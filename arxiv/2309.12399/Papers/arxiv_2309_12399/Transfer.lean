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

public import Papers.arxiv_2309_12399.MUBFormula
public import Mathlib.Computability.Partrec
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.ModelTheory.Definability
import Mathlib.Computability.Primrec.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2309_12399.CauchyIndex
import TauCeti.ModelTheory.Algebra.OrderedRing.SignCondition

/-!
# Transfer of Mutually Unbiased Bases Across Real Closed Fields

This module formalizes Section 6 (`\label{sec:other}`, `main.tex:240-269`), Section 7
(`main.tex:276`), and the Abstract (`main.tex:61`) of `arXiv:2309.12399`:

- **Universal RCF transfer**: for every ordered real closed field `R`, `ExistsMUBOver R d k ↔
  ExistsMUB d k` (for `d > 0`), and `maxMUBOver R d = maxMUB d` (for `d ≥ 2`).
- **Real closed subfields of `ℝ`**: for any real closed subfield `M : Subfield ℝ`, if `k` MUBs
  exist in `ℂ^d` (in particular for the maximum `k = maxMUB d`), then there exist `k` MUBs in
  `ℂ^d` whose vector entries all have real and imaginary parts in `M` (`main.tex:276`).
- **Real algebraic numbers** (`realAlgebraicSubfield := (algebraicClosure ℚ ℝ).toSubfield`):
  characterized as roots of nonzero polynomials in `ℤ[X]`, proved `IsRealClosed`, yielding
  MUB realization with algebraic complex parameters (`main.tex:257,276`).
- **First-order definable real numbers** (`IsDefinableReal`): characterized as coinciding with
  the real algebraic numbers via uniform RCF quantifier elimination, yielding MUB realization
  with definable complex parameters (`main.tex:61`).
- **Computable real numbers** (`IsComputableReal`): every real algebraic number admits a
  computable rational approximation algorithm (via exact integer dyadic bisection of its minimal
  polynomial), yielding MUB realization with computable complex parameters (`main.tex:61,257`).

## Main definitions

- `Papers.arxiv_2309_12399.realAlgebraicSubfield`: the subfield of real algebraic numbers in
  `ℝ`.
- `Papers.arxiv_2309_12399.IsDefinableReal`: parameter-free `L_or`-definability of a real
  number in `ℝ`.
- `Papers.arxiv_2309_12399.IsComputableReal`: existence of a computable rational approximation
  algorithm achieving precision `1 / (n + 1)` for every `n : ℕ`.

## Main results

- `Papers.arxiv_2309_12399.existsMUBOver_iff_existsMUB`,
  `Papers.arxiv_2309_12399.maxMUBOver_eq_maxMUB`: universal transfer across all real closed
  fields.
- `Papers.arxiv_2309_12399.existsMUB_mem_subfield_of_isRealClosed`,
  `Papers.arxiv_2309_12399.existsMUB_maxMUB_mem_subfield_of_isRealClosed`: realization inside
  any real closed subfield of `ℝ`.
- `Papers.arxiv_2309_12399.isRealClosed_realAlgebraicSubfield`,
  `Papers.arxiv_2309_12399.existsMUB_maxMUB_realAlgebraic`: real algebraic transfer.
- `Papers.arxiv_2309_12399.isDefinableReal_iff_isAlgebraic`,
  `Papers.arxiv_2309_12399.existsMUB_maxMUB_definable`: definable real transfer.
- `Papers.arxiv_2309_12399.isComputableReal_of_isAlgebraic`,
  `Papers.arxiv_2309_12399.existsMUB_maxMUB_computable`: computable real transfer.
-/

public section

namespace Papers.arxiv_2309_12399

open FirstOrder FirstOrder.Language Polynomial MvPolynomial
open scoped BigOperators InnerProductSpace

universe u

section UniversalRCFTransfer

/-- **Universal RCF Transfer for MUB Existence** (`main.tex:257`):
for any ordered real closed field `R`, `k` MUBs exist in `(R[i])^d` iff `k` MUBs exist in `ℂ^d`
(for every dimension `d > 0`). -/
theorem existsMUBOver_iff_existsMUB (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {d k : ℕ} (hd : 0 < d) :
    ExistsMUBOver R d k ↔ ExistsMUB d k := by
  let _ := Ring.compatibleRingOfRing R
  let _ := Language.orderStructure R
  rw [← realize_mubSentence_iff_existsMUBOver R, realize_sentence_iff_real R,
    realize_mubSentence_real_iff hd]

/-- **Universal RCF Transfer for Maximum MUB Cardinality** (`main.tex:257,276`):
for any ordered real closed field `R` and any dimension `d ≥ 2`, the maximum number of MUBs in
`(R[i])^d` equals the maximum number of MUBs in `ℂ^d`. -/
theorem maxMUBOver_eq_maxMUB (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {d : ℕ} (hd : 2 ≤ d) :
    maxMUBOver R d = maxMUB d := by
  apply le_antisymm
  · exact le_maxMUB hd ((existsMUBOver_iff_existsMUB R (by omega)).mp (existsMUBOver_maxMUBOver hd))
  · exact le_maxMUBOver hd ((existsMUBOver_iff_existsMUB R (by omega)).mpr (existsMUB_maxMUB hd))

/-- **Realization inside any Real Closed Subfield of `ℝ`** (`main.tex:276`):
for any real closed subfield `M : Subfield ℝ`, if `k` MUBs exist in `ℂ^d` (`d > 0`), then there
exists a family of `k` mutually unbiased orthonormal bases `B` of `ℂ^d` whose coordinates all have
real and imaginary parts in `M`. -/
theorem existsMUB_mem_subfield_of_isRealClosed (M : Subfield ℝ) [IsRealClosed M]
    {d k : ℕ} (hd : 0 < d) (h : ExistsMUB d k) :
    ∃ B : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      IsMutuallyUnbiasedBases B ∧
      ∀ (m : Fin k) (i j : Fin d), (B m i j).re ∈ M ∧ (B m i j).im ∈ M := by
  have _ : IsOrderedAddMonoid M :=
    { add_le_add_left := fun _ _ hab c => add_le_add_left (α := ℝ) hab c.1 }
  have _ : ZeroLEOneClass M := ⟨(zero_le_one : (0 : ℝ) ≤ 1)⟩
  have _ : IsStrictOrderedRing M :=
    IsStrictOrderedRing.of_mul_pos fun _ _ ha hb => mul_pos (α := ℝ) ha hb
  obtain ⟨ψM, hψM⟩ := (existsMUBOver_iff_existsMUB M hd).mpr h
  -- Embed `ψM` from `M[i]^d` into `ℝ[i]^d` and then into `ℂ^d` via `QuadraticAlgebra.equivComplex`.
  let ψR : Fin k → Fin d → Fin d → QuadraticAlgebra ℝ (-1) 0 :=
    fun m i r => mapComplexRCF M.subtype (ψM m i r)
  have hψR : IsMUBFamilyOver ℝ ψR := hψM.map M.subtype
  let v : Fin k → Fin d → EuclideanSpace ℂ (Fin d) :=
    fun m i => WithLp.toLp 2 (fun r => QuadraticAlgebra.equivComplex (ψR m i r))
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have horth : ∀ m, Orthonormal ℂ (v m) := by
    intro m
    rw [orthonormal_iff_ite]
    intro i j
    have h1 := congrArg QuadraticAlgebra.equivComplex (hψR.1 m j i)
    rw [equivComplex_hermInner] at h1
    by_cases hij : i = j
    · subst hij; simpa [v] using h1
    · have hji : j ≠ i := Ne.symm hij
      simpa [v, hij, hji] using h1
  have hmub : ∀ m n, m ≠ n → ∀ i j, ‖⟪v m i, v n j⟫_ℂ‖ ^ 2 = (1 : ℝ) / d := by
    intro m n hmn i j
    have h1 := hψR.2 n m hmn.symm j i
    rw [norm_eq_norm_sq_equivComplex, equivComplex_hermInner] at h1
    exact eq_div_of_mul_eq hdR (by linarith)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hcard : Fintype.card (Fin d) = Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by simp
  let B : Fin k → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun m => (basisOfOrthonormalOfCardEqFinrank (horth m) hcard).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using horth m)
  refine ⟨B, ?_, fun m i j => ?_⟩
  · rw [isMutuallyUnbiasedBases_iff_pairwise]
    intro m n hmn i j
    simpa [B, coe_basisOfOrthonormalOfCardEqFinrank] using hmub m n hmn i j
  · have hBj : B m i = v m i := by
      change ((basisOfOrthonormalOfCardEqFinrank (horth m) hcard).toOrthonormalBasis _ : Fin d →
        _) i = _
      simp [coe_basisOfOrthonormalOfCardEqFinrank]
    rw [hBj]
    simp only [v, QuadraticAlgebra.re_equivComplex,
      QuadraticAlgebra.im_equivComplex, ψR, re_mapComplexRCF, im_mapComplexRCF,
      Subfield.coe_subtype]
    exact ⟨(ψM m i j).re.2, (ψM m i j).im.2⟩

/-- **Maximal MUB realization inside any Real Closed Subfield of `ℝ`** (`main.tex:276`):
for any real closed subfield `M : Subfield ℝ` and any dimension `d ≥ 2`, there exists a maximal
set of `maxMUB d` mutually unbiased bases in `ℂ^d` whose vector entries all have real and
imaginary parts in `M`. -/
theorem existsMUB_maxMUB_mem_subfield_of_isRealClosed (M : Subfield ℝ) [IsRealClosed M]
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : Fin (maxMUB d) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      IsMutuallyUnbiasedBases B ∧
      ∀ (m : Fin (maxMUB d)) (i j : Fin d), (B m i j).re ∈ M ∧ (B m i j).im ∈ M :=
  existsMUB_mem_subfield_of_isRealClosed M (by omega) (existsMUB_maxMUB hd)

end UniversalRCFTransfer

section RealAlgebraicNumbers

/-- The subfield of real algebraic numbers in `ℝ`, defined as the underlying subfield of
`algebraicClosure ℚ ℝ` (`main.tex:257`). -/
noncomputable def realAlgebraicSubfield : Subfield ℝ :=
  (algebraicClosure ℚ ℝ).toSubfield

/-- A real number belongs to `realAlgebraicSubfield` iff it is algebraic over `ℚ`. -/
theorem mem_realAlgebraicSubfield_iff_isAlgebraic {x : ℝ} :
    x ∈ realAlgebraicSubfield ↔ IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff

/-- A real number belongs to `realAlgebraicSubfield` iff it is a root of a nonzero integer
polynomial (`main.tex:257`). -/
theorem mem_realAlgebraicSubfield_iff_exists_int_poly {x : ℝ} :
    x ∈ realAlgebraicSubfield ↔ ∃ p : ℤ[X], p ≠ 0 ∧ Polynomial.aeval x p = 0 := by
  rw [mem_realAlgebraicSubfield_iff_isAlgebraic]
  constructor
  · rintro ⟨q, hq_ne, hq_eval⟩
    -- Clear denominators of `q : ℚ[X]` using the product of all coefficient denominators.
    let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).pos
    let p : ℤ[X] := ∑ i ∈ q.support,
      Polynomial.C ((q.coeff i).num * ((D / (q.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
    have hp_map : p.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      dsimp only [p]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i ∈ q.support
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
          have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
          have hden0 : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff i).den_nz
          have hmul : q.coeff i * ((q.coeff i).den : ℚ) = ((q.coeff i).num : ℚ) :=
            calc
              q.coeff i * ((q.coeff i).den : ℚ)
                = ((q.coeff i).num / (q.coeff i).den : ℚ) * (q.coeff i).den := by
                  rw [Rat.num_div_den]
              _ = ((q.coeff i).num : ℚ) := div_mul_cancel₀ _ hden0
          rw [Nat.cast_div hdvd hden0, ← mul_div_assoc, div_eq_iff hden0, mul_assoc, hmul, mul_comm]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd hi h
      · have h0 : Finset.sum q.support (fun j =>
            if i = j then (q.coeff j).num * ↑(D / (q.coeff j).den) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [show i ≠ j from fun h => hi (h ▸ hj)]
        rw [h0, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
    have hp_ne : p ≠ 0 := by
      intro hp0
      rw [hp0, Polynomial.map_zero] at hp_map
      have hC : (Polynomial.C (D : ℚ)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDpos.ne')
      exact mul_ne_zero hC hq_ne hp_map.symm
    refine ⟨p, hp_ne, ?_⟩
    have hint : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
    have hcomp : Polynomial.aeval x p = Polynomial.aeval x (p.map (Int.castRingHom ℚ)) := by
      rw [hint, Polynomial.aeval_map_algebraMap]
    rw [hcomp, hp_map, map_mul, hq_eval, mul_zero]
  · rintro ⟨p, hp_ne, hp_eval⟩
    refine ⟨p.map (Int.castRingHom ℚ), ?_, ?_⟩
    · exact fun h => hp_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
    · have hint : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
      have hcomp : Polynomial.aeval x (p.map (Int.castRingHom ℚ)) = Polynomial.aeval x p := by
        rw [hint, Polynomial.aeval_map_algebraMap]
      rw [hcomp, hp_eval]

/-- The real algebraic numbers form a real closed field (`main.tex:257`). -/
instance isRealClosed_realAlgebraicSubfield : IsRealClosed realAlgebraicSubfield := by
  have _ : IsOrderedAddMonoid realAlgebraicSubfield :=
    { add_le_add_left := fun _ _ hab c => add_le_add_left (α := ℝ) hab c.1 }
  have _ : ZeroLEOneClass realAlgebraicSubfield := ⟨(zero_le_one : (0 : ℝ) ≤ 1)⟩
  have _ : IsStrictOrderedRing realAlgebraicSubfield :=
    IsStrictOrderedRing.of_mul_pos fun _ _ ha hb => mul_pos (α := ℝ) ha hb
  refine IsRealClosed.of_linearOrderedField (fun {a} ha => ?_) (fun {p} hp => ?_)
  · -- `√a` satisfies `X^2 - a = 0` over `algebraicClosure ℚ ℝ`, hence lies in it.
    let s : ℝ := Real.sqrt a.1
    have hs_alg : IsAlgebraic (algebraicClosure ℚ ℝ) s := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (⟨a.1, a.2⟩ : algebraicClosure ℚ ℝ), ?_, ?_⟩
      · intro h0
        have := congrArg (fun f => f.coeff 2) h0
        simp at this
      · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          IntermediateField.algebraMap_apply, s, Real.sq_sqrt (show (0 : ℝ) ≤ a.1 from ha),
          sub_self]
    have hs_mem : s ∈ algebraicClosure ℚ ℝ := by
      have h1 : s ∈ algebraicClosure (algebraicClosure ℚ ℝ) ℝ := mem_algebraicClosure_iff.mpr hs_alg
      rw [algebraicClosure.algebraicClosure_eq_bot] at h1
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h1
      simp [← hy]
    refine ⟨⟨s, hs_mem⟩, ?_⟩
    apply Subtype.ext
    change a.1 = s * s
    rw [← sq, Real.sq_sqrt (show (0 : ℝ) ≤ a.1 from ha)]
  · -- Map `p` to `ℝ[X]`, extract a real root `r`, and show `r ∈ algebraicClosure ℚ ℝ`.
    let pR : ℝ[X] := p.map realAlgebraicSubfield.subtype
    have hpR_odd : Odd pR.natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hpR_odd
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hp
      exact Nat.not_odd_zero hp
    let e : realAlgebraicSubfield ≃+* algebraicClosure ℚ ℝ :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let pA : (algebraicClosure ℚ ℝ)[X] := p.map e.toRingHom
    have hr_alg : IsAlgebraic (algebraicClosure ℚ ℝ) r := by
      refine ⟨pA, fun h => hp_ne (Polynomial.map_injective _ e.injective (by simpa using h)), ?_⟩
      have hcomp : (algebraMap (algebraicClosure ℚ ℝ) ℝ).comp e.toRingHom =
          realAlgebraicSubfield.subtype := by ext x; rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      simpa [pR, Polynomial.IsRoot, Polynomial.eval_map] using hr
    have hr_mem : r ∈ algebraicClosure ℚ ℝ := by
      have h1 : r ∈ algebraicClosure (algebraicClosure ℚ ℝ) ℝ := mem_algebraicClosure_iff.mpr hr_alg
      rw [algebraicClosure.algebraicClosure_eq_bot] at h1
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h1
      simp [← hy]
    refine ⟨⟨r, hr_mem⟩, ?_⟩
    apply Subtype.val_injective
    have hev : realAlgebraicSubfield.subtype (p.eval ⟨r, hr_mem⟩) = pR.eval r := by
      simp only [pR, Polynomial.eval_map]
      exact Polynomial.hom_eval₂ p (RingHom.id _) realAlgebraicSubfield.subtype ⟨r, hr_mem⟩
    change realAlgebraicSubfield.subtype (p.eval ⟨r, hr_mem⟩) = 0
    rw [hev]
    exact hr

/-- **Real Algebraic MUB Realization** (`main.tex:257,276`):
for any dimension `d ≥ 2`, the maximum number `maxMUB d` of MUBs in `ℂ^d` is achieved by a
family whose coordinates all have real algebraic real and imaginary parts. -/
theorem existsMUB_maxMUB_realAlgebraic {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : Fin (maxMUB d) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      IsMutuallyUnbiasedBases B ∧
      ∀ (m : Fin (maxMUB d)) (i j : Fin d),
        IsAlgebraic ℚ (B m i j).re ∧ IsAlgebraic ℚ (B m i j).im := by
  obtain ⟨B, hB, hmem⟩ := existsMUB_maxMUB_mem_subfield_of_isRealClosed realAlgebraicSubfield hd
  exact ⟨B, hB, fun m i j =>
    ⟨mem_realAlgebraicSubfield_iff_isAlgebraic.mp (hmem m i j).1,
     mem_realAlgebraicSubfield_iff_isAlgebraic.mp (hmem m i j).2⟩⟩

end RealAlgebraicNumbers

section DefinableReals

/-- A real number `r` is first-order definable (without parameters) in the ordered ring `(ℝ, L_or)`
if `{![r]}` is `∅`-definable in `L_or` (`main.tex:61`). -/
@[expose] def IsDefinableReal (r : ℝ) : Prop :=
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  (∅ : Set ℝ).Definable L_or ({fun _ : Fin 1 => r} : Set (Fin 1 → ℝ))

/-- Every real algebraic number is first-order definable in `(ℝ, L_or)` without parameters. -/
theorem isDefinableReal_of_isAlgebraic {r : ℝ} (hr : IsAlgebraic ℚ r) : IsDefinableReal r := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  obtain ⟨p, hp_ne, hp_eval⟩ := mem_realAlgebraicSubfield_iff_exists_int_poly.mp
    (mem_realAlgebraicSubfield_iff_isAlgebraic.mpr hr)
  -- Isolate `r` among the finitely many real roots of `p` by rational endpoints `a < r < b`.
  let pR : ℝ[X] := p.map (Int.castRingHom ℝ)
  have hpR_ne : pR ≠ 0 :=
    fun h => hp_ne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
  let otherRoots : Finset ℝ := pR.roots.toFinset.erase r
  have hbelow : ∃ a : ℚ, (a : ℝ) < r ∧ ∀ z ∈ otherRoots, z < r → z < (a : ℝ) := by
    let leftRoots := otherRoots.filter (· < r)
    by_cases hne : leftRoots.Nonempty
    · let m := leftRoots.max' hne
      have hm_lt : m < r := (Finset.mem_filter.mp (Finset.max'_mem leftRoots hne)).2
      obtain ⟨a, hma, har⟩ := exists_rat_btwn hm_lt
      refine ⟨a, har, fun z hz hzr => ?_⟩
      have hle : z ≤ m := Finset.le_max' leftRoots z (Finset.mem_filter.mpr ⟨hz, hzr⟩)
      exact lt_of_le_of_lt hle hma
    · obtain ⟨a, _, har⟩ := exists_rat_btwn (sub_one_lt r)
      refine ⟨a, har, fun z hz hzr => ?_⟩
      exact absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzr⟩⟩ hne
  have habove : ∃ b : ℚ, r < (b : ℝ) ∧ ∀ z ∈ otherRoots, r < z → (b : ℝ) < z := by
    let rightRoots := otherRoots.filter (r < ·)
    by_cases hne : rightRoots.Nonempty
    · let m := rightRoots.min' hne
      have hm_gt : r < m := (Finset.mem_filter.mp (Finset.min'_mem rightRoots hne)).2
      obtain ⟨b, hrb, hbm⟩ := exists_rat_btwn hm_gt
      refine ⟨b, hrb, fun z hz hrz => ?_⟩
      have hle : m ≤ z := Finset.min'_le rightRoots z (Finset.mem_filter.mpr ⟨hz, hrz⟩)
      exact lt_of_lt_of_le hbm hle
    · obtain ⟨b, hrb, _⟩ := exists_rat_btwn (lt_add_one r)
      refine ⟨b, hrb, fun z hz hrz => ?_⟩
      exact absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hrz⟩⟩ hne
  obtain ⟨a, har, hbelow⟩ := hbelow
  obtain ⟨b, hrb, habove⟩ := habove
  -- Characterize `{r}` as the sign condition: `p(x) = 0 ∧ a.den * x - a.num > 0 ∧ b.num - b.den * x
  -- > 0`.
  let mvP : MvPolynomial (Fin 1 ⊕ Fin 0) ℤ :=
    Polynomial.aeval (MvPolynomial.X (Sum.inl (0 : Fin 1))) p
  let mvLo : MvPolynomial (Fin 1 ⊕ Fin 0) ℤ :=
    MvPolynomial.C (a.den : ℤ) * MvPolynomial.X (Sum.inl 0) - MvPolynomial.C a.num
  let mvHi : MvPolynomial (Fin 1 ⊕ Fin 0) ℤ :=
    MvPolynomial.C b.num - MvPolynomial.C (b.den : ℤ) * MvPolynomial.X (Sum.inl 0)
  let polys : Fin 3 → MvPolynomial (Fin 1 ⊕ Fin 0) ℤ := ![mvP, mvLo, mvHi]
  let Φ : (Fin 3 → SignType) → Prop := fun s => s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 1
  obtain ⟨φ, -, hφ⟩ := BoundedFormula.exists_isQF_realize_iff_sign.{0, 0, 0} polys Φ
  have hreal_iff : ∀ (v : Fin 1 → ℝ) (xs : Fin 0 → ℝ), φ.Realize v xs ↔ v 0 = r := by
    intro v xs
    rw [hφ ℝ v xs]
    have h0 : MvPolynomial.aeval (Sum.elim v xs) mvP = pR.eval (v 0) := by
      dsimp only [mvP, pR]
      rw [Polynomial.eval_map]
      have haux : ∀ q : ℤ[X],
          MvPolynomial.aeval (Sum.elim v xs)
            (Polynomial.aeval
              (MvPolynomial.X (Sum.inl (0 : Fin 1)) : MvPolynomial (Fin 1 ⊕ Fin 0) ℤ) q) =
          Polynomial.eval₂ (Int.castRingHom ℝ) (v 0) q := fun q => by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add, map_add, Polynomial.eval₂_add, ih₁, ih₂]
        | monomial k c =>
          rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
            MvPolynomial.aeval_X, Sum.elim_inl, Int.coe_castRingHom]
          simp only [eq_intCast, map_intCast]
      exact haux p
    have h1 : 0 < MvPolynomial.aeval (Sum.elim v xs) mvLo ↔ (a : ℝ) < v 0 := by
      dsimp only [mvLo]
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inl,
        eq_intCast, map_intCast, map_natCast, sub_pos]
      have ha_den : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr a.pos
      have hrat : (a : ℝ) = (a.num : ℝ) / (a.den : ℝ) := by exact_mod_cast (Rat.num_div_den a).symm
      rw [hrat, div_lt_iff₀ ha_den, mul_comm]
    have h2 : 0 < MvPolynomial.aeval (Sum.elim v xs) mvHi ↔ v 0 < (b : ℝ) := by
      dsimp only [mvHi]
      simp only [map_sub, map_mul, MvPolynomial.aeval_X, Sum.elim_inl,
        eq_intCast, map_intCast, map_natCast, sub_pos]
      have hb_den : (0 : ℝ) < (b.den : ℝ) := Nat.cast_pos.mpr b.pos
      have hrat : (b : ℝ) = (b.num : ℝ) / (b.den : ℝ) := by exact_mod_cast (Rat.num_div_den b).symm
      rw [hrat, lt_div_iff₀ hb_den, mul_comm]
    have hp0 : polys 0 = mvP := rfl
    have hp1 : polys 1 = mvLo := rfl
    have hp2 : polys 2 = mvHi := rfl
    simp only [Φ, hp0, hp1, hp2, sign_eq_zero_iff, sign_eq_one_iff, h0, h1, h2]
    constructor
    · rintro ⟨hroot, hlo, hhi⟩
      by_contra hne
      have hmem : v 0 ∈ otherRoots := Finset.mem_erase.mpr
        ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpR_ne).mpr hroot)⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hbelow (v 0) hmem hlt]
      · linarith [habove (v 0) hmem hgt]
    · rintro hvr
      rw [hvr]
      refine ⟨?_, har, hrb⟩
      simpa [pR, Polynomial.eval_map, Polynomial.aeval_def] using hp_eval
  rw [IsDefinableReal, Set.definable_iff_exists_formula_sum]
  refine ⟨Formula.relabel Sum.inr φ, ?_⟩
  ext v
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Formula.realize_relabel]
  have hcomp : Sum.elim (Subtype.val : (∅ : Set ℝ) → ℝ) v ∘ Sum.inr = v := by ext i; rfl
  rw [hcomp, Formula.Realize, hreal_iff v]
  exact ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩

/-- Every parameter-free `L_or`-definable real number is algebraic over `ℚ` (via uniform RCF
quantifier elimination and polynomial continuity). -/
theorem isAlgebraic_of_isDefinableReal {r : ℝ} (hr : IsDefinableReal r) : IsAlgebraic ℚ r := by
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  rw [IsDefinableReal, Set.definable_iff_exists_formula_sum] at hr
  obtain ⟨φ₀, hφ₀⟩ := hr
  let proj : (∅ : Set ℝ) ⊕ Fin 1 → Fin 1 := Sum.elim (fun y => False.elim y.2) id
  let φ : L_or.Formula (Fin 1) := Formula.relabel proj φ₀
  obtain ⟨ψ, hψ_qf, hψ⟩ := exists_isQF_realize_iff_of_isRealClosed.{0, 0} φ
  obtain ⟨m, p, Φ, hp⟩ := BoundedFormula.IsQF.exists_realize_iff_sign.{0, 0} hψ_qf
  have hsing : ∀ x : ℝ, Φ (fun i => SignType.sign
      (MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => x) default) (p i))) ↔ x = r := by
    intro x
    rw [← hp ℝ (fun _ => x) default, ← hψ ℝ (fun _ => x) default]
    have hmem : (fun _ : Fin 1 => x) ∈ ({fun _ : Fin 1 => r} : Set (Fin 1 → ℝ)) ↔ x = r := by
      simp [funext_iff]
    rw [← hmem, hφ₀]
    simp only [Set.mem_ofPred_eq]
    rw [Formula.boundedFormula_realize_eq_realize, Formula.realize_relabel]
    have hcomp : (fun _ : Fin 1 => x) ∘ proj =
        Sum.elim (Subtype.val : (∅ : Set ℝ) → ℝ) (fun _ : Fin 1 => x) := by
      ext (y | i)
      · exact False.elim y.2
      · rfl
    rw [hcomp]
  -- Convert each `p i : MvPolynomial (Fin 1 ⊕ Fin 0) ℤ` into a univariate `q i : ℤ[X]`.
  let q : Fin m → ℤ[X] := fun i =>
    MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => Polynomial.X) default) (p i)
  have hq_eval : ∀ (i : Fin m) (x : ℝ),
      Polynomial.aeval x (q i) =
        MvPolynomial.aeval (Sum.elim (fun _ : Fin 1 => x) default) (p i) := by
    intro i x
    dsimp only [q]
    induction (p i) using MvPolynomial.induction_on with
    | C c => simp
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | mul_X f a ih =>
      rcases a with j | j
      · rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Polynomial.aeval_X,
          MvPolynomial.aeval_X, Sum.elim_inl, ih]
      · exact Fin.elim0 j
  -- If `r` is not a root of any nonzero `q i`, continuity preserves all signs on a neighborhood.
  by_contra hnotalg
  have hno_root : ∀ i : Fin m, q i ≠ 0 → Polynomial.aeval r (q i) ≠ 0 := by
    intro i hq0 hroot
    exact hnotalg (mem_realAlgebraicSubfield_iff_isAlgebraic.mp
      (mem_realAlgebraicSubfield_iff_exists_int_poly.mpr ⟨q i, hq0, hroot⟩))
  have hcont : ∀ i : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, |x - r| < δ → SignType.sign (Polynomial.aeval x (q i)) =
        SignType.sign (Polynomial.aeval r (q i)) := by
    intro i
    by_cases hq0 : q i = 0
    · exact ⟨1, zero_lt_one, fun x _ => by simp [hq0]⟩
    · have hne : Polynomial.aeval r (q i) ≠ 0 := hno_root i hq0
      let f : ℝ → ℝ := fun x => Polynomial.eval x ((q i).map (Int.castRingHom ℝ))
      have hf_eq : ∀ x, f x = Polynomial.aeval x (q i) := fun x => by
        simp [f, Polynomial.eval_map, Polynomial.aeval_def]
      have hf_cont : ContinuousAt f r := ((q i).map (Int.castRingHom ℝ)).continuous.continuousAt
      have hne' : f r ≠ 0 := by rwa [hf_eq]
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (|f r|) (abs_pos.mpr hne')
      refine ⟨δ, hδpos, fun x hx => ?_⟩
      have hdist : |f x - f r| < |f r| := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hx)
      rw [← hf_eq x, ← hf_eq r]
      rcases lt_or_gt_of_ne hne' with hneg | hpos
      · rw [abs_of_neg hneg] at hdist
        have hfx : f x < 0 := by linarith [(abs_lt.mp hdist).2]
        rw [sign_neg hneg, sign_neg hfx]
      · rw [abs_of_pos hpos] at hdist
        have hfx : 0 < f x := by linarith [(abs_lt.mp hdist).1]
        rw [sign_pos hpos, sign_pos hfx]
  choose δ hδpos hδ using hcont
  have hδ_ne : (Finset.univ.image δ).Nonempty := by
    by_cases hm : m = 0
    · exfalso
      have h0 := (hsing (r + 1)).mp (by
        have hr0 := (hsing r).mpr rfl
        convert hr0 using 1)
      linarith
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      exact (Finset.univ_nonempty).image δ
  let ε : ℝ := (Finset.univ.image δ).min' hδ_ne
  have hεpos : 0 < ε := by
    have hmem := Finset.min'_mem (Finset.univ.image δ) hδ_ne
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    dsimp only [ε]
    rw [← hi]
    exact hδpos i
  have hsame : ∀ i : Fin m,
      SignType.sign (Polynomial.aeval (r + ε / 2) (q i)) =
        SignType.sign (Polynomial.aeval r (q i)) := fun i => by
    apply hδ i
    have hle : ε ≤ δ i := Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ i))
    rw [add_sub_cancel_left, abs_of_pos (half_pos hεpos)]
    linarith
  have hsat : r + ε / 2 = r := by
    rw [← hsing (r + ε / 2)]
    have hr_sat := (hsing r).mpr rfl
    have heq : (fun i => SignType.sign (MvPolynomial.aeval
        (Sum.elim (fun _ : Fin 1 => r + ε / 2) default) (p i))) =
        (fun i => SignType.sign (MvPolynomial.aeval
          (Sum.elim (fun _ : Fin 1 => r) default) (p i))) := by
      funext i
      rw [← hq_eval i, ← hq_eval i, hsame i]
    rwa [heq]
  linarith

/-- A real number is parameter-free `L_or`-definable in `ℝ` iff it is real algebraic. -/
theorem isDefinableReal_iff_isAlgebraic {r : ℝ} : IsDefinableReal r ↔ IsAlgebraic ℚ r :=
  ⟨isAlgebraic_of_isDefinableReal, isDefinableReal_of_isAlgebraic⟩

/-- **Definable Complex Parameters MUB Realization** (`main.tex:61`):
in any dimension `d ≥ 2`, the maximum number `maxMUB d` of MUBs in `ℂ^d` is achieved with
first-order definable real and imaginary parts. -/
theorem existsMUB_maxMUB_definable {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : Fin (maxMUB d) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      IsMutuallyUnbiasedBases B ∧
      ∀ (m : Fin (maxMUB d)) (i j : Fin d),
        IsDefinableReal (B m i j).re ∧ IsDefinableReal (B m i j).im := by
  obtain ⟨B, hB, halg⟩ := existsMUB_maxMUB_realAlgebraic hd
  exact ⟨B, hB, fun m i j =>
    ⟨isDefinableReal_of_isAlgebraic (halg m i j).1,
     isDefinableReal_of_isAlgebraic (halg m i j).2⟩⟩

end DefinableReals

section ComputableReals

/-- A real number `r` is computable (`main.tex:61,257`) if there exist computable integer/natural
functions `(f, g)` outputting rational approximations `f n / g n` (with `0 < g n`) within
precision `1 / (n + 1)` of `r` for every `n : ℕ`. -/
@[expose] def IsComputableReal (r : ℝ) : Prop :=
  ∃ (f : ℕ → ℤ) (g : ℕ → ℕ), Computable f ∧ Computable g ∧
    ∀ n : ℕ, 0 < g n ∧ |r - (f n : ℝ) / (g n : ℝ)| ≤ 1 / ((n : ℝ) + 1)

/-- Homogeneous integer evaluation of `p : ℤ[X]` at `num / 2^e`:
`homogEval p num e = ∑ i ∈ range (d + 1), p.coeff i * num ^ i * (2 ^ e) ^ (d - i)`. -/
private def homogEval (p : ℤ[X]) (d : ℕ) (num : ℤ) (e : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), p.coeff i * num ^ i * ((2 : ℤ) ^ e) ^ (d - i)

private theorem homogEval_cast_real (p : ℤ[X]) {d : ℕ} (hdeg : p.natDegree ≤ d)
    (num : ℤ) (e : ℕ) :
    (homogEval p d num e : ℝ) =
      ((2 : ℝ) ^ e) ^ d * Polynomial.aeval ((num : ℝ) / (2 : ℝ) ^ e) p := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have h2ne : (2 : ℝ) ^ e ≠ 0 := h2pos.ne'
  rw [homogEval, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (f := algebraMap ℤ ℝ) (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hile : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [div_pow]
  have hpow : ((2 : ℝ) ^ e) ^ d = ((2 : ℝ) ^ e) ^ (d - i) * ((2 : ℝ) ^ e) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hile]
  rw [hpow]
  simp only [eq_intCast]
  field_simp [h2ne]

/-- Primitive recursiveness of natural-number exponentiation via `Nat.Primrec.pow`. -/
private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Helper encoding `(isNeg, mag) : Bool × ℕ` into `ℤ`. -/
private def ofBoolNat (p : Bool × ℕ) : ℤ :=
  if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

/-- Helper decoding `z : ℤ` into `(isNeg, natAbs)`. -/
private def toBoolNat (z : ℤ) : Bool × ℕ :=
  (decide (z < 0), z.natAbs)

private theorem ofBoolNat_toBoolNat (z : ℤ) : ofBoolNat (toBoolNat z) = z := by
  dsimp only [ofBoolNat, toBoolNat]
  by_cases hz : z < 0
  · simp [hz, abs_of_neg hz]
  · simp [hz, abs_of_nonneg (not_lt.mp hz)]

private theorem primrec_ofBoolNat : Primrec ofBoolNat := by
  rw [← Primrec.encode_iff]
  have hfun : (fun p : Bool × ℕ => Encodable.encode (ofBoolNat p)) =
      fun p => if p.1 then (if p.2 = 0 then 0 else 2 * (p.2 - 1) + 1) else 2 * p.2 := by
    funext ⟨b, a⟩
    cases b with
    | false =>
      change Equiv.intEquivNat (Int.ofNat a) = 2 * a
      rfl
    | true =>
      cases a with
      | zero =>
        change Equiv.intEquivNat (Int.ofNat 0) = 0
        rfl
      | succ k =>
        change Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1
        rfl
  rw [hfun]
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_double_succ.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))))
    (Primrec.nat_double.comp Primrec.snd)

private theorem primrec_toBoolNat : Primrec toBoolNat := by
  have hfun : toBoolNat = fun z : ℤ =>
      let n := Encodable.encode z
      (n.bodd, if n.bodd then n.div2 + 1 else n.div2) := by
    funext z
    cases z with
    | ofNat k =>
      have henc : Encodable.encode (Int.ofNat k) = 2 * k := rfl
      dsimp only [toBoolNat]
      rw [henc]
      simp [Nat.bodd_mul, Nat.div2_val]
    | negSucc k =>
      have henc : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl
      have hbodd : (2 * k + 1).bodd = true := by simp [Nat.bodd_mul]
      have hdiv2 : (2 * k + 1).div2 = k := by simp [Nat.div2_val]
      dsimp only [toBoolNat]
      rw [henc, hbodd, hdiv2]
      simp
  rw [hfun]
  have henc : Primrec (fun z : ℤ => Encodable.encode z) := Primrec.encode
  have hb : Primrec (fun z : ℤ => (Encodable.encode z).bodd) := Primrec.nat_bodd.comp henc
  have hd : Primrec (fun z : ℤ => (Encodable.encode z).div2) := Primrec.nat_div2.comp henc
  exact hb.pair (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.succ.comp hd) hd)

private theorem primrec_ofNat_int : Primrec (fun n : ℕ => (n : ℤ)) :=
  primrec_ofBoolNat.comp ((Primrec.const false).pair Primrec.id)

private theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hfun : (fun p : ℤ × ℤ => p.1 * p.2) = fun p =>
      let a := toBoolNat p.1
      let b := toBoolNat p.2
      ofBoolNat (xor a.1 b.1, a.2 * b.2) := by
    funext ⟨x, y⟩
    dsimp only [toBoolNat, ofBoolNat]
    by_cases hx : x < 0 <;> by_cases hy : y < 0
    · simp only [hx, hy, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul,
        Int.natCast_natAbs, abs_of_neg hx, abs_of_neg hy]
      ring
    · simp only [hx, hy, decide_true, decide_false, Bool.xor_false, ↓reduceIte, Nat.cast_mul,
        Int.natCast_natAbs, abs_of_neg hx, abs_of_nonneg (not_lt.mp hy)]
      ring
    · simp only [hx, hy, decide_true, decide_false, Bool.xor_true, Bool.not_false, ↓reduceIte,
        Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hx), abs_of_neg hy]
      ring
    · simp only [hx, hy, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul,
        Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hx), abs_of_nonneg (not_lt.mp hy)]
  change Primrec (fun p : ℤ × ℤ => p.1 * p.2)
  rw [hfun]
  have ha : Primrec (fun p : ℤ × ℤ => toBoolNat p.1) := primrec_toBoolNat.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ => toBoolNat p.2) := primrec_toBoolNat.comp Primrec.snd
  have hxor : Primrec (fun p : ℤ × ℤ => xor (toBoolNat p.1).1 (toBoolNat p.2).1) :=
    (Primrec.dom_bool₂ xor).comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)
  exact primrec_ofBoolNat.comp
    (hxor.pair (Primrec.nat_mul.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb)))

private theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hfun : (fun p : ℤ × ℤ => p.1 + p.2) = fun p =>
      let a := toBoolNat p.1
      let b := toBoolNat p.2
      if a.1 = b.1 then ofBoolNat (a.1, a.2 + b.2)
      else if a.2 ≤ b.2 then ofBoolNat (b.1, b.2 - a.2)
      else ofBoolNat (a.1, a.2 - b.2) := by
    funext ⟨x, y⟩
    dsimp only [toBoolNat, ofBoolNat]
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;>
      simp only [hx, hy, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte]
    · have : (x.natAbs : ℤ) = -x := by omega
      have : (y.natAbs : ℤ) = -y := by omega
      omega
    · split_ifs with hle <;> omega
    · split_ifs with hle <;> omega
    · omega
  change Primrec (fun p : ℤ × ℤ => p.1 + p.2)
  rw [hfun]
  have ha : Primrec (fun p : ℤ × ℤ => toBoolNat p.1) := primrec_toBoolNat.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ => toBoolNat p.2) := primrec_toBoolNat.comp Primrec.snd
  have ha1 := Primrec.fst.comp ha
  have ha2 := Primrec.snd.comp ha
  have hb1 := Primrec.fst.comp hb
  have hb2 := Primrec.snd.comp hb
  exact Primrec.ite (Primrec.eq.comp ha1 hb1)
    (primrec_ofBoolNat.comp (ha1.pair (Primrec.nat_add.comp ha2 hb2)))
    (Primrec.ite (Primrec.nat_le.comp ha2 hb2)
      (primrec_ofBoolNat.comp (hb1.pair (Primrec.nat_sub.comp hb2 ha2)))
      (primrec_ofBoolNat.comp (ha1.pair (Primrec.nat_sub.comp ha2 hb2))))

private theorem primrecRel_int_le : PrimrecRel ((· ≤ ·) : ℤ → ℤ → Prop) := by
  have hfun : (fun p : ℤ × ℤ => p.1 ≤ p.2) = fun p =>
      let a := toBoolNat p.1
      let b := toBoolNat p.2
      (a.1 = true ∧ b.1 = false) ∨
      (a.1 = true ∧ b.1 = true ∧ b.2 ≤ a.2) ∨
      (a.1 = false ∧ b.1 = false ∧ a.2 ≤ b.2) := by
    funext ⟨x, y⟩
    apply propext
    dsimp only [toBoolNat]
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy] <;> omega
  change PrimrecPred (fun p : ℤ × ℤ => p.1 ≤ p.2)
  rw [hfun]
  have ha : Primrec (fun p : ℤ × ℤ => toBoolNat p.1) := primrec_toBoolNat.comp Primrec.fst
  have hb : Primrec (fun p : ℤ × ℤ => toBoolNat p.2) := primrec_toBoolNat.comp Primrec.snd
  have ha1 := Primrec.fst.comp ha
  have ha2 := Primrec.snd.comp ha
  have hb1 := Primrec.fst.comp hb
  have hb2 := Primrec.snd.comp hb
  have haT := Primrec.eq.comp ha1 (Primrec.const true)
  have haF := Primrec.eq.comp ha1 (Primrec.const false)
  have hbT := Primrec.eq.comp hb1 (Primrec.const true)
  have hbF := Primrec.eq.comp hb1 (Primrec.const false)
  exact (haT.and hbF).or ((haT.and (hbT.and (Primrec.nat_le.comp hb2 ha2))).or
    (haF.and (hbF.and (Primrec.nat_le.comp ha2 hb2))))

/-- Primitive recursiveness of `ℤ` power via `Primrec`. -/
private theorem primrec_int_pow_const (k : ℕ) : Primrec (fun z : ℤ => z ^ k) := by
  induction k with
  | zero => simpa using Primrec.const (1 : ℤ)
  | succ k ih =>
    simpa [pow_succ] using primrec_int_mul.comp ih Primrec.id

private theorem primrec_two_pow_int : Primrec (fun e : ℕ => ((2 : ℤ) ^ e)) := by
  have hnat : Primrec (fun e : ℕ => 2 ^ e) :=
    primrec_nat_pow.comp (Primrec.const 2) Primrec.id
  exact primrec_ofNat_int.comp hnat

private theorem primrec_homogEval (p : ℤ[X]) (d : ℕ) :
    Primrec (fun q : ℤ × ℕ => homogEval p d q.1 q.2) := by
  unfold homogEval
  induction d with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.sub_self]
    exact Primrec.const (p.coeff 0)
  | succ d ih =>
    -- Sum over `range (d + 2)` by induction on `k` (keeping the outer degree `d + 1` fixed).
    suffices h : ∀ k : ℕ, Primrec (fun q : ℤ × ℕ =>
        ∑ i ∈ Finset.range k, p.coeff i * q.1 ^ i * ((2 : ℤ) ^ q.2) ^ (d + 1 - i)) from h (d + 2)
    intro k
    induction k with
    | zero => simpa using Primrec.const (0 : ℤ)
    | succ k ihk =>
      simp only [Finset.sum_range_succ]
      have hterm : Primrec (fun q : ℤ × ℕ =>
          p.coeff k * q.1 ^ k * ((2 : ℤ) ^ q.2) ^ (d + 1 - k)) :=
        primrec_int_mul.comp
          (primrec_int_mul.comp (Primrec.const (p.coeff k))
            ((primrec_int_pow_const k).comp Primrec.fst))
          ((primrec_int_pow_const (d + 1 - k)).comp (primrec_two_pow_int.comp Primrec.snd))
      exact primrec_int_add.comp ihk hterm

/-- Every real algebraic number is computable (`main.tex:61,257`), proved by exact integer dyadic
bisection of a squarefree integer polynomial changing sign at `r`. -/
theorem isComputableReal_of_isAlgebraic {r : ℝ} (hr : IsAlgebraic ℚ r) : IsComputableReal r := by
  -- Case 1: `r` is rational.
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = r
  · obtain ⟨q, rfl⟩ := hrat
    refine ⟨fun _ => q.num, fun _ => q.den, Computable.const q.num, Computable.const q.den,
      fun n => ⟨q.pos, ?_⟩⟩
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq, sub_self, abs_zero]
    positivity
  -- Case 2: `r` is irrational and algebraic over `ℚ`.
  · have hr_int : IsIntegral ℚ r := hr.isIntegral
    let mpoly : ℚ[X] := minpoly ℚ r
    have hm_irred : Irreducible mpoly := minpoly.irreducible hr_int
    have hm_sep : mpoly.Separable := hm_irred.separable
    -- Clear denominators of `mpoly` to obtain `p₀ : ℤ[X]` with simple root `r`.
    let D : ℕ := ∏ i ∈ mpoly.support, (mpoly.coeff i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (mpoly.coeff i).pos
    let p₀ : ℤ[X] := ∑ i ∈ mpoly.support,
      Polynomial.C ((mpoly.coeff i).num * ((D / (mpoly.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
    have hp₀_map : p₀.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * mpoly := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      dsimp only [p₀]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i ∈ mpoly.support
      · rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
          have hdvd : (mpoly.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
          have hden0 : ((mpoly.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mpoly.coeff i).den_nz
          have hmul : mpoly.coeff i * ((mpoly.coeff i).den : ℚ) = ((mpoly.coeff i).num : ℚ) :=
            calc
              mpoly.coeff i * ((mpoly.coeff i).den : ℚ)
                = ((mpoly.coeff i).num / (mpoly.coeff i).den : ℚ) * (mpoly.coeff i).den := by
                  rw [Rat.num_div_den]
              _ = ((mpoly.coeff i).num : ℚ) := div_mul_cancel₀ _ hden0
          rw [Nat.cast_div hdvd hden0, ← mul_div_assoc, div_eq_iff hden0, mul_assoc, hmul, mul_comm]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd hi h
      · have h0 : Finset.sum mpoly.support (fun j =>
            if i = j then (mpoly.coeff j).num * ↑(D / (mpoly.coeff j).den) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [show i ≠ j from fun h => hi (h ▸ hj)]
        rw [h0, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
    have hp₀R_eq : p₀.map (Int.castRingHom ℝ) =
        Polynomial.C (D : ℝ) * mpoly.map (algebraMap ℚ ℝ) := by
      have h1 := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hp₀_map
      rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C] at h1
      have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
        ext; simp
      simpa [hcomp] using h1
    have hmpolyR_ne : mpoly.map (algebraMap ℚ ℝ) ≠ 0 := fun h =>
      hm_irred.ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective (by simpa using h))
    have hp₀R_ne : p₀.map (Int.castRingHom ℝ) ≠ 0 := by
      rw [hp₀R_eq]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDpos.ne')) hmpolyR_ne
    have hroot : (p₀.map (Int.castRingHom ℝ)).eval r = 0 := by
      rw [hp₀R_eq, Polynomial.eval_mul, Polynomial.eval_map]
      have := minpoly.aeval ℚ r
      rw [Polynomial.aeval_def] at this
      rw [this, mul_zero]
    have hmult : (p₀.map (Int.castRingHom ℝ)).rootMultiplicity r = 1 := by
      have hm_sepR : (mpoly.map (algebraMap ℚ ℝ)).Separable := hm_sep.map
      have hmult_m : (mpoly.map (algebraMap ℚ ℝ)).rootMultiplicity r = 1 := by
        have hpos : 0 < (mpoly.map (algebraMap ℚ ℝ)).rootMultiplicity r := by
          rw [Polynomial.rootMultiplicity_pos hmpolyR_ne]
          have haev := minpoly.aeval ℚ r
          rw [Polynomial.aeval_def] at haev
          simpa [Polynomial.IsRoot, Polynomial.eval_map] using haev
        have hle : (mpoly.map (algebraMap ℚ ℝ)).rootMultiplicity r ≤ 1 :=
          Polynomial.rootMultiplicity_le_one_of_separable hm_sepR r
        omega
      rw [hp₀R_eq, Polynomial.rootMultiplicity_mul (by
          rw [← hp₀R_eq]; exact hp₀R_ne),
        Polynomial.rootMultiplicity_C, zero_add, hmult_m]
    -- Isolate `r` inside a dyadic interval `[m₀ / 2^M, (m₀ + 1) / 2^M]` containing no other root.
    let otherRoots : Finset ℝ := (p₀.map (Int.castRingHom ℝ)).roots.toFinset.erase r
    have hisol : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, z ≠ r → |z - r| ≤ δ →
        (p₀.map (Int.castRingHom ℝ)).eval z ≠ 0 := by
      by_cases hne : otherRoots.Nonempty
      · let dists := otherRoots.image fun z => |z - r|
        let dmin := dists.min' (hne.image _)
        have hdmin_pos : 0 < dmin := by
          obtain ⟨z, hz, hzd⟩ := Finset.mem_image.mp (Finset.min'_mem dists (hne.image _))
          dsimp only [dmin]
          rw [← hzd]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hz).1)
        refine ⟨dmin / 2, half_pos hdmin_pos, fun z hzr hzd hz0 => ?_⟩
        have hzmem : z ∈ otherRoots := Finset.mem_erase.mpr
          ⟨hzr, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀R_ne).mpr hz0)⟩
        have hle : dmin ≤ |z - r| := Finset.min'_le dists _ (Finset.mem_image_of_mem _ hzmem)
        linarith
      · refine ⟨1, zero_lt_one, fun z hzr _ hz0 => ?_⟩
        have hzmem : z ∈ otherRoots := Finset.mem_erase.mpr
          ⟨hzr, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₀R_ne).mpr hz0)⟩
        exact hne ⟨z, hzmem⟩
    obtain ⟨δ, hδpos, hisol⟩ := hisol
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδpos (show (1 / 2 : ℝ) < 1 by norm_num)
    have h2M : (1 : ℝ) / (2 : ℝ) ^ M < δ := by simpa [one_div, inv_pow] using hM
    let m₀ : ℤ := ⌊r * (2 : ℝ) ^ M⌋
    let lo : ℝ := (m₀ : ℝ) / (2 : ℝ) ^ M
    let hi : ℝ := ((m₀ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ M
    have h2Mpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hlo_lt : lo < r := by
      have hle : lo ≤ r := by
        rw [div_le_iff₀ h2Mpos]
        exact Int.floor_le _
      refine lt_of_le_of_ne hle fun heq => hrat ⟨(m₀ : ℚ) / (2 : ℚ) ^ M, ?_⟩
      simpa [lo] using heq
    have hhi_gt : r < hi := by
      dsimp only [hi]
      rw [lt_div_iff₀ h2Mpos]
      simp [m₀]
    have hno_other : ∀ x ∈ Set.Icc lo hi, x ≠ r → (p₀.map (Int.castRingHom ℝ)).eval x ≠ 0 := by
      intro x hx hxr
      apply hisol x hxr
      have hdiff : hi - lo = 1 / (2 : ℝ) ^ M := by
        dsimp only [lo, hi]
        push_cast
        ring
      have h1 : x - r ≤ hi - lo := by linarith [hx.2, hlo_lt]
      have h2 : r - x ≤ hi - lo := by linarith [hx.1, hhi_gt]
      rw [abs_le]
      constructor <;> linarith
    have hsign_change :
        SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval lo) =
          -SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval hi) := by
      set pR := p₀.map (Int.castRingHom ℝ)
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hq_r : q.eval r ≠ 0 := by
        intro hqr
        obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
        have hdvd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ pR :=
          ⟨q', by rw [hq_eq, hq']; ring⟩
        have hle2 := (Polynomial.le_rootMultiplicity_iff hp₀R_ne).mpr hdvd2
        omega
      have hq_nz : ∀ x ∈ Set.Icc lo hi, q.eval x ≠ 0 := by
        intro x hx hqx
        by_cases hxr : x = r
        · exact hq_r (hxr ▸ hqx)
        · exact hno_other x hx hxr (by simp [pR, hq_eq, hqx])
      have hq_const := signEvalConst q (hlo_lt.trans hhi_gt).le hq_nz
      simp only [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sign_mul, sign_neg (sub_neg.mpr hlo_lt),
        sign_pos (sub_pos.mpr hhi_gt), neg_one_mul, one_mul, hq_const]
    have hlo_ne : (p₀.map (Int.castRingHom ℝ)).eval lo ≠ 0 :=
      hno_other lo ⟨le_rfl, (hlo_lt.trans hhi_gt).le⟩ hlo_lt.ne
    -- Flip sign of `p₀` if needed so `p(lo) < 0 < p(hi)`.
    let p : ℤ[X] := if (p₀.map (Int.castRingHom ℝ)).eval lo < 0 then p₀ else -p₀
    have hp_lo : Polynomial.aeval lo p < 0 := by
      dsimp only [p]
      by_cases hneg : (p₀.map (Int.castRingHom ℝ)).eval lo < 0
      · rw [ite_eq_left hneg]
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using hneg
      · rw [ite_eq_right hneg]
        have hpos : 0 < (p₀.map (Int.castRingHom ℝ)).eval lo :=
          lt_of_le_of_ne (not_lt.mp hneg) hlo_ne.symm
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using neg_neg_of_pos hpos
    have hp_hi : 0 < Polynomial.aeval hi p := by
      dsimp only [p]
      by_cases hneg : (p₀.map (Int.castRingHom ℝ)).eval lo < 0
      · rw [ite_eq_left hneg]
        have hs : SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval hi) = 1 := by
          rw [sign_neg hneg] at hsign_change
          cases h : SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval hi) <;> simp_all
        have hpos := sign_eq_one_iff.mp hs
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using hpos
      · rw [ite_eq_right hneg]
        have hpos : 0 < (p₀.map (Int.castRingHom ℝ)).eval lo :=
          lt_of_le_of_ne (not_lt.mp hneg) hlo_ne.symm
        have hs : SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval hi) = -1 := by
          rw [sign_pos hpos] at hsign_change
          cases h : SignType.sign ((p₀.map (Int.castRingHom ℝ)).eval hi) <;> simp_all
        have hneg' := sign_eq_neg_one_iff.mp hs
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using neg_pos.mpr hneg'
    have hp_sign_left : ∀ x ∈ Set.Ico lo r, Polynomial.aeval x p < 0 := by
      intro x hx
      have hnz : ∀ y ∈ Set.Icc lo x, (p.map (Int.castRingHom ℝ)).eval y ≠ 0 := fun y hy => by
        have hyne : y ≠ r := (lt_of_le_of_lt hy.2 hx.2).ne
        have hyI : y ∈ Set.Icc lo hi := ⟨hy.1, hy.2.trans (hx.2.le.trans hhi_gt.le)⟩
        by_cases hneg : (p₀.map (Int.castRingHom ℝ)).eval lo < 0
        · simpa [p, hneg] using hno_other y hyI hyne
        · simpa [p, hneg] using hno_other y hyI hyne
      have hconst := signEvalConst (p.map (Int.castRingHom ℝ)) hx.1 hnz
      have hlo_s : SignType.sign ((p.map (Int.castRingHom ℝ)).eval lo) = -1 := by
        rw [sign_neg]
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using hp_lo
      rw [hlo_s] at hconst
      have := sign_eq_neg_one_iff.mp hconst.symm
      simpa [Polynomial.eval_map, Polynomial.aeval_def] using this
    have hp_sign_right : ∀ x ∈ Set.Ioc r hi, 0 < Polynomial.aeval x p := by
      intro x hx
      have hnz : ∀ y ∈ Set.Icc x hi, (p.map (Int.castRingHom ℝ)).eval y ≠ 0 := fun y hy => by
        have hyne : y ≠ r := (lt_of_lt_of_le hx.1 hy.1).ne'
        have hyI : y ∈ Set.Icc lo hi := ⟨hlo_lt.le.trans (hx.1.le.trans hy.1), hy.2⟩
        by_cases hneg : (p₀.map (Int.castRingHom ℝ)).eval lo < 0
        · simpa [p, hneg] using hno_other y hyI hyne
        · simpa [p, hneg] using hno_other y hyI hyne
      have hconst := signEvalConst (p.map (Int.castRingHom ℝ)) hx.2 hnz
      have hhi_s : SignType.sign ((p.map (Int.castRingHom ℝ)).eval hi) = 1 := by
        rw [sign_pos]
        simpa [Polynomial.eval_map, Polynomial.aeval_def] using hp_hi
      rw [hhi_s] at hconst
      have := sign_eq_one_iff.mp hconst
      simpa [Polynomial.eval_map, Polynomial.aeval_def] using this
    -- Define the primitive recursive integer dyadic bisection state `(num, exp)`.
    let d := p.natDegree
    let step : ℤ × ℕ → ℤ × ℕ := fun st =>
      let mid := 2 * st.1 + 1
      let e' := st.2 + 1
      if homogEval p d mid e' ≤ 0 then (mid, e') else (2 * st.1, e')
    have hstep_prim : Primrec step := by
      have hmid : Primrec (fun st : ℤ × ℕ => 2 * st.1 + 1) :=
        primrec_int_add.comp (primrec_int_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
      have he' : Primrec (fun st : ℤ × ℕ => st.2 + 1) :=
        Primrec.succ.comp Primrec.snd
      have hcond : PrimrecPred (fun st : ℤ × ℕ => homogEval p d (2 * st.1 + 1) (st.2 + 1) ≤ 0) :=
        primrecRel_int_le.comp ((primrec_homogEval p d).comp (hmid.pair he')) (Primrec.const 0)
      exact Primrec.ite hcond (hmid.pair he')
        ((primrec_int_mul.comp (Primrec.const 2) Primrec.fst).pair he')
    let f : ℕ → ℤ := fun n => (step^[n] (m₀, M)).1
    let g : ℕ → ℕ := fun n => 2 ^ (M + n)
    have hf_comp : Computable f := by
      have hiter : Primrec (fun n : ℕ => step^[n] (m₀, M)) :=
        Primrec.nat_iterate Primrec.id (Primrec.const (m₀, M)) (hstep_prim.comp Primrec.snd)
      exact (Primrec.fst.comp hiter).to_comp
    have hg_comp : Computable g :=
      (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_add.comp (Primrec.const M) Primrec.id)).to_comp
    -- Invariant of dyadic bisection: at step `n`, `st.2 = M + n` and `st.1 / 2^(M+n) < r < (st.1 +
    -- 1) / 2^(M+n)`.
    have hinv : ∀ n : ℕ,
        (step^[n] (m₀, M)).2 = M + n ∧
        lo ≤ ((step^[n] (m₀, M)).1 : ℝ) / (2 : ℝ) ^ (M + n) ∧
        ((step^[n] (m₀, M)).1 : ℝ) / (2 : ℝ) ^ (M + n) < r ∧
        r < (((step^[n] (m₀, M)).1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n) ∧
        (((step^[n] (m₀, M)).1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n) ≤ hi := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.add_zero]
        exact ⟨trivial, le_rfl, hlo_lt, hhi_gt, le_rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set st := step^[n] (m₀, M)
        obtain ⟨he, hlo_st, hlt_r, hgt_r, hhi_st⟩ := ih
        have h2e : (0 : ℝ) < (2 : ℝ) ^ (M + n) := by positivity
        have h2e1 : (0 : ℝ) < (2 : ℝ) ^ (M + n + 1) := by positivity
        have hmid_val : ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) =
            ((st.1 : ℝ) / (2 : ℝ) ^ (M + n) + ((st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n)) / 2 := by
          push_cast; rw [pow_succ]; ring
        have hleft_val : ((2 * st.1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) =
            (st.1 : ℝ) / (2 : ℝ) ^ (M + n) := by
          push_cast; rw [pow_succ]; ring
        have hright_val : (((2 * st.1 + 1) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) =
            ((st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n) := by
          push_cast; rw [pow_succ]; ring
        have hmid_ne_r : ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) ≠ r := fun heq =>
          hrat ⟨((2 * st.1 + 1 : ℤ) : ℚ) / (2 : ℚ) ^ (M + n + 1), by simpa using heq⟩
        have hmid_lo : lo ≤ ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) := by
          rw [hmid_val]; linarith
        have hmid_hi : ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) ≤ hi := by
          rw [hmid_val]; linarith
        have hhom : (homogEval p d (2 * st.1 + 1) (st.2 + 1) : ℝ) =
            ((2 : ℝ) ^ (M + n + 1)) ^ d *
              Polynomial.aeval (((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1)) p := by
          rw [he]
          exact homogEval_cast_real p le_rfl (2 * st.1 + 1) (M + n + 1)
        dsimp only [step]
        by_cases hle0 : homogEval p d (2 * st.1 + 1) (st.2 + 1) ≤ 0
        · rw [ite_eq_left hle0]
          have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (M + n + 1)) ^ d := by positivity
          have haeval_le :
              Polynomial.aeval (((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1)) p ≤ 0 := by
            have hcast : (homogEval p d (2 * st.1 + 1) (st.2 + 1) : ℝ) ≤ 0 := by
              exact_mod_cast hle0
            rw [hhom] at hcast
            exact nonpos_of_mul_nonpos_right hcast hpow_pos
          have hmid_lt_r : ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) < r := by
            rcases lt_or_gt_of_ne hmid_ne_r with hlt | hgt
            · exact hlt
            · exfalso
              linarith [hp_sign_right _ ⟨hgt, hmid_hi⟩]
          refine ⟨by omega, hmid_lo, hmid_lt_r, ?_, ?_⟩
          · dsimp only; rw [← Nat.add_assoc, hright_val]; exact hgt_r
          · dsimp only; rw [← Nat.add_assoc, hright_val]; exact hhi_st
        · rw [ite_eq_right hle0]
          have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ (M + n + 1)) ^ d := by positivity
          have haeval_pos :
              0 < Polynomial.aeval (((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1)) p := by
            have hcast : (0 : ℝ) < (homogEval p d (2 * st.1 + 1) (st.2 + 1) : ℝ) := by
              exact_mod_cast (not_le.mp hle0)
            rw [hhom] at hcast
            exact pos_of_mul_pos_right hcast hpow_pos.le
          have hr_lt_mid : r < ((2 * st.1 + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (M + n + 1) := by
            rcases lt_or_gt_of_ne hmid_ne_r with hlt | hgt
            · exfalso
              linarith [hp_sign_left _ ⟨hmid_lo, hlt⟩]
            · exact hgt
          refine ⟨by omega, ?_, ?_, hr_lt_mid, hmid_hi⟩
          · dsimp only; rw [← Nat.add_assoc, hleft_val]; exact hlo_st
          · dsimp only; rw [← Nat.add_assoc, hleft_val]; exact hlt_r
    refine ⟨f, g, hf_comp, hg_comp, fun n => ⟨by positivity, ?_⟩⟩
    obtain ⟨_, _, hlt_r, hgt_r, _⟩ := hinv n
    have hdiff : (((f n + 1 : ℤ) : ℝ) / (g n : ℝ)) - ((f n : ℝ) / (g n : ℝ)) = 1 / (g n : ℝ) := by
      push_cast; ring
    have h2n : (n : ℝ) + 1 ≤ (g n : ℝ) := by
      have hnat : n + 1 ≤ 2 ^ (M + n) :=
        calc
          n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
          _ ≤ 2 ^ (M + n) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left n M)
      exact_mod_cast hnat
    have hinv_le : 1 / (g n : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h2n
    have hgt_r' : r < ((f n + 1 : ℤ) : ℝ) / (g n : ℝ) := by
      simpa [f, g] using hgt_r
    have hlt_r' : (f n : ℝ) / (g n : ℝ) < r := by
      simpa [f, g] using hlt_r
    rw [abs_of_pos (sub_pos.mpr hlt_r')]
    linarith

/-- **Computable Complex Parameters MUB Realization** (`main.tex:61,257`):
in any dimension `d ≥ 2`, the maximum number `maxMUB d` of MUBs in `ℂ^d` is achieved with
computable real and imaginary parts. -/
theorem existsMUB_maxMUB_computable {d : ℕ} (hd : 2 ≤ d) :
    ∃ B : Fin (maxMUB d) → OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      IsMutuallyUnbiasedBases B ∧
      ∀ (m : Fin (maxMUB d)) (i j : Fin d),
        IsComputableReal (B m i j).re ∧ IsComputableReal (B m i j).im := by
  obtain ⟨B, hB, halg⟩ := existsMUB_maxMUB_realAlgebraic hd
  exact ⟨B, hB, fun m i j =>
    ⟨isComputableReal_of_isAlgebraic (halg m i j).1,
     isComputableReal_of_isAlgebraic (halg m i j).2⟩⟩

end ComputableReals

end Papers.arxiv_2309_12399
