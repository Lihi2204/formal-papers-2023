module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Clifford Geometric Algebra `Cℓ(p, q)` and Sub-plane Exponential

This module formalizes the Clifford geometric algebra `Cℓ(p, q)` over `ℝ^{p,q}`, its graded
blade basis, the principal reverse involution, the Euclidean inner product and modulus, the
`L²(ℝ, Cℓ(p, q))` inner product and norm, and the complex sub-plane `ℂ_μ` with its exponential
map.

## Main definitions

* `Papers.«arxiv-2305.02048».stdBasis`, `Papers.«arxiv-2305.02048».eGen`: the standard orthogonal
  basis of `ℝ^{p,q}` and its Clifford generators.
* `Papers.«arxiv-2305.02048».bladeBasis`, `Papers.«arxiv-2305.02048».blade`,
  `Papers.«arxiv-2305.02048».cliffCoord`, `Papers.«arxiv-2305.02048».gradePart`: the ordered
  blade basis, multivector coordinates, and grade-`ℓ` projections.
* `Papers.«arxiv-2305.02048».negSignFlip`, `Papers.«arxiv-2305.02048».principalReverse`: the
  negative-square sign flip automorphism and principal reverse anti-automorphism.
* `Papers.«arxiv-2305.02048».cliffInner`, `Papers.«arxiv-2305.02048».cliffModulus`: the positive-
  definite scalar inner product and Euclidean multivector modulus.
* `Papers.«arxiv-2305.02048».cliffL2Sesquilinear`, `Papers.«arxiv-2305.02048».cliffL2Inner`,
  `Papers.«arxiv-2305.02048».cliffL2NormSq`, `Papers.«arxiv-2305.02048».cliffL2Norm`: the
  `L²(ℝ, Cℓ(p, q))` pairings and norm.
* `Papers.«arxiv-2305.02048».subplaneCmu`, `Papers.«arxiv-2305.02048».cexpMu`: the complex
  sub-plane `ℂ_μ` and exponential `θ ↦ cos θ + sin θ • μ` for `μ² = -1`.

## Source correspondence

Formalizes Section 2 (`Eq. (1)–(11)`, `(13)–(14)`) and the start of Section 3 (`Eq. (11.1)–(12)`)
of Said Fahlaoui and Hakim Monaim, *General One-dimensional Clifford Fourier Transform and
Application to Probability Theory*, `arXiv:2305.02048`.
-/

public section

namespace Papers.arxiv_2305_02048

open scoped symmDiff

/-! ### Standard basis and Clifford generators -/

/-- The standard coordinate basis of `ℝ^{p,q}`. -/
@[expose] noncomputable def stdBasis (p q : ℕ) : Module.Basis (Fin (p + q)) ℝ (Fin (p + q) → ℝ) :=
  Pi.basisFun ℝ (Fin (p + q))

/-- Unfolding lemma for `stdBasis`. -/
theorem stdBasis_def (p q : ℕ) : stdBasis p q = Pi.basisFun ℝ (Fin (p + q)) := rfl

/-- The `i`-th canonical generator `eᵢ` of `Cℓ(p, q)`. -/
@[expose] def eGen (p q : ℕ) (i : Fin (p + q)) : CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1)

/-- Unfolding lemma for `eGen`. -/
theorem eGen_def (p q : ℕ) (i : Fin (p + q)) :
    eGen p q i = CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (Pi.single i 1) := rfl

private theorem eGen_eq_ι_stdBasis (p q : ℕ) (i : Fin (p + q)) :
    eGen p q i = CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (stdBasis p q i) := by
  simp [eGen, stdBasis]

/-- The standard basis of `ℝ^{p,q}` is pairwise orthogonal for the polar form of
`TauCeti.realCliffordForm p q`. -/
theorem isOrtho_stdBasis (p q : ℕ) :
    (QuadraticMap.associated (TauCeti.realCliffordForm p q)).IsOrthoᵢ (stdBasis p q) :=
  TauCeti.isOrthoᵢ_associated_realCliffordForm p q

/-- Clifford anticommutation relation `eₗ eₖ + eₖ eₗ = 2 δ_{l,k} εₗ`. -/
theorem eGen_mul_eGen_add_swap (p q : ℕ) (l k : Fin (p + q)) :
    eGen p q l * eGen p q k + eGen p q k * eGen p q l =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (if l = k then 2 * TauCeti.realCliffordWeight p q l else 0) := by
  rw [eGen_def, eGen_def, CliffordAlgebra.ι_mul_ι_add_swap]
  congr 1
  rw [TauCeti.polar_realCliffordForm_single]
  by_cases hlk : l = k
  · subst hlk
    simp [mul_comm]
  · simp [hlk]

/-- Each canonical generator squares to its signature weight `εₗ ∈ {1, -1}`. -/
@[simp]
theorem eGen_mul_self (p q : ℕ) (l : Fin (p + q)) :
    eGen p q l * eGen p q l =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (TauCeti.realCliffordWeight p q l) := by
  rw [eGen_def, CliffordAlgebra.ι_sq_scalar]
  simp

/-- Distinct canonical generators anticommute. -/
theorem eGen_mul_eGen_of_ne {p q : ℕ} {l k : Fin (p + q)} (hlk : l ≠ k) :
    eGen p q l * eGen p q k = -(eGen p q k * eGen p q l) := by
  have h := eGen_mul_eGen_add_swap p q l k
  rw [ite_eq_right hlk, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### Graded blade basis and grade projections -/

/-- The `2^{p+q}`-element graded blade basis of `Cℓ(p, q)` indexed by subsets of `Fin (p + q)`. -/
@[expose] noncomputable def bladeBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) :=
  CliffordAlgebra.basis (TauCeti.realCliffordForm p q) (stdBasis p q)

/-- Unfolding lemma for `bladeBasis`. -/
theorem bladeBasis_def (p q : ℕ) :
    bladeBasis p q = CliffordAlgebra.basis (TauCeti.realCliffordForm p q) (stdBasis p q) := rfl

/-- The ordered basis blade `e_Σ` indexed by a subset `s ⊆ Fin (p + q)`. -/
@[expose] noncomputable def blade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  bladeBasis p q s

/-- Unfolding lemma for `blade`. -/
theorem blade_def (p q : ℕ) (s : Finset (Fin (p + q))) : blade p q s = bladeBasis p q s := rfl

/-- The empty blade is the multiplicative unit `1`. -/
@[simp]
theorem blade_empty (p q : ℕ) : blade p q ∅ = 1 := by
  rw [blade_def, bladeBasis_def, CliffordAlgebra.basis_empty]

/-- A singleton blade `{i}` is the generator `eᵢ`. -/
@[simp]
theorem blade_singleton (p q : ℕ) (i : Fin (p + q)) : blade p q {i} = eGen p q i := by
  rw [blade_def, bladeBasis_def, CliffordAlgebra.basis_singleton, eGen_eq_ι_stdBasis]

/-- Every blade is the ordered product of its generators in increasing index order. -/
theorem blade_eq_prod_map_sort (p q : ℕ) (s : Finset (Fin (p + q))) :
    blade p q s = ((s.sort (· ≤ ·)).map (eGen p q)).prod := by
  rw [blade_def, bladeBasis_def, CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_stdBasis p q),
    List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ (eGen_eq_ι_stdBasis p q i).symm)

/-- The real coordinate of a multivector `x` along the blade `e_s`. -/
@[expose] noncomputable def cliffCoord (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) : ℝ :=
  (bladeBasis p q).repr x s

/-- Unfolding lemma for `cliffCoord`. -/
theorem cliffCoord_def (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) : cliffCoord p q x s = (bladeBasis p q).repr x s := rfl

@[simp]
theorem cliffCoord_zero (p q : ℕ) (s : Finset (Fin (p + q))) : cliffCoord p q 0 s = 0 := by
  simp [cliffCoord]

@[simp]
theorem cliffCoord_add (p q : ℕ) (x y : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (x + y) s = cliffCoord p q x s + cliffCoord p q y s := by
  simp [cliffCoord]

@[simp]
theorem cliffCoord_sub (p q : ℕ) (x y : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) :
    cliffCoord p q (x - y) s = cliffCoord p q x s - cliffCoord p q y s := by
  simp [cliffCoord]

@[simp]
theorem cliffCoord_neg (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) : cliffCoord p q (-x) s = -cliffCoord p q x s := by
  simp [cliffCoord]

@[simp]
theorem cliffCoord_smul (p q : ℕ) (c : ℝ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q))
    (s : Finset (Fin (p + q))) : cliffCoord p q (c • x) s = c * cliffCoord p q x s := by
  simp [cliffCoord]

@[simp]
theorem cliffCoord_blade (p q : ℕ) (s t : Finset (Fin (p + q))) :
    cliffCoord p q (blade p q s) t = if s = t then 1 else 0 := by
  by_cases h : s = t <;> simp [cliffCoord, blade, h]

@[simp]
theorem cliffCoord_empty (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoord p q x ∅ = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) x := by
  rw [cliffCoord_def, bladeBasis_def, CliffordAlgebra.basis_repr_empty]

theorem cliffCoord_algebraMap_empty (p q : ℕ) (r : ℝ) :
    cliffCoord p q (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r) ∅ = r := by
  simp

private theorem cliffCoord_sum {ι : Type*} (p q : ℕ) (S : Finset ι)
    (f : ι → CliffordAlgebra (TauCeti.realCliffordForm p q)) (u : Finset (Fin (p + q))) :
    cliffCoord p q (∑ i ∈ S, f i) u = ∑ i ∈ S, cliffCoord p q (f i) u := by
  simp [cliffCoord]

/-- Two multivectors with identical blade coordinates are equal. -/
theorem ext_cliffCoord {p q : ℕ} {x y : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (h : ∀ s, cliffCoord p q x s = cliffCoord p q y s) : x = y :=
  (bladeBasis p q).repr.injective (Finsupp.ext h)

/-- Expansion of a multivector in the graded blade basis. -/
theorem sum_cliffCoord_smul_blade (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ∑ s : Finset (Fin (p + q)), cliffCoord p q x s • blade p q s = x :=
  (bladeBasis p q).sum_repr x

/-- The grade-`ℓ` projection `⟨x⟩_ℓ` of a multivector `x`. -/
@[expose] noncomputable def gradePart (p q : ℕ) (ℓ : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (p + q)) ↦ s.card = ℓ),
    cliffCoord p q x s • blade p q s

/-- Unfolding lemma for `gradePart`. -/
theorem gradePart_def (p q : ℕ) (ℓ : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    gradePart p q ℓ x =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (p + q)) ↦ s.card = ℓ),
        cliffCoord p q x s • blade p q s := rfl

/-- The grade-`0` projection is the scalar part. -/
theorem gradePart_zero (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    gradePart p q 0 x =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
        (CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) x) := by
  have hfilter : Finset.univ.filter (fun s : Finset (Fin (p + q)) ↦ s.card = 0) = {∅} := by
    ext s
    simp
  rw [gradePart_def, hfilter, Finset.sum_singleton, cliffCoord_empty, blade_empty,
    Algebra.algebraMap_eq_smul_one]

/-- Decomposition of a multivector as the sum of its grade-`ℓ` parts for `0 ≤ ℓ ≤ p + q`. -/
theorem sum_gradePart (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ∑ ℓ ∈ Finset.range (p + q + 1), gradePart p q ℓ x = x := by
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin (p + q)))),
      s.card ∈ Finset.range (p + q + 1) := by
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ s) (by simp))
  simp only [gradePart_def]
  rw [Finset.sum_fiberwise_of_maps_to hmaps]
  exact sum_cliffCoord_smul_blade p q x

/-! ### Negative-square sign flip and principal reverse -/

private def negSignFlipVec (p q : ℕ) : (Fin (p + q) → ℝ) →ₗ[ℝ] (Fin (p + q) → ℝ) where
  toFun v i := TauCeti.realCliffordWeight p q i * v i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

private theorem negSignFlipVec_sq (p q : ℕ) (v : Fin (p + q) → ℝ) :
    CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (negSignFlipVec p q v) *
      CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (negSignFlipVec p q v) =
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (TauCeti.realCliffordForm p q v) := by
  rw [CliffordAlgebra.ι_sq_scalar]
  congr 1
  simp only [TauCeti.realCliffordForm_apply, negSignFlipVec, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    TauCeti.realCliffordWeight p q i *
        (TauCeti.realCliffordWeight p q i * v i * (TauCeti.realCliffordWeight p q i * v i))
      = (TauCeti.realCliffordWeight p q i * TauCeti.realCliffordWeight p q i) *
          (TauCeti.realCliffordWeight p q i * (v i * v i)) := by ring
    _ = TauCeti.realCliffordWeight p q i * (v i * v i) := by
          rw [TauCeti.realCliffordWeight_mul_self, one_mul]

/-- The algebra automorphism flipping the sign of every negative-square generator
`eᵢ ↦ εᵢ eᵢ`. -/
noncomputable def negSignFlip (p q : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →ₐ[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  CliffordAlgebra.lift (TauCeti.realCliffordForm p q)
    ⟨CliffordAlgebra.ι (TauCeti.realCliffordForm p q) ∘ₗ negSignFlipVec p q,
      negSignFlipVec_sq p q⟩

/-- `negSignFlip` scales each canonical generator `eᵢ` by its signature weight `εᵢ`. -/
@[simp]
theorem negSignFlip_eGen (p q : ℕ) (i : Fin (p + q)) :
    negSignFlip p q (eGen p q i) = TauCeti.realCliffordWeight p q i • eGen p q i := by
  rw [eGen_def, negSignFlip, CliffordAlgebra.lift_ι_apply, LinearMap.comp_apply]
  have hv : negSignFlipVec p q (Pi.single i 1) =
      TauCeti.realCliffordWeight p q i • Pi.single i 1 := by
    ext j
    by_cases hji : j = i <;> simp [negSignFlipVec, hji]
  rw [hv, map_smul]

/-- `negSignFlip` scales each blade `e_s` by the product of its generator weights. -/
theorem negSignFlip_blade (p q : ℕ) (s : Finset (Fin (p + q))) :
    negSignFlip p q (blade p q s) =
      (∏ i ∈ s, TauCeti.realCliffordWeight p q i) • blade p q s := by
  rw [blade_eq_prod_map_sort, map_list_prod, List.map_map]
  have hmap : ((s.sort (· ≤ ·)).map (negSignFlip p q ∘ eGen p q)).prod =
      ((s.sort (· ≤ ·)).map (TauCeti.realCliffordWeight p q)).prod •
        ((s.sort (· ≤ ·)).map (eGen p q)).prod := by
    induction (s.sort (· ≤ ·)) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, negSignFlip_eGen, ih,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (TauCeti.realCliffordWeight p q a)]
  rw [hmap, ← List.prod_toFinset _ (s.sort_nodup _), Finset.sort_toFinset]

/-- `negSignFlip` is an involution. -/
@[simp]
theorem negSignFlip_involutive (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    negSignFlip p q (negSignFlip p q x) = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι v =>
    rw [negSignFlip, CliffordAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CliffordAlgebra.lift_ι_apply, LinearMap.comp_apply]
    have hv : negSignFlipVec p q (negSignFlipVec p q v) = v := by
      ext i
      simp only [negSignFlipVec, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc,
        TauCeti.realCliffordWeight_mul_self, one_mul]
    rw [hv]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The principal reverse `x ↦ \tilde{x}` on `Cℓ(p, q)`, obtained by composing the negative-square
sign flip with Clifford reversal. -/
@[expose] noncomputable def principalReverse (p q : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →ₗ[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  CliffordAlgebra.reverse.comp (negSignFlip p q).toLinearMap

/-- Unfolding lemma for `principalReverse`. -/
theorem principalReverse_def (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    principalReverse p q x = CliffordAlgebra.reverse (negSignFlip p q x) := rfl

@[simp]
theorem principalReverse_one (p q : ℕ) : principalReverse p q 1 = 1 := by
  simp [principalReverse_def]

@[simp]
theorem principalReverse_algebraMap (p q : ℕ) (r : ℝ) :
    principalReverse p q (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
  simp [principalReverse_def]

@[simp]
theorem principalReverse_eGen (p q : ℕ) (i : Fin (p + q)) :
    principalReverse p q (eGen p q i) = TauCeti.realCliffordWeight p q i • eGen p q i := by
  rw [principalReverse_def, negSignFlip_eGen, map_smul, eGen_def, CliffordAlgebra.reverse_ι]

private theorem reverse_blade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.reverse (blade p q s) =
      ((-1 : ℝ) ^ (s.card * (s.card - 1) / 2)) • blade p q s := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has
    have hmul_ι : blade p q s *
        CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (stdBasis p q a) =
          ((-1 : ℝ) ^ s.card) •
            (CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (stdBasis p q a) * blade p q s) := by
      simpa [blade_def, bladeBasis_def] using
        CliffordAlgebra.basis_mul_ι_of_notMem (isOrtho_stdBasis p q) has
    rw [blade_def, bladeBasis_def,
      CliffordAlgebra.basis_insert_of_forall_lt (isOrtho_stdBasis p q) ha,
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, ← bladeBasis_def, ← blade_def,
      ih, smul_mul_assoc, hmul_ι, smul_smul, hcard, Nat.add_sub_cancel]
    congr 1
    rw [mul_comm, ← pow_add]
    congr 1
    rcases s.card with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
      omega

/-- Action of the principal reverse on a graded basis blade `e_s`. -/
theorem principalReverse_blade (p q : ℕ) (s : Finset (Fin (p + q))) :
    principalReverse p q (blade p q s) =
      ((-1 : ℝ) ^ (s.card * (s.card - 1) / 2) *
        ∏ i ∈ s, TauCeti.realCliffordWeight p q i) • blade p q s := by
  rw [principalReverse_def, negSignFlip_blade, map_smul, reverse_blade, smul_smul, mul_comm]

/-- The principal reverse is an anti-automorphism: `\widetilde{x y} = \tilde{y} \tilde{x}`. -/
@[simp]
theorem principalReverse_mul (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    principalReverse p q (x * y) = principalReverse p q y * principalReverse p q x := by
  simp [principalReverse_def]

/-- The principal reverse is an involution: `\widetilde{\tilde{x}} = x`. -/
@[simp]
theorem principalReverse_involutive (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    principalReverse p q (principalReverse p q x) = x := by
  have hrev (v : Fin (p + q) → ℝ) :
      principalReverse p q (CliffordAlgebra.ι (TauCeti.realCliffordForm p q) v) =
        CliffordAlgebra.ι (TauCeti.realCliffordForm p q) (negSignFlipVec p q v) := by
    simp [principalReverse_def, negSignFlip]
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [principalReverse_algebraMap]
  | ι v =>
    rw [hrev, hrev]
    have hv : negSignFlipVec p q (negSignFlipVec p q v) = v := by
      ext i
      simp only [negSignFlipVec, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc,
        TauCeti.realCliffordWeight_mul_self, one_mul]
    rw [hv]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- Grade-projection formula for the principal reverse involution (`Eq. (7)`):
`\widetilde{C} = \sum_{\ell=0}^{p+q} (-1)^{\ell(\ell-1)/2} \overline{\langle C \rangle_\ell}`. -/
theorem principalReverse_eq_sum_gradePart (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    principalReverse p q x =
      ∑ ℓ ∈ Finset.range (p + q + 1),
        ((-1 : ℝ) ^ (ℓ * (ℓ - 1) / 2)) • negSignFlip p q (gradePart p q ℓ x) := by
  conv_lhs => rw [← sum_gradePart p q x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [gradePart_def, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : s.card = ℓ := (Finset.mem_filter.mp hs).2
  rw [map_smul, map_smul, principalReverse_blade, negSignFlip_blade, hcard, smul_smul, smul_smul,
    smul_smul]
  congr 1
  ring

/-! ### Scalar inner product and Clifford Euclidean modulus -/

/-- The positive-definite scalar product `⟨x \tilde{y}⟩_0` on `Cℓ(p, q)`. -/
@[expose] noncomputable def cliffInner (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) : ℝ :=
  CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (x * principalReverse p q y)

/-- Unfolding lemma for `cliffInner`. -/
theorem cliffInner_def (p q : ℕ) (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x y =
      CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (x * principalReverse p q y) :=
  rfl

@[simp]
theorem cliffInner_zero_left (p q : ℕ) (y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q 0 y = 0 := by
  simp [cliffInner_def]

@[simp]
theorem cliffInner_zero_right (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x 0 = 0 := by
  simp [cliffInner_def]

theorem cliffInner_add_left (p q : ℕ)
    (x₁ x₂ y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q (x₁ + x₂) y = cliffInner p q x₁ y + cliffInner p q x₂ y := by
  simp [cliffInner_def, add_mul]

theorem cliffInner_add_right (p q : ℕ)
    (x y₁ y₂ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x (y₁ + y₂) = cliffInner p q x y₁ + cliffInner p q x y₂ := by
  simp [cliffInner_def, mul_add]

theorem cliffInner_smul_left (p q : ℕ) (c : ℝ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q (c • x) y = c * cliffInner p q x y := by
  simp [cliffInner_def]

theorem cliffInner_smul_right (p q : ℕ) (c : ℝ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x (c • y) = c * cliffInner p q x y := by
  simp [cliffInner_def]

private theorem cliffInner_sum_left {ι : Type*} (p q : ℕ) (S : Finset ι)
    (f : ι → CliffordAlgebra (TauCeti.realCliffordForm p q))
    (y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q (∑ i ∈ S, f i) y = ∑ i ∈ S, cliffInner p q (f i) y := by
  simp [cliffInner_def, Finset.sum_mul]

private theorem cliffInner_sum_right {ι : Type*} (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) (S : Finset ι)
    (g : ι → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x (∑ i ∈ S, g i) = ∑ i ∈ S, cliffInner p q x (g i) := by
  simp [cliffInner_def, Finset.mul_sum]

/-- The graded blades form an orthonormal basis for `cliffInner`. -/
@[simp]
theorem cliffInner_blade_blade (p q : ℕ) (s t : Finset (Fin (p + q))) :
    cliffInner p q (blade p q s) (blade p q t) = if s = t then 1 else 0 := by
  rw [cliffInner_def, CliffordAlgebra.scalarTrace_mul_comm, principalReverse_def,
    negSignFlip_blade, map_smul, smul_mul_assoc, map_smul, smul_eq_mul, blade_def, blade_def,
    bladeBasis_def,
    CliffordAlgebra.scalarTrace_reverse_basis_mul_basis (isOrtho_stdBasis p q) t s]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, ite_eq_left rfl, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hform : TauCeti.realCliffordForm p q (stdBasis p q i) =
        TauCeti.realCliffordWeight p q i := by
      simp [stdBasis]
    rw [hform, TauCeti.realCliffordWeight_mul_self]
  · rw [ite_eq_right hst, ite_eq_right (Ne.symm hst), mul_zero]

/-- Coordinate formula for the scalar product: `cliffInner p q x y = ∑ s, x_s * y_s`. -/
theorem cliffInner_eq_sum (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x y =
      ∑ s : Finset (Fin (p + q)), cliffCoord p q x s * cliffCoord p q y s := by
  calc
    cliffInner p q x y
      = cliffInner p q (∑ s : Finset (Fin (p + q)), cliffCoord p q x s • blade p q s)
          (∑ t : Finset (Fin (p + q)), cliffCoord p q y t • blade p q t) := by
            rw [sum_cliffCoord_smul_blade, sum_cliffCoord_smul_blade]
    _ = ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
          cliffCoord p q x s *
            (cliffCoord p q y t * cliffInner p q (blade p q s) (blade p q t)) := by
            simp only [cliffInner_sum_left, cliffInner_sum_right, cliffInner_smul_left,
              cliffInner_smul_right]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
    _ = ∑ s : Finset (Fin (p + q)), cliffCoord p q x s * cliffCoord p q y s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro t _ hts
              rw [cliffInner_blade_blade, ite_eq_right hts.symm, mul_zero, mul_zero]
            · intro hs
              exact absurd (Finset.mem_univ s) hs

/-- Symmetry of the scalar product `cliffInner`. -/
theorem cliffInner_comm (p q : ℕ) (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffInner p q x y = cliffInner p q y x := by
  simp only [cliffInner_eq_sum, mul_comm]

/-- The Euclidean multivector modulus `|x| = √⟨x \tilde{x}⟩_0` on `Cℓ(p, q)`. -/
@[expose] noncomputable def cliffModulus (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) : ℝ :=
  Real.sqrt (cliffInner p q x x)

/-- Unfolding lemma for `cliffModulus`. -/
theorem cliffModulus_def (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q x = Real.sqrt (cliffInner p q x x) := rfl

/-- Coordinate formula `|x| = √(∑ s, x_s²)`. -/
theorem cliffModulus_eq_sqrt_sum_sq (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q x = Real.sqrt (∑ s : Finset (Fin (p + q)), cliffCoord p q x s ^ 2) := by
  rw [cliffModulus_def, cliffInner_eq_sum]
  simp [sq]

/-- Squared Euclidean modulus `|x|² = ∑ s, x_s²`. -/
theorem cliffModulus_sq (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q x ^ 2 = ∑ s : Finset (Fin (p + q)), cliffCoord p q x s ^ 2 := by
  rw [cliffModulus_eq_sqrt_sum_sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)

@[simp]
theorem cliffModulus_nonneg (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    0 ≤ cliffModulus p q x :=
  Real.sqrt_nonneg _

@[simp]
theorem cliffModulus_zero (p q : ℕ) : cliffModulus p q 0 = 0 := by
  simp [cliffModulus_def]

@[simp]
theorem cliffModulus_one (p q : ℕ) : cliffModulus p q 1 = 1 := by
  rw [← blade_empty, cliffModulus_def, cliffInner_blade_blade, ite_eq_left rfl, Real.sqrt_one]

@[simp]
theorem cliffModulus_blade (p q : ℕ) (s : Finset (Fin (p + q))) :
    cliffModulus p q (blade p q s) = 1 := by
  rw [cliffModulus_def, cliffInner_blade_blade, ite_eq_left rfl, Real.sqrt_one]

/-- Faithfulness of the Euclidean modulus: `|x| = 0 ↔ x = 0`. -/
@[simp]
theorem cliffModulus_eq_zero_iff (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q x = 0 ↔ x = 0 := by
  rw [cliffModulus_eq_sqrt_sum_sq,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun s _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ext_cliffCoord fun s ↦ ?_, fun h ↦ by subst h; simp⟩
  have hs := h s (Finset.mem_univ s)
  rw [sq_eq_zero_iff] at hs
  rw [hs, cliffCoord_zero]

/-- Absolute homogeneity of `cliffModulus`: `|c • x| = |c| * |x|`. -/
@[simp]
theorem cliffModulus_smul (p q : ℕ) (c : ℝ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q (c • x) = |c| * cliffModulus p q x := by
  rw [cliffModulus_eq_sqrt_sum_sq, cliffModulus_eq_sqrt_sum_sq]
  have hsum : ∑ s : Finset (Fin (p + q)), cliffCoord p q (c • x) s ^ 2 =
      c ^ 2 * ∑ s : Finset (Fin (p + q)), cliffCoord p q x s ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp]
theorem cliffModulus_neg (p q : ℕ) (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q (-x) = cliffModulus p q x := by
  simpa using cliffModulus_smul p q (-1) x

/-- Triangle inequality for `cliffModulus`. -/
theorem cliffModulus_add_le (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q (x + y) ≤ cliffModulus p q x + cliffModulus p q y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s ↦ cliffCoord p q x s) (fun s ↦ cliffCoord p q y s)
  have hinner : cliffInner p q x y ≤ cliffModulus p q x * cliffModulus p q y := by
    rw [cliffInner_eq_sum, cliffModulus_eq_sqrt_sum_sq, cliffModulus_eq_sqrt_sum_sq,
      ← Real.sqrt_mul (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : cliffModulus p q (x + y) ^ 2 ≤ (cliffModulus p q x + cliffModulus p q y) ^ 2 := by
    simp only [cliffModulus_sq]
    have hexp : ∑ s : Finset (Fin (p + q)), cliffCoord p q (x + y) s ^ 2 =
        (∑ s, cliffCoord p q x s ^ 2) + 2 * cliffInner p q x y +
          ∑ s, cliffCoord p q y s ^ 2 := by
      rw [cliffInner_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [cliffCoord_add]
      ring
    rw [hexp]
    nlinarith [cliffModulus_nonneg p q x, cliffModulus_nonneg p q y,
      cliffModulus_sq p q x, cliffModulus_sq p q y]
  exact (sq_le_sq₀ (cliffModulus_nonneg p q _)
    (add_nonneg (cliffModulus_nonneg p q x) (cliffModulus_nonneg p q y))).mp hsq

theorem cliffModulus_sub_le (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q (x - y) ≤ cliffModulus p q x + cliffModulus p q y := by
  rw [sub_eq_add_neg, ← cliffModulus_neg p q y]
  exact cliffModulus_add_le p q x (-y)

/-- Every blade coordinate is bounded in magnitude by `cliffModulus`. -/
theorem abs_cliffCoord_le_cliffModulus (p q : ℕ)
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) (s : Finset (Fin (p + q))) :
    |cliffCoord p q x s| ≤ cliffModulus p q x := by
  rw [cliffModulus_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun t _ ↦ sq_nonneg (cliffCoord p q x t)) (Finset.mem_univ s))

private theorem sum_sq_le_sq_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : 0 ≤ ∑ i ∈ S, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- The Euclidean modulus is bounded above by a constant multiple of the operator norm. -/
theorem exists_cliffModulus_le_mul_norm (p q : ℕ) :
    ∃ C > 0, ∀ x : CliffordAlgebra (TauCeti.realCliffordForm p q),
      cliffModulus p q x ≤ C * ‖x‖ := by
  let φ : Finset (Fin (p + q)) → CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
    fun s ↦ ((bladeBasis p q).coord s).toContinuousLinearMap
  refine ⟨1 + ∑ s : Finset (Fin (p + q)), ‖φ s‖,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  have hsum : cliffModulus p q x ≤ ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| := by
    rw [cliffModulus_eq_sqrt_sum_sq]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun s _ ↦ abs_nonneg _, ?_⟩
    have hle : ∑ s : Finset (Fin (p + q)), cliffCoord p q x s ^ 2 =
        ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ (sq_abs _).symm
    rw [hle]
    exact sum_sq_le_sq_sum Finset.univ (fun s ↦ |cliffCoord p q x s|) fun s _ ↦ abs_nonneg _
  have hcoord : ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| ≤
      (∑ s : Finset (Fin (p + q)), ‖φ s‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    simpa [φ, cliffCoord_def] using (φ s).le_opNorm x
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

/-- The operator norm is bounded above by a constant multiple of the Euclidean modulus. -/
theorem exists_norm_le_mul_cliffModulus (p q : ℕ) :
    ∃ C > 0, ∀ x : CliffordAlgebra (TauCeti.realCliffordForm p q),
      ‖x‖ ≤ C * cliffModulus p q x := by
  refine ⟨1 + ∑ s : Finset (Fin (p + q)), ‖blade p q s‖,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ ↦ norm_nonneg _), fun x ↦ ?_⟩
  calc
    ‖x‖ = ‖∑ s : Finset (Fin (p + q)), cliffCoord p q x s • blade p q s‖ := by
          rw [sum_cliffCoord_smul_blade]
    _ ≤ ∑ s : Finset (Fin (p + q)), ‖cliffCoord p q x s • blade p q s‖ := norm_sum_le _ _
    _ = ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| * ‖blade p q s‖ := by
          simp [norm_smul]
    _ ≤ ∑ s : Finset (Fin (p + q)), cliffModulus p q x * ‖blade p q s‖ := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (abs_cliffCoord_le_cliffModulus p q x s) (norm_nonneg _)
    _ = (∑ s : Finset (Fin (p + q)), ‖blade p q s‖) * cliffModulus p q x := by
          rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ s : Finset (Fin (p + q)), ‖blade p q s‖) * cliffModulus p q x := by
          nlinarith [cliffModulus_nonneg p q x]

private theorem abs_cliffCoord_blade_mul_blade (p q : ℕ)
    (s t u : Finset (Fin (p + q))) :
    |cliffCoord p q (blade p q s * blade p q t) u| = if s ∆ t = u then 1 else 0 := by
  have hQ : ∀ i : Fin (p + q),
      TauCeti.realCliffordForm p q (stdBasis p q i) = 1 ∨
        TauCeti.realCliffordForm p q (stdBasis p q i) = -1 := by
    intro i
    have hform : TauCeti.realCliffordForm p q (stdBasis p q i) =
        TauCeti.realCliffordWeight p q i := by
      simp [stdBasis]
    rw [hform]
    exact mul_self_eq_one_iff.mp (TauCeti.realCliffordWeight_mul_self p q i)
  rcases CliffordAlgebra.basis_mul_basis_eq_or (isOrtho_stdBasis p q) hQ s t with h | h
  · rw [blade_def, blade_def, bladeBasis_def, h, ← bladeBasis_def, ← blade_def, cliffCoord_blade]
    split_ifs <;> simp
  · rw [blade_def, blade_def, bladeBasis_def, h, ← bladeBasis_def, ← blade_def, cliffCoord_neg,
      abs_neg, cliffCoord_blade]
    split_ifs <;> simp

/-- Submultiplicativity of the Euclidean modulus: `|x y| ≤ 2^{p+q} |x| |y|`. -/
theorem cliffModulus_mul_le (p q : ℕ)
    (x y : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffModulus p q (x * y) ≤ (2 : ℝ) ^ (p + q) * cliffModulus p q x * cliffModulus p q y := by
  have hcoord_le (u : Finset (Fin (p + q))) :
      cliffCoord p q (x * y) u ^ 2 ≤ cliffModulus p q x ^ 2 * cliffModulus p q y ^ 2 := by
    have hexp : cliffCoord p q (x * y) u =
        ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
          cliffCoord p q x s * (cliffCoord p q y t *
            cliffCoord p q (blade p q s * blade p q t) u) := by
      calc
        cliffCoord p q (x * y) u
          = cliffCoord p q
              ((∑ s : Finset (Fin (p + q)), cliffCoord p q x s • blade p q s) *
                ∑ t : Finset (Fin (p + q)), cliffCoord p q y t • blade p q t) u := by
                  rw [sum_cliffCoord_smul_blade, sum_cliffCoord_smul_blade]
        _ = ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
              cliffCoord p q x s * (cliffCoord p q y t *
                cliffCoord p q (blade p q s * blade p q t) u) := by
                  simp only [Finset.sum_mul, Finset.mul_sum, cliffCoord_sum, smul_mul_assoc,
                    mul_smul_comm, cliffCoord_smul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
                  ring
    have habs : |cliffCoord p q (x * y) u| ≤
        ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| * |cliffCoord p q y (s ∆ u)| := by
      rw [hexp]
      calc
        |∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
            cliffCoord p q x s * (cliffCoord p q y t *
              cliffCoord p q (blade p q s * blade p q t) u)|
          ≤ ∑ s : Finset (Fin (p + q)), |∑ t : Finset (Fin (p + q)),
              cliffCoord p q x s * (cliffCoord p q y t *
                cliffCoord p q (blade p q s * blade p q t) u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Finset (Fin (p + q)), ∑ t : Finset (Fin (p + q)),
              |cliffCoord p q x s * (cliffCoord p q y t *
                cliffCoord p q (blade p q s * blade p q t) u)| :=
            Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| * |cliffCoord p q y (s ∆ u)| := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [abs_mul, abs_cliffCoord_blade_mul_blade, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single (s ∆ u)]
            · rw [ite_eq_left (symmDiff_symmDiff_cancel_left s u)]
            · intro t _ htu
              rw [ite_eq_right]
              intro hst
              apply htu
              rw [← hst, symmDiff_symmDiff_cancel_left]
            · intro hs
              exact absurd (Finset.mem_univ (s ∆ u)) hs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s ↦ |cliffCoord p q x s|) (fun s ↦ |cliffCoord p q y (s ∆ u)|)
    have hbij : ∑ s : Finset (Fin (p + q)), |cliffCoord p q y (s ∆ u)| ^ 2 =
        ∑ t : Finset (Fin (p + q)), cliffCoord p q y t ^ 2 := by
      have hcomm : ∑ s : Finset (Fin (p + q)), |cliffCoord p q y (s ∆ u)| ^ 2 =
          ∑ s : Finset (Fin (p + q)), |cliffCoord p q y (u ∆ s)| ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [symmDiff_comm]
      rw [hcomm]
      exact Finset.sum_bijective (u ∆ ·) (symmDiff_right_involutive u).bijective
        (fun _ ↦ by simp) (fun s _ ↦ sq_abs _)
    have hsqx : ∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| ^ 2 =
        cliffModulus p q x ^ 2 := by
      rw [cliffModulus_sq]
      exact Finset.sum_congr rfl fun s _ ↦ sq_abs _
    calc
      cliffCoord p q (x * y) u ^ 2 = |cliffCoord p q (x * y) u| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| * |cliffCoord p q y (s ∆ u)|) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _)
            (Finset.sum_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr habs
      _ ≤ (∑ s : Finset (Fin (p + q)), |cliffCoord p q x s| ^ 2) *
            (∑ s : Finset (Fin (p + q)), |cliffCoord p q y (s ∆ u)| ^ 2) := hcs
      _ = cliffModulus p q x ^ 2 * cliffModulus p q y ^ 2 := by
          rw [hsqx, hbij, ← cliffModulus_sq]
  have hsum_le : cliffModulus p q (x * y) ^ 2 ≤
      ((2 : ℝ) ^ (p + q) * cliffModulus p q x * cliffModulus p q y) ^ 2 := by
    rw [cliffModulus_sq]
    have hcard : (Finset.univ : Finset (Finset (Fin (p + q)))).card = 2 ^ (p + q) := by
      simp [Fintype.card_finset]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p + q) := one_le_pow₀ (by norm_num)
    calc
      ∑ u : Finset (Fin (p + q)), cliffCoord p q (x * y) u ^ 2
        ≤ ∑ _u : Finset (Fin (p + q)), cliffModulus p q x ^ 2 * cliffModulus p q y ^ 2 :=
          Finset.sum_le_sum fun u _ ↦ hcoord_le u
      _ = (2 : ℝ) ^ (p + q) * (cliffModulus p q x ^ 2 * cliffModulus p q y ^ 2) := by
          simp [hcard]
      _ ≤ ((2 : ℝ) ^ (p + q)) ^ 2 * (cliffModulus p q x ^ 2 * cliffModulus p q y ^ 2) := by
          have hpow : (2 : ℝ) ^ (p + q) ≤ ((2 : ℝ) ^ (p + q)) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hpow (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((2 : ℝ) ^ (p + q) * cliffModulus p q x * cliffModulus p q y) ^ 2 := by ring
  exact (sq_le_sq₀ (cliffModulus_nonneg p q _)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (cliffModulus_nonneg p q x))
      (cliffModulus_nonneg p q y))).mp hsum_le

/-! ### `L²(ℝ, Cℓ(p, q))` inner product and norm -/

/-- The Clifford-valued sesquilinear pairing `∫_ℝ f(x) \overline{g(x)} dx`. -/
@[expose] noncomputable def cliffL2Sesquilinear (p q : ℕ)
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  ∫ x : ℝ, f x * negSignFlip p q (g x)

/-- Unfolding lemma for `cliffL2Sesquilinear`. -/
theorem cliffL2Sesquilinear_def (p q : ℕ)
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Sesquilinear p q f g = ∫ x : ℝ, f x * negSignFlip p q (g x) := rfl

/-- The real `L²(ℝ, Cℓ(p, q))` inner product `∫_ℝ ⟨f(x) \tilde{g(x)}⟩_0 dx`. -/
@[expose] noncomputable def cliffL2Inner (p q : ℕ)
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) : ℝ :=
  ∫ x : ℝ, cliffInner p q (f x) (g x)

/-- Unfolding lemma for `cliffL2Inner`. -/
theorem cliffL2Inner_def (p q : ℕ)
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Inner p q f g = ∫ x : ℝ, cliffInner p q (f x) (g x) := rfl

/-- Symmetry of the `L²(ℝ, Cℓ(p, q))` real inner product. -/
theorem cliffL2Inner_comm (p q : ℕ)
    (f g : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Inner p q f g = cliffL2Inner p q g f := by
  simp only [cliffL2Inner_def, cliffInner_comm]

/-- The squared `L²(ℝ, Cℓ(p, q))` norm `∫_ℝ |f(x)|² dx`. -/
@[expose] noncomputable def cliffL2NormSq (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) : ℝ :=
  ∫ x : ℝ, cliffModulus p q (f x) ^ 2

/-- Unfolding lemma for `cliffL2NormSq`. -/
theorem cliffL2NormSq_def (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2NormSq p q f = ∫ x : ℝ, cliffModulus p q (f x) ^ 2 := rfl

theorem cliffL2NormSq_nonneg (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    0 ≤ cliffL2NormSq p q f :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

theorem cliffL2Inner_self_eq_cliffL2NormSq (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Inner p q f f = cliffL2NormSq p q f := by
  simp only [cliffL2Inner_def, cliffL2NormSq_def, cliffModulus_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (Real.sq_sqrt (by
    dsimp only
    rw [cliffInner_eq_sum]
    exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _)).symm

/-- The `L²(ℝ, Cℓ(p, q))` norm `√(∫_ℝ |f(x)|² dx)`. -/
@[expose] noncomputable def cliffL2Norm (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) : ℝ :=
  Real.sqrt (cliffL2NormSq p q f)

/-- Unfolding lemma for `cliffL2Norm`. -/
theorem cliffL2Norm_def (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Norm p q f = Real.sqrt (cliffL2NormSq p q f) := rfl

theorem cliffL2Norm_nonneg (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    0 ≤ cliffL2Norm p q f :=
  Real.sqrt_nonneg _

theorem cliffL2Norm_sq (p q : ℕ)
    (f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffL2Norm p q f ^ 2 = cliffL2NormSq p q f :=
  Real.sq_sqrt (cliffL2NormSq_nonneg p q f)

private theorem integral_finset_sum_real {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x : ℝ, g i x := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hg
    have ha_int : MeasureTheory.Integrable (g a) := hg a (Finset.mem_insert_self a S)
    have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ S, g i x) := by
      clear ih ha ha_int hg
      revert hS_int
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert b T hb ihT =>
        intro hT
        simp only [Finset.sum_insert hb]
        exact (hT b (Finset.mem_insert_self b T)).add
          (ihT fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hsum, ih hS_int]

/-- Coordinate decomposition of the squared `L²(ℝ, Cℓ(p, q))` norm. -/
theorem cliffL2NormSq_eq_sum_integral (p q : ℕ)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x ↦ cliffCoord p q (f x) s ^ 2)) :
    cliffL2NormSq p q f =
      ∑ s : Finset (Fin (p + q)), ∫ x : ℝ, cliffCoord p q (f x) s ^ 2 := by
  simp only [cliffL2NormSq_def, cliffModulus_sq]
  exact integral_finset_sum_real Finset.univ (fun s x ↦ cliffCoord p q (f x) s ^ 2)
    fun s _ ↦ hf s

/-! ### Complex sub-plane `ℂ_μ` and Clifford exponential -/

/-- The 2-dimensional sub-plane `ℂ_μ = span{1, μ}` of `Cℓ(p, q)`. -/
@[expose] noncomputable def subplaneCmu {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    Submodule ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) :=
  Submodule.span ℝ {1, μ}

/-- Unfolding lemma for `subplaneCmu`. -/
theorem subplaneCmu_def {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    subplaneCmu μ = Submodule.span ℝ {1, μ} := rfl

/-- Characterization of elements of `subplaneCmu μ` as `a + b • μ` with `a, b ∈ ℝ`. -/
theorem mem_subplaneCmu_iff {p q : ℕ}
    {μ z : CliffordAlgebra (TauCeti.realCliffordForm p q)} :
    z ∈ subplaneCmu μ ↔
      ∃ a b : ℝ, z = algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) a + b • μ := by
  rw [subplaneCmu_def, Submodule.mem_span_pair]
  simp only [Algebra.algebraMap_eq_smul_one, eq_comm]

/-- The Clifford exponential `e^{θ μ} = cos θ + sin θ • μ` for `μ² = -1`. -/
@[expose] noncomputable def cexpMu {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (θ : ℝ) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (Real.cos θ) + Real.sin θ • μ

/-- Unfolding lemma for `cexpMu`. -/
theorem cexpMu_def {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (θ : ℝ) :
    cexpMu μ θ =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (Real.cos θ) +
        Real.sin θ • μ := rfl

theorem cexpMu_mem_subplaneCmu {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (θ : ℝ) :
    cexpMu μ θ ∈ subplaneCmu μ :=
  mem_subplaneCmu_iff.mpr ⟨Real.cos θ, Real.sin θ, rfl⟩

@[simp]
theorem cexpMu_zero {p q : ℕ} (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cexpMu μ 0 = 1 := by
  simp [cexpMu_def]

/-- Addition formula `e^{(θ₁ + θ₂) μ} = e^{θ₁ μ} e^{θ₂ μ}` when `μ² = -1`. -/
theorem cexpMu_add {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (θ₁ θ₂ : ℝ) :
    cexpMu μ (θ₁ + θ₂) = cexpMu μ θ₁ * cexpMu μ θ₂ := by
  simp only [cexpMu_def, Real.cos_add, Real.sin_add, Algebra.algebraMap_eq_smul_one, sub_smul,
    add_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hμ, smul_neg]
  module

/-- Commutativity of Clifford exponentials sharing the same root `μ` of `-1`. -/
theorem cexpMu_comm {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (θ₁ θ₂ : ℝ) :
    cexpMu μ θ₁ * cexpMu μ θ₂ = cexpMu μ θ₂ * cexpMu μ θ₁ := by
  rw [← cexpMu_add hμ θ₁ θ₂, add_comm θ₁ θ₂, cexpMu_add hμ θ₂ θ₁]

@[simp]
theorem cexpMu_mul_neg {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (θ : ℝ) :
    cexpMu μ θ * cexpMu μ (-θ) = 1 := by
  rw [← cexpMu_add hμ, add_neg_cancel, cexpMu_zero]

@[simp]
theorem cexpMu_neg_mul {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (θ : ℝ) :
    cexpMu μ (-θ) * cexpMu μ θ = 1 := by
  rw [← cexpMu_add hμ, neg_add_cancel, cexpMu_zero]

/-- Derivative of `θ ↦ e^{θ μ}` when `μ² = -1`. -/
theorem hasDerivAt_cexpMu {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (θ : ℝ) :
    HasDerivAt (cexpMu μ) (cexpMu μ θ * μ) θ := by
  have hcos : HasDerivAt
      (fun t : ℝ ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (Real.cos t))
      ((-Real.sin θ) • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))) θ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (Real.hasDerivAt_cos θ).smul_const (1 : CliffordAlgebra (TauCeti.realCliffordForm p q))
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t • μ) (Real.cos θ • μ) θ :=
    (Real.hasDerivAt_sin θ).smul_const μ
  have hsum : HasDerivAt (cexpMu μ)
      ((-Real.sin θ) • (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) + Real.cos θ • μ) θ :=
    hcos.add hsin
  convert hsum using 1
  simp only [cexpMu_def, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    hμ, smul_neg, neg_smul]
  abel

/-- Derivative of `t ↦ e^{(c t) μ}` when `μ² = -1`. -/
theorem hasDerivAt_cexpMu_mul {p q : ℕ} {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (c θ : ℝ) :
    HasDerivAt (fun t ↦ cexpMu μ (c * t)) (cexpMu μ (c * θ) * (c • μ)) θ := by
  have hc : HasDerivAt (fun t : ℝ ↦ c * t) c θ := by
    simpa using (hasDerivAt_id θ).const_mul c
  have hcomp : HasDerivAt (fun t ↦ cexpMu μ (c * t)) (c • (cexpMu μ (c * θ) * μ)) θ :=
    (hasDerivAt_cexpMu hμ (c * θ)).scomp θ hc
  rwa [← mul_smul_comm] at hcomp

/-- Differentiability of `t ↦ e^{(c t) μ}` when `μ² = -1`. -/
theorem differentiable_cexpMu_mul {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (c : ℝ) :
    Differentiable ℝ (fun t ↦ cexpMu μ (c * t)) :=
  fun θ ↦ (hasDerivAt_cexpMu_mul hμ c θ).differentiableAt

/-- Upper bound on the Euclidean modulus of `cexpMu μ θ`. -/
theorem cliffModulus_cexpMu_le (p q : ℕ)
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (θ : ℝ) :
    cliffModulus p q (cexpMu μ θ) ≤ |Real.cos θ| + |Real.sin θ| * cliffModulus p q μ := by
  calc
    cliffModulus p q (cexpMu μ θ)
      ≤ cliffModulus p q (algebraMap ℝ _ (Real.cos θ)) +
          cliffModulus p q (Real.sin θ • μ) := cliffModulus_add_le p q _ _
    _ = |Real.cos θ| + |Real.sin θ| * cliffModulus p q μ := by
          rw [Algebra.algebraMap_eq_smul_one, cliffModulus_smul, cliffModulus_one, mul_one,
            cliffModulus_smul]

private theorem scalarTrace_eq_zero_of_sq_eq_neg_one {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) μ = 0 := by
  let V := CliffordAlgebra (TauCeti.realCliffordForm p q)
  let T : V →ₗ[ℝ] V := LinearMap.mulLeft ℝ μ
  let Tℂ : Module.End ℂ (TensorProduct ℝ ℂ V) := T.baseChange ℂ
  have hTℂ : Tℂ * Tℂ = -1 := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul c v =>
      change (T.baseChange ℂ) ((T.baseChange ℂ) (c ⊗ₜ[ℝ] v)) = -(c ⊗ₜ[ℝ] v)
      simp [T, ← mul_assoc, hμ, TensorProduct.tmul_neg]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  let P₁ : Module.End ℂ (TensorProduct ℝ ℂ V) := (1 / 2 : ℂ) • (1 - Complex.I • Tℂ)
  let P₂ : Module.End ℂ (TensorProduct ℝ ℂ V) := (1 / 2 : ℂ) • (1 + Complex.I • Tℂ)
  have hP₁ : IsIdempotentElem P₁ := by
    change ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ)) * ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ)) =
      (1 / 2 : ℂ) • (1 - Complex.I • Tℂ)
    calc
      ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ)) * ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ))
        = (1 / 4 : ℂ) •
            (1 - Complex.I • Tℂ - Complex.I • Tℂ + (Complex.I * Complex.I) • (Tℂ * Tℂ)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, one_mul, mul_one]
            module
      _ = (1 / 4 : ℂ) • ((2 : ℂ) • (1 - Complex.I • Tℂ)) := by
            rw [Complex.I_mul_I, hTℂ]
            simp only [neg_smul, one_smul, neg_neg]
            module
      _ = (1 / 2 : ℂ) • (1 - Complex.I • Tℂ) := by
            rw [smul_smul]
            norm_num
  have hP₂ : IsIdempotentElem P₂ := by
    change ((1 / 2 : ℂ) • (1 + Complex.I • Tℂ)) * ((1 / 2 : ℂ) • (1 + Complex.I • Tℂ)) =
      (1 / 2 : ℂ) • (1 + Complex.I • Tℂ)
    calc
      ((1 / 2 : ℂ) • (1 + Complex.I • Tℂ)) * ((1 / 2 : ℂ) • (1 + Complex.I • Tℂ))
        = (1 / 4 : ℂ) •
            (1 + Complex.I • Tℂ + Complex.I • Tℂ + (Complex.I * Complex.I) • (Tℂ * Tℂ)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, one_mul, mul_one]
            module
      _ = (1 / 4 : ℂ) • ((2 : ℂ) • (1 + Complex.I • Tℂ)) := by
            rw [Complex.I_mul_I, hTℂ]
            simp only [neg_smul, one_smul]
            module
      _ = (1 / 2 : ℂ) • (1 + Complex.I • Tℂ) := by
            rw [smul_smul]
            norm_num
  have hdecomp : Tℂ = Complex.I • (P₁ - P₂) := by
    change Tℂ = Complex.I • ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ) -
      (1 / 2 : ℂ) • (1 + Complex.I • Tℂ))
    symm
    calc
      Complex.I • ((1 / 2 : ℂ) • (1 - Complex.I • Tℂ) - (1 / 2 : ℂ) • (1 + Complex.I • Tℂ))
        = (-(Complex.I * Complex.I)) • Tℂ := by
            simp only [smul_sub, smul_smul]
            module
      _ = Tℂ := by
            rw [Complex.I_mul_I, neg_neg, one_smul]
  have him1 : (LinearMap.trace ℂ (TensorProduct ℝ ℂ V) P₁).im = 0 := by
    rw [LinearMap.trace_eq_finrank_range_of_isIdempotentElem hP₁]
    simp
  have him2 : (LinearMap.trace ℂ (TensorProduct ℝ ℂ V) P₂).im = 0 := by
    rw [LinearMap.trace_eq_finrank_range_of_isIdempotentElem hP₂]
    simp
  have hre : (LinearMap.trace ℂ (TensorProduct ℝ ℂ V) Tℂ).re = 0 := by
    rw [hdecomp, map_smul, map_sub]
    simp [him1, him2]
  have hbase : LinearMap.trace ℂ (TensorProduct ℝ ℂ V) Tℂ =
      algebraMap ℝ ℂ (LinearMap.trace ℝ V T) :=
    LinearMap.trace_baseChange T ℂ
  have htr : LinearMap.trace ℝ V T = 0 := by
    have h := congrArg Complex.re hbase
    simpa [hre] using h.symm
  have hreg := CliffordAlgebra.trace_mulLeft_eq_two_pow_mul_scalarTrace
    (Q := TauCeti.realCliffordForm p q) μ
  rw [Module.finrank_pi, Fintype.card_fin] at hreg
  change LinearMap.trace ℝ V T = (2 : ℝ) ^ (p + q) *
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) μ at hreg
  rw [htr] at hreg
  exact (mul_eq_zero.mp hreg.symm).resolve_left (pow_ne_zero _ two_ne_zero)

private theorem cliffModulus_linear_comb_sq {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hnorm : cliffModulus p q μ = 1) (a b : ℝ) :
    cliffModulus p q (algebraMap ℝ _ a + b • μ) ^ 2 = a ^ 2 + b ^ 2 := by
  have horth : cliffInner p q 1 μ = 0 := by
    rw [cliffInner_def, one_mul, principalReverse_def,
      CliffordAlgebra.scalarTrace_reverse]
    have hfix : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
        (negSignFlip p q μ) =
          CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) μ := by
      have hμ_exp := sum_cliffCoord_smul_blade p q μ
      calc
        CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (negSignFlip p q μ)
          = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
              (negSignFlip p q (∑ s : Finset (Fin (p + q)),
                cliffCoord p q μ s • blade p q s)) := by rw [hμ_exp]
        _ = ∑ s : Finset (Fin (p + q)),
              cliffCoord p q μ s * ((∏ i ∈ s, TauCeti.realCliffordWeight p q i) *
                CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (blade p q s)) := by
              simp [map_sum, map_smul, negSignFlip_blade, smul_eq_mul]
        _ = ∑ s : Finset (Fin (p + q)),
              cliffCoord p q μ s *
                CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (blade p q s) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              by_cases hs : s = ∅
              · subst hs; simp
              · rw [← cliffCoord_empty, cliffCoord_blade, ite_eq_right hs]
                ring
        _ = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q)
              (∑ s : Finset (Fin (p + q)), cliffCoord p q μ s • blade p q s) := by
              simp [map_sum, map_smul, smul_eq_mul]
        _ = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) μ := by rw [hμ_exp]
    rw [hfix, scalarTrace_eq_zero_of_sq_eq_neg_one hμ]
  rw [cliffModulus_def,
    Real.sq_sqrt (by rw [cliffInner_eq_sum]; exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _),
    Algebra.algebraMap_eq_smul_one, cliffInner_add_left,
    cliffInner_add_right, cliffInner_add_right, cliffInner_smul_left, cliffInner_smul_right,
    cliffInner_smul_left, cliffInner_smul_right, cliffInner_smul_left, cliffInner_smul_right,
    cliffInner_smul_left, cliffInner_smul_right, cliffInner_comm p q μ 1, horth]
  have h1 : cliffInner p q (1 : CliffordAlgebra (TauCeti.realCliffordForm p q)) 1 = 1 := by
    rw [← blade_empty, cliffInner_blade_blade, ite_eq_left rfl]
  have hμ2 : cliffInner p q μ μ = 1 := by
    have h := congrArg (· ^ 2) hnorm
    rw [cliffModulus_def,
      Real.sq_sqrt (by rw [cliffInner_eq_sum]; exact Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _),
      one_pow] at h
    exact h
  rw [h1, hμ2]
  ring

/-- Unit-modulus property `|e^{θ μ}| = 1` when `μ² = -1` and `|μ| = 1`. -/
theorem cliffModulus_cexpMu_eq_one {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hnorm : cliffModulus p q μ = 1) (θ : ℝ) :
    cliffModulus p q (cexpMu μ θ) = 1 := by
  have hsq : cliffModulus p q (cexpMu μ θ) ^ 2 = 1 ^ 2 := by
    rw [cexpMu_def, cliffModulus_linear_comb_sq hμ hnorm, Real.cos_sq_add_sin_sq, one_pow]
  exact (sq_eq_sq₀ (cliffModulus_nonneg p q _) zero_le_one).mp hsq

/-- Polar form `q = |q| e^{θ μ}` for every element `q = a + b • μ ∈ ℂ_μ`. -/
theorem polar_form_cexpMu {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hμ : μ * μ = -1) (hnorm : cliffModulus p q μ = 1) (a b : ℝ) :
    ∃ θ : ℝ, algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) a + b • μ =
      cliffModulus p q
        (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) a + b • μ) •
        cexpMu μ θ := by
  let w : ℂ := ⟨a, b⟩
  have hmod : cliffModulus p q
      (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) a + b • μ) = ‖w‖ := by
    have hsq : cliffModulus p q
        (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) a + b • μ) ^ 2 =
          ‖w‖ ^ 2 := by
      rw [cliffModulus_linear_comb_sq hμ hnorm, Complex.sq_norm, Complex.normSq_apply]
      simp [w, sq]
    exact (sq_eq_sq₀ (cliffModulus_nonneg p q _) (norm_nonneg w)).mp hsq
  refine ⟨Complex.arg w, ?_⟩
  rw [hmod, cexpMu_def, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_add,
    smul_smul, smul_smul]
  by_cases hw : w = 0
  · have ha : a = 0 := congrArg Complex.re hw
    have hb : b = 0 := congrArg Complex.im hw
    simp [ha, hb, hw]
  · have hcos : ‖w‖ * Real.cos (Complex.arg w) = a := by
      rw [Complex.cos_arg hw, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    have hsin : ‖w‖ * Real.sin (Complex.arg w) = b := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    rw [hcos, hsin]

/-- For any `μ ∈ Cℓ(p, q)` satisfying `μ² = -1`, unit Euclidean modulus `|μ| = 1` is equivalent
to skew-symmetry under the principal reverse `\widetilde{μ} = -μ`. -/
theorem cliffModulus_eq_one_iff_principalReverse_eq_neg {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1) :
    cliffModulus p q μ = 1 ↔ principalReverse p q μ = -μ := by
  have hscalar_one : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) 1 = 1 := by
    rw [← cliffCoord_empty, ← blade_empty, cliffCoord_blade, ite_eq_left rfl]
  refine ⟨fun hnorm ↦ ?_, fun hrev ↦ ?_⟩
  · have hμ_inner : cliffInner p q μ μ = 1 := by
      have hsq : cliffInner p q μ μ = cliffModulus p q μ ^ 2 := by
        rw [cliffInner_eq_sum, cliffModulus_sq]
        simp [sq]
      rw [hsq, hnorm, one_pow]
    have hrev_inner : cliffInner p q (principalReverse p q μ) (principalReverse p q μ) = 1 := by
      rw [cliffInner_def, principalReverse_involutive, CliffordAlgebra.scalarTrace_mul_comm,
        ← cliffInner_def, hμ_inner]
    have hcross : cliffInner p q (principalReverse p q μ) μ = -1 := by
      rw [cliffInner_def, ← principalReverse_mul, hμ, map_neg, principalReverse_one,
        map_neg, hscalar_one]
    have hsum_inner :
        cliffInner p q (principalReverse p q μ + μ) (principalReverse p q μ + μ) = 0 := by
      rw [cliffInner_add_left, cliffInner_add_right, cliffInner_add_right,
        cliffInner_comm p q μ (principalReverse p q μ), hrev_inner, hcross, hμ_inner]
      ring
    have hsum_mod : cliffModulus p q (principalReverse p q μ + μ) = 0 := by
      rw [cliffModulus_def, hsum_inner, Real.sqrt_zero]
    exact eq_neg_of_add_eq_zero_left ((cliffModulus_eq_zero_iff p q _).mp hsum_mod)
  · have hμ_inner : cliffInner p q μ μ = 1 := by
      rw [cliffInner_def, hrev, mul_neg, hμ, neg_neg, hscalar_one]
    rw [cliffModulus_def, hμ_inner, Real.sqrt_one]

end Papers.arxiv_2305_02048
