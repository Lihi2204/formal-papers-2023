module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Regularity in Bounded Functions

This module formalizes Section 2.0 (notation, vector-indexed Fourier coefficients, Fact 9,
Fact 10, and Definition 21 granularity) of Iyer and Whitmeyer, *Searching for Regularity in
Bounded Functions* (LIPIcs ICALP 2023, `doi:10.4230/LIPIcs.ICALP.2023.83`, full version
`arXiv:2207.13312`).

## Main definitions

* `vecSupport`, `ofFinset`, `vecChi`, `vecFourierCoeff`: vector-indexed Boolean characters and
  Fourier coefficients on `ι → Bool`.
* `coordSubspace`: the coordinate subspace `span(J)` of vectors supported on `J : Finset ι`.
* `coordRestrict`: fixing the coordinates in `J` to `b` (`f_{J ← b}`).
* `IsGranular`: `G`-granularity (Definition 21).

## Main results

* `disjoint_cosets_of_disjoint`: Fact 9 (distinct translates by an independent subspace are
  disjoint).
* `vecFourierCoeff_coordRestrict`: Fact 10 (Fourier coefficients of coordinate restrictions).
* `dotProduct_single`: coordinate extraction via `Pi.single i true`.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

/-! ### Vector-indexed Boolean Fourier analysis -/

section VectorFourier

/-- The support of a Boolean vector `γ : ι → Bool` as a `Finset ι`. -/
@[expose] def vecSupport {ι : Type*} [Fintype ι] (γ : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => γ i = true

@[simp]
theorem mem_vecSupport {ι : Type*} [Fintype ι] {γ : ι → Bool} {i : ι} :
    i ∈ vecSupport γ ↔ γ i = true := by
  simp [vecSupport]

@[simp]
theorem card_vecSupport {ι : Type*} [Fintype ι] (γ : ι → Bool) :
    #(vecSupport γ) = weight γ :=
  rfl

/-- Reconstruct a Boolean vector from a `Finset ι` support. -/
@[expose] def ofFinset {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι → Bool :=
  fun i => decide (i ∈ S)

@[simp]
theorem ofFinset_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    ofFinset S i = decide (i ∈ S) :=
  rfl

@[simp]
theorem vecSupport_ofFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    vecSupport (ofFinset S) = S := by
  ext i
  simp

@[simp]
theorem ofFinset_vecSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ι → Bool) :
    ofFinset (vecSupport γ) = γ := by
  funext i
  cases h : γ i <;> simp [h]

/-- Equivalence between `ι → Bool` and `Finset ι` via `vecSupport`. -/
@[expose] def vecSupportEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃ Finset ι where
  toFun := vecSupport
  invFun := ofFinset
  left_inv := ofFinset_vecSupport
  right_inv := vecSupport_ofFinset

@[simp]
theorem vecSupport_zero {ι : Type*} [Fintype ι] :
    vecSupport (0 : ι → Bool) = ∅ := by
  ext i
  simp [show (0 : Bool) = false from rfl]

@[simp]
theorem ofFinset_empty {ι : Type*} [DecidableEq ι] :
    ofFinset (∅ : Finset ι) = 0 := by
  funext i
  simp [show (0 : Bool) = false from rfl]

@[simp]
theorem vecSupport_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vecSupport (Pi.single i true : ι → Bool) = {i} := by
  ext j
  by_cases h : j = i <;> simp [h, show (0 : Bool) = false from rfl]

@[simp]
theorem ofFinset_singleton {ι : Type*} [DecidableEq ι] (i : ι) :
    ofFinset ({i} : Finset ι) = Pi.single i true := by
  funext j
  by_cases h : j = i <;> simp [h, show (0 : Bool) = false from rfl]

@[simp]
theorem vecSupport_add {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → Bool) :
    vecSupport (u + v) = symmDiff (vecSupport u) (vecSupport v) := by
  ext i
  simp only [mem_vecSupport, Pi.add_apply, Bool.add_eq_xor, mem_symmDiff]
  cases u i <;> cases v i <;> decide

@[simp]
theorem ofFinset_symmDiff {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    ofFinset (symmDiff S T) = ofFinset S + ofFinset T := by
  funext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp only [ofFinset_apply, Pi.add_apply, mem_symmDiff, hS, hT] <;> decide

/-- Dot product with a standard basis vector `Pi.single i true` extracts coordinate `i`. -/
theorem single_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → Bool) :
    (Pi.single i true : ι → Bool) ⬝ᵥ x = x i := by
  rw [dotProduct, Finset.sum_eq_single i]
  · simp; cases x i <;> rfl
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Bool) (i : ι) :
    x ⬝ᵥ (Pi.single i true : ι → Bool) = x i := by
  rw [dotProduct_comm, single_dotProduct]

/-- The parity of `x` masked by `γ` equals `parityOn (vecSupport γ) x`. -/
theorem dotProduct_eq_parityOn {ι : Type*} [Fintype ι] (γ x : ι → Bool) :
    γ ⬝ᵥ x = parityOn (vecSupport γ) x := by
  classical
  rw [dotProduct, parityOn_eq_sum]
  calc
    ∑ i : ι, γ i * x i
      = ∑ i : ι, (if i ∈ vecSupport γ then x i else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : γ i = true
        · simp [hi]; cases x i <;> rfl
        · have hfalse : γ i = false := Bool.eq_false_of_not_eq_true hi
          simp [hfalse]
          rfl
    _ = ∑ i ∈ vecSupport γ, x i := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The character `χ_γ(x) = (-1)^⟨γ, x⟩` indexed by `γ : ι → Bool`. -/
@[expose] def vecChi {ι : Type*} [Fintype ι] (γ x : ι → Bool) : ℝ :=
  chi ℝ (vecSupport γ) x

theorem vecChi_eq_signVal {ι : Type*} [Fintype ι] (γ x : ι → Bool) :
    vecChi γ x = signVal (γ ⬝ᵥ x) := by
  rw [vecChi, chi_eq_signVal_parityOn, dotProduct_eq_parityOn]

@[simp]
theorem vecChi_zero {ι : Type*} [Fintype ι] (x : ι → Bool) : vecChi 0 x = 1 := by
  simp [vecChi]

theorem vecChi_add_right {ι : Type*} [Fintype ι] (γ x y : ι → Bool) :
    vecChi γ (x + y) = vecChi γ x * vecChi γ y := by
  simp only [vecChi, chi_add]

theorem vecChi_add_left {ι : Type*} [Fintype ι] (γ₁ γ₂ x : ι → Bool) :
    vecChi (γ₁ + γ₂) x = vecChi γ₁ x * vecChi γ₂ x := by
  classical
  simp only [vecChi, vecSupport_add, chi_mul_chi]

@[simp]
theorem abs_vecChi {ι : Type*} [Fintype ι] (γ x : ι → Bool) : |vecChi γ x| = 1 :=
  abs_chi (vecSupport γ) x

/-- The vector-indexed Fourier coefficient `f̂(γ) = 𝔼_x [f(x) χ_γ(x)]`. -/
@[expose] noncomputable def vecFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (γ : ι → Bool) : ℝ :=
  Cslib.BitString.fourierCoeff f (vecSupport γ)

theorem vecFourierCoeff_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (γ : ι → Bool) :
    vecFourierCoeff f γ = 𝔼 x, f x * vecChi γ x :=
  rfl

theorem vecFourierCoeff_eq_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (γ : ι → Bool) :
    vecFourierCoeff f γ = Cslib.BitString.fourierCoeff f (vecSupport γ) :=
  rfl

@[simp]
theorem vecFourierCoeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    vecFourierCoeff f 0 = 𝔼 x, f x := by
  rw [vecFourierCoeff, vecSupport_zero, fourierCoeff_empty]

theorem vecFourierCoeff_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) (γ : ι → Bool) :
    vecFourierCoeff (f + g) γ = vecFourierCoeff f γ + vecFourierCoeff g γ :=
  fourierCoeff_add f g (vecSupport γ)

theorem vecFourierCoeff_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → ℝ) (γ : ι → Bool) :
    vecFourierCoeff (f - g) γ = vecFourierCoeff f γ - vecFourierCoeff g γ :=
  fourierCoeff_sub f g (vecSupport γ)

theorem vecFourierCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → Bool) → ℝ) (γ : ι → Bool) :
    vecFourierCoeff (c • f) γ = c * vecFourierCoeff f γ :=
  fourierCoeff_const_mul c f (vecSupport γ)

theorem sum_vecFourierCoeff_mul_vecChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ γ : ι → Bool, vecFourierCoeff f γ * vecChi γ x = f x := by
  rw [← sum_fourierCoeff_mul_chi f x]
  exact Fintype.sum_equiv vecSupportEquiv _ _ fun _ => rfl

theorem abs_vecFourierCoeff_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (γ : ι → Bool) :
    |vecFourierCoeff f γ| ≤ 1 :=
  abs_fourierCoeff_le_one_of_abs_le_one hf (vecSupport γ)

theorem abs_le_sum_abs_vecFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    |f x| ≤ ∑ γ : ι → Bool, |vecFourierCoeff f γ| := by
  have h := abs_le_sum_abs_fourierCoeff f x
  refine h.trans_eq (Fintype.sum_equiv vecSupportEquiv.symm _ _ fun S => ?_)
  simp [vecFourierCoeff, vecSupportEquiv]

theorem totalDegree_le_iff_vecFourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {d : ℕ} :
    totalDegree f ≤ d ↔ ∀ γ : ι → Bool, d < weight γ → vecFourierCoeff f γ = 0 := by
  rw [totalDegree_le_iff_fourierCoeff_eq_zero]
  refine ⟨fun h γ hγ => h (vecSupport γ) hγ, fun h S hS => ?_⟩
  have := h (ofFinset S) (by simpa [← card_vecSupport] using hS)
  simpa [vecFourierCoeff] using this

theorem fourierCoeff_eq_zero_of_totalDegree_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {γ : ι → Bool} (h : totalDegree f < weight γ) :
    vecFourierCoeff f γ = 0 :=
  (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp le_rfl) γ h

end VectorFourier

/-! ### Coordinate subspaces and Fact 9 -/

section Subspaces

/-- The coordinate subspace `span(J)` of vectors supported on `J : Finset ι`. -/
@[expose] def coordSubspace {ι : Type*} (J : Finset ι) : Submodule Bool (ι → Bool) where
  carrier := {x | ∀ i, i ∉ J → x i = false}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by
    rw [Pi.add_apply, hx i hi, hy i hi]
    rfl
  smul_mem' c x hx i hi := by
    rw [Pi.smul_apply, smul_eq_mul, hx i hi]
    cases c <;> rfl

@[simp]
theorem mem_coordSubspace {ι : Type*} {J : Finset ι} {x : ι → Bool} :
    x ∈ coordSubspace J ↔ ∀ i, i ∉ J → x i = false :=
  Iff.rfl

theorem mem_coordSubspace_iff_vecSupport_subset {ι : Type*} [Fintype ι]
    {J : Finset ι} {x : ι → Bool} :
    x ∈ coordSubspace J ↔ vecSupport x ⊆ J := by
  rw [mem_coordSubspace, Finset.subset_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · by_contra hiJ
    have hx := h i hiJ
    rw [mem_vecSupport] at hi
    simp [hi] at hx
  · by_contra hx
    have hx' : x i = true := Bool.eq_true_of_not_eq_false hx
    exact hi (h (mem_vecSupport.mpr hx'))

theorem single_mem_coordSubspace {ι : Type*} [DecidableEq ι] {J : Finset ι} {i : ι}
    (hi : i ∈ J) :
    (Pi.single i true : ι → Bool) ∈ coordSubspace J := fun j hj => by
  have hne : j ≠ i := fun h => hj (h ▸ hi)
  simp [hne, show (0 : Bool) = false from rfl]

theorem isCompl_coordSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    IsCompl (coordSubspace J) (coordSubspace Jᶜ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · ext x
    simp only [Submodule.mem_inf, mem_coordSubspace, Finset.mem_compl, not_not, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ => funext fun i => ?_, fun hx => by
      subst hx
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
    by_cases hi : i ∈ J
    · exact h2 i hi
    · exact h1 i hi
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨fun i => if i ∈ J then x i else false, fun i hi => by simp [hi],
      fun i => if i ∈ J then false else x i, fun i hi => by
        simp only [Finset.mem_compl] at hi
        simp [hi], funext fun i => ?_⟩
    rw [Pi.add_apply]
    by_cases hi : i ∈ J <;> cases hxi : x i <;> simp [hi] <;> rfl

theorem orthogonal_coordSubspace {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    orthogonal (coordSubspace J) = coordSubspace Jᶜ := by
  ext y
  rw [mem_orthogonal, mem_coordSubspace]
  refine ⟨fun h i hi => ?_, fun hy x hx => ?_⟩
  · have hiJ : i ∈ J := Finset.notMem_compl.mp hi
    have hdot := h (Pi.single i true) (single_mem_coordSubspace hiJ)
    rwa [single_dotProduct] at hdot
  · rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ J
    · have hi' : i ∉ Jᶜ := Finset.notMem_compl.mpr hi
      rw [hy i hi']
      cases x i <;> rfl
    · rw [hx i hi]
      cases y i <;> rfl

theorem finrank_coordSubspace {ι : Type*} [Finite ι] (J : Finset ι) :
    finrank Bool (coordSubspace J) = #J := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e : coordSubspace J ≃ₗ[Bool] (↥J → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun f => ⟨fun i => if h : i ∈ J then f ⟨i, h⟩ else false,
        fun i hi => by simp [hi]⟩
      left_inv := fun x => Subtype.ext <| funext fun i => by
        by_cases hi : i ∈ J
        · simp [hi]
        · exact (dite_eq_right_iff.mpr fun h => absurd h hi).trans (x.2 i hi).symm
      right_inv := fun f => funext fun i => by simp [i.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Fact 9**: If two subspaces `A` and `B` are independent (`Disjoint A B`), then for all
distinct `b, b' ∈ B`, the affine cosets `AffineSubspace.mk' b A` and `AffineSubspace.mk' b' A` are
disjoint. -/
theorem disjoint_cosets_of_disjoint {V : Type*} [AddCommGroup V] [Module Bool V]
    {A B : Submodule Bool V} (hAB : Disjoint A B) {b b' : V}
    (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    Disjoint (AffineSubspace.mk' b A : Set V) (AffineSubspace.mk' b' A : Set V) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx hx'
  have hmemA : (x - b) - (x - b') ∈ A := A.sub_mem hx hx'
  have hmemB : b' - b ∈ B := B.sub_mem hb' hb
  have heq : (x - b) - (x - b') = b' - b := by abel
  have hzero : b' - b = 0 := by
    rw [← Submodule.mem_bot (R := Bool), ← hAB.eq_bot, Submodule.mem_inf]
    exact ⟨heq ▸ hmemA, hmemB⟩
  exact hne (sub_eq_zero.mp hzero).symm

end Subspaces

/-! ### Fact 10: Coordinate restrictions -/

section CoordRestrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restrict `f` by fixing the coordinates in `J` to `b` (`f_{J ← b}`). -/
@[expose] def coordRestrict (f : (ι → Bool) → ℝ) (J : Finset ι) (b : ι → Bool) :
    (ι → Bool) → ℝ :=
  fun x => f (Jᶜ.piecewise x b)

theorem coordRestrict_apply (f : (ι → Bool) → ℝ) (J : Finset ι) (b x : ι → Bool) :
    coordRestrict f J b x = f (Jᶜ.piecewise x b) :=
  rfl

theorem coordRestrict_eq_add {J : Finset ι} {b x : ι → Bool}
    (hb : b ∈ coordSubspace J) (hx : x ∈ coordSubspace Jᶜ) :
    Jᶜ.piecewise x b = x + b := by
  funext i
  by_cases hi : i ∈ Jᶜ
  · have hiJ : i ∉ J := Finset.mem_compl.mp hi
    rw [Finset.piecewise_eq_of_mem _ _ _ hi, Pi.add_apply, mem_coordSubspace.mp hb i hiJ]
    cases x i <;> rfl
  · have hiJ : i ∈ J := by simpa using hi
    have hxi : x i = false := (mem_coordSubspace.mp hx i) (by simpa using hiJ)
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.add_apply, hxi]
    cases b i <;> rfl

theorem abs_coordRestrict_le_one {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (J : Finset ι) (b x : ι → Bool) :
    |coordRestrict f J b x| ≤ 1 :=
  hf _

theorem totalDegree_coordRestrict_le (f : (ι → Bool) → ℝ) (J : Finset ι) (b : ι → Bool) :
    totalDegree (coordRestrict f J b) ≤ totalDegree f := by
  rw [totalDegree_le_iff_fourierCoeff_eq_zero]
  intro S hS
  rw [show coordRestrict f J b = fun x => f (Jᶜ.piecewise x b) from rfl, fourierCoeff_piecewise]
  refine Finset.sum_eq_zero fun U hU => ?_
  rw [Finset.mem_filter] at hU
  have hUS : #S ≤ #U := hU.2 ▸ Finset.card_le_card Finset.inter_subset_left
  rw [fourierCoeff_eq_zero_of_mem_lowDegree (mem_lowDegree_totalDegree f) (lt_of_lt_of_le hS hUS),
    zero_mul]

/-- **Fact 10**: Fourier coefficients of a coordinate restriction `f_{J ← b}`. -/
theorem vecFourierCoeff_coordRestrict (f : (ι → Bool) → ℝ) (J : Finset ι) (b : ι → Bool)
    {γ : ι → Bool} (hγ : γ ∈ coordSubspace Jᶜ) :
    vecFourierCoeff (coordRestrict f J b) γ =
      ∑ β ∈ (Finset.univ.filter fun x : ι → Bool => ∀ i, i ∉ J → x i = false),
        vecFourierCoeff f (β + γ) * vecChi β b := by
  rw [vecFourierCoeff, show coordRestrict f J b = fun x => f (Jᶜ.piecewise x b) from rfl,
    fourierCoeff_piecewise]
  have hγ_sub : vecSupport γ ⊆ Jᶜ := mem_coordSubspace_iff_vecSupport_subset.mp hγ
  refine Finset.sum_bij' (fun U _ => ofFinset (U \ Jᶜ))
    (fun β _ => symmDiff (vecSupport β) (vecSupport γ)) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter] at hU ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← mem_coordSubspace, mem_coordSubspace_iff_vecSupport_subset, vecSupport_ofFinset]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simpa using this
  · intro β hβ
    rw [Finset.mem_filter] at hβ ⊢
    have hβ_sub : vecSupport β ⊆ J := mem_coordSubspace_iff_vecSupport_subset.mp hβ.2
    refine ⟨Finset.mem_univ _, ?_⟩
    ext i
    simp only [Finset.mem_inter, mem_symmDiff]
    constructor
    · rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, h2⟩
      · exact absurd (hβ_sub h1) (Finset.mem_compl.mp h2)
      · exact h1
    · intro hi
      exact ⟨Or.inr ⟨hi, fun h => (Finset.mem_compl.mp (hγ_sub hi)) (hβ_sub h)⟩, hγ_sub hi⟩
  · intro U hU
    rw [Finset.mem_filter] at hU
    rw [vecSupport_ofFinset, ← hU.2]
    ext i
    simp only [mem_symmDiff, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hi : i ∈ Jᶜ <;> simp [hi]
  · intro β hβ
    rw [Finset.mem_filter] at hβ
    have hβ_sub : vecSupport β ⊆ J := mem_coordSubspace_iff_vecSupport_subset.mp hβ.2
    have hsdiff : symmDiff (vecSupport β) (vecSupport γ) \ Jᶜ = vecSupport β := by
      ext i
      simp only [Finset.mem_sdiff, mem_symmDiff]
      constructor
      · rintro ⟨⟨h1, _⟩ | ⟨h1, _⟩, h2⟩
        · exact h1
        · exact absurd (hγ_sub h1) h2
      · intro hi
        exact ⟨Or.inl ⟨hi, fun h => (Finset.mem_compl.mp (hγ_sub h)) (hβ_sub hi)⟩,
          Finset.mem_compl.not.mpr (not_not.mpr (hβ_sub hi))⟩
    rw [hsdiff, ofFinset_vecSupport]
  · intro U hU
    rw [Finset.mem_filter] at hU
    have hsum : vecSupport (ofFinset (U \ Jᶜ) + γ) = U := by
      rw [vecSupport_add, vecSupport_ofFinset, ← hU.2]
      ext i
      simp only [mem_symmDiff, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hi : i ∈ Jᶜ <;> simp [hi]
    rw [vecFourierCoeff, vecChi, hsum, vecSupport_ofFinset]

theorem vecFourierCoeff_coordRestrict_eq_zero (f : (ι → Bool) → ℝ) (J : Finset ι) (b : ι → Bool)
    {γ : ι → Bool} (hγ : γ ∉ coordSubspace Jᶜ) :
    vecFourierCoeff (coordRestrict f J b) γ = 0 := by
  rw [vecFourierCoeff, show coordRestrict f J b = fun x => f (Jᶜ.piecewise x b) from rfl,
    fourierCoeff_piecewise]
  refine Finset.sum_eq_zero fun U hU => ?_
  rw [Finset.mem_filter] at hU
  exfalso
  apply hγ
  rw [mem_coordSubspace_iff_vecSupport_subset, ← hU.2]
  exact Finset.inter_subset_right

end CoordRestrict

/-! ### Definition 21: Granularity -/

section Granularity

/-- **Definition 21**: `f` is `G`-granular if every value `f x` is an integer multiple of `G`. -/
@[expose] def IsGranular {α : Type*} (f : α → ℝ) (G : ℝ) : Prop :=
  ∀ x : α, ∃ z : ℤ, f x = z * G

theorem isGranular_smul {α : Type*} {f : α → ℝ} {G : ℝ} (hf : IsGranular f G) (c : ℤ) :
    IsGranular (fun x => c * f x) (c * G) := fun x => by
  obtain ⟨z, hz⟩ := hf x
  exact ⟨z, by dsimp only; rw [hz]; ring⟩

theorem isGranular_zero {α : Type*} (G : ℝ) : IsGranular (fun _ : α => (0 : ℝ)) G :=
  fun _ => ⟨0, by simp⟩

end Granularity

end Papers.lipics_icalp_2023_83
