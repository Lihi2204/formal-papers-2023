module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2309_11019.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.LinearEquiv
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Affine Disperser Lower Bounds for Polynomial NOBF Sources

This module formalizes Section 5.2 of arXiv:2309.11019 (`sections/impossibility.tex:77-132`):

## Main results

* `prop_polynomials_restricted_non_linear` (`prop:polynomials-restricted-non-linear`,
  `sections/impossibility.tex:96`), `prop_nobf_affine_lower_bound_general`
  (`prop:nobf-affine-lower-bound-general`, `sections/impossibility.tex:118`), and
  `thm_nobf_affine_lower_bound` (`thm:nobf-affine-lower-bound`, `sections/impossibility.tex:85`):
  degree-`d` polynomial NOBF sources with min-entropy `n - c₂ n / (log n)^{d-1}` avoiding all
  affine subspaces of dimension `c₁ log n`.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset Module
open scoped BigOperators ENNReal NNReal

/-! ### Section 5.2: Affine dispersers cannot disperse from polynomial NOBF sources -/

/-- A function `f : BitString k → ZMod 2` lies in `lowDegree (ZMod 2) (Fin k) 1` if and only if
`fun x ↦ bitEquiv (f x)` is affine over `𝔽₂`. -/
private theorem mem_lowDegree_one_iff_isAffine {k : ℕ} (f : BitString k → ZMod 2) :
    f ∈ lowDegree (ZMod 2) (Fin k) 1 ↔ IsAffine (fun x ↦ bitEquiv (f x)) := by
  classical
  constructor
  · intro hf x y z
    have hadd : f (x + y + z) = f x + f y + f z := by
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨S, hS, rfl⟩ := hg
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]
          simp only [monomial_empty, Pi.one_apply]
          decide
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          simp only [monomial_singleton, Pi.add_apply, ← bitEquiv_symm_apply, map_add]
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ => simp only [Pi.add_apply, ih₁, ih₂]; ring
      | smul c g _ ih => simp only [Pi.smul_apply, smul_eq_mul, ih]; ring
    simp only [← map_add, hadd]
  · intro haff
    let c₀ : ZMod 2 := f 0
    let c : Fin k → ZMod 2 := fun i ↦ f (Pi.single i true) + c₀
    have hlin : (fun x : BitString k ↦ c₀ + ∑ i : Fin k, c i * bitVal (ZMod 2) (x i)) = f := by
      let g₁ : BitString k → BitString 1 := fun x _ ↦
        bitEquiv (c₀ + ∑ i, c i * bitVal (ZMod 2) (x i))
      let g₂ : BitString k → BitString 1 := fun x _ ↦ bitEquiv (f x)
      have hg₁_aff : IsAffine g₁ := by
        intro x y z
        funext _
        simp only [g₁, Pi.add_apply, ← map_add]
        congr 1
        have hbit (i : Fin k) : bitVal (ZMod 2) (x i + y i + z i) =
            bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (y i) + bitVal (ZMod 2) (z i) := by
          simp only [← bitEquiv_symm_apply, map_add]
        simp_rw [hbit]
        have hmul (i : Fin k) : c i * (bitVal (ZMod 2) (x i) + bitVal (ZMod 2) (y i) +
            bitVal (ZMod 2) (z i)) =
            c i * bitVal (ZMod 2) (x i) + c i * bitVal (ZMod 2) (y i) +
              c i * bitVal (ZMod 2) (z i) := by ring
        simp_rw [hmul, Finset.sum_add_distrib]
        have hc0 : c₀ + c₀ + c₀ = c₀ := by
          have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
          rw [hchar, zero_add]
        calc c₀ + (∑ i, c i * bitVal (ZMod 2) (x i) + ∑ i, c i * bitVal (ZMod 2) (y i) +
              ∑ i, c i * bitVal (ZMod 2) (z i))
            = (c₀ + c₀ + c₀) + (∑ i, c i * bitVal (ZMod 2) (x i) +
              ∑ i, c i * bitVal (ZMod 2) (y i) + ∑ i, c i * bitVal (ZMod 2) (z i)) := by rw [hc0]
          _ = _ := by ring
      have hg₂_aff : IsAffine g₂ := fun x y z ↦ funext fun _ ↦ haff x y z
      have hg_eq : g₁ = g₂ := by
        refine hg₁_aff.ext_single hg₂_aff ?_ ?_
        · funext _
          simp only [g₁, g₂, Pi.zero_apply, Bool.zero_eq_false, bitVal_false, mul_zero,
            Finset.sum_const_zero, add_zero, c₀]
        · intro i
          funext _
          simp only [g₁, g₂]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp only [Pi.single_eq_same, ← bitEquiv_symm_apply, bitEquiv_symm_true, mul_one, c]
            have hchar : c₀ + c₀ = 0 := by
              have h2 : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
              exact h2 c₀
            calc c₀ + (f (Pi.single i true) + c₀) = (c₀ + c₀) + f (Pi.single i true) := by ring
              _ = f (Pi.single i true) := by rw [hchar, zero_add]
          · intro j _ hji
            simp [Pi.single_eq_of_ne hji, Bool.zero_eq_false]
          · intro h; exact absurd (Finset.mem_univ i) h
      funext x
      exact bitEquiv.injective (congrFun (congrFun hg_eq x) 0)
    rw [← hlin]
    refine Submodule.add_mem _ (const_mem_lowDegree 1 c₀) ?_
    have hsum_fun : (fun x : BitString k ↦ ∑ i : Fin k, c i * bitVal (ZMod 2) (x i)) =
        ∑ i : Fin k, c i • (fun x ↦ bitVal (ZMod 2) (x i)) := by
      funext x; rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul]
    rw [hsum_fun]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bitVal_mem_lowDegree i)

/-- Precomposing with an affine map `g : BitString k → BitString n` preserves `lowDegree d`. -/
theorem comp_affine_mem_lowDegree {k n d : ℕ} {g : BitString k → BitString n} (hg : IsAffine g)
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) d) :
    (fun x : BitString k ↦ f (g x)) ∈ lowDegree (ZMod 2) (Fin k) d := by
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨S, hS, rfl⟩ := hp
    have hfun : (fun x : BitString k ↦ monomial (ZMod 2) S (g x)) =
        ∏ i ∈ S, (fun x : BitString k ↦ bitVal (ZMod 2) (g x i)) := by
      funext x; simp [monomial, Finset.prod_apply]
    rw [hfun]
    have hcoord (i : Fin n) : (fun x : BitString k ↦ bitVal (ZMod 2) (g x i)) ∈
        lowDegree (ZMod 2) (Fin k) 1 := by
      rw [mem_lowDegree_one_iff_isAffine]
      intro x y z
      have h1 : ∀ u : BitString k, bitEquiv (bitVal (ZMod 2) (g u i)) = g u i := fun u ↦ by
        rw [← bitEquiv_symm_apply, bitEquiv.apply_symm_apply]
      simp only [h1]
      exact congrFun (hg x y z) i
    have hprod := prod_mem_lowDegree S (a := 1) fun i _ ↦ hcoord i
    rw [mul_one] at hprod
    exact lowDegree_mono hS hprod
  | zero => exact Submodule.zero_mem _
  | add p₁ p₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c p _ ih => exact Submodule.smul_mem _ c ih

/-- Parameterizing a nonempty `k`-dimensional affine subspace `U ⊆ BitString n` by an injective
affine map `φ : BitString k → BitString n` with an affine left inverse
`ψ : BitString n → BitString k`. -/
private theorem exists_affine_param_retract {n k : ℕ}
    (U : AffineSubspace Bool (BitString n)) (hU : (U : Set (BitString n)).Nonempty)
    (hk : finrank Bool U.direction = k) :
    ∃ (φ : BitString k → BitString n) (ψ : BitString n → BitString k),
      IsAffine φ ∧ IsAffine ψ ∧ (∀ x, ψ (φ x) = x) ∧ Set.range φ = (U : Set (BitString n)) := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  let W : Submodule Bool (BitString n) := U.direction
  have hW_dim : finrank Bool W = k := hk
  let eW : BitString k ≃ₗ[Bool] W := linearEquivSubmoduleBool W hW_dim
  obtain ⟨r, hr⟩ := exists_isCompl_bool W
  let projW : BitString n →ₗ[Bool] W := Submodule.projectionOnto W r hr
  let φ : BitString k → BitString n := fun x ↦ u₀ + (eW x).1
  let ψ : BitString n → BitString k := fun y ↦ eW.symm (projW (y + u₀))
  have hφ_aff : IsAffine φ := by
    intro x y z
    dsimp only [φ]
    have hadd : (eW (x + y + z)).1 = (eW x).1 + (eW y).1 + (eW z).1 := by simp [map_add]
    rw [hadd]
    calc u₀ + ((eW x).1 + (eW y).1 + (eW z).1)
        = (u₀ + u₀) + u₀ + (eW x).1 + (eW y).1 + (eW z).1 := by
            rw [BitString.add_self, zero_add]; abel
      _ = (u₀ + (eW x).1) + (u₀ + (eW y).1) + (u₀ + (eW z).1) := by abel
  have hψ_aff : IsAffine ψ := by
    intro x y z
    dsimp only [ψ]
    have h3 : x + y + z + u₀ = (x + u₀) + (y + u₀) + (z + u₀) := by
      calc x + y + z + u₀ = x + y + z + (u₀ + u₀) + u₀ := by
              rw [BitString.add_self, add_zero]
        _ = (x + u₀) + (y + u₀) + (z + u₀) := by abel
    rw [h3, map_add, map_add, map_add, map_add]
  have hretract : ∀ x : BitString k, ψ (φ x) = x := by
    intro x
    dsimp only [φ, ψ, projW]
    have hcancel : u₀ + (eW x).1 + u₀ = (eW x).1 := by
      calc u₀ + (eW x).1 + u₀ = (u₀ + u₀) + (eW x).1 := by abel
        _ = (eW x).1 := by rw [BitString.add_self, zero_add]
    rw [hcancel, Submodule.projectionOnto_apply_left hr (eW x), LinearEquiv.symm_apply_apply]
  have hrange : Set.range φ = (U : Set (BitString n)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      dsimp only [φ]
      have hmem : (eW x).1 ∈ U.direction := (eW x).2
      have hv := AffineSubspace.vadd_mem_of_mem_direction hmem hu₀
      exact SetLike.mem_coe.mpr (by simpa only [vadd_eq_add, add_comm] using hv)
    · intro hy
      have hdiff : y + u₀ ∈ W := by
        have hv : y -ᵥ u₀ ∈ U.direction := AffineSubspace.vsub_mem_direction hy hu₀
        have hneg : -u₀ = u₀ := funext fun j ↦ by simp only [Pi.neg_apply]; cases u₀ j <;> rfl
        have hv' : y + u₀ ∈ U.direction := by
          simpa only [vsub_eq_sub, sub_eq_add_neg, hneg] using hv
        exact hv'
      refine ⟨eW.symm ⟨y + u₀, hdiff⟩, ?_⟩
      dsimp only [φ]
      rw [LinearEquiv.apply_symm_apply]
      calc u₀ + (y + u₀) = (u₀ + u₀) + y := by abel
        _ = y := by rw [BitString.add_self, zero_add]
  exact ⟨φ, ψ, hφ_aff, hψ_aff, hretract, hrange⟩

/-- For any nonempty `k`-dimensional affine subspace `U ⊆ BitString n`, the fraction of polynomials
`p ∈ lowDegree (ZMod 2) (Fin n) d` (`d ≥ 1`) whose restriction to `U` is affine is
`2 ^ (k + 1) / 2 ^ #{S : Finset (Fin k) | #S ≤ d}` (exact cardinality formula). -/
private theorem card_lowDegree_affine_on_subspace {n k d : ℕ} (hd : 1 ≤ d)
    (U : AffineSubspace Bool (BitString n)) (hU : (U : Set (BitString n)).Nonempty)
    (hk : finrank Bool U.direction = k) :
    Nat.card {p : lowDegree (ZMod 2) (Fin n) d //
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, p.1 (x + y + z) = p.1 x + p.1 y + p.1 z} *
      2 ^ #{S : Finset (Fin k) | #S ≤ d} =
    Nat.card (lowDegree (ZMod 2) (Fin n) d) * 2 ^ (k + 1) := by
  classical
  obtain ⟨φ, ψ, hφ, hψ, hret, hrange⟩ := exists_affine_param_retract U hU hk
  let R : lowDegree (ZMod 2) (Fin n) d →ₗ[ZMod 2] lowDegree (ZMod 2) (Fin k) d :=
    { toFun := fun p ↦ ⟨fun x ↦ p.1 (φ x), comp_affine_mem_lowDegree hφ p.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hR_surj : Function.Surjective R := by
    intro q
    refine ⟨⟨fun y ↦ q.1 (ψ y), comp_affine_mem_lowDegree hψ q.2⟩, ?_⟩
    apply Subtype.ext
    funext x
    simp [R, hret x]
  let A₁ : Submodule (ZMod 2) (lowDegree (ZMod 2) (Fin k) d) :=
    (lowDegree (ZMod 2) (Fin k) 1).comap (lowDegree (ZMod 2) (Fin k) d).subtype
  let Pre : Submodule (ZMod 2) (lowDegree (ZMod 2) (Fin n) d) := A₁.comap R
  have hmem_Pre (p : lowDegree (ZMod 2) (Fin n) d) :
      p ∈ Pre ↔ ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, p.1 (x + y + z) = p.1 x + p.1 y + p.1 z := by
    change (fun x ↦ p.1 (φ x)) ∈ lowDegree (ZMod 2) (Fin k) 1 ↔ _
    rw [mem_lowDegree_one_iff_isAffine]
    constructor
    · intro h x hx y hy z hz
      have hx' : x ∈ Set.range φ := hrange.symm ▸ SetLike.mem_coe.mpr hx
      have hy' : y ∈ Set.range φ := hrange.symm ▸ SetLike.mem_coe.mpr hy
      have hz' : z ∈ Set.range φ := hrange.symm ▸ SetLike.mem_coe.mpr hz
      obtain ⟨a, rfl⟩ := hx'
      obtain ⟨b, rfl⟩ := hy'
      obtain ⟨c, rfl⟩ := hz'
      have h1 := h a b c
      rw [← hφ a b c]
      apply bitEquiv.injective
      simpa only [map_add] using h1
    · intro h a b c
      have ha : φ a ∈ U := SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self a)
      have hb : φ b ∈ U := SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self b)
      have hc : φ c ∈ U := SetLike.mem_coe.mp (hrange ▸ Set.mem_range_self c)
      have h1 := h (φ a) ha (φ b) hb (φ c) hc
      rw [← hφ a b c] at h1
      simp only [h1, map_add]
  have hcard_Pre_eq :
      Nat.card {p : lowDegree (ZMod 2) (Fin n) d //
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, p.1 (x + y + z) = p.1 x + p.1 y + p.1 z} =
        Fintype.card Pre := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun p _ ↦ (hmem_Pre p).symm)
  rw [hcard_Pre_eq, Nat.card_eq_fintype_card]
  -- Rank-nullity on `R` and `R.restrict Pre → A₁`.
  have hcard_cod : Fintype.card (lowDegree (ZMod 2) (Fin k) d) =
      2 ^ #{S : Finset (Fin k) | #S ≤ d} := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, finrank_lowDegree]
  have hcard_A1 : Fintype.card A₁ = 2 ^ (k + 1) := by
    have heq : Fintype.card A₁ = Fintype.card (lowDegree (ZMod 2) (Fin k) 1) := by
      let e : A₁ ≃ lowDegree (ZMod 2) (Fin k) 1 :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, lowDegree_mono hd y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Fintype.card_congr e
    rw [heq, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, finrank_lowDegree]
    have hcard_le1 : #{S : Finset (Fin k) | #S ≤ 1} = k + 1 := by
      have hunion' : Finset.univ.filter (fun S : Finset (Fin k) ↦ #S ≤ 1) =
          insert (∅ : Finset (Fin k))
            (Finset.univ.image fun i : Fin k ↦ ({i} : Finset (Fin k))) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro h
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩) <;> simp
      rw [hunion', Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_fin, add_comm]
      simp
    rw [hcard_le1]
  -- `finrank Pre = finrank (ker R) + finrank A₁` and `finrank Dom = finrank (ker R) + finrank Cod`.
  have hrn_full := LinearMap.finrank_range_add_finrank_ker R
  rw [LinearMap.range_eq_top.mpr hR_surj, finrank_top] at hrn_full
  let Rpre : Pre →ₗ[ZMod 2] A₁ :=
    { toFun := fun x ↦ ⟨R x.1, x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add R _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul R _ _) }
  have hRpre_surj : Function.Surjective Rpre := by
    intro y
    obtain ⟨x, hx⟩ := hR_surj y.1
    exact ⟨⟨x, show R x ∈ A₁ from hx.symm ▸ y.2⟩, Subtype.ext hx⟩
  have hker_eq : finrank (ZMod 2) (LinearMap.ker Rpre) = finrank (ZMod 2) (LinearMap.ker R) := by
    let e : LinearMap.ker Rpre ≃ₗ[ZMod 2] LinearMap.ker R :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have := x.2
          rw [LinearMap.mem_ker] at this ⊢
          exact congrArg Subtype.val this⟩
        invFun := fun x ↦ ⟨⟨x.1, by
          change R x.1 ∈ A₁
          rw [LinearMap.mem_ker.mp x.2]
          exact Submodule.zero_mem A₁⟩, Subtype.ext (LinearMap.mem_ker.mp x.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  have hrn_pre := LinearMap.finrank_range_add_finrank_ker Rpre
  rw [LinearMap.range_eq_top.mpr hRpre_surj, finrank_top, hker_eq] at hrn_pre
  have hc1 : Fintype.card Pre = 2 ^ finrank (ZMod 2) Pre := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  have hc2 : Fintype.card (lowDegree (ZMod 2) (Fin k) d) =
      2 ^ finrank (ZMod 2) (lowDegree (ZMod 2) (Fin k) d) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  have hc3 : Fintype.card (lowDegree (ZMod 2) (Fin n) d) =
      2 ^ finrank (ZMod 2) (lowDegree (ZMod 2) (Fin n) d) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  have hc4 : Fintype.card A₁ = 2 ^ finrank (ZMod 2) A₁ := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  rw [← hcard_cod, ← hcard_A1, hc1, hc2, hc3, hc4, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Elementary lower bound `(k / d) ^ d ≤ k.choose d` in cleared-denominator form:
`k ^ d ≤ d ^ d * k.choose d` for `1 ≤ d ≤ k`. -/
private theorem pow_le_pow_mul_choose {k d : ℕ} (hdk : d ≤ k) :
    k ^ d ≤ d ^ d * k.choose d := by
  have hmul : d.factorial * k ^ d ≤ d ^ d * (d.factorial * k.choose d) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
      Nat.factorial_eq_prod_range_add_one]
    have hfac_rev : ∏ i ∈ Finset.range d, (i + 1) = ∏ i ∈ Finset.range d, (d - i) := by
      refine Finset.prod_nbij' (fun i ↦ d - 1 - i) (fun i ↦ d - 1 - i) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_range] at hi; omega
      · intro i hi; simp only [Finset.mem_range] at hi; omega
      · intro i hi; simp only [Finset.mem_range] at hi; omega
    rw [hfac_rev, show k ^ d = ∏ _i ∈ Finset.range d, k by simp,
      show d ^ d = ∏ _i ∈ Finset.range d, d by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hi' : i < d := Finset.mem_range.mp hi
    have hle : i * d ≤ i * k := Nat.mul_le_mul_left i hdk
    have hk_ge : i ≤ k := hi'.le.trans hdk
    zify [hi'.le, hk_ge]
    nlinarith
  have hfac_pos : 0 < d.factorial := Nat.factorial_pos d
  rw [mul_left_comm] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hfac_pos

/-- Number of nonempty `k`-dimensional affine subspaces of `BitString n` is at most
`2 ^ (n * (k + 1))`. -/
theorem card_affineSubspaces_dim_le (n k : ℕ) :
    Nat.card {U : AffineSubspace Bool (BitString n) //
        (U : Set (BitString n)).Nonempty ∧ finrank Bool U.direction = k} ≤
      2 ^ (n * (k + 1)) := by
  classical
  let Good := Finset.univ.filter fun U : AffineSubspace Bool (BitString n) ↦
    (U : Set (BitString n)).Nonempty ∧ finrank Bool U.direction = k
  -- Each `U ∈ Good` is the image of `(u₀, v₁, ..., v_k) ↦ u₀ + span {v₁, ..., v_k}`.
  let mkAff : BitString n × (Fin k → BitString n) → AffineSubspace Bool (BitString n) :=
    fun p ↦ AffineSubspace.mk' p.1 (Submodule.span Bool (Set.range p.2))
  have hsub : Good ⊆ Finset.univ.image mkAff := by
    intro U hU
    obtain ⟨⟨u₀, hu₀⟩, hdim⟩ := (Finset.mem_filter.mp hU).2
    let eW : BitString k ≃ₗ[Bool] U.direction := linearEquivSubmoduleBool U.direction hdim
    let v : Fin k → BitString n := fun i ↦ (eW (Pi.single i true)).1
    refine Finset.mem_image.mpr ⟨(u₀, v), Finset.mem_univ _, ?_⟩
    have hspan : Submodule.span Bool (Set.range v) = U.direction := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (eW (Pi.single i true)).2
      · intro w hw
        let x : BitString k := eW.symm ⟨w, hw⟩
        have hx : x = ∑ i : Fin k, x i • (Pi.single i true : BitString k) := by
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [Pi.smul_apply, smul_eq_mul, Bool.mul_eq_and]
          · intro i _ hij; simp [Pi.smul_apply, Pi.single_eq_of_ne hij.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hw_eq : w = ∑ i : Fin k, x i • v i := by
          have h1 := congrArg (fun u : BitString k ↦ (eW u).1) hx
          simpa only [x, LinearEquiv.apply_symm_apply, map_sum, map_smul,
            Submodule.coe_sum, SetLike.val_smul, v] using h1
        rw [hw_eq]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    dsimp only [mkAff]
    rw [hspan, AffineSubspace.mk'_eq hu₀]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #Good ≤ #(Finset.univ.image mkAff) := Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (BitString n × (Fin k → BitString n))) := Finset.card_image_le
    _ = 2 ^ (n * (k + 1)) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, ← pow_mul, ← pow_add]
        congr 1
        ring

/-- **Claim 5.9** (`prop:polynomials-restricted-non-linear`, `sections/impossibility.tex:96-113`):
with universal constant `c = 5`, for all `2 ≤ d` and `0 < t < n`, there exist `t` degree-`≤ d`
polynomials `p₁, ..., p_t : 𝔽₂ⁿ → 𝔽₂` such that on every nonempty affine subspace `U ⊆ 𝔽₂ⁿ` of
dimension `k ≥ 5 * d * (n / t) ^ (1 / (d - 1))`, at least one `p_i` is not affine on `U`. -/
theorem prop_polynomials_restricted_non_linear {d n t : ℕ}
    (hd : 2 ≤ d) (ht0 : 0 < t) (htn : t < n) :
    ∃ p : Fin t → lowDegree (ZMod 2) (Fin n) d,
      ∀ (U : AffineSubspace Bool (BitString n)),
        (U : Set (BitString n)).Nonempty →
        (5 : ℝ) * (d : ℝ) * ((n : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          (finrank Bool U.direction : ℝ) →
        ∃ i : Fin t, ¬ (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
          (p i).1 (x + y + z) = (p i).1 x + (p i).1 y + (p i).1 z) := by
  classical
  -- It suffices to forbid all affine subspaces of minimal dimension `k₀ = ⌈5 d (n/t)^{1/(d-1)}⌉`.
  set thresh : ℝ := (5 : ℝ) * (d : ℝ) * ((n : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  set k₀ : ℕ := Nat.ceil thresh
  have hk₀_ge : thresh ≤ (k₀ : ℝ) := Nat.le_ceil thresh
  -- If `n < k₀`, no affine subspace of `BitString n` can have dimension `≥ k₀`.
  by_cases hnk : n < k₀
  · refine ⟨fun _ ↦ 0, fun U _ hdim ↦ ?_⟩
    exfalso
    have hle : finrank Bool U.direction ≤ n := by
      have := Submodule.finrank_le U.direction
      rwa [Module.finrank_fin_fun] at this
    have hk₀_le : k₀ ≤ finrank Bool U.direction := Nat.ceil_le.mpr hdim
    omega
  push Not at hnk
  -- Prove the counting inequality: `2 ^ (n * (k₀ + 1)) * 2 ^ ((k₀ + 1) * t) < 2 ^ (#{S ≤ d} * t)`.
  have hgt_one : (1 : ℝ) < (n : ℝ) / (t : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < t)]
    exact_mod_cast htn
  have hrpow_gt1 : (1 : ℝ) < ((n : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_lt_rpow hgt_one (by
      have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      positivity)
  have hk₀_ge_5d : (5 * d : ℕ) ≤ k₀ := by
    have : (5 : ℝ) * (d : ℝ) < thresh := by
      dsimp only [thresh]
      have hd_pos : (0 : ℝ) < 5 * (d : ℝ) := by positivity
      nlinarith
    have : ((5 * d : ℕ) : ℝ) ≤ (k₀ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hdk₀ : d ≤ k₀ := by omega
  have hchoose_le_sub : k₀.choose d ≤ #{S : Finset (Fin k₀) | #S ≤ d} - (k₀ + 1) := by
    have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin k₀) ↦ #S ≤ 1)
        (Finset.powersetCard d (Finset.univ : Finset (Fin k₀))) := by
      rw [Finset.disjoint_left]
      intro S hS1 hSd
      have h1 := (Finset.mem_filter.mp hS1).2
      have h2 := (Finset.mem_powersetCard.mp hSd).2
      omega
    have hsub : (Finset.univ.filter fun S : Finset (Fin k₀) ↦ #S ≤ 1) ∪
        Finset.powersetCard d (Finset.univ : Finset (Fin k₀)) ⊆
        Finset.univ.filter fun S : Finset (Fin k₀) ↦ #S ≤ d := by
      intro S hS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hS with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.trans (by omega)
      · exact (Finset.mem_powersetCard.mp h2).2.le
    have hcard_le1 : #(Finset.univ.filter fun S : Finset (Fin k₀) ↦ #S ≤ 1) = k₀ + 1 := by
      have hunion' : Finset.univ.filter (fun S : Finset (Fin k₀) ↦ #S ≤ 1) =
          insert (∅ : Finset (Fin k₀))
            (Finset.univ.image fun i : Fin k₀ ↦ ({i} : Finset (Fin k₀))) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro h
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨i, rfl⟩
        · rintro (rfl | ⟨i, rfl⟩) <;> simp
      rw [hunion', Finset.card_insert_of_notMem,
        Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_fin, add_comm]
      simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_le1, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hexp_lt : n * (k₀ + 1) < (#{S : Finset (Fin k₀) | #S ≤ d} - (k₀ + 1)) * t := by
    have hpow_5_aux : ∀ m : ℕ, 2 ≤ m → 2 * m < 5 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [h1, pow_succ]
        nlinarith
    have hpow_5 : 2 * d < 5 ^ (d - 1) := hpow_5_aux d hd
    have hpow_d : ((n : ℝ) / (t : ℝ)) * (5 : ℝ) ^ (d - 1) ≤ ((k₀ : ℝ) / (d : ℝ)) ^ (d - 1) := by
      have hdiv : (5 : ℝ) * ((n : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          (k₀ : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
        linarith
      have h1 := pow_le_pow_left₀ (by positivity) hdiv (d - 1)
      rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / (t : ℝ)) ^ _) (d - 1),
        ← Real.rpow_mul (by positivity)] at h1
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
      rw [hcast, one_div, inv_mul_cancel₀ hd1_ne, Real.rpow_one, mul_comm] at h1
      exact h1
    have hreal_lt : ((n * (k₀ + 1) : ℕ) : ℝ) < ((k₀.choose d * t : ℕ) : ℝ) := by
      have hch : ((k₀ : ℝ) / (d : ℝ)) ^ d ≤ (k₀.choose d : ℝ) := by
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ d), mul_comm]
        exact_mod_cast pow_le_pow_mul_choose hdk₀
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (by omega : 0 < k₀)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hk1_le : (k₀ : ℝ) + 1 ≤ 2 * (k₀ : ℝ) := by
        have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₀)
        linarith
      have h5d_gt : 2 * (d : ℝ) < (5 : ℝ) ^ (d - 1) := by exact_mod_cast hpow_5
      have hsplit : ((k₀ : ℝ) / (d : ℝ)) ^ d =
          ((k₀ : ℝ) / (d : ℝ)) * ((k₀ : ℝ) / (d : ℝ)) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      push_cast
      calc (n : ℝ) * ((k₀ : ℝ) + 1)
          ≤ (n : ℝ) * (2 * (k₀ : ℝ)) := by gcongr
        _ < (n : ℝ) * (((5 : ℝ) ^ (d - 1) / (d : ℝ)) * (k₀ : ℝ)) := by
            have hlt : 2 < (5 : ℝ) ^ (d - 1) / (d : ℝ) := by
              rw [lt_div_iff₀ hd_pos]; linarith
            nlinarith [mul_pos hn_pos hk₀_pos]
        _ = ((k₀ : ℝ) / (d : ℝ)) * (((n : ℝ) / (t : ℝ)) * (5 : ℝ) ^ (d - 1)) * (t : ℝ) := by
            field_simp [ht_pos.ne', hd_pos.ne']
        _ ≤ ((k₀ : ℝ) / (d : ℝ)) * ((k₀ : ℝ) / (d : ℝ)) ^ (d - 1) * (t : ℝ) := by gcongr
        _ = ((k₀ : ℝ) / (d : ℝ)) ^ d * (t : ℝ) := by rw [← hsplit]
        _ ≤ (k₀.choose d : ℝ) * (t : ℝ) := by gcongr
    have hnat_lt : n * (k₀ + 1) < k₀.choose d * t := by exact_mod_cast hreal_lt
    exact hnat_lt.trans_le (Nat.mul_le_mul_right t hchoose_le_sub)
  -- Union bound over all nonempty `k₀`-dimensional affine subspaces `U`.
  let Poly := Fin t → lowDegree (ZMod 2) (Fin n) d
  let GoodU := Finset.univ.filter fun U : AffineSubspace Bool (BitString n) ↦
    (U : Set (BitString n)).Nonempty ∧ finrank Bool U.direction = k₀
  let BadOf (U : AffineSubspace Bool (BitString n)) : Finset Poly :=
    Finset.univ.filter fun p : Poly ↦
      ∀ i : Fin t, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
        (p i).1 (x + y + z) = (p i).1 x + (p i).1 y + (p i).1 z
  have hBadOf_card (U : AffineSubspace Bool (BitString n)) (hU : U ∈ GoodU) :
      #(BadOf U) * (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t =
        Fintype.card Poly * (2 ^ (k₀ + 1)) ^ t := by
    obtain ⟨hUne, hUdim⟩ := (Finset.mem_filter.mp hU).2
    let SingleU : Finset (lowDegree (ZMod 2) (Fin n) d) :=
      Finset.univ.filter fun q ↦
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, q.1 (x + y + z) = q.1 x + q.1 y + q.1 z
    have hBad_eq : BadOf U = Fintype.piFinset (fun _ : Fin t ↦ SingleU) := by
      ext p
      rw [Fintype.mem_piFinset]
      simp [BadOf, SingleU]
    have hcard_single : #SingleU * 2 ^ #{S : Finset (Fin k₀) | #S ≤ d} =
        Fintype.card (lowDegree (ZMod 2) (Fin n) d) * 2 ^ (k₀ + 1) := by
      have h1 := card_lowDegree_affine_on_subspace (by omega : 1 ≤ d) U hUne hUdim
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h1
    rw [hBad_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow, hcard_single, mul_pow, Fintype.card_fun, Fintype.card_fin]
  have hBadAll_lt : #(GoodU.biUnion BadOf) < Fintype.card Poly := by
    have hpow_pos : 0 < (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t := by positivity
    refine Nat.lt_of_mul_lt_mul_right (a := (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t) ?_
    calc #(GoodU.biUnion BadOf) * (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t
        ≤ (∑ U ∈ GoodU, #(BadOf U)) * (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ U ∈ GoodU, #(BadOf U) * (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t :=
          Finset.sum_mul _ _ _
      _ = ∑ _U ∈ GoodU, Fintype.card Poly * (2 ^ (k₀ + 1)) ^ t :=
          Finset.sum_congr rfl fun U hU ↦ hBadOf_card U hU
      _ = #GoodU * (Fintype.card Poly * (2 ^ (k₀ + 1)) ^ t) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (n * (k₀ + 1)) * (Fintype.card Poly * (2 ^ (k₀ + 1)) ^ t) :=
          Nat.mul_le_mul_right _
            (by simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
              card_affineSubspaces_dim_le n k₀)
      _ = Fintype.card Poly * 2 ^ (n * (k₀ + 1) + (k₀ + 1) * t) := by
          rw [← pow_mul, mul_left_comm, ← pow_add]
      _ < Fintype.card Poly * 2 ^ (#{S : Finset (Fin k₀) | #S ≤ d} * t) := by
          have hPoly_pos : 0 < Fintype.card Poly := Fintype.card_pos
          refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) ?_) hPoly_pos
          have hle1 : k₀ + 1 ≤ #{S : Finset (Fin k₀) | #S ≤ d} := by
            have := Nat.choose_pos hdk₀
            omega
          rw [Nat.sub_mul] at hexp_lt
          omega
      _ = Fintype.card Poly * (2 ^ #{S : Finset (Fin k₀) | #S ≤ d}) ^ t := by rw [pow_mul]
  have hex : ∃ p : Poly, p ∉ GoodU.biUnion BadOf := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset Poly) ⊆ GoodU.biUnion BadOf := fun p _ ↦ hno p
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, fun U hU hdim ↦ ?_⟩
  have hk₀_le_dim : k₀ ≤ finrank Bool U.direction := Nat.ceil_le.mpr hdim
  -- Pass to a `k₀`-dimensional affine subspace `U' ⊆ U`.
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨W', hW'_le, hW'_dim⟩ := exists_submodule_finrank_eq_bool U.direction k₀ hk₀_le_dim
  let U' : AffineSubspace Bool (BitString n) := AffineSubspace.mk' u₀ W'
  have hU'_le : U' ≤ U := by
    rw [← AffineSubspace.mk'_eq hu₀]
    intro x hx
    rw [AffineSubspace.mem_mk'] at hx ⊢
    exact hW'_le hx
  have hU'_ne : (U' : Set (BitString n)).Nonempty := ⟨u₀, AffineSubspace.self_mem_mk' u₀ W'⟩
  have hU'_dim : finrank Bool U'.direction = k₀ := by
    rw [AffineSubspace.direction_mk']
    exact hW'_dim
  have hU'_mem : U' ∈ GoodU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_ne, hU'_dim⟩
  have hp_not : p ∉ BadOf U' := fun hbad ↦ hp (Finset.mem_biUnion.mpr ⟨U', hU'_mem, hbad⟩)
  simp only [BadOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hp_not
  obtain ⟨i, x, hx, y, hy, z, hz, hne⟩ := hp_not
  exact ⟨i, fun hall ↦ hne (hall x (hU'_le hx) y (hU'_le hy) z (hU'_le hz))⟩

/-- **Claim 5.10** (`prop:nobf-affine-lower-bound-general`, `sections/impossibility.tex:118-128`):
with universal constant `c = 5`, for all `2 ≤ d` and `0 < t < k`, there exists a degree-`d` binary
polynomial NOBF source `X` over `k + t` bits with `minEntropy X = k` whose support contains no
affine subspace of dimension `≥ 5 * d * (k / t) ^ (1 / (d - 1))`. -/
theorem prop_nobf_affine_lower_bound_general {d k t : ℕ} (hd : 2 ≤ d) (ht0 : 0 < t) (htk : t < k) :
    ∃ X : PMF (BitString (k + t)),
      IsBinaryPolyNOBFSource d k X ∧
      minEntropy X = (k : ℝ) ∧
      ∀ U : AffineSubspace Bool (BitString (k + t)),
        (U : Set (BitString (k + t))).Nonempty →
        (U : Set (BitString (k + t))) ⊆ X.support →
        (finrank Bool U.direction : ℝ) <
          (5 : ℝ) * (d : ℝ) * ((k : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  classical
  obtain ⟨p, hp⟩ := prop_polynomials_restricted_non_linear hd ht0 htk
  -- Lift each `p j ∈ lowDegree (ZMod 2) (Fin k) d` to an `MvPolynomial`.
  have hP_ex : ∀ j : Fin t, ∃ Q : MvPolynomial (Fin k) (ZMod 2),
      Q.totalDegree ≤ d ∧
      ∀ y : BitString k, MvPolynomial.eval ((zmod2EquivBitString k).symm y) Q = (p j).1 y := by
    intro j
    let fj : BitString k → ZMod 2 := (p j).1
    have hj : fj ∈ lowDegree (ZMod 2) (Fin k) d := (p j).2
    rw [lowDegree_eq_map_restrictTotalDegree] at hj
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := hj
    refine ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hQ_mem, fun y ↦ ?_⟩
    have h1 := congrFun hQ_eq y
    simp only [AlgHom.toLinearMap_apply] at h1
    change MvPolynomial.eval ((zmod2EquivBitString k).symm y) Q = fj y
    rw [← h1]
    exact (aeval_bitVal_eq_eval Q y).symm
  choose Q hQ_deg hQ_eval using hP_ex
  let f : BitString k → BitString (k + t) := fun y ↦
    Fin.append y (fun j ↦ bitEquiv ((p j).1 y))
  let X : PMF (BitString (k + t)) := (PMF.uniformOfFintype (BitString k)).map f
  have hX_nobf : IsBinaryPolyNOBFSource d k X := by
    let G : Finset (Fin (k + t)) := Finset.univ.image (Fin.castAdd t)
    have hG_card : G.card = k := by
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k t),
        Finset.card_univ, Fintype.card_fin]
    let eG : Fin k ≃ G :=
      { toFun := fun i ↦ ⟨Fin.castAdd t i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun g ↦ ⟨g.1.1, by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp g.2
          have : g.1.1 = i.1 := by have := congrArg Fin.val hi; exact this.symm
          omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun g ↦ Subtype.ext (Fin.ext rfl) }
    let P : Fin (k + t) → MvPolynomial G (ZMod 2) := fun idx ↦
      if h : idx ∈ G then MvPolynomial.X ⟨idx, h⟩
      else MvPolynomial.rename eG (Q ⟨idx.1 - k, by
        have hge : k ≤ idx.1 := by
          by_contra hlt; push Not at hlt
          exact h (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        omega⟩)
    refine ⟨G, hG_card, P, fun idx hidx ↦ dite_eq_left hidx, fun idx hidx ↦ ?_, ?_⟩
    · simp only [P, hidx, ↓reduceDIte]
      exact (MvPolynomial.totalDegree_rename_le eG _).trans (hQ_deg _)
    · let eDom : BitString k ≃ (G → ZMod 2) :=
        (zmod2EquivBitString k).symm.toEquiv.trans (Equiv.arrowCongr eG (Equiv.refl (ZMod 2)))
      have hunif : PMF.uniformOfFintype (G → ZMod 2) =
          (PMF.uniformOfFintype (BitString k)).map eDom := by
        rw [PMF.uniformOfFintype_map_equiv]
      rw [hunif, PMF.map_comp, PMF.map_comp]
      congr 1
      funext y idx
      simp only [Function.comp_apply, zmod2EquivBitString_symm_apply, eDom, Equiv.trans_apply]
      by_cases hidx : idx ∈ G
      · simp only [P, hidx, ↓reduceDIte, MvPolynomial.eval_X]
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hidx
        simp [f, Fin.append_left, eG]
      · simp only [P, hidx, ↓reduceDIte, MvPolynomial.eval_rename]
        have hge : k ≤ idx.1 := by
          by_contra hlt; push Not at hlt
          exact hidx (Finset.mem_image.mpr ⟨⟨idx.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hidx_eq : idx = Fin.natAdd k ⟨idx.1 - k, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hidx_eq]
        simp only [f, Fin.append_right, bitEquiv.symm_apply_apply, ← hQ_eval]
        congr 1
  refine ⟨X, hX_nobf, minEntropy_of_isBinaryPolyNOBFSource hX_nobf, fun U hUne hUsub ↦ ?_⟩
  by_contra hge
  push Not at hge
  -- Project `U` onto the first `k` coordinates via `fstBits`.
  let projL : BitString (k + t) →ₗ[Bool] BitString k :=
    { toFun := fstBits
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c _ ↦ by cases c <;> rfl }
  let projA : BitString (k + t) →ᵃ[Bool] BitString k := projL.toAffineMap
  let U₀ : AffineSubspace Bool (BitString k) := U.map projA
  have hU₀_ne : (U₀ : Set (BitString k)).Nonempty := by
    obtain ⟨u, hu⟩ := hUne
    exact ⟨projA u, AffineSubspace.mem_map_of_mem projA hu⟩
  -- Every `u ∈ U ⊆ supp(X)` satisfies `u = f (fstBits u)`, so `projL` is injective on
  -- `U.direction`.
  have hU_graph (u : BitString (k + t)) (hu : u ∈ U) : u = f (fstBits u) := by
    have hmem : u ∈ X.support := hUsub hu
    rw [PMF.support_map] at hmem
    obtain ⟨y, -, rfl⟩ := hmem
    simp [f, fstBits_append]
  have hU₀_dim : finrank Bool U₀.direction = finrank Bool U.direction := by
    rw [AffineSubspace.map_direction]
    have hinj : Set.InjOn projL (U.direction : Set (BitString (k + t))) := by
      obtain ⟨u₀, hu₀⟩ := hUne
      intro v₁ hv₁ v₂ hv₂ hEq
      have hm1 : u₀ + v₁ ∈ U := by
        simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv₁ hu₀
      have hm2 : u₀ + v₂ ∈ U := by
        simpa only [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv₂ hu₀
      have hfst : fstBits (u₀ + v₁) = fstBits (u₀ + v₂) := by
        change projL (u₀ + v₁) = projL (u₀ + v₂)
        rw [map_add, map_add, hEq]
      have hu_eq : u₀ + v₁ = u₀ + v₂ := by
        rw [hU_graph _ hm1, hU_graph _ hm2, hfst]
      exact add_left_cancel hu_eq
    have hker : LinearMap.ker (projL.domRestrict U.direction) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro ⟨v, hv⟩ h0
      apply Subtype.ext
      exact hinj hv (Submodule.zero_mem _) (by simpa using h0)
    have hrange_eq : U.direction.map projL = LinearMap.range (projL.domRestrict U.direction) := by
      ext y; simp [Submodule.mem_map]
    change finrank Bool ↥(U.direction.map projL) = finrank Bool U.direction
    rw [hrange_eq]
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
  obtain ⟨i, hi⟩ := hp U₀ hU₀_ne (hU₀_dim.symm ▸ hge)
  apply hi
  intro x hx y hy z hz
  obtain ⟨ux, hux, rfl⟩ := AffineSubspace.mem_map.mp hx
  obtain ⟨uy, huy, rfl⟩ := AffineSubspace.mem_map.mp hy
  obtain ⟨uz, huz, rfl⟩ := AffineSubspace.mem_map.mp hz
  -- `ux + uy + uz ∈ U` since `U` is an affine subspace over `Bool`.
  have hsum_mem : ux + uy + uz ∈ U := by
    have h1 : ux -ᵥ uy ∈ U.direction := AffineSubspace.vsub_mem_direction hux huy
    have h2 := AffineSubspace.vadd_mem_of_mem_direction h1 huz
    have hneg : -uy = uy := funext fun j ↦ by simp only [Pi.neg_apply]; cases uy j <;> rfl
    have h3 : (ux -ᵥ uy) +ᵥ uz = ux + uy + uz := by
      simp only [vsub_eq_sub, vadd_eq_add, sub_eq_add_neg, hneg]
    rwa [h3] at h2
  have hproj_sum : projA ux + projA uy + projA uz = projA (ux + uy + uz) := by
    change projL ux + projL uy + projL uz = projL (ux + uy + uz)
    rw [map_add, map_add]
  rw [hproj_sum]
  have hcoord (u : BitString (k + t)) (hu : u ∈ U) :
      (p i).1 (projA u) = bitEquiv.symm (u (Fin.natAdd k i)) := by
    have hgr := hU_graph u hu
    conv_rhs => rw [hgr]
    simp [f, Fin.append_right, projA, projL, bitEquiv.symm_apply_apply]
    rfl
  rw [hcoord _ hsum_mem, hcoord _ hux, hcoord _ huy, hcoord _ huz]
  simp only [Pi.add_apply, map_add]

/-- **Theorem 5.8** (`thm:nobf-affine-lower-bound`, `sections/impossibility.tex:85-90, 130-132`):
for any degree `d ≥ 2` and constant `c₁ > 0`, there exist a constant `c₂ > 0` and threshold `N₀`
such that for all `n ≥ N₀`, there exists a degree-`d` binary polynomial NOBF source `X` on `n` bits
with `minEntropy X ≥ n - c₂ * n / (log₂ n) ^ (d - 1)` whose support contains no affine subspace of
dimension at least `c₁ * log₂ n`. -/
theorem thm_nobf_affine_lower_bound {d : ℕ} (hd : 2 ≤ d) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ (c₂ : ℝ) (N₀ : ℕ), 0 < c₂ ∧
      ∀ n ≥ N₀,
        ∃ X : PMF (BitString n),
          (∃ k, IsBinaryPolyNOBFSource d k X ∧
            (n : ℝ) - c₂ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (k : ℝ)) ∧
          ∀ U : AffineSubspace Bool (BitString n),
            (U : Set (BitString n)).Nonempty →
            (U : Set (BitString n)) ⊆ X.support →
            (finrank Bool U.direction : ℝ) < c₁ * Real.logb 2 (n : ℝ) := by
  let c₂ : ℝ := 2 * (5 * (d : ℝ) / c₁) ^ (d - 1)
  have hc₂_pos : 0 < c₂ := by positivity
  -- Pick `N₀` large enough so that `c₂ / (log₂ n)^(d-1) ≤ 1 / 4` and `c₂ n / (log₂ n)^(d-1) ≥ 2`.
  let p : ℕ := d - 1
  have hp_pos : 0 < p := by omega
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℕ := max 4 (Nat.ceil (4 * (5 * (d : ℝ) / c₁) + 4))
  let K : ℕ := Nat.ceil (((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2) + 1
  let N₀ : ℕ := max (2 ^ (2 * M)) K
  refine ⟨c₂, N₀, hc₂_pos, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := by
    have hM4 : 4 ≤ M := le_max_left _ _
    have : 4 ≤ 2 ^ (2 * M) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right two_pos (by omega)
    exact this.trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : (2 * M : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 * M) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    rw [show (2 * M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; rfl, ← Real.logb_two_pow (2 * M)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 4 _
    linarith
  have hratio_le : c₂ / (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ 1 / 4 := by
    have hbase : 5 * (d : ℝ) / c₁ ≤ (M : ℝ) / 4 := by
      have hM_ge : Nat.ceil (4 * (5 * (d : ℝ) / c₁) + 4) ≤ M := le_max_right 4 _
      have hceil : 4 * (5 * (d : ℝ) / c₁) + 4 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hM_ge)
      linarith
    have hq : (5 * (d : ℝ) / c₁) / Real.logb 2 (n : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    have hpow : ((5 * (d : ℝ) / c₁) / Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (1 / 8 : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hq (d - 1)
    have heighth : (1 / 8 : ℝ) ^ (d - 1) ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ d - 1)).trans_eq (pow_one _)
    dsimp only [c₂]
    rw [mul_div_assoc, ← div_pow]
    linarith
  -- Choose `t = ⌊c₂ * n / (log₂ n)^(d-1)⌋`.
  set tReal : ℝ := c₂ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (d - 1)
  have htReal_ge2 : 2 ≤ tReal := by
    -- Elementary bound: `log n ≤ 2 p * n ^ (1 / (2 p))` since `log y ≤ y` for `y = n ^ (1/(2p))`.
    have hlog_le : Real.log (n : ℝ) ≤ (2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) := by
      have hy_pos : 0 < (n : ℝ) ^ (1 / (2 * (p : ℝ))) := by positivity
      have h1 : Real.log ((n : ℝ) ^ (1 / (2 * (p : ℝ)))) ≤ (n : ℝ) ^ (1 / (2 * (p : ℝ))) := by
        linarith [Real.log_le_sub_one_of_pos hy_pos]
      rw [Real.log_rpow hn_pos] at h1
      have h2p : (0 : ℝ) < 2 * (p : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 h2p.le
      have hmul : (2 * (p : ℝ)) * (1 / (2 * (p : ℝ)) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp
      rwa [hmul] at h2
    have hlogb_le : Real.logb 2 (n : ℝ) ≤
        (2 * (p : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      calc Real.log (n : ℝ) ≤ (2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) := hlog_le
        _ = (2 * (p : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.log 2 := by
            field_simp
    have hpow_le : (Real.logb 2 (n : ℝ)) ^ p ≤
        (2 * (p : ℝ) / Real.log 2) ^ p * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (Real.logb 2 (n : ℝ)) ^ p
          ≤ ((2 * (p : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / (2 * (p : ℝ)))) ^ p :=
            pow_le_pow_left₀ hlog_pos.le hlogb_le p
        _ = (2 * (p : ℝ) / Real.log 2) ^ p * ((n : ℝ) ^ (1 / (2 * (p : ℝ)))) ^ p := mul_pow _ _ _
        _ = (2 * (p : ℝ) / Real.log 2) ^ p * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            congr 1
            rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hn_pos.le]
            congr 1
            field_simp
    have hC_le : (2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hnK : ((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2 ≤ (n : ℝ) := by
        have hK1 : ((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2 ≤ (K : ℝ) := by
          have : ((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2 ≤
              (Nat.ceil (((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2) : ℝ) := Nat.le_ceil _
          have hK_eq : (K : ℝ) =
              (Nat.ceil (((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2) : ℝ) + 1 := by
            dsimp only [K]; push_cast; rfl
          linarith
        exact hK1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
      have hsq : (((2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂)) ^ 2) ^ ((1 : ℝ) / 2) ≤
          (n : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hnK (by norm_num)
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hsq
    have hdenom_le : (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (c₂ / 2) * (n : ℝ) := by
      have hhalf_sq : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right hC_le
        (show 0 ≤ (c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) by positivity)
      calc (Real.logb 2 (n : ℝ)) ^ (d - 1)
          ≤ (2 * (p : ℝ) / Real.log 2) ^ p * (n : ℝ) ^ ((1 : ℝ) / 2) := hpow_le
        _ = (2 * (p : ℝ) / Real.log 2) ^ p * (2 / c₂) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
            field_simp
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * ((c₂ / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := hmul
        _ = (c₂ / 2) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (c₂ / 2) * (n : ℝ) := by rw [hhalf_sq]
    dsimp only [tReal]
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    linarith
  set t : ℕ := Nat.floor tReal
  have ht_pos : 0 < t := Nat.floor_pos.mpr (by linarith)
  have ht_le_real : (t : ℝ) ≤ tReal := Nat.floor_le (by positivity)
  have ht_ge_half : tReal / 2 ≤ (t : ℝ) := by
    have hlt := Nat.lt_floor_add_one tReal
    linarith
  have ht_lt_half_n : t < n - t := by
    have h1 : (t : ℝ) ≤ (n : ℝ) / 4 := by
      have : tReal ≤ (n : ℝ) / 4 := by
        dsimp only [tReal]
        rw [mul_comm c₂, mul_div_assoc]
        nlinarith [hratio_le, hn_pos]
      linarith
    have h2 : 4 * t ≤ n := by
      have : ((4 * t : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let k := n - t
  have hkt : k + t = n := Nat.sub_add_cancel (by omega)
  obtain ⟨X, hnobf, hmin, hnoaff⟩ := prop_nobf_affine_lower_bound_general hd ht_pos ht_lt_half_n
  have hbound : (5 : ℝ) * (d : ℝ) * ((k : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      c₁ * Real.logb 2 (n : ℝ) := by
    have hkt_le : (k : ℝ) / (t : ℝ) ≤ (n : ℝ) / (tReal / 2) := by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
      exact div_le_div₀ (by positivity) hk_le (by positivity) ht_ge_half
    have hfrac : (n : ℝ) / (tReal / 2) =
        (Real.logb 2 (n : ℝ) / (5 * (d : ℝ) / c₁)) ^ (d - 1) := by
      dsimp only [tReal, c₂]
      rw [div_pow]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h5d_ne : 5 * (d : ℝ) / c₁ ≠ 0 := by positivity
      have hlog_ne : Real.logb 2 (n : ℝ) ≠ 0 := hlog_pos.ne'
      field_simp
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    have hrpow : ((k : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
        Real.logb 2 (n : ℝ) / (5 * (d : ℝ) / c₁) := by
      calc ((k : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
          ≤ ((Real.logb 2 (n : ℝ) / (5 * (d : ℝ) / c₁)) ^ (d - 1)) ^
              ((1 : ℝ) / ((d : ℝ) - 1)) := by
            rw [← hfrac]
            exact Real.rpow_le_rpow (by positivity) hkt_le (by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
              positivity)
        _ = Real.logb 2 (n : ℝ) / (5 * (d : ℝ) / c₁) := by
            rw [← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul (by positivity)]
            have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
              exact_mod_cast Nat.cast_sub (by omega : 1 ≤ d)
            rw [hcast, one_div, mul_inv_cancel₀ hd1_ne, Real.rpow_one]
    calc (5 : ℝ) * (d : ℝ) * ((k : ℝ) / (t : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))
        ≤ (5 : ℝ) * (d : ℝ) * (Real.logb 2 (n : ℝ) / (5 * (d : ℝ) / c₁)) := by gcongr
      _ = c₁ * Real.logb 2 (n : ℝ) := by
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          field_simp
  have hk_ge : (n : ℝ) - c₂ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (k : ℝ) := by
    have hkn : (n : ℝ) - (t : ℝ) = (k : ℝ) := by
      have : (k : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast hkt
      linarith
    linarith [ht_le_real]
  have hcast : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) {X₁ : PMF (BitString n₁)},
      (IsBinaryPolyNOBFSource d k X₁ ∧
        ∀ U : AffineSubspace Bool (BitString n₁), (U : Set (BitString n₁)).Nonempty →
          (U : Set (BitString n₁)) ⊆ X₁.support →
          (finrank Bool U.direction : ℝ) < c₁ * Real.logb 2 (n : ℝ)) →
      ∃ X₂ : PMF (BitString n₂),
        (∃ k', IsBinaryPolyNOBFSource d k' X₂ ∧
          (n : ℝ) - c₂ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (d - 1) ≤ (k' : ℝ)) ∧
        ∀ U : AffineSubspace Bool (BitString n₂), (U : Set (BitString n₂)).Nonempty →
          (U : Set (BitString n₂)) ⊆ X₂.support →
          (finrank Bool U.direction : ℝ) < c₁ * Real.logb 2 (n : ℝ) := by
    rintro n₁ _ rfl X₁ ⟨h1, h2⟩
    exact ⟨X₁, ⟨k, h1, hk_ge⟩, h2⟩
  exact hcast hkt ⟨hnobf, fun U hUne hUsub ↦ (hnoaff U hUne hUsub).trans_le hbound⟩

end Papers.arxiv_2309_11019
