module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Hatami, Kaave Hosseini, Shachar
   Lovett, Anthony Ostuni, "Refuting approaches to the log-rank conjecture for XOR functions",
   arXiv:2312.09400, https://arxiv.org/abs/2312.09400. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09400.Defs
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fourier expansion of affine subspaces and orthogonal coset intersections

This module formalizes:
* **Fact 2.1 (`fct:Fourier_subspace`)**: for an affine subspace `A = V + v ⊆ 𝔽₂ⁿ` of codimension
  `k`, the indicator function has Fourier expansion
  `𝟙_A(x) = ∑_{α ∈ V^⊥} 2 ^ (-k) * χ_α(v) * χ_α(x)`, so its Fourier support is `V^⊥`.
* **Claim 3.6 (`claim:intersectionsize`)**: if `W₁, W₂ ⊆ 𝔽₂ⁿ` are linear subspaces with
  `W₁ ∩ W₂ = {0}`, then for every `x ∈ 𝔽₂ⁿ`,
  `|W₁^⊥ ∩ (W₂^⊥ + x)| = 2 ^ (n - dim W₁ - dim W₂)`.

Both results are stated for an arbitrary finite coordinate type `ι` on `ι → ZMod 2` using the
canonical `Cslib.BitString.orthogonal` complement and Mathlib's `Submodule` / `AffineSubspace`.

## Main results

* `Papers.arxiv_2312_09400.indicator_affineSubspace_eq_sum_fourier`: Fact 2.1.
* `Papers.arxiv_2312_09400.fourierCoeff_indicator_affineSubspace`: exact Fourier coefficients
  of `𝟙_{V + v}`.
* `Papers.arxiv_2312_09400.fourierSupport_indicator_affineSubspace`: `supp(𝟙_{V + v}̂) = V^⊥`.
* `Papers.arxiv_2312_09400.card_orthogonal_inter_translate`: Claim 3.6.
-/

public section

namespace Papers.arxiv_2312_09400

open Finset Module Cslib.BitString
open scoped BigOperators

/-! ### Subspace duality over `𝔽₂` -/

/-- Membership in `AffineSubspace.mk' v V` over `ZMod 2` is equivalent to `x + v ∈ V`. -/
private theorem mem_affineSubspace_mk'_zmod2 {ι : Type*} (V : Submodule (ZMod 2) (ι → ZMod 2))
    (v x : ι → ZMod 2) :
    x ∈ AffineSubspace.mk' v V ↔ x + v ∈ V := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2]

section OrthogonalAlgebra

variable {ι : Type*} [Fintype ι]

/-- The orthogonal complement `V^⊥` has dimension `|ι| - dim V`. -/
theorem finrank_orthogonal_zmod2 (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    finrank (ZMod 2) (orthogonal V) = Fintype.card ι - finrank (ZMod 2) V := by
  have h := finrank_orthogonal_add_finrank V
  omega

/-- The orthogonal complement of the sum of two subspaces is the intersection of their orthogonal
complements. -/
theorem orthogonal_sup (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthogonal (W₁ ⊔ W₂) = orthogonal W₁ ⊓ orthogonal W₂ := by
  ext y
  simp only [mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro hy
    exact ⟨fun x hx => hy x (Submodule.mem_sup_left hx),
      fun x hx => hy x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hy₁, hy₂⟩ x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_dotProduct, hy₁ x₁ hx₁, hy₂ x₂ hx₂, add_zero]

/-- The orthogonal complement of the intersection of two subspaces is the sum of their orthogonal
complements. -/
theorem orthogonal_inf (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) :
    orthogonal (W₁ ⊓ W₂) = orthogonal W₁ ⊔ orthogonal W₂ := by
  have h := orthogonal_sup (orthogonal W₁) (orthogonal W₂)
  rw [orthogonal_orthogonal, orthogonal_orthogonal] at h
  have h' := congrArg orthogonal h
  simpa only [orthogonal_orthogonal] using h'.symm

/-- The orthogonal complement of `⊥` is `⊤`. -/
@[simp]
theorem orthogonal_bot_zmod2 : orthogonal (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = ⊤ := by
  ext y
  simp [mem_orthogonal]

end OrthogonalAlgebra

/-! ### Subspace finsets, Fact 2.1, and Claim 3.6 -/

section SubspaceFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `Finset` of elements of a subspace `V` of `ι → ZMod 2`. -/
noncomputable def submoduleFinset (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    Finset (ι → ZMod 2) :=
  @Finset.filter _ (fun x => x ∈ V) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_submoduleFinset {V : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ submoduleFinset V ↔ x ∈ V := by
  simp [submoduleFinset]

/-- A subspace `V` of `ι → ZMod 2` has cardinality `2 ^ finrank (ZMod 2) V`. -/
theorem card_submoduleFinset (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (submoduleFinset V).card = 2 ^ finrank (ZMod 2) V := by
  classical
  have h1 : (submoduleFinset V).card = Fintype.card V := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext x; simp)
  rw [h1, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod]

/-- The orthogonal complement `V^⊥` has cardinality `2 ^ (|ι| - dim V)`. -/
theorem card_orthogonal_zmod2 (V : Submodule (ZMod 2) (ι → ZMod 2)) :
    (submoduleFinset (orthogonal V)).card = 2 ^ (Fintype.card ι - finrank (ZMod 2) V) := by
  rw [card_submoduleFinset, finrank_orthogonal_zmod2]

/-- Character sum over a subspace `U`: equals `|U|` if `x ∈ U^⊥`, and `0` otherwise. -/
theorem sum_chi_submodule (U : Submodule (ZMod 2) (ι → ZMod 2)) (x : ι → ZMod 2) :
    (∑ α ∈ submoduleFinset U, chi α x) =
      (orthogonal U : Set (ι → ZMod 2)).indicator
        (fun _ => (2 : ℝ) ^ finrank (ZMod 2) U) x := by
  classical
  by_cases hx : x ∈ orthogonal U
  · rw [Set.indicator_of_mem hx]
    have hterm : ∀ α ∈ submoduleFinset U, chi α x = 1 := fun α hα => by
      rw [mem_submoduleFinset] at hα
      exact chi_eq_one_of_dotProduct_eq_zero
        (by rw [dotProduct_comm]; exact mem_orthogonal.mp hx α hα)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_submoduleFinset]
    norm_cast
  · rw [Set.indicator_of_notMem hx]
    rw [mem_orthogonal] at hx
    push Not at hx
    obtain ⟨β, hβU, hβdot⟩ := hx
    have hβ1 : β ⬝ᵥ x = 1 := by
      rcases zmod2_eq_zero_or_one (β ⬝ᵥ x) with h | h
      · exact absurd h hβdot
      · exact h
    have hchiβ : chi β x = -1 := by
      rw [chi_comm]
      exact chi_eq_neg_one_of_dotProduct_eq_one hβ1
    have hshift :
        (∑ α ∈ submoduleFinset U, chi α x) =
          ∑ α ∈ submoduleFinset U, chi (α + β) x := by
      refine Finset.sum_bij (fun α _ => α + β) ?_ ?_ ?_ ?_
      · intro α hα
        rw [mem_submoduleFinset] at hα ⊢
        exact U.add_mem hα hβU
      · intro α₁ _ α₂ _ h
        have h' := congrArg (· + β) h
        simpa only [add_add_cancel_right_zmod2] using h'
      · intro γ hγ
        rw [mem_submoduleFinset] at hγ
        exact ⟨γ + β, mem_submoduleFinset.mpr (U.add_mem hγ hβU),
          add_add_cancel_right_zmod2 γ β⟩
      · intro α _; rw [add_add_cancel_right_zmod2]
    have hneg :
        (∑ α ∈ submoduleFinset U, chi (α + β) x) =
          -(∑ α ∈ submoduleFinset U, chi α x) := by
      simp only [chi_add_left, hchiβ, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- **Fact 2.1 (`fct:Fourier_subspace`, O'Donnell Prop. 3.12)**: if `A = V + v ⊆ 𝔽₂^ι` is an
affine subspace of codimension `k = |ι| - dim V`, then
`𝟙_A(x) = ∑_{α ∈ V^⊥} 2^(-k) χ_α(v) χ_α(x)`. -/
theorem indicator_affineSubspace_eq_sum_fourier
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2)
    (k : ℕ) (hk : Fintype.card ι - finrank (ZMod 2) V = k)
    (x : ι → ZMod 2) :
    (AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ)) x =
      ∑ α ∈ submoduleFinset (orthogonal V),
        ((2 : ℝ) ^ k)⁻¹ * chi α v * chi α x := by
  have hsum :
      (∑ α ∈ submoduleFinset (orthogonal V),
          ((2 : ℝ) ^ k)⁻¹ * chi α v * chi α x) =
        ((2 : ℝ) ^ k)⁻¹ *
          ∑ α ∈ submoduleFinset (orthogonal V), chi α (x + v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [chi_add_right]
    ring
  rw [hsum, sum_chi_submodule (orthogonal V) (x + v), orthogonal_orthogonal,
    finrank_orthogonal_zmod2, hk]
  by_cases hx : x ∈ AffineSubspace.mk' v V
  · have hxv : x + v ∈ V := (mem_affineSubspace_mk'_zmod2 V v x).mp hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxv, inv_mul_cancel₀ (by positivity)]
  · have hxv : x + v ∉ V := fun h => hx ((mem_affineSubspace_mk'_zmod2 V v x).mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxv, mul_zero]

/-- Exact Fourier coefficients of the indicator of an affine subspace `A = V + v`. -/
theorem fourierCoeff_indicator_affineSubspace
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2) (α : ι → ZMod 2) :
    fourierCoeff
      ((AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ))) α =
      (orthogonal V : Set (ι → ZMod 2)).indicator
        (fun β => ((2 : ℝ) ^ (Fintype.card ι - finrank (ZMod 2) V))⁻¹ * chi β v) α := by
  classical
  have hind :
      ((AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ))) =
        fun x => ∑ β : ι → ZMod 2,
          (orthogonal V : Set (ι → ZMod 2)).indicator
            (fun γ => ((2 : ℝ) ^ (Fintype.card ι - finrank (ZMod 2) V))⁻¹ * chi γ v) β *
            chi β x := by
    funext x
    rw [indicator_affineSubspace_eq_sum_fourier V v _ rfl x]
    have hfilt : submoduleFinset (orthogonal V) =
        Finset.univ.filter (fun β => β ∈ orthogonal V) := by
      ext β; simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : β ∈ orthogonal V
    · simp [hβ]
    · simp [hβ]
  rw [hind, fourierCoeff_sum_mul_chi]

/-- The Fourier support of `𝟙_{V + v}` is exactly `V^⊥`. -/
theorem fourierSupport_indicator_affineSubspace
    (V : Submodule (ZMod 2) (ι → ZMod 2)) (v : ι → ZMod 2) :
    fourierSupport
      ((AffineSubspace.mk' v V : Set (ι → ZMod 2)).indicator (fun _ => (1 : ℝ))) =
      submoduleFinset (orthogonal V) := by
  ext α
  rw [mem_fourierSupport, fourierCoeff_indicator_affineSubspace, mem_submoduleFinset]
  by_cases hα : α ∈ orthogonal V
  · rw [Set.indicator_of_mem hα]
    exact ⟨fun _ => hα, fun _ => mul_ne_zero (inv_ne_zero (by positivity)) (chi_ne_zero α v)⟩
  · rw [Set.indicator_of_notMem hα]
    simp [hα]

/-- **Claim 3.6 (`claim:intersectionsize`)**: if `W₁, W₂ ⊆ 𝔽₂^ι` are linear subspaces with
`W₁ ∩ W₂ = {0}`, then for every `x ∈ 𝔽₂^ι`,
`|W₁^⊥ ∩ (W₂^⊥ + x)| = 2 ^ (|ι| - dim W₁ - dim W₂)`. -/
theorem card_orthogonal_inter_translate
    (W₁ W₂ : Submodule (ZMod 2) (ι → ZMod 2)) (hdisj : W₁ ⊓ W₂ = ⊥) (x : ι → ZMod 2) :
    (submoduleFinset (orthogonal W₁) ∩
      translateSupport (submoduleFinset (orthogonal W₂)) x).card =
      2 ^ (Fintype.card ι - finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂) := by
  have hsup : orthogonal W₁ ⊔ orthogonal W₂ = ⊤ := by
    rw [← orthogonal_inf, hdisj, orthogonal_bot_zmod2]
  have hx : x ∈ orthogonal W₁ ⊔ orthogonal W₂ := by
    rw [hsup]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, hxuw⟩ := Submodule.mem_sup.mp hx
  have hcard_eq :
      (submoduleFinset (orthogonal W₁) ∩
          translateSupport (submoduleFinset (orthogonal W₂)) x).card =
        (submoduleFinset (orthogonal W₁ ⊓ orthogonal W₂)).card := by
    refine Finset.card_bij (fun y _ => y + u) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_inter, mem_submoduleFinset, mem_translateSupport,
        Submodule.mem_inf] at hy ⊢
      refine ⟨(orthogonal W₁).add_mem hy.1 hu, ?_⟩
      have hrew : y + u = (y + x) + w := by
        rw [← hxuw]
        calc y + u = y + u + (w + w) := by rw [add_self_zmod2, add_zero]
          _ = y + (u + w) + w := by abel
      rw [hrew]
      exact (orthogonal W₂).add_mem hy.2 hw
    · intro y₁ _ y₂ _ h
      have h' := congrArg (· + u) h
      simpa only [add_add_cancel_right_zmod2] using h'
    · intro z hz
      simp only [mem_submoduleFinset, Submodule.mem_inf] at hz
      refine ⟨z + u, ?_, add_add_cancel_right_zmod2 z u⟩
      simp only [Finset.mem_inter, mem_submoduleFinset, mem_translateSupport]
      refine ⟨(orthogonal W₁).add_mem hz.1 hu, ?_⟩
      have hrew : z + u + x = z + w := by
        rw [← hxuw]
        calc z + u + (u + w) = z + (u + u) + w := by abel
          _ = z + w := by rw [add_self_zmod2, add_zero]
      rw [hrew]
      exact (orthogonal W₂).add_mem hz.2 hw
  rw [hcard_eq, card_submoduleFinset]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (orthogonal W₁) (orthogonal W₂)
  rw [hsup, finrank_top, Module.finrank_fintype_fun_eq_card] at hmod
  have h1 := finrank_orthogonal_add_finrank W₁
  have h2 := finrank_orthogonal_add_finrank W₂
  have hinf_dim : finrank (ZMod 2) ↥(orthogonal W₁ ⊓ orthogonal W₂) =
      Fintype.card ι - finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂ := by omega
  rw [hinf_dim]

end SubspaceFourier

end Papers.arxiv_2312_09400
