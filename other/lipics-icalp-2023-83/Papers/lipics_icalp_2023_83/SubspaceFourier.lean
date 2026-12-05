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

public import Papers.lipics_icalp_2023_83.Defs
public import CslibFrontier.Foundations.Data.BitString.AffineSubspace
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace Fourier Analysis and Regularity

This module formalizes Section 2.1, Section 1.1 (regularity codimension `r(f, δ)`, parity kill
number `C_min^⊕[f]`, minimum certificate complexity `C_min[f]`, and affine dispersers), and
Appendix A.1's Corollary 33 from Iyer and Whitmeyer, *Searching for Regularity in Bounded Functions*
(LIPIcs ICALP 2023, `doi:10.4230/LIPIcs.ICALP.2023.83`, full version `arXiv:2207.13312`).

## Main definitions

* `subspaceFourierCoeff`: Fourier coefficients of `f` restricted to `AffineSubspace.mk' α V`.
* `IsSubspaceRegular`, `regularityCodim`: `δ`-regularity (Definition 11) and `r(f, δ)`.
* `parityKillNumber`, `minCertComplexity`: `C_min^⊕[f]` and `C_min[f]`.
* `linearAdjoint`: transpose/adjoint of a `Bool`-linear map (`Mᵀ`).

## Main results

* `subspaceFourierCoeff_eq_signVal_mul_expect`: Fact 12.
* `subspaceFourierCoeff_eq_sum_coset`: Proposition 13.
* `isCompl_image_adjoint_orthogonal`: Proposition 15.
* `subspaceFourierCoeff_map`: Proposition 16.
* `exists_affineSubspace_regular_iff_coordRestrict`: Corollary 17.
* `vecFourierCoeff_comp_linearEquiv_symm`: Fact 18.
* `subspaceFourierCoeff_hyperplane_zero`: Corollary 33.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

private theorem bit_vsub_eq_add {ι : Type*} (x y : ι → Bool) : x -ᵥ y = x + y := by
  funext i
  rw [vsub_eq_sub, Pi.sub_apply, Pi.add_apply]
  cases x i <;> cases y i <;> rfl

private theorem bit_add_self {ι : Type*} (x : ι → Bool) : x + x = 0 := by
  funext i
  rw [Pi.add_apply, Pi.zero_apply]
  cases x i <;> rfl

/-! ### Section 2.1: Subspace Fourier coefficients and regularity -/

section SubspaceFourier

/-- Expectation finset for a `Bool`-submodule `V` of `ι → Bool`. -/
@[expose] noncomputable def submoduleFinset {ι : Type*} [Fintype ι]
    (V : Submodule Bool (ι → Bool)) : Finset (ι → Bool) := by
  classical
  exact Finset.univ.filter (· ∈ V)

theorem submoduleFinset_nonempty {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool)) :
    (submoduleFinset V).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.zero_mem⟩⟩

@[simp]
theorem mem_submoduleFinset {ι : Type*} [Fintype ι] {V : Submodule Bool (ι → Bool)}
    {x : ι → Bool} :
    x ∈ submoduleFinset V ↔ x ∈ V := by
  classical
  simp [submoduleFinset]

theorem card_submoduleFinset {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool)) :
    #(submoduleFinset V) = 2 ^ finrank Bool V := by
  classical
  have hcard : #(submoduleFinset V) = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [submoduleFinset]
  rw [hcard, natCard_submodule_bool]

/-- The Fourier coefficient of `f` restricted to the affine subspace `α +ᵥ V` at `γ`. -/
@[expose] noncomputable def subspaceFourierCoeff {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) : ℝ :=
  (submoduleFinset V).expect fun x => f (x + α) * vecChi γ x

theorem subspaceFourierCoeff_eq_expect {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    subspaceFourierCoeff f V α γ =
      (submoduleFinset V).expect fun x => f (x + α) * vecChi γ x :=
  rfl

theorem subspaceFourierCoeff_add {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ℝ)
    (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    subspaceFourierCoeff (f + g) V α γ =
      subspaceFourierCoeff f V α γ + subspaceFourierCoeff g V α γ := by
  simp only [subspaceFourierCoeff, Pi.add_apply, add_mul, Finset.expect_add_distrib]

theorem subspaceFourierCoeff_smul {ι : Type*} [Fintype ι] (c : ℝ) (f : (ι → Bool) → ℝ)
    (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    subspaceFourierCoeff (c • f) V α γ = c * subspaceFourierCoeff f V α γ := by
  simp only [subspaceFourierCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_expect]

private theorem abs_expect_le {α : Type*} (s : Finset α) (g : α → ℝ) :
    |s.expect g| ≤ s.expect (fun x => |g x|) := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (a := (#s : ℝ)) (Nat.cast_nonneg (#s))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem expect_le_expect_of_le {α : Type*} (s : Finset α) {g h : α → ℝ}
    (hle : ∀ x ∈ s, g x ≤ h x) : s.expect g ≤ s.expect h := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hle) (Nat.cast_nonneg _)

theorem abs_subspaceFourierCoeff_le_one {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    |subspaceFourierCoeff f V α γ| ≤ 1 := by
  rw [subspaceFourierCoeff]
  refine (abs_expect_le _ _).trans ?_
  calc
    (submoduleFinset V).expect (fun x => |f (x + α) * vecChi γ x|)
      ≤ (submoduleFinset V).expect (fun _ => (1 : ℝ)) := by
        refine expect_le_expect_of_le _ fun x _ => ?_
        rw [abs_mul, abs_vecChi, mul_one]
        exact hf _
    _ = 1 := Finset.expect_const (submoduleFinset_nonempty V) 1

/-- Character expectation over a subspace `V` is `1` on `orthogonal V` and `0` outside. -/
theorem expect_vecChi_submodule {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool))
    (γ : ι → Bool) :
    (submoduleFinset V).expect (fun x => vecChi γ x) =
      @ite ℝ (γ ∈ orthogonal V) (Classical.propDecidable _) 1 0 := by
  classical
  split_ifs with hγ
  · have h1 : ∀ x ∈ submoduleFinset V, vecChi γ x = 1 := fun x hx => by
      rw [mem_submoduleFinset] at hx
      rw [vecChi_eq_signVal, dotProduct_comm, (mem_orthogonal.mp hγ) x hx,
        show (0 : Bool) = false from rfl, signVal_false]
    rw [Finset.expect_congr rfl h1, Finset.expect_const (submoduleFinset_nonempty V) 1]
  · rw [mem_orthogonal] at hγ
    push Not at hγ
    obtain ⟨v₀, hv₀, hdot⟩ := hγ
    have hdot_true : v₀ ⬝ᵥ γ = true := Bool.eq_true_of_not_eq_false hdot
    have hchi : vecChi γ v₀ = -1 := by
      rw [vecChi_eq_signVal, dotProduct_comm, hdot_true, signVal_true]
    have hbij : (submoduleFinset V).expect (fun x => vecChi γ (x + v₀)) =
        (submoduleFinset V).expect (fun x => vecChi γ x) := by
      refine Finset.expect_bij (fun x _ => x + v₀) ?_ (fun _ _ => rfl) ?_ ?_
      · intro x hx
        rw [mem_submoduleFinset] at hx ⊢
        exact V.add_mem hx hv₀
      · intro x _ y _ hxy
        simpa [add_assoc] using congrArg (· + v₀) hxy
      · intro y hy
        rw [mem_submoduleFinset] at hy
        refine ⟨y + v₀, mem_submoduleFinset.mpr (V.add_mem hy hv₀), ?_⟩
        simp [add_assoc, BitString.add_self]
    have hneg : (submoduleFinset V).expect (fun x => vecChi γ (x + v₀)) =
        -((submoduleFinset V).expect (fun x => vecChi γ x)) := by
      calc
        (submoduleFinset V).expect (fun x => vecChi γ (x + v₀))
          = (submoduleFinset V).expect (fun x => vecChi γ v₀ * vecChi γ x) := by
            refine Finset.expect_congr rfl fun x _ => ?_
            rw [vecChi_add_right, mul_comm]
        _ = vecChi γ v₀ * (submoduleFinset V).expect (fun x => vecChi γ x) := by
            rw [← Finset.mul_expect]
        _ = -((submoduleFinset V).expect (fun x => vecChi γ x)) := by rw [hchi, neg_one_mul]
    linarith

/-- Orthonormality of `{χ_γ : γ ∈ W}` on `V` when `W` is independent from `V⊥`. -/
theorem expect_vecChi_mul_vecChi_of_disjoint {ι : Type*} [Fintype ι]
    {V W : Submodule Bool (ι → Bool)} (hVW : Disjoint W (orthogonal V))
    {γ₁ γ₂ : ι → Bool} (h₁ : γ₁ ∈ W) (h₂ : γ₂ ∈ W) :
    (submoduleFinset V).expect (fun x => vecChi γ₁ x * vecChi γ₂ x) =
      @ite ℝ (γ₁ = γ₂) (Classical.propDecidable _) 1 0 := by
  classical
  have hprod : (fun x => vecChi γ₁ x * vecChi γ₂ x) = fun x => vecChi (γ₁ + γ₂) x :=
    funext fun x => (vecChi_add_left γ₁ γ₂ x).symm
  rw [hprod, expect_vecChi_submodule]
  split_ifs with hmem heq heq
  · rfl
  · exfalso
    have hbot : γ₁ + γ₂ ∈ W ⊓ orthogonal V := ⟨W.add_mem h₁ h₂, hmem⟩
    rw [hVW.eq_bot, Submodule.mem_bot] at hbot
    exact heq (by
      have := congrArg (· + γ₂) hbot
      simpa [add_assoc, BitString.add_self] using this)
  · exfalso
    apply hmem
    subst heq
    simp [BitString.add_self]
  · rfl

/-- **Fact 12**: `subspaceFourierCoeff` in terms of expectation over `AffineSubspace.mk' α V`. -/
theorem subspaceFourierCoeff_eq_signVal_mul_expect {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    subspaceFourierCoeff f V α γ =
      vecChi γ α *
        (@Finset.filter (ι → Bool) (· ∈ AffineSubspace.mk' α V)
          (fun x => Classical.propDecidable (x ∈ AffineSubspace.mk' α V))
          (@Finset.univ (ι → Bool)
            (@Pi.instFintype ι (fun _ => Bool) (Classical.decEq ι) _ _))).expect
          (fun y => f y * vecChi γ y) := by
  classical
  rw [subspaceFourierCoeff, Finset.mul_expect]
  refine Finset.expect_bij (fun x _ => x + α) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_submoduleFinset] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
    simpa [add_assoc, BitString.add_self] using hx
  · intro x _
    rw [vecChi_add_right, vecChi_eq_signVal γ α]
    cases γ ⬝ᵥ α <;> simp [signVal]
  · intro x _ y _ hxy
    simpa [add_assoc] using congrArg (· + α) hxy
  · intro y hy
    rw [Finset.mem_filter, AffineSubspace.mem_mk', bit_vsub_eq_add] at hy
    refine ⟨y + α, mem_submoduleFinset.mpr hy.2, ?_⟩
    simp [add_assoc, BitString.add_self]

/-- Shifting `α` inside `AffineSubspace.mk' α V` preserves `|subspaceFourierCoeff f V α γ|`. -/
theorem abs_subspaceFourierCoeff_congr {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} {V : Submodule Bool (ι → Bool)}
    {α α' γ : ι → Bool} (hα : α' ∈ AffineSubspace.mk' α V) :
    |subspaceFourierCoeff f V α' γ| = |subspaceFourierCoeff f V α γ| := by
  classical
  have hU : AffineSubspace.mk' α' V = AffineSubspace.mk' α V := by
    have hdir : V = (AffineSubspace.mk' α V).direction := (AffineSubspace.direction_mk' α V).symm
    conv_lhs => rw [hdir]
    exact AffineSubspace.mk'_eq hα
  rw [subspaceFourierCoeff_eq_signVal_mul_expect, subspaceFourierCoeff_eq_signVal_mul_expect, hU,
    abs_mul, abs_mul, abs_vecChi, abs_vecChi, one_mul]

/-- If `γ` and `γ'` agree modulo `V⊥`, they have the same subspace Fourier coefficient. -/
theorem subspaceFourierCoeff_congr_mod_orthogonal {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (V : Submodule Bool (ι → Bool)) (α : ι → Bool) {γ γ' : ι → Bool}
    (hmod : γ + γ' ∈ orthogonal V) :
    subspaceFourierCoeff f V α γ = subspaceFourierCoeff f V α γ' := by
  refine Finset.expect_congr rfl fun x hx => ?_
  rw [mem_submoduleFinset] at hx
  have hdot : (γ + γ') ⬝ᵥ x = false := by
    rw [dotProduct_comm]
    exact mem_orthogonal.mp hmod x hx
  have heq : γ ⬝ᵥ x = γ' ⬝ᵥ x := by
    have hbool : ∀ a b : Bool, a + b = false → a = b := by decide
    exact hbool _ _ (by simpa [add_dotProduct] using hdot)
  simp [vecChi_eq_signVal, heq]

/-- **Equation (1)**: Subspace Fourier expansion over any complement `W` of `V⊥`. -/
theorem sum_subspaceFourierCoeff_mul_vecChi {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {V W : Submodule Bool (ι → Bool)} (hVW : IsCompl W (orthogonal V))
    (α : ι → Bool) {x : ι → Bool} (hx : x ∈ V) :
    ∑ γ ∈ submoduleFinset W, subspaceFourierCoeff f V α γ * vecChi γ x = f (x + α) := by
  classical
  have hx_mem : x ∈ submoduleFinset V := mem_submoduleFinset.mpr hx
  have hsum_eq : ∑ γ ∈ submoduleFinset W, subspaceFourierCoeff f V α γ * vecChi γ x =
      (submoduleFinset V).expect fun y =>
        f (y + α) * ∑ γ ∈ submoduleFinset W, vecChi γ (y + x) := by
    simp only [subspaceFourierCoeff, Finset.expect_eq_sum_div_card]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [vecChi_add_right]
    ring
  rw [hsum_eq]
  have hkernel : ∀ y ∈ submoduleFinset V,
      ∑ γ ∈ submoduleFinset W, vecChi γ (y + x) =
        if y = x then (#(submoduleFinset W) : ℝ) else 0 := by
    intro y hy
    rw [mem_submoduleFinset] at hy
    split_ifs with hyx
    · subst hyx
      simp [BitString.add_self, vecChi_eq_signVal, show (0 : Bool) = false from rfl]
    · have hv_ne : y + x ≠ 0 := fun h0 => hyx (by
        have := congrArg (· + x) h0
        simpa [add_assoc, BitString.add_self] using this)
      have hv_not_orthW : y + x ∉ orthogonal W := by
        intro hmemW
        have hmemV : y + x ∈ orthogonal (orthogonal V) := by
          rw [orthogonal_orthogonal_bool]
          exact V.add_mem hy hx
        have htop : ∀ δ : ι → Bool, δ ⬝ᵥ (y + x) = false := fun δ => by
          have hmem : δ ∈ W ⊔ orthogonal V := hVW.codisjoint.eq_top ▸ Submodule.mem_top
          obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hmem
          rw [← hwu, add_dotProduct, mem_orthogonal.mp hmemW w hw,
            mem_orthogonal.mp hmemV u hu]
          rfl
        apply hv_ne
        funext i
        have := htop (Pi.single i true)
        rw [single_dotProduct] at this
        exact this
      rw [mem_orthogonal] at hv_not_orthW
      push Not at hv_not_orthW
      obtain ⟨γ₀, hγ₀, hdot⟩ := hv_not_orthW
      have hdot_true : γ₀ ⬝ᵥ (y + x) = true := Bool.eq_true_of_not_eq_false hdot
      have hchi₀ : vecChi γ₀ (y + x) = -1 := by
        rw [vecChi_eq_signVal, hdot_true, signVal_true]
      have hbij : ∑ γ ∈ submoduleFinset W, vecChi (γ + γ₀) (y + x) =
          ∑ γ ∈ submoduleFinset W, vecChi γ (y + x) := by
        refine Finset.sum_bij (fun γ _ => γ + γ₀) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro γ hγ
          rw [mem_submoduleFinset] at hγ ⊢
          exact W.add_mem hγ hγ₀
        · intro a _ b _ hab
          simpa [add_assoc] using congrArg (· + γ₀) hab
        · intro b hb
          rw [mem_submoduleFinset] at hb
          refine ⟨b + γ₀, mem_submoduleFinset.mpr (W.add_mem hb hγ₀), ?_⟩
          simp [add_assoc, BitString.add_self]
      have hneg : ∑ γ ∈ submoduleFinset W, vecChi (γ + γ₀) (y + x) =
          -(∑ γ ∈ submoduleFinset W, vecChi γ (y + x)) := by
        calc
          ∑ γ ∈ submoduleFinset W, vecChi (γ + γ₀) (y + x)
            = ∑ γ ∈ submoduleFinset W, vecChi γ₀ (y + x) * vecChi γ (y + x) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              rw [vecChi_add_left, mul_comm]
          _ = vecChi γ₀ (y + x) * ∑ γ ∈ submoduleFinset W, vecChi γ (y + x) := by
              rw [← Finset.mul_sum]
          _ = -(∑ γ ∈ submoduleFinset W, vecChi γ (y + x)) := by rw [hchi₀, neg_one_mul]
      linarith
  have hdim_eq : finrank Bool W = finrank Bool V := by
    have h1 := finrank_sup_add_finrank_inf_bool W (orthogonal V)
    rw [hVW.codisjoint.eq_top, hVW.disjoint.eq_bot, finrank_bot, add_zero,
      show finrank Bool (⊤ : Submodule Bool (ι → Bool)) = Fintype.card ι by
        rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card]]
      at h1
    have h2 := finrank_orthogonal_add_finrank_bool V
    omega
  have hcard_eq : (#(submoduleFinset W) : ℝ) = #(submoduleFinset V) := by
    simp only [card_submoduleFinset, hdim_eq]
  rw [Finset.expect_congr rfl fun y hy => by rw [hkernel y hy]]
  rw [Finset.expect_eq_sum_div_card]
  have hsum : ∑ y ∈ submoduleFinset V,
      f (y + α) * (if y = x then (#(submoduleFinset W) : ℝ) else 0) =
      f (x + α) * #(submoduleFinset V) := by
    rw [Finset.sum_eq_single_of_mem x hx_mem]
    · simp [hcard_eq]
    · intro y _ hyx
      simp [hyx]
  rw [hsum]
  have hpos : (#(submoduleFinset V) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (submoduleFinset_nonempty V)).ne'
  field_simp

/-- **Proposition 13**: Fourier coefficients of `f_{α + V}` equal signed sums over the coset
`γ + V⊥`. -/
theorem subspaceFourierCoeff_eq_sum_coset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (V : Submodule Bool (ι → Bool)) (α γ : ι → Bool) :
    subspaceFourierCoeff f V α γ =
      ∑ β ∈ submoduleFinset (orthogonal V),
        vecFourierCoeff f (γ + β) * vecChi (γ + β) α := by
  classical
  have hexp (x : ι → Bool) :
      f (x + α) = ∑ δ : ι → Bool, vecFourierCoeff f δ * vecChi δ α * vecChi δ x := by
    rw [← sum_vecFourierCoeff_mul_vecChi f (x + α)]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [vecChi_add_right]
    ring
  simp only [subspaceFourierCoeff, hexp, Finset.sum_mul, Finset.expect_sum_comm]
  have hterm (δ : ι → Bool) :
      (submoduleFinset V).expect (fun x => vecFourierCoeff f δ * vecChi δ α * vecChi δ x *
        vecChi γ x) =
      vecFourierCoeff f δ * vecChi δ α *
        if δ + γ ∈ orthogonal V then 1 else 0 := by
    have hmul (x : ι → Bool) :
        vecFourierCoeff f δ * vecChi δ α * vecChi δ x * vecChi γ x =
          vecFourierCoeff f δ * vecChi δ α * vecChi (δ + γ) x := by
      rw [vecChi_add_left]
      ring
    simp only [hmul, ← Finset.mul_expect, expect_vecChi_submodule]
  simp only [hterm, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun δ _ => δ + γ) ?_ ?_ ?_ ?_
  · intro δ hδ
    rw [Finset.mem_filter] at hδ
    exact mem_submoduleFinset.mpr hδ.2
  · intro a _ b _ hab
    simpa [add_assoc] using congrArg (· + γ) hab
  · intro β hβ
    rw [mem_submoduleFinset] at hβ
    refine ⟨γ + β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [add_assoc, BitString.add_self, add_comm] using hβ
    · rw [add_right_comm, BitString.add_self, zero_add]
  · intro δ _
    simp only [show γ + (δ + γ) = δ by
      rw [add_left_comm, BitString.add_self, add_zero]]

/-- **Corollary 33**: Restricting to a hyperplane `V` with `V⊥ = span({γ})` gives
`f_{α+V}^(0) = f̂(0) ± f̂(γ)`. -/
theorem subspaceFourierCoeff_hyperplane_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {V : Submodule Bool (ι → Bool)} {γ : ι → Bool} (hγ : γ ≠ 0)
    (hperp : orthogonal V = Submodule.span Bool {γ}) (α : ι → Bool) :
    subspaceFourierCoeff f V α 0 =
      vecFourierCoeff f 0 + signVal (γ ⬝ᵥ α) * vecFourierCoeff f γ := by
  classical
  rw [subspaceFourierCoeff_eq_sum_coset]
  have hset : submoduleFinset (orthogonal V) = {0, γ} := by
    ext β
    rw [mem_submoduleFinset, hperp, Submodule.mem_span_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      cases c <;> simp [show (false : Bool) = 0 from rfl, show (true : Bool) = 1 from rfl]
    · rintro (rfl | rfl)
      · exact ⟨false, by simp [show (false : Bool) = 0 from rfl]⟩
      · exact ⟨true, by simp [show (true : Bool) = 1 from rfl]⟩
  rw [hset, Finset.sum_pair hγ.symm]
  simp [vecChi_eq_signVal, mul_comm, show (0 : Bool) = false from rfl]

theorem exists_shift_abs_subspaceFourierCoeff_hyperplane_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → ℝ) {V : Submodule Bool (ι → Bool)} {γ : ι → Bool}
    (hγ : γ ≠ 0) (hperp : orthogonal V = Submodule.span Bool {γ}) :
    ∃ α : ι → Bool,
      |subspaceFourierCoeff f V α 0| = |vecFourierCoeff f 0| + |vecFourierCoeff f γ| := by
  have hi : ∃ i : ι, γ i = true := by
    by_contra h
    push Not at h
    apply hγ
    funext i
    exact Bool.eq_false_of_not_eq_true (h i)
  obtain ⟨i, hi⟩ := hi
  have hdot1 : γ ⬝ᵥ (Pi.single i true : ι → Bool) = true := by
    rw [dotProduct_single, hi]
  have hdot0 : γ ⬝ᵥ (0 : ι → Bool) = false := dotProduct_zero γ
  have heq0 := subspaceFourierCoeff_hyperplane_zero f hγ hperp 0
  have heq1 := subspaceFourierCoeff_hyperplane_zero f hγ hperp (Pi.single i true)
  rw [hdot0, signVal_false, one_mul] at heq0
  rw [hdot1, signVal_true, neg_one_mul] at heq1
  rcases le_or_gt 0 (vecFourierCoeff f 0) with h0 | h0 <;>
    rcases le_or_gt 0 (vecFourierCoeff f γ) with hg | hg
  · refine ⟨0, ?_⟩
    rw [heq0, abs_of_nonneg (add_nonneg h0 hg), abs_of_nonneg h0, abs_of_nonneg hg]
  · refine ⟨Pi.single i true, ?_⟩
    rw [heq1, abs_of_nonneg (by linarith), abs_of_nonneg h0, abs_of_neg hg]
  · refine ⟨Pi.single i true, ?_⟩
    rw [heq1, abs_of_neg (by linarith), abs_of_neg h0, abs_of_nonneg hg]
    ring
  · refine ⟨0, ?_⟩
    rw [heq0, abs_of_neg (add_neg h0 hg), abs_of_neg h0, abs_of_neg hg]
    ring

/-- **Definition 11**: `f` restricted to affine subspace `U` is `δ`-regular. -/
@[expose] def IsSubspaceRegular {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (U : AffineSubspace Bool (ι → Bool)) (δ : ℝ) : Prop :=
  ∀ γ : ι → Bool, γ ∉ orthogonal U.direction → ∀ α ∈ U,
    |subspaceFourierCoeff f U.direction α γ| ≤ δ

theorem isSubspaceRegular_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    {U : AffineSubspace Bool (ι → Bool)} {δ : ℝ} :
    IsSubspaceRegular f U δ ↔
      ∀ γ : ι → Bool, γ ∉ orthogonal U.direction → ∀ α ∈ U,
        |subspaceFourierCoeff f U.direction α γ| ≤ δ :=
  Iff.rfl

theorem isSubspaceRegular_iff_forall_mem_compl {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    {V W : Submodule Bool (ι → Bool)} (hVW : IsCompl W (orthogonal V)) {α : ι → Bool} {δ : ℝ} :
    IsSubspaceRegular f (AffineSubspace.mk' α V) δ ↔
      ∀ γ ∈ W, γ ≠ 0 → |subspaceFourierCoeff f V α γ| ≤ δ := by
  have hdir : (AffineSubspace.mk' α V).direction = V := AffineSubspace.direction_mk' α V
  have hα_mem : α ∈ AffineSubspace.mk' α V := AffineSubspace.self_mem_mk' α V
  constructor
  · intro h γ hγ hne
    have hnotin : γ ∉ orthogonal V := fun hmem => by
      have hbot : γ ∈ W ⊓ orthogonal V := ⟨hγ, hmem⟩
      rw [hVW.disjoint.eq_bot, Submodule.mem_bot] at hbot
      exact hne hbot
    have hres := h γ (by simpa [hdir] using hnotin) α hα_mem
    simpa [hdir] using hres
  · intro h γ hnotin α' hα'
    rw [hdir] at hnotin ⊢
    have hmem : γ ∈ W ⊔ orthogonal V := hVW.codisjoint.eq_top ▸ Submodule.mem_top
    obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp hmem
    have hw_ne : w ≠ 0 := by
      rintro rfl
      apply hnotin
      simpa [← hwu] using hu
    have hmod : γ + w ∈ orthogonal V := by
      have : γ + w = u := by
        calc
          γ + w = (w + u) + w := by rw [hwu]
          _ = u + (w + w) := by abel
          _ = u := by simp [BitString.add_self]
      exact this ▸ hu
    rw [abs_subspaceFourierCoeff_congr hα', subspaceFourierCoeff_congr_mod_orthogonal f V α hmod]
    exact h w hw hw_ne

theorem isSubspaceRegular_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {δ : ℝ} :
    IsSubspaceRegular f (⊤ : AffineSubspace Bool (ι → Bool)) δ ↔
      ∀ γ : ι → Bool, γ ≠ 0 → |vecFourierCoeff f γ| ≤ δ := by
  have htop_eq : (⊤ : AffineSubspace Bool (ι → Bool)) =
      AffineSubspace.mk' (0 : ι → Bool) (⊤ : Submodule Bool (ι → Bool)) := by
    ext x
    simp
  have horth : orthogonal (⊤ : Submodule Bool (ι → Bool)) = ⊥ := by
    ext γ
    rw [mem_orthogonal, Submodule.mem_bot]
    refine ⟨fun h => funext fun i => ?_, fun h x _ => by subst h; simp⟩
    have := h (Pi.single i true) trivial
    rwa [single_dotProduct] at this
  have hcompl : IsCompl (⊤ : Submodule Bool (ι → Bool))
      (orthogonal (⊤ : Submodule Bool (ι → Bool))) := by
    rw [horth]
    exact isCompl_top_bot
  rw [htop_eq, isSubspaceRegular_iff_forall_mem_compl hcompl]
  have hsub (γ : ι → Bool) :
      subspaceFourierCoeff f ⊤ 0 γ = vecFourierCoeff f γ := by
    rw [subspaceFourierCoeff, vecFourierCoeff_eq_expect]
    have hfin : submoduleFinset (⊤ : Submodule Bool (ι → Bool)) = Finset.univ := by
      ext x; simp
    rw [hfin]
    exact Finset.expect_congr rfl fun x _ => by simp
  simp [hsub]

theorem isSubspaceRegular_zero_iff_const {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {U : AffineSubspace Bool (ι → Bool)} (hU : (U : Set (ι → Bool)).Nonempty) :
    IsSubspaceRegular f U 0 ↔ ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  obtain ⟨α, hα⟩ := hU
  have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
  obtain ⟨W, hW⟩ := exists_isCompl_bool (orthogonal U.direction)
  rw [← hUeq, isSubspaceRegular_iff_forall_mem_compl hW.symm]
  constructor
  · intro h x hx y hy
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add] at hx hy
    have hfx : f x = subspaceFourierCoeff f U.direction α 0 := by
      rw [show x = (x + α) + α by simp [add_assoc, BitString.add_self],
        ← sum_subspaceFourierCoeff_mul_vecChi f hW.symm α hx]
      rw [Finset.sum_eq_single_of_mem 0 (mem_submoduleFinset.mpr W.zero_mem)]
      · simp
      · intro γ hγ hne
        rw [mem_submoduleFinset] at hγ
        have h0 : subspaceFourierCoeff f U.direction α γ = 0 :=
          abs_nonpos_iff.mp (h γ hγ hne)
        simp [h0]
    have hfy : f y = subspaceFourierCoeff f U.direction α 0 := by
      rw [show y = (y + α) + α by simp [add_assoc, BitString.add_self],
        ← sum_subspaceFourierCoeff_mul_vecChi f hW.symm α hy]
      rw [Finset.sum_eq_single_of_mem 0 (mem_submoduleFinset.mpr W.zero_mem)]
      · simp
      · intro γ hγ hne
        rw [mem_submoduleFinset] at hγ
        have h0 : subspaceFourierCoeff f U.direction α γ = 0 :=
          abs_nonpos_iff.mp (h γ hγ hne)
        simp [h0]
    exact hfx.trans hfy.symm
  · intro hconst γ hγ hne
    have hnotin : γ ∉ orthogonal U.direction := fun hmem => by
      have hbot : γ ∈ W ⊓ orthogonal U.direction := ⟨hγ, hmem⟩
      rw [hW.symm.disjoint.eq_bot, Submodule.mem_bot] at hbot
      exact hne hbot
    rw [subspaceFourierCoeff]
    have hval : ∀ x ∈ submoduleFinset U.direction, f (x + α) = f α := fun x hx => by
      rw [mem_submoduleFinset] at hx
      apply hconst
      · rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
        simpa [add_assoc, BitString.add_self] using hx
      · exact AffineSubspace.self_mem_mk' α U.direction
    have hsum : (submoduleFinset U.direction).expect (fun x => f (x + α) * vecChi γ x) =
        f α * (submoduleFinset U.direction).expect (fun x => vecChi γ x) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x hx => by rw [hval x hx]
    rw [hsum, expect_vecChi_submodule]
    simp [hnotin]

theorem isSubspaceRegular_coordSubspace_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (J : Finset ι) (b : ι → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : b ∈ coordSubspace Jᶜ) :
    IsSubspaceRegular (coordRestrict g Jᶜ b) (⊤ : AffineSubspace Bool (ι → Bool)) δ ↔
      IsSubspaceRegular g (AffineSubspace.mk' b (coordSubspace J)) δ := by
  rw [isSubspaceRegular_top_iff,
    isSubspaceRegular_iff_forall_mem_compl
      (orthogonal_coordSubspace J ▸ isCompl_coordSubspace J)]
  have hcoeff : ∀ γ ∈ coordSubspace J,
      vecFourierCoeff (coordRestrict g Jᶜ b) γ =
        subspaceFourierCoeff g (coordSubspace J) b γ := by
    intro γ hγ
    rw [vecFourierCoeff_coordRestrict g Jᶜ b (by simpa using hγ),
      subspaceFourierCoeff_eq_sum_coset, orthogonal_coordSubspace]
    have hset : (Finset.univ.filter fun x : ι → Bool => ∀ i, i ∉ Jᶜ → x i = false) =
        submoduleFinset (coordSubspace Jᶜ) := by
      ext x
      simp [mem_coordSubspace]
    rw [hset]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [mem_submoduleFinset] at hβ
    have hdot : γ ⬝ᵥ b = false := by
      have h0 := mem_orthogonal.mp (orthogonal_coordSubspace J ▸ hb) γ hγ
      simpa [dotProduct_comm, show (0 : Bool) = false from rfl] using h0
    have hdot_sum : (γ + β) ⬝ᵥ b = β ⬝ᵥ b := by
      rw [add_dotProduct, hdot]
      cases β ⬝ᵥ b <;> rfl
    rw [add_comm β γ, vecChi_eq_signVal β b, vecChi_eq_signVal (γ + β) b, hdot_sum]
  constructor
  · intro h γ hγ hne
    rw [← hcoeff γ hγ]
    exact h γ hne
  · intro h γ hne
    by_cases hγ : γ ∈ coordSubspace J
    · rw [hcoeff γ hγ]
      exact h γ hγ hne
    · rw [vecFourierCoeff_coordRestrict_eq_zero g Jᶜ b (by simpa using hγ), abs_zero]
      exact hδ

end SubspaceFourier

/-! ### Regularity codimension r(f, δ), parity kill number, and disperser connection -/

section RegularityMeasure

/-- The minimum codimension `r(f, δ)` of an affine subspace on which `f` is `δ`-regular. -/
@[expose] noncomputable def regularityCodim {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (δ : ℝ) : ℕ :=
  sInf { c : ℕ | ∃ U : AffineSubspace Bool (ι → Bool), (U : Set (ι → Bool)).Nonempty ∧
    Fintype.card ι - finrank Bool U.direction = c ∧ IsSubspaceRegular f U δ }

theorem regularityCodim_eq_sInf {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (δ : ℝ) :
    regularityCodim f δ =
      sInf { c : ℕ | ∃ U : AffineSubspace Bool (ι → Bool), (U : Set (ι → Bool)).Nonempty ∧
        Fintype.card ι - finrank Bool U.direction = c ∧ IsSubspaceRegular f U δ } :=
  rfl

theorem isSubspaceRegular_singleton {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (α : ι → Bool) (δ : ℝ) :
    IsSubspaceRegular f (AffineSubspace.mk' α (⊥ : Submodule Bool (ι → Bool))) δ := by
  intro γ hnotin
  exfalso
  apply hnotin
  rw [AffineSubspace.direction_mk', mem_orthogonal]
  intro x hx
  rw [Submodule.mem_bot] at hx
  subst hx
  simp

theorem exists_regularityCodim_witness {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (δ : ℝ) :
    (Fintype.card ι) ∈ { c : ℕ | ∃ U : AffineSubspace Bool (ι → Bool),
      (U : Set (ι → Bool)).Nonempty ∧
      Fintype.card ι - finrank Bool U.direction = c ∧ IsSubspaceRegular f U δ } := by
  refine ⟨AffineSubspace.mk' 0 (⊥ : Submodule Bool (ι → Bool)),
    AffineSubspace.mk'_nonempty 0 ⊥, ?_, isSubspaceRegular_singleton f 0 δ⟩
  rw [AffineSubspace.direction_mk', finrank_bot, Nat.sub_zero]

theorem regularityCodim_le_of_isSubspaceRegular {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} {U : AffineSubspace Bool (ι → Bool)}
    (hU : (U : Set (ι → Bool)).Nonempty) {δ : ℝ}
    (hreg : IsSubspaceRegular f U δ) :
    regularityCodim f δ ≤ Fintype.card ι - finrank Bool U.direction :=
  Nat.sInf_le ⟨U, hU, rfl, hreg⟩

theorem regularityCodim_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (δ : ℝ) :
    regularityCodim f δ ≤ Fintype.card ι :=
  Nat.sInf_le (exists_regularityCodim_witness f δ)

theorem exists_affineSubspace_regularityCodim {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) (δ : ℝ) :
    ∃ U : AffineSubspace Bool (ι → Bool), (U : Set (ι → Bool)).Nonempty ∧
      Fintype.card ι - finrank Bool U.direction = regularityCodim f δ ∧
      IsSubspaceRegular f U δ :=
  Nat.sInf_mem ⟨_, exists_regularityCodim_witness f δ⟩

theorem le_regularityCodim_iff {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} {δ : ℝ} {c : ℕ} :
    c ≤ regularityCodim f δ ↔
      ∀ U : AffineSubspace Bool (ι → Bool), (U : Set (ι → Bool)).Nonempty →
        IsSubspaceRegular f U δ → c ≤ Fintype.card ι - finrank Bool U.direction :=
  ⟨fun hc U hU hreg => le_trans hc (regularityCodim_le_of_isSubspaceRegular hU hreg),
    fun h => by
      obtain ⟨U, hU, hcodim, hreg⟩ := exists_affineSubspace_regularityCodim f δ
      exact hcodim ▸ h U hU hreg⟩

theorem regularityCodim_mono {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    regularityCodim f δ₂ ≤ regularityCodim f δ₁ := by
  obtain ⟨U, hU, hcodim, hreg⟩ := exists_affineSubspace_regularityCodim f δ₁
  rw [← hcodim]
  exact regularityCodim_le_of_isSubspaceRegular hU fun γ hγ α hα => (hreg γ hγ α hα).trans hδ

/-- The parity kill number `C_min^⊕[f] = r(f, 0)`. -/
@[expose] noncomputable def parityKillNumber {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : ℕ :=
  regularityCodim f 0

theorem parityKillNumber_eq_regularityCodim {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    parityKillNumber f = regularityCodim f 0 :=
  rfl

/-- The minimum certificate complexity `C_min[f]`, i.e., the minimum number of coordinates to fix
to make `f` constant. -/
@[expose] noncomputable def minCertComplexity {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) : ℕ := by
  classical
  exact sInf { c : ℕ | ∃ (J : Finset ι) (b : ι → Bool), #J = c ∧
    ∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
      y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) → f x = f y }

theorem regularityCodim_le_parityKillNumber {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    regularityCodim f δ ≤ parityKillNumber f :=
  regularityCodim_mono f hδ

theorem parityKillNumber_le_minCertComplexity {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    parityKillNumber f ≤ minCertComplexity f := by
  classical
  have hmem : Fintype.card ι ∈ { c : ℕ | ∃ (J : Finset ι) (b : ι → Bool), #J = c ∧
      ∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
        y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) → f x = f y } := by
    refine ⟨Finset.univ, 0, Finset.card_univ, fun x y hx hy => ?_⟩
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add, add_zero] at hx hy
    have hx0 : x = 0 := funext fun i => mem_coordSubspace.mp hx i (by simp)
    have hy0 : y = 0 := funext fun i => mem_coordSubspace.mp hy i (by simp)
    simp [hx0, hy0]
  obtain ⟨J, b, hJ, hconst⟩ := Nat.sInf_mem ⟨_, hmem⟩
  let U : AffineSubspace Bool (ι → Bool) := AffineSubspace.mk' b (coordSubspace Jᶜ)
  have hUne : (U : Set (ι → Bool)).Nonempty := AffineSubspace.mk'_nonempty b (coordSubspace Jᶜ)
  have hreg : IsSubspaceRegular f U 0 :=
    (isSubspaceRegular_zero_iff_const f hUne).mpr fun x hx y hy => hconst x y hx hy
  have hle := regularityCodim_le_of_isSubspaceRegular hUne hreg
  have hcodim : Fintype.card ι - finrank Bool U.direction = #J := by
    rw [AffineSubspace.direction_mk', finrank_coordSubspace, Finset.card_compl]
    have hleJ : #J ≤ Fintype.card ι := Finset.card_le_univ J
    omega
  rw [parityKillNumber]
  rw [hcodim, hJ] at hle
  exact hle

theorem not_isAffineDisperser_of_parityKillNumber_le {n k : ℕ} (f : BitString n → Bool)
    (hk : k ≤ n - parityKillNumber (fun x => bitVal ℝ (f x))) :
    ¬ IsAffineDisperser f k := by
  intro hdisp
  obtain ⟨U, hUne, hcodim, hreg⟩ :=
    exists_affineSubspace_regularityCodim (fun x => bitVal ℝ (f x)) 0
  have hconst := (isSubspaceRegular_zero_iff_const _ hUne).mp hreg
  have hdim_le : finrank Bool U.direction ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
  have hk_le_dim : k ≤ finrank Bool U.direction := by
    rw [parityKillNumber, ← hcodim, Fintype.card_fin] at hk
    omega
  obtain ⟨W, hW_le, hW_dim⟩ := exists_submodule_finrank_eq_bool U.direction k hk_le_dim
  obtain ⟨α, hα⟩ := hUne
  let A : AffineSubspace Bool (BitString n) := AffineSubspace.mk' α W
  have hA_le : (A : Set (BitString n)) ⊆ U := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hx
    have hmem : x -ᵥ α ∈ U.direction := hW_le hx
    simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hα
  have hA_const : ∀ x ∈ A, ∀ y ∈ A, f x = f y := fun x hx y hy => by
    have hbit : bitVal ℝ (f x) = bitVal ℝ (f y) := hconst x (hA_le hx) y (hA_le hy)
    cases hfx : f x <;> cases hfy : f y <;> simp_all [bitVal]
  let VZ := submoduleZModIso (Fin n) W
  have hdimZ : finrank (ZMod 2) VZ = k := by
    simpa [VZ] using hW_dim
  let eZ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] VZ :=
    LinearEquiv.ofFinrankEq (Fin k → ZMod 2) VZ (by simp [hdimZ])
  let lZ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := VZ.subtype.comp eZ.toLinearMap
  let l : BitString k →ₗ[Bool] BitString n := (linearMapZModEquiv (Fin k) (Fin n)).symm lZ
  let g : BitString k → BitString n := fun x => l x + α
  have hg_aff : IsAffine g := by
    intro x y z
    funext i
    simp only [g, Pi.add_apply, map_add]
    cases l x i <;> cases l y i <;> cases l z i <;> cases α i <;> rfl
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have hlxy : l x = l y := by
      have := congrArg (· + α) hxy
      simpa [g, add_assoc, BitString.add_self] using this
    apply (toZModSpace (Fin k)).injective
    apply eZ.injective
    apply Subtype.ext
    change lZ (toZModSpace (Fin k) x) = lZ (toZModSpace (Fin k) y)
    have h1 := congrArg (toZModSpace (Fin n)) hlxy
    rw [show l x = (linearMapZModEquiv (Fin k) (Fin n)).symm lZ x from rfl,
      show l y = (linearMapZModEquiv (Fin k) (Fin n)).symm lZ y from rfl,
      linearMapZModEquiv_symm_apply, linearMapZModEquiv_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
    exact h1
  obtain ⟨x, y, hxy⟩ := hdisp g hg_aff hg_inj
  have hxA : g x ∈ A := by
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
    have hl_mem : l x ∈ W := by
      rw [← toZModSpace_mem_submoduleZModIso]
      have hlmem : toZModSpace (Fin n) (l x) = lZ (toZModSpace (Fin k) x) := by
        rw [show l x = (linearMapZModEquiv (Fin k) (Fin n)).symm lZ x from rfl,
          linearMapZModEquiv_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hlmem]
      exact (eZ (toZModSpace (Fin k) x)).2
    simpa [g, add_assoc, BitString.add_self] using hl_mem
  have hyA : g y ∈ A := by
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
    have hl_mem : l y ∈ W := by
      rw [← toZModSpace_mem_submoduleZModIso]
      have hlmem : toZModSpace (Fin n) (l y) = lZ (toZModSpace (Fin k) y) := by
        rw [show l y = (linearMapZModEquiv (Fin k) (Fin n)).symm lZ y from rfl,
          linearMapZModEquiv_symm_apply, LinearEquiv.apply_symm_apply]
      rw [hlmem]
      exact (eZ (toZModSpace (Fin k) y)).2
    simpa [g, add_assoc, BitString.add_self] using hl_mem
  exact hxy (hA_const (g x) hxA (g y) hyA)

end RegularityMeasure

/-! ### Linear adjoints, Fact 18, Propositions 15–16, and Corollary 17 -/

section LinearTransformations

/-- The transpose/adjoint `Mᵀ` of a `Bool`-linear map `M : (ι → Bool) →ₗ[Bool] (ι → Bool)`. -/
@[expose] def linearAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → Bool) →ₗ[Bool] (ι → Bool)) : (ι → Bool) →ₗ[Bool] (ι → Bool) where
  toFun γ j := γ ⬝ᵥ M (Pi.single j true)
  map_add' γ₁ γ₂ := funext fun _ => add_dotProduct γ₁ γ₂ _
  map_smul' c γ := funext fun _ => smul_dotProduct c γ _

theorem linearAdjoint_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → Bool) →ₗ[Bool] (ι → Bool)) (γ : ι → Bool) (j : ι) :
    linearAdjoint M γ j = γ ⬝ᵥ M (Pi.single j true) :=
  rfl

theorem linearAdjoint_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : (ι → Bool) →ₗ[Bool] (ι → Bool)) (γ x : ι → Bool) :
    γ ⬝ᵥ M x = linearAdjoint M γ ⬝ᵥ x := by
  have hx : x = ∑ j : ι, x j • Pi.single j true := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      cases x i <;> rfl
    · intro j _ hji
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hji.symm]
      cases x j <;> rfl
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  conv_lhs => rw [hx]
  rw [map_sum, dotProduct_sum, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, dotProduct_smul, smul_eq_mul, linearAdjoint_apply, mul_comm]

theorem linearAdjoint_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : (ι → Bool) →ₗ[Bool] (ι → Bool)) :
    linearAdjoint (M₁.comp M₂) = (linearAdjoint M₂).comp (linearAdjoint M₁) := by
  refine LinearMap.ext fun γ => funext fun j => ?_
  simp only [linearAdjoint_apply, LinearMap.comp_apply]
  rw [linearAdjoint_dotProduct, linearAdjoint_dotProduct, dotProduct_single]

theorem linearAdjoint_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    linearAdjoint (LinearMap.id : (ι → Bool) →ₗ[Bool] (ι → Bool)) = LinearMap.id := by
  refine LinearMap.ext fun γ => funext fun j => ?_
  rw [LinearMap.id_apply, linearAdjoint_apply, LinearMap.id_apply, dotProduct_single]

theorem linearAdjoint_equiv_symm_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (ι → Bool) ≃ₗ[Bool] (ι → Bool)) (γ : ι → Bool) :
    linearAdjoint e.symm.toLinearMap (linearAdjoint e.toLinearMap γ) = γ := by
  have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x j; simp
  have h := congrArg (fun T => T γ)
    (linearAdjoint_comp e.toLinearMap e.symm.toLinearMap)
  rw [hcomp, linearAdjoint_id, LinearMap.id_apply, LinearMap.comp_apply] at h
  exact h.symm

theorem linearAdjoint_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : (ι → Bool) ≃ₗ[Bool] (ι → Bool)) :
    Function.Injective (linearAdjoint e.toLinearMap) := by
  intro γ₁ γ₂ h
  have h1 := linearAdjoint_equiv_symm_left e γ₁
  have h2 := linearAdjoint_equiv_symm_left e γ₂
  rw [← h1, ← h2, h]

/-- **Fact 18**: For an invertible linear map `M` and `g = f ∘ M⁻¹`, `ĝ(γ) = f̂(Mᵀ γ)`. -/
theorem vecFourierCoeff_comp_linearEquiv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (M : (ι → Bool) ≃ₗ[Bool] (ι → Bool)) (γ : ι → Bool) :
    vecFourierCoeff (fun x => f (M.symm x)) γ =
      vecFourierCoeff f (linearAdjoint M.toLinearMap γ) := by
  simp only [vecFourierCoeff_eq_expect]
  refine Fintype.expect_equiv M.symm _ _ fun x => ?_
  rw [vecChi_eq_signVal, vecChi_eq_signVal, ← linearAdjoint_dotProduct]
  change f (M.symm x) * signVal (γ ⬝ᵥ x) =
    f (M.symm x) * signVal (γ ⬝ᵥ M (M.symm x))
  rw [M.apply_symm_apply]

theorem vecFourierCoeff_comp_linearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (M : (ι → Bool) ≃ₗ[Bool] (ι → Bool)) (γ : ι → Bool) :
    vecFourierCoeff (fun x => f (M x)) γ =
      vecFourierCoeff f (linearAdjoint M.symm.toLinearMap γ) := by
  simpa using vecFourierCoeff_comp_linearEquiv_symm f M.symm γ

/-- **Definition 14 existence**: Any subspace `V` of dimension `#J` can be mapped onto
`coordSubspace J` by a linear automorphism `M`. -/
theorem exists_linearEquiv_map_eq_coordSubspace {ι : Type*} [Finite ι]
    (V : Submodule Bool (ι → Bool)) (J : Finset ι) (hdim : finrank Bool V = #J) :
    ∃ M : (ι → Bool) ≃ₗ[Bool] (ι → Bool),
      V.map M.toLinearMap = coordSubspace J := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let VZ := submoduleZModIso ι V
  let JZ := submoduleZModIso ι (coordSubspace J)
  have hdimV : finrank (ZMod 2) VZ = #J := by
    simpa [VZ] using hdim
  have hdimJ : finrank (ZMod 2) JZ = #J := by
    simpa [JZ] using finrank_coordSubspace J
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl VZ
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl JZ
  have hdimW₁ : finrank (ZMod 2) W₁ = finrank (ZMod 2) W₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hW₂
    omega
  let eV : VZ ≃ₗ[ZMod 2] JZ := LinearEquiv.ofFinrankEq VZ JZ (hdimV.trans hdimJ.symm)
  let eW : W₁ ≃ₗ[ZMod 2] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hdimW₁
  let e1 := Submodule.prodEquivOfIsCompl VZ W₁ hW₁
  let e2 := Submodule.prodEquivOfIsCompl JZ W₂ hW₂
  let MZ : (ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2) :=
    e1.symm.trans ((eV.prodCongr eW).trans e2)
  let M_lin : (ι → Bool) →ₗ[Bool] (ι → Bool) :=
    (linearMapZModEquiv ι ι).symm MZ.toLinearMap
  let M_inv : (ι → Bool) →ₗ[Bool] (ι → Bool) :=
    (linearMapZModEquiv ι ι).symm MZ.symm.toLinearMap
  let M : (ι → Bool) ≃ₗ[Bool] (ι → Bool) :=
    { toLinearMap := M_lin
      invFun := M_inv
      left_inv := fun x => (toZModSpace ι).injective <| by
        simp only [M_lin, M_inv, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          linearMapZModEquiv_symm_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, MZ.symm_apply_apply]
      right_inv := fun x => (toZModSpace ι).injective <| by
        simp only [M_lin, M_inv, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          linearMapZModEquiv_symm_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, MZ.apply_symm_apply] }
  refine ⟨M, ?_⟩
  rw [← (submoduleZModIso ι).injective.eq_iff, submoduleZModIso_map]
  have heq_lin : linearMapZModEquiv ι ι M.toLinearMap = MZ.toLinearMap := by
    ext z i
    simp [M, M_lin]
  rw [heq_lin]
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv_eq : (e1 (⟨v, hv⟩, (0 : W₁)) : ι → ZMod 2) = v := by
      simp [e1]
    have hMZ : MZ v = e2 (eV ⟨v, hv⟩, 0) := by
      calc
        MZ v = MZ (e1 (⟨v, hv⟩, (0 : W₁))) := by rw [hv_eq]
        _ = e2 (eV ⟨v, hv⟩, eW 0) := by simp [MZ]
        _ = e2 (eV ⟨v, hv⟩, 0) := by simp
    rw [hMZ]
    simp [e2]
  · intro hz
    let v : VZ := eV.symm ⟨z, hz⟩
    refine ⟨v.1, v.2, ?_⟩
    have hv_eq : (e1 (v, (0 : W₁)) : ι → ZMod 2) = v.1 := by simp [e1]
    calc
      MZ v.1 = MZ (e1 (v, (0 : W₁))) := by rw [hv_eq]
      _ = e2 (eV v, eW 0) := by simp [MZ]
      _ = e2 (⟨z, hz⟩, 0) := by simp [v]
      _ = z := by simp [e2]

/-- **Proposition 15**: If `M` maps `V` onto `span(J)`, then `W = Mᵀ(span(J))` is a complement
of `V⊥`. -/
theorem isCompl_image_adjoint_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Submodule Bool (ι → Bool)} {J : Finset ι} (M : (ι → Bool) ≃ₗ[Bool] (ι → Bool))
    (hmap : V.map M.toLinearMap = coordSubspace J) :
    IsCompl ((coordSubspace J).map (linearAdjoint M.toLinearMap)) (orthogonal V) := by
  let W := (coordSubspace J).map (linearAdjoint M.toLinearMap)
  have hdisj : W ⊓ orthogonal V = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwW, hwV⟩
    obtain ⟨γ, hγJ, rfl⟩ := Submodule.mem_map.mp hwW
    have hzero : γ = 0 := by
      funext j
      by_cases hj : j ∈ J
      · have hs : (Pi.single j true : ι → Bool) ∈ coordSubspace J := single_mem_coordSubspace hj
        rw [← hmap, Submodule.mem_map] at hs
        obtain ⟨v, hv, hMv⟩ := hs
        have hdot0 := mem_orthogonal.mp hwV v hv
        rw [dotProduct_comm, ← linearAdjoint_dotProduct, hMv, dotProduct_single] at hdot0
        exact hdot0
      · exact mem_coordSubspace.mp hγJ j hj
    simp [hzero]
  have hdimW : finrank Bool W = #J := by
    rw [← (Submodule.equivMapOfInjective (linearAdjoint M.toLinearMap)
      (linearAdjoint_injective M) (coordSubspace J)).finrank_eq, finrank_coordSubspace]
  have hdimV : finrank Bool V = #J := by
    rw [(Submodule.equivMapOfInjective M.toLinearMap M.injective V).finrank_eq, hmap,
      finrank_coordSubspace]
  have hdim_sum := finrank_sup_add_finrank_inf_bool W (orthogonal V)
  rw [hdisj, finrank_bot, add_zero, hdimW] at hdim_sum
  have horth_dim := finrank_orthogonal_add_finrank_bool V
  rw [hdimV] at horth_dim
  have htop : W ⊔ orthogonal V = ⊤ := by
    rw [← (submoduleZModIso ι).injective.eq_iff, map_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_submoduleZModIso, Module.finrank_fintype_fun_eq_card]
    omega
  exact isCompl_iff.mpr ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr htop⟩

/-- **Proposition 16**: Restricting `f` to `α +ᵥ V` and restricting `f ∘ M⁻¹` to
`M α +ᵥ span(J)` have equal Fourier coefficient magnitudes. -/
theorem subspaceFourierCoeff_map {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ)
    {V : Submodule Bool (ι → Bool)} {J : Finset ι} (M : (ι → Bool) ≃ₗ[Bool] (ι → Bool))
    (hmap : V.map M.toLinearMap = coordSubspace J) (α γ : ι → Bool) :
    subspaceFourierCoeff f V α (linearAdjoint M.toLinearMap γ) =
      subspaceFourierCoeff (fun x => f (M.symm x)) (coordSubspace J) (M α) γ := by
  simp only [subspaceFourierCoeff]
  refine Finset.expect_bij (fun x _ => M x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_submoduleFinset] at hx ⊢
    rw [← hmap, Submodule.mem_map]
    exact ⟨x, hx, rfl⟩
  · intro x _
    rw [← M.map_add, M.symm_apply_apply, vecChi_eq_signVal, vecChi_eq_signVal,
      ← linearAdjoint_dotProduct]
    rfl
  · intro x _ y _ hxy
    exact M.injective hxy
  · intro y hy
    rw [mem_submoduleFinset, ← hmap, Submodule.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, mem_submoduleFinset.mpr hx, rfl⟩

/-- **Corollary 17**: Existence of a `k`-dimensional `δ`-regular affine subspace is equivalent to
existence of `M`, `J` of size `k`, and `b ∈ coordSubspace Jᶜ` such that `(f ∘ M)_{Jᶜ ← b}` is
`δ`-regular. -/
theorem exists_affineSubspace_regular_iff_coordRestrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ U : AffineSubspace Bool (ι → Bool), (U : Set (ι → Bool)).Nonempty ∧
        finrank Bool U.direction = k ∧ IsSubspaceRegular f U δ) ↔
      ∃ (M : (ι → Bool) ≃ₗ[Bool] (ι → Bool)) (J : Finset ι) (b : ι → Bool),
        #J = k ∧ b ∈ coordSubspace Jᶜ ∧
        IsSubspaceRegular (coordRestrict (fun x => f (M x)) Jᶜ b)
          (⊤ : AffineSubspace Bool (ι → Bool)) δ := by
  constructor
  · rintro ⟨U, hUne, hdim, hreg⟩
    obtain ⟨α, hα⟩ := hUne
    have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
    obtain ⟨J, hJ⟩ : ∃ J : Finset ι, #J = k := by
      obtain ⟨J, -, hJ⟩ :=
        Finset.exists_subset_card_eq (by simpa using hk : k ≤ (#(Finset.univ : Finset ι)))
      exact ⟨J, hJ⟩
    obtain ⟨M, hmap⟩ := exists_linearEquiv_map_eq_coordSubspace U.direction J (hdim.trans hJ.symm)
    let b : ι → Bool := fun i => if i ∈ J then false else M α i
    have hb_mem : b ∈ coordSubspace Jᶜ := fun i hi => by
      simp only [Finset.mem_compl, not_not] at hi
      simp [b, hi]
    have hcompl := isCompl_image_adjoint_orthogonal M hmap
    have hreg_orig := (isSubspaceRegular_iff_forall_mem_compl hcompl).mp (hUeq ▸ hreg)
    have hdiff : M α + b ∈ coordSubspace J := fun i hi => by
      rw [Pi.add_apply]
      simp only [b, hi, ↓reduceIte]
      cases M α i <;> rfl
    have hV_reg : IsSubspaceRegular (fun x => f (M.symm x))
        (AffineSubspace.mk' b (coordSubspace J)) δ := by
      rw [isSubspaceRegular_iff_forall_mem_compl
        (orthogonal_coordSubspace J ▸ isCompl_coordSubspace J)]
      intro γ hγ hne
      have hα_shift : b ∈ AffineSubspace.mk' (M α) (coordSubspace J) := by
        rw [AffineSubspace.mem_mk', bit_vsub_eq_add, add_comm]
        exact hdiff
      rw [abs_subspaceFourierCoeff_congr hα_shift, ← subspaceFourierCoeff_map f M hmap α γ]
      refine hreg_orig _ (Submodule.mem_map.mpr ⟨γ, hγ, rfl⟩) ?_
      intro h0
      exact hne (linearAdjoint_injective M (by simpa using h0))
    refine ⟨M.symm, J, b, hJ, hb_mem, ?_⟩
    exact (isSubspaceRegular_coordSubspace_iff (fun x => f (M.symm x)) J b hδ hb_mem).mpr hV_reg
  · rintro ⟨M, J, b, hJ, hb_mem, hreg⟩
    have hV_reg := (isSubspaceRegular_coordSubspace_iff (fun x => f (M x)) J b hδ hb_mem).mp hreg
    let V : Submodule Bool (ι → Bool) := (coordSubspace J).map M.toLinearMap
    have hmap : V.map M.symm.toLinearMap = coordSubspace J := by
      ext x
      simp only [V, Submodule.mem_map, LinearEquiv.coe_coe]
      refine ⟨?_, fun hx => ⟨M x, ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩⟩
      rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    let α : ι → Bool := M b
    have hUeq_ne : (AffineSubspace.mk' α V : Set (ι → Bool)).Nonempty :=
      AffineSubspace.mk'_nonempty α V
    have hdim : finrank Bool (AffineSubspace.mk' α V).direction = k := by
      rw [AffineSubspace.direction_mk']
      have hfin : finrank Bool V = #J := by
        rw [← (Submodule.equivMapOfInjective M.toLinearMap
          M.injective (coordSubspace J)).finrank_eq, finrank_coordSubspace]
      exact hfin.trans hJ
    have hcompl := isCompl_image_adjoint_orthogonal M.symm hmap
    have hV_compl := (isSubspaceRegular_iff_forall_mem_compl
      (orthogonal_coordSubspace J ▸ isCompl_coordSubspace J)).mp hV_reg
    refine ⟨AffineSubspace.mk' α V, hUeq_ne, hdim, ?_⟩
    rw [isSubspaceRegular_iff_forall_mem_compl hcompl]
    rintro w ⟨γ, hγ, rfl⟩ hw_ne
    have heq := subspaceFourierCoeff_map f M.symm hmap α γ
    simp only [LinearEquiv.symm_symm] at heq
    rw [heq, show M.symm α = b from M.symm_apply_apply b]
    refine hV_compl γ hγ ?_
    intro h0
    apply hw_ne
    subst h0
    simp

end LinearTransformations

end Papers.lipics_icalp_2023_83
