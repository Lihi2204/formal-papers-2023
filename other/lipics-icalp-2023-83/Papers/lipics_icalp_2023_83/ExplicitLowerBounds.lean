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
public import Papers.lipics_icalp_2023_83.SubspaceFourier
public import Papers.lipics_icalp_2023_83.LowerBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Power Lower Bound (Lemma 31)

This module formalizes Lemma 31 in Section 5.2.2 and Appendix A.2 of Iyer and Whitmeyer
(*Searching for Regularity in Bounded Functions*, LIPIcs ICALP 2023):

- **Parity-kill composition for `g4`** (`parityKillNumber_g4BlockMap`,
  `minCertComplexity_g4BlockMap`, related to O'Donnell et al. [18]):
  `C_min[h] + C_min^⊕[h] ≤ C_min^⊕[h ∘ g4^M]` and `3 * C_min[h] ≤ C_min[h ∘ g4^M]`.
- **Iterated composition** (`parityKillNumber_g4Pow`):
  `C_min[g4Pow k] ≥ 3 ^ k` and `C_min^⊕[g4Pow k] ≥ (3 ^ k + 1) / 2`.
- **Lemma 31** (`lemma31_explicit_power`): for every `0 < δ < 1 / 2`, there exists an explicit
  Boolean function `f` on `n = 4 ^ k` variables with
  `r(signVal ∘ f, δ) ≥ (1 / 6) * (log₂ (1 / δ)) ^ (log₂ 3)`.
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

section GadgetG4

/-- The 4-bit gadget `g₄(y₀, y₁, y₂, y₃) = (y₀ ⊕ y₁) ⊕ ((y₀ ⊕ y₃) ∧ (y₁ ⊕ y₂))` of [18]. -/
@[expose] def g4 (y : Fin 4 → Bool) : Bool :=
  xor (xor (y 0) (y 1)) (xor (y 0) (y 3) && xor (y 1) (y 2))

/-- Composing `h : BitString M → Bool` with `M` independent copies of `g4`. -/
@[expose] def g4BlockMap {M : ℕ} (h : BitString M → Bool) : BitString (M * 4) → Bool :=
  fun x => h fun i => g4 fun j => x (finProdFinEquiv (i, j))

/-- The `k`-fold iterated composition `g4^{∘ k}` on `4 ^ k` bits. -/
@[expose] def g4Pow : (k : ℕ) → BitString (4 ^ k) → Bool
  | 0 => fun x => x 0
  | k + 1 => g4BlockMap (g4Pow k)

private theorem signVal_g4 (y : Fin 4 → Bool) :
    signVal (g4 y) =
      (chi ℝ ({0, 1} : Finset (Fin 4)) y + chi ℝ ({1, 3} : Finset (Fin 4)) y +
        chi ℝ ({0, 2} : Finset (Fin 4)) y - chi ℝ ({2, 3} : Finset (Fin 4)) y) / 2 := by
  have hchi2 (a b : Fin 4) (hab : a ≠ b) :
      chi ℝ ({a, b} : Finset (Fin 4)) y = signVal (y a) * signVal (y b) := by
    rw [chi_eq_signVal_parityOn, parityOn_eq_sum, Finset.sum_pair hab, Bool.add_eq_xor]
    cases y a <;> cases y b <;> norm_num [signVal]
  rw [hchi2 0 1 (by decide), hchi2 1 3 (by decide), hchi2 0 2 (by decide),
    hchi2 2 3 (by decide), g4]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> norm_num [signVal]

private theorem signVal_g4_block_mem_lowDegree (M : ℕ) (i : Fin M) :
    (fun x : BitString (M * 4) => signVal (g4 fun j => x (finProdFinEquiv (i, j)))) ∈
      lowDegree ℝ (Fin (M * 4)) 2 := by
  have hchi (a b : Fin 4) (hab : a ≠ b) (x : BitString (M * 4)) :
      chi ℝ ({a, b} : Finset (Fin 4)) (fun j => x (finProdFinEquiv (i, j))) =
        chi ℝ ({finProdFinEquiv (i, a), finProdFinEquiv (i, b)} : Finset (Fin (M * 4))) x := by
    have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (i, b) :=
      fun h => hab (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
    rw [chi_eq_signVal_parityOn, chi_eq_signVal_parityOn, parityOn_eq_sum, parityOn_eq_sum,
      Finset.sum_pair hab, Finset.sum_pair hne]
  have hmem (a b : Fin 4) :
      chi ℝ ({finProdFinEquiv (i, a), finProdFinEquiv (i, b)} : Finset (Fin (M * 4))) ∈
        lowDegree ℝ (Fin (M * 4)) 2 :=
    lowDegree_mono Finset.card_le_two (chi_mem_lowDegree _)
  have heq :
      (fun x : BitString (M * 4) => signVal (g4 fun j => x (finProdFinEquiv (i, j)))) =
      (1 / 2 : ℝ) •
        (chi ℝ ({finProdFinEquiv (i, 0), finProdFinEquiv (i, 1)} : Finset (Fin (M * 4))) +
         chi ℝ ({finProdFinEquiv (i, 1), finProdFinEquiv (i, 3)} : Finset (Fin (M * 4))) +
         chi ℝ ({finProdFinEquiv (i, 0), finProdFinEquiv (i, 2)} : Finset (Fin (M * 4))) -
         chi ℝ ({finProdFinEquiv (i, 2), finProdFinEquiv (i, 3)} : Finset (Fin (M * 4)))) := by
    funext x
    rw [signVal_g4, hchi 0 1 (by decide) x, hchi 1 3 (by decide) x, hchi 0 2 (by decide) x,
      hchi 2 3 (by decide) x]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [heq]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact hmem 0 1
  · exact hmem 1 3
  · exact hmem 0 2
  · exact hmem 2 3

private theorem mem_lowDegree_g4BlockMap {M d : ℕ} {f : BitString M → ℝ}
    (hf : f ∈ lowDegree ℝ (Fin M) d) :
    (fun x : BitString (M * 4) => f fun i => g4 fun j => x (finProdFinEquiv (i, j))) ∈
      lowDegree ℝ (Fin (M * 4)) (2 * d) := by
  have hfourier := (mem_lowDegree_iff_fourierCoeff_eq_zero).mp hf
  let filt : Finset (Finset (Fin M)) := Finset.univ.filter fun S : Finset (Fin M) => #S ≤ d
  have hfilt_sub : filt ⊆ Finset.univ := Finset.filter_subset _ _
  have hdecomp :
      (fun x : BitString (M * 4) => f fun i => g4 fun j => x (finProdFinEquiv (i, j))) =
      ∑ S ∈ filt, fourierCoeff f S •
        (fun x : BitString (M * 4) =>
          chi ℝ S fun i => g4 fun j => x (finProdFinEquiv (i, j))) := by
    funext x
    rw [← sum_fourierCoeff_mul_chi f (fun i => g4 fun j => x (finProdFinEquiv (i, j)))]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset hfilt_sub]
    intro S _ hSn
    have hgt : d < #S := by
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hSn
      omega
    rw [hfourier S hgt, zero_mul]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
  have hSd : #S ≤ d := (Finset.mem_filter.mp hS).2
  have hprod :
      (fun x : BitString (M * 4) =>
        chi ℝ S fun i => g4 fun j => x (finProdFinEquiv (i, j))) =
      ∏ i ∈ S, fun x : BitString (M * 4) =>
        signVal (g4 fun j => x (finProdFinEquiv (i, j))) := by
    funext x
    rw [Finset.prod_apply, chi]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases g4 fun j => x (finProdFinEquiv (i, j)) <;> norm_num [signVal]
  rw [hprod]
  have hdeg_prod := prod_mem_lowDegree S fun i _ => signVal_g4_block_mem_lowDegree M i
  refine lowDegree_mono ?_ hdeg_prod
  calc
    #S * 2 = 2 * #S := mul_comm _ _
    _ ≤ 2 * d := Nat.mul_le_mul_left 2 hSd

/-- `signVal ∘ g4Pow k` has Boolean Fourier degree at most `2 ^ k`. -/
theorem signVal_g4Pow_mem_lowDegree (k : ℕ) :
    (fun x => signVal (g4Pow k x)) ∈ lowDegree ℝ (Fin (4 ^ k)) (2 ^ k) := by
  induction k with
  | zero =>
    have h0 : (fun x : BitString (4 ^ 0) => signVal (g4Pow 0 x)) =
        (1 : BitString (4 ^ 0) → ℝ) - (2 : ℝ) • (fun x => bitVal ℝ (x 0)) := by
      funext x
      simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      cases hx : x 0 <;> norm_num [g4Pow, signVal, bitVal, hx]
    rw [h0, show (2 ^ 0 : ℕ) = 1 from rfl]
    exact Submodule.sub_mem _ (one_mem_lowDegree 1)
      (Submodule.smul_mem _ 2 (bitVal_mem_lowDegree (R := ℝ) (0 : Fin (4 ^ 0))))
  | succ k ih =>
    rw [show (2 ^ (k + 1) : ℕ) = 2 * 2 ^ k by ring]
    exact mem_lowDegree_g4BlockMap ih

/-- Granularity lift: if a Boolean function `f` has degree `≤ d` and `δ < (2 ^ (d - 1))⁻¹`,
then any `δ`-regular affine subspace for `signVal ∘ f` is `0`-regular. -/
theorem isSubspaceRegular_zero_of_mem_lowDegree {n d : ℕ} (f : BitString n → Bool)
    (hf : (fun x => signVal (f x)) ∈ lowDegree ℝ (Fin n) d)
    {U : AffineSubspace Bool (BitString n)} (_hUne : (U : Set (BitString n)).Nonempty)
    {δ : ℝ} (hδ : δ < ((2 : ℝ) ^ (d - 1))⁻¹)
    (hreg : IsSubspaceRegular (fun x => signVal (f x)) U δ) :
    IsSubspaceRegular (fun x => signVal (f x)) U 0 := by
  intro γ hγ α hα
  have hbd := hreg γ hγ α hα
  have hcoset := subspaceFourierCoeff_eq_sum_coset (fun x => signVal (f x)) U.direction α γ
  have hgran : ∀ β : BitString n, ∃ z : ℤ,
      vecFourierCoeff (fun x => signVal (f x)) (γ + β) * vecChi (γ + β) α =
        (z : ℝ) * ((2 : ℝ) ^ (d - 1))⁻¹ := fun β => by
    obtain ⟨z₀, hz₀⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hf
      (vecSupport (γ + β))
    change vecFourierCoeff (fun x => signVal (f x)) (γ + β) = (z₀ : ℝ) / 2 ^ (d - 1) at hz₀
    rw [hz₀, vecChi_eq_signVal, div_eq_mul_inv]
    cases (γ + β) ⬝ᵥ α
    · exact ⟨z₀, by simp [signVal]⟩
    · exact ⟨-z₀, by simp [signVal]⟩
  choose zfn hzfn using hgran
  let Z : ℤ := ∑ β ∈ submoduleFinset (orthogonal U.direction), zfn β
  have hsum_eq : subspaceFourierCoeff (fun x => signVal (f x)) U.direction α γ =
      (Z : ℝ) / 2 ^ (d - 1) := by
    rw [hcoset, div_eq_mul_inv]
    simp only [Z, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => hzfn β
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  rw [hsum_eq, abs_div, abs_of_pos h2pos] at hbd
  have hlt : |(Z : ℝ)| / (2 : ℝ) ^ (d - 1) < ((2 : ℝ) ^ (d - 1))⁻¹ := lt_of_le_of_lt hbd hδ
  rw [inv_eq_one_div, div_lt_div_iff_of_pos_right h2pos] at hlt
  have hZabs : |Z| < 1 := by exact_mod_cast hlt
  have hZ0 : Z = 0 := Int.abs_lt_one_iff.mp hZabs
  rw [hsum_eq, hZ0, Int.cast_zero, zero_div, abs_zero]

/-! #### 3-bit reduction and affine-subspace image containment for g4 -/

private abbrev Block3 (M R : ℕ) := (Fin M → Fin 3 → Bool) × (Fin R → Bool)

private def g3 (v : Fin 3 → Bool) : Bool :=
  xor (v 2) (v 0 && v 1)

private def yMap (M R : ℕ) (p : Block3 M R) : (Fin M → Bool) × (Fin R → Bool) :=
  (fun i => g3 (p.1 i), p.2)

private def pi4to3 : (Fin 4 → Bool) →ₗ[Bool] (Fin 3 → Bool) where
  toFun y i := match i with
    | ⟨0, _⟩ => xor (y 0) (y 3)
    | ⟨1, _⟩ => xor (y 1) (y 2)
    | ⟨2, _⟩ => xor (y 0) (y 1)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, Bool.add_eq_xor] <;>
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> rfl
  map_smul' c x := by
    funext i
    fin_cases i <;> cases c <;> simp [Pi.smul_apply, smul_eq_mul] <;>
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

private theorem g3_pi4to3 (y : Fin 4 → Bool) : g3 (pi4to3 y) = g4 y := by
  simp only [g3, g4, pi4to3, LinearMap.coe_mk, AddHom.coe_mk]

private theorem pi4to3_surjective : Function.Surjective pi4to3 := by
  intro v
  refine ⟨fun j => match j with
    | ⟨0, _⟩ => v 2
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => v 1
    | ⟨3, _⟩ => xor (v 0) (v 2), ?_⟩
  funext i
  fin_cases i <;> simp [pi4to3]
  cases v 0 <;> cases v 2 <;> rfl

private noncomputable def block3EquivFun (M R : ℕ) :
    Block3 M R ≃ₗ[Bool] (((Fin M × Fin 3) ⊕ Fin R) → Bool) where
  toFun p s := match s with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr k => p.2 k
  invFun f := (fun i j => f (Sum.inl (i, j)), fun k => f (Sum.inr k))
  left_inv _p := Prod.ext rfl rfl
  right_inv _f := funext fun s => match s with
    | Sum.inl (_, _) => rfl
    | Sum.inr _ => rfl
  map_add' _p _q := funext fun s => match s with
    | Sum.inl (_, _) => rfl
    | Sum.inr _ => rfl
  map_smul' _c _p := funext fun s => match s with
    | Sum.inl (_, _) => rfl
    | Sum.inr _ => rfl

private theorem finrank_block3 (M R : ℕ) :
    finrank Bool (Block3 M R) = 3 * M + R := by
  rw [(block3EquivFun M R).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

private theorem natCard_block3_submodule {M R : ℕ} (V : Submodule Bool (Block3 M R)) :
    Nat.card V = 2 ^ finrank Bool V := by
  let e := block3EquivFun M R
  have h1 := natCard_submodule_bool (V.map e.toLinearMap)
  have h2 : Nat.card V = Nat.card ↥(V.map e.toLinearMap) :=
    Nat.card_congr (e.submoduleMap V).toEquiv
  have h3 : finrank Bool V = finrank Bool (V.map e.toLinearMap) :=
    (e.submoduleMap V).finrank_eq
  rw [h2, h1, h3]

private noncomputable def pairEquivSum (M R : ℕ) :
    ((Fin M → Bool) × (Fin R → Bool)) ≃ₗ[Bool] ((Fin M ⊕ Fin R) → Bool) where
  toFun p s := match s with
    | Sum.inl i => p.1 i
    | Sum.inr k => p.2 k
  invFun f := (fun i => f (Sum.inl i), fun k => f (Sum.inr k))
  left_inv _p := Prod.ext rfl rfl
  right_inv _f := funext fun s => match s with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  map_add' _p _q := funext fun s => match s with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  map_smul' _c _p := funext fun s => match s with
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

private theorem natCard_pair_submodule {M R : ℕ}
    (V : Submodule Bool ((Fin M → Bool) × (Fin R → Bool))) :
    Nat.card V = 2 ^ finrank Bool V := by
  let e := pairEquivSum M R
  have h1 := natCard_submodule_bool (V.map e.toLinearMap)
  have h2 : Nat.card V = Nat.card ↥(V.map e.toLinearMap) :=
    Nat.card_congr (e.submoduleMap V).toEquiv
  have h3 : finrank Bool V = finrank Bool (V.map e.toLinearMap) :=
    (e.submoduleMap V).finrank_eq
  rw [h2, h1, h3]

private theorem finrank_map_add_ker_of_equiv {E F ι₁ ι₂ : Type*}
    [AddCommGroup E] [Module Bool E] [Finite ι₁]
    [AddCommGroup F] [Module Bool F]
    (e₁ : E ≃ₗ[Bool] (ι₁ → Bool)) (e₂ : F ≃ₗ[Bool] (ι₂ → Bool))
    (L : E →ₗ[Bool] F) (V : Submodule Bool E) :
    finrank Bool (V.map L) + finrank Bool ↥(V ⊓ LinearMap.ker L) = finrank Bool V := by
  let L' : (ι₁ → Bool) →ₗ[Bool] (ι₂ → Bool) := (e₂.toLinearMap.comp L).comp e₁.symm.toLinearMap
  have h := finrank_map_add_finrank_inf_ker_bool L' (V.map e₁.toLinearMap)
  have hmap : ((V.map e₁.toLinearMap).map L') = (V.map L).map e₂.toLinearMap := by
    ext y
    simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe, L']
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨L x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e₁ x, ⟨x, hx, rfl⟩, by simp⟩
  have hker : ((V.map e₁.toLinearMap) ⊓ LinearMap.ker L') =
      (V ⊓ LinearMap.ker L).map e₁.toLinearMap := by
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe, L']
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h0⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      apply e₂.injective
      simpa using h0
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simp [h0]⟩
  have h1 : finrank Bool ((V.map L).map e₂.toLinearMap) = finrank Bool (V.map L) :=
    (e₂.submoduleMap (V.map L)).finrank_eq.symm
  have h2 : finrank Bool ↥((V ⊓ LinearMap.ker L).map e₁.toLinearMap) =
      finrank Bool ↥(V ⊓ LinearMap.ker L) :=
    (e₁.submoduleMap (V ⊓ LinearMap.ker L)).finrank_eq.symm
  have h3 : finrank Bool (V.map e₁.toLinearMap) = finrank Bool V :=
    (e₁.submoduleMap V).finrank_eq.symm
  rw [hmap, hker, h1, h2, h3] at h
  exact h

private theorem finrank_linear_image_codim_le_of_equiv {E F ι₁ ι₂ : Type*}
    [AddCommGroup E] [Module Bool E] [Module.Finite Bool E] [Finite ι₁]
    [AddCommGroup F] [Module Bool F] [Module.Finite Bool F]
    (e₁ : E ≃ₗ[Bool] (ι₁ → Bool)) (e₂ : F ≃ₗ[Bool] (ι₂ → Bool))
    (L : E →ₗ[Bool] F) (hsurj : Function.Surjective L) (V : Submodule Bool E) :
    finrank Bool F - finrank Bool (V.map L) ≤ finrank Bool E - finrank Bool V := by
  have htop_map : (⊤ : Submodule Bool E).map L = ⊤ :=
    (Submodule.map_top L).trans (LinearMap.range_eq_top.mpr hsurj)
  have hrank_top := finrank_map_add_ker_of_equiv e₁ e₂ L (⊤ : Submodule Bool E)
  rw [htop_map, top_inf_eq, finrank_top, finrank_top] at hrank_top
  have hrank_V := finrank_map_add_ker_of_equiv e₁ e₂ L V
  have hker_le : finrank Bool ↥(V ⊓ LinearMap.ker L) ≤ finrank Bool ↥(LinearMap.ker L) :=
    Submodule.finrank_mono inf_le_right
  have hV_le : finrank Bool V ≤ finrank Bool E := Submodule.finrank_le V
  have hmap_le : finrank Bool (V.map L) ≤ finrank Bool F := Submodule.finrank_le (V.map L)
  omega

private theorem mem_mk'_image_iff {E F : Type*} [AddCommGroup E] [Module Bool E]
    [AddCommGroup F] [Module Bool F] (L : E →ₗ[Bool] F) (α : E) (V : Submodule Bool E) (y : F) :
    y ∈ L '' (AffineSubspace.mk' α V : Set E) ↔
      y ∈ AffineSubspace.mk' (L α) (V.map L) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx
    rw [AffineSubspace.mem_mk', vsub_eq_sub, ← map_sub]
    exact Submodule.mem_map_of_mem hx
  · intro hy
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map] at hy
    obtain ⟨v, hv, hv_eq⟩ := hy
    refine ⟨α + v, ?_, ?_⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact hv
    · rw [map_add, hv_eq, add_sub_cancel]

private noncomputable def case2Phi (M R : ℕ) (r : Bool) :
    Block3 (M + 1) R →ₗ[Bool] Block3 M (R + 1) where
  toFun p := (Fin.tail p.1, Fin.cons (xor (p.1 0 2) (r && p.1 0 1)) p.2)
  map_add' p q := Prod.ext (funext fun _ => rfl) (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · change xor (xor (p.1 0 2) (q.1 0 2)) (r && xor (p.1 0 1) (q.1 0 1)) =
        xor (xor (p.1 0 2) (r && p.1 0 1)) (xor (q.1 0 2) (r && q.1 0 1))
      cases p.1 0 2 <;> cases q.1 0 2 <;> cases p.1 0 1 <;> cases q.1 0 1 <;> cases r <;> rfl
    · simp)
  map_smul' c p := by
    cases c
    · simp only [RingHom.id_apply]
      refine Prod.ext (funext fun _ => rfl) (funext fun i => Fin.cases ?_ (fun _ => rfl) i)
      change xor false (r && false) = false
      simp
    · simp only [RingHom.id_apply]
      rfl

private theorem case2_reduce (M R : ℕ) (V : Submodule Bool (Block3 (M + 1) R))
    (α : Block3 (M + 1) R)
    (hc0 : (Pi.single 0 (Pi.single 2 true), (0 : Fin R → Bool)) ∉ V) :
    ∃ (r : Bool) (α' : Block3 (M + 1) R) (V' : Submodule Bool (Block3 (M + 1) R)),
      (AffineSubspace.mk' α' V' : Set (Block3 (M + 1) R)) ⊆ AffineSubspace.mk' α V ∧
      (∀ x ∈ AffineSubspace.mk' α' V', x.1 0 0 = r) ∧
      (3 * M + (R + 1)) - finrank Bool (V'.map (case2Phi M R r)) ≤
        (3 * (M + 1) + R) - finrank Bool V - 1 ∧
      finrank Bool V < 3 * (M + 1) + R := by
  classical
  let e_c0 : Block3 (M + 1) R := (Pi.single 0 (Pi.single 2 true), 0)
  let e_b0 : Block3 (M + 1) R := (Pi.single 0 (Pi.single 1 true), 0)
  let e_bc0 : Block3 (M + 1) R := (Pi.single 0 (Pi.single 1 true + Pi.single 2 true), 0)
  have hV_lt : finrank Bool V < 3 * (M + 1) + R := by
    have hle : finrank Bool V ≤ 3 * (M + 1) + R :=
      (Submodule.finrank_le V).trans_eq (finrank_block3 (M + 1) R)
    have hne : finrank Bool V ≠ 3 * (M + 1) + R := by
      intro heq
      have hcardV : Fintype.card ↥V = Fintype.card (Block3 (M + 1) R) := by
        rw [← Nat.card_eq_fintype_card, natCard_block3_submodule V, heq]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        rw [pow_add, mul_comm 3 (M + 1), pow_mul, pow_right_comm]
      have hsurjV : Function.Surjective (Subtype.val : ↥V → Block3 (M + 1) R) :=
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcardV⟩).2
      obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurjV e_c0
      change x = e_c0 at hxeq
      change e_c0 ∉ V at hc0
      rw [← hxeq] at hc0
      exact hc0 hx
    omega
  have hnot_both : e_b0 ∉ V ∨ e_bc0 ∉ V := by
    by_contra hboth
    push Not at hboth
    apply hc0
    have heq : (Pi.single 0 (Pi.single 2 true), (0 : Fin R → Bool)) = e_b0 + e_bc0 := by
      refine Prod.ext (funext fun i => ?_) (by simp [e_b0, e_bc0])
      refine Fin.cases (funext fun t => ?_) (fun j => ?_) i
      · change (Pi.single (2 : Fin 3) (true : Bool) : Fin 3 → Bool) t =
          xor ((Pi.single (1 : Fin 3) (true : Bool) : Fin 3 → Bool) t)
            (((Pi.single (1 : Fin 3) (true : Bool) : Fin 3 → Bool) +
              (Pi.single (2 : Fin 3) (true : Bool) : Fin 3 → Bool)) t)
        fin_cases t <;> rfl
      · simp [e_b0, e_bc0]
    rw [heq]
    exact V.add_mem hboth.1 hboth.2
  by_cases hconst : ∀ v ∈ V, v.1 0 0 = false
  · refine ⟨α.1 0 0, α, V, Set.Subset.rfl, fun x hx => ?_, ?_, hV_lt⟩
    · rw [AffineSubspace.mem_mk', vsub_eq_sub] at hx
      have hv0 := hconst _ hx
      have hsub : (x - α).1 0 0 = xor (x.1 0 0) (α.1 0 0) := by
        change x.1 0 0 - α.1 0 0 = xor (x.1 0 0) (α.1 0 0)
        cases x.1 0 0 <;> cases α.1 0 0 <;> rfl
      rw [hsub] at hv0
      cases hx0 : x.1 0 0 <;> cases hα0 : α.1 0 0 <;> simp_all
    · have hker_le : finrank Bool ↥(V ⊓ LinearMap.ker (case2Phi M R (α.1 0 0))) ≤ 1 := by
        let f0 : Fin 3 → Bool := fun t => match t with
          | ⟨0, _⟩ => false
          | ⟨1, _⟩ => true
          | ⟨2, _⟩ => α.1 0 0
        let kVec : Block3 (M + 1) R := (Pi.single 0 f0, (0 : Fin R → Bool))
        have hsub_k : ∀ v ∈ V ⊓ LinearMap.ker (case2Phi M R (α.1 0 0)),
            v = 0 ∨ v = kVec := by
          rintro v ⟨hvV, hvK⟩
          change v ∈ LinearMap.ker (case2Phi M R (α.1 0 0)) at hvK
          rw [LinearMap.mem_ker] at hvK
          have ha0 : v.1 0 0 = false := hconst v hvV
          have htail : Fin.tail v.1 = 0 := congrArg Prod.fst hvK
          have hz : Fin.tail (case2Phi M R (α.1 0 0) v).2 = 0 :=
            congrArg (fun p => Fin.tail p.2) hvK
          have hcons : xor (v.1 0 2) (α.1 0 0 && v.1 0 1) = false :=
            congrArg (fun p => p.2 0) hvK
          have hv2_eq : v.2 = 0 := by simpa [case2Phi] using hz
          have hc_eq : v.1 0 2 = (α.1 0 0 && v.1 0 1) := by
            cases h2 : v.1 0 2 <;> cases h1 : v.1 0 1 <;> cases hα : α.1 0 0 <;> simp_all
          cases hb : v.1 0 1
          · left
            refine Prod.ext (funext fun i => ?_) hv2_eq
            refine Fin.cases ?_ (fun j => ?_) i
            · funext t
              fin_cases t <;> simp [ha0, hb, hc_eq, show (0 : Bool) = false from rfl]
            · exact congrFun htail j
          · right
            refine Prod.ext (funext fun i => ?_) hv2_eq
            refine Fin.cases ?_ (fun j => ?_) i
            · funext t; fin_cases t <;> simp [kVec, f0, ha0, hb, hc_eq]
            · have hj := congrFun htail j
              simp only [kVec]
              rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
              exact hj
        have hcard : Nat.card ↥(V ⊓ LinearMap.ker (case2Phi M R (α.1 0 0))) ≤ 2 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hsub_fin : (Finset.univ.filter fun v : Block3 (M + 1) R =>
              v ∈ V ⊓ LinearMap.ker (case2Phi M R (α.1 0 0))) ⊆ ({0, kVec} : Finset _) := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rcases hsub_k v hv.2 with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub_fin).trans Finset.card_le_two
        rw [natCard_block3_submodule] at hcard
        have hpow : 2 ^ finrank Bool ↥(V ⊓ LinearMap.ker (case2Phi M R (α.1 0 0))) ≤ 2 ^ 1 := by
          simpa using hcard
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      have hrank := finrank_map_add_ker_of_equiv
        (block3EquivFun (M + 1) R) (block3EquivFun M (R + 1)) (case2Phi M R (α.1 0 0)) V
      omega
  · push Not at hconst
    obtain ⟨v₀, hv₀V, hv₀_ne⟩ := hconst
    have hv₀_true : v₀.1 0 0 = true := Bool.eq_true_of_not_eq_false hv₀_ne
    let r : Bool := if e_b0 ∈ V then true else false
    have hr_not : if r = false then e_b0 ∉ V else e_bc0 ∉ V := by
      by_cases heb : e_b0 ∈ V
      · have hr : r = true := by simp [r, heb]
        rw [hr]
        simp only [Bool.true_eq_false, ↓reduceIte]
        exact hnot_both.resolve_left (not_not.mpr heb)
      · have hr : r = false := by simp [r, heb]
        rw [hr]
        simp only [↓reduceIte]
        exact heb
    let α' : Block3 (M + 1) R := if α.1 0 0 = r then α else α + v₀
    let V' : Submodule Bool (Block3 (M + 1) R) :=
      { carrier := {v ∈ V | v.1 0 0 = false}
        zero_mem' := ⟨V.zero_mem, rfl⟩
        add_mem' := fun {a b} hx hy => ⟨V.add_mem hx.1 hy.1, by
          change xor (a.1 0 0) (b.1 0 0) = false
          rw [hx.2, hy.2]; rfl⟩
        smul_mem' := fun c {x} hx => ⟨V.smul_mem c hx.1, by
          cases c
          · rw [show (false : Bool) = 0 from rfl, zero_smul]; rfl
          · rw [show (true : Bool) = 1 from rfl, one_smul]; exact hx.2⟩ }
    refine ⟨r, α', V', ?_, ?_, ?_, hV_lt⟩
    · intro x hx
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx ⊢
      have hxV : x - α' ∈ V := hx.1
      have hα'V : α' - α ∈ V := by
        dsimp only [α']
        split_ifs
        · simp [V.zero_mem]
        · simpa using hv₀V
      have hsum : x - α = (x - α') + (α' - α) := by abel
      rw [hsum]
      exact V.add_mem hxV hα'V
    · intro x hx
      rw [AffineSubspace.mem_mk', vsub_eq_sub] at hx
      have hx0 : (x - α').1 0 0 = false := hx.2
      have hα'0 : α'.1 0 0 = r := by
        dsimp only [α']
        split_ifs with h
        · exact h
        · change xor (α.1 0 0) (v₀.1 0 0) = r
          rw [hv₀_true]
          cases hα : α.1 0 0 <;> cases hr : r <;> simp_all
      have hsub : (x - α').1 0 0 = xor (x.1 0 0) (α'.1 0 0) := by
        change x.1 0 0 - α'.1 0 0 = xor (x.1 0 0) (α'.1 0 0)
        cases x.1 0 0 <;> cases α'.1 0 0 <;> rfl
      rw [hsub, hα'0] at hx0
      cases hx1 : x.1 0 0 <;> cases hr : r <;> simp_all
    · have hker_bot : V' ⊓ LinearMap.ker (case2Phi M R r) = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨hvV', hvK⟩
        change v ∈ LinearMap.ker (case2Phi M R r) at hvK
        rw [LinearMap.mem_ker] at hvK
        have ha0 : v.1 0 0 = false := hvV'.2
        have htail : Fin.tail v.1 = 0 := congrArg Prod.fst hvK
        have hz : Fin.tail (case2Phi M R r v).2 = 0 := congrArg (fun p => Fin.tail p.2) hvK
        have hcons : xor (v.1 0 2) (r && v.1 0 1) = false := congrArg (fun p => p.2 0) hvK
        have hv2_eq : v.2 = 0 := by simpa [case2Phi] using hz
        have hc_eq : v.1 0 2 = (r && v.1 0 1) := by
          cases h2 : v.1 0 2 <;> cases h1 : v.1 0 1 <;> cases hr : r <;> simp_all
        cases hb : v.1 0 1
        · rw [Submodule.mem_bot]
          refine Prod.ext (funext fun i => ?_) hv2_eq
          refine Fin.cases ?_ (fun j => ?_) i
          · funext t; fin_cases t <;> simp [ha0, hb, hc_eq, show (0 : Bool) = false from rfl]
          · exact congrFun htail j
        · exfalso
          cases hr : r
          · have hveq : v = e_b0 := by
              refine Prod.ext (funext fun i => ?_) hv2_eq
              refine Fin.cases ?_ (fun j => ?_) i
              · funext t
                fin_cases t <;> simp [e_b0, ha0, hb, hc_eq, hr, show (0 : Bool) = false from rfl]
              · have hj := congrFun htail j
                change v.1 j.succ = 0 at hj
                rw [hj]
                simp [e_b0, Fin.succ_ne_zero j]
            rw [hr] at hr_not
            exact hr_not (hveq ▸ hvV'.1)
          · have hveq : v = e_bc0 := by
              refine Prod.ext (funext fun i => ?_) hv2_eq
              refine Fin.cases ?_ (fun j => ?_) i
              · funext t
                fin_cases t <;> simp [e_bc0, ha0, hb, hc_eq, hr, show (0 : Bool) = false from rfl]
              · have hj := congrFun htail j
                change v.1 j.succ = 0 at hj
                rw [hj]
                simp [e_bc0, Fin.succ_ne_zero j]
            rw [hr] at hr_not
            exact hr_not (hveq ▸ hvV'.1)
      have hdim_map : finrank Bool (V'.map (case2Phi M R r)) = finrank Bool V' := by
        have hrank := finrank_map_add_ker_of_equiv
          (block3EquivFun (M + 1) R) (block3EquivFun M (R + 1)) (case2Phi M R r) V'
        rw [hker_bot, finrank_bot, add_zero] at hrank
        exact hrank
      let coordA0 : Block3 (M + 1) R →ₗ[Bool] BitString 1 :=
        { toFun := fun p _ => p.1 0 0
          map_add' := fun _ _ => funext fun _ => rfl
          map_smul' := fun _ _ => funext fun _ => rfl }
      have hker_A0 : V ⊓ LinearMap.ker coordA0 = V' := by
        ext v
        simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff,
          show (0 : BitString 1) = fun _ => false from rfl]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 0⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
      have hmap_top : V.map coordA0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        cases hy : y 0
        · exact ⟨0, V.zero_mem, funext fun t => by rw [Fin.eq_zero t]; exact hy.symm⟩
        · exact ⟨v₀, hv₀V, funext fun t => by
            rw [Fin.eq_zero t]
            change v₀.1 0 0 = y 0
            rw [hv₀_true, hy]⟩
      have hrank_A0 := finrank_map_add_ker_of_equiv
        (block3EquivFun (M + 1) R) (LinearEquiv.refl Bool _) coordA0 V
      rw [hmap_top, hker_A0, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hrank_A0
      omega

private theorem image_contains_affine_subspace_psi :
    ∀ (M R : ℕ) (V : Submodule Bool (Block3 M R)) (α : Block3 M R),
      ∃ (S : Finset (Fin M)) (W : Submodule Bool ((Fin M → Bool) × (Fin R → Bool)))
        (β : (Fin M → Bool) × (Fin R → Bool)),
        (AffineSubspace.mk' β W : Set ((Fin M → Bool) × (Fin R → Bool))) ⊆
          yMap M R '' (AffineSubspace.mk' α V : Set (Block3 M R)) ∧
        (∀ i ∉ S, (Pi.single i true, (0 : Fin R → Bool)) ∈ W) ∧
        #S + ((M + R) - finrank Bool W) ≤ (3 * M + R) - finrank Bool V := by
  intro M
  induction M with
  | zero =>
    intro R V α
    let eR : Block3 0 R ≃ₗ[Bool] ((Fin 0 → Bool) × (Fin R → Bool)) :=
      { toFun := fun p => (Fin.elim0, p.2)
        invFun := fun q => (Fin.elim0, q.2)
        left_inv := fun p => Prod.ext (funext fun i => i.elim0) rfl
        right_inv := fun q => Prod.ext (funext fun i => i.elim0) rfl
        map_add' := fun _ _ => Prod.ext (funext fun i => i.elim0) rfl
        map_smul' := fun _ _ => Prod.ext (funext fun i => i.elim0) rfl }
    refine ⟨∅, V.map eR.toLinearMap, eR α, ?_, fun i _ => i.elim0, ?_⟩
    · intro q hq
      have himg : q ∈ eR.toLinearMap '' (AffineSubspace.mk' α V : Set (Block3 0 R)) :=
        (mem_mk'_image_iff eR.toLinearMap α V q).mpr hq
      obtain ⟨p, hp, rfl⟩ := himg
      refine ⟨p, hp, ?_⟩
      ext i
      · exact i.elim0
      · rfl
    · have hdim : finrank Bool (V.map eR.toLinearMap) = finrank Bool V :=
        (eR.submoduleMap V).finrank_eq.symm
      simp [hdim]
  | succ M ih =>
    intro R V α
    let e_c0 : Block3 (M + 1) R := (Pi.single 0 (Pi.single 2 true), 0)
    by_cases hc0 : e_c0 ∈ V
    · -- Case 1: `e_{c₀} ∈ V`
      let piTail : Block3 (M + 1) R →ₗ[Bool] Block3 M R :=
        { toFun := fun p => (Fin.tail p.1, p.2)
          map_add' := fun _ _ => Prod.ext (funext fun _ => rfl) rfl
          map_smul' := fun _ _ => Prod.ext (funext fun _ => rfl) rfl }
      have hsurj : Function.Surjective piTail := fun q =>
        ⟨(Fin.cons 0 q.1, q.2), Prod.ext (funext fun _ => rfl) rfl⟩
      obtain ⟨S', W', β', hsub', hbasis', hcost'⟩ :=
        ih R (V.map piTail) (piTail α)
      let liftMap : ((Fin M → Bool) × (Fin R → Bool)) →ₗ[Bool]
          ((Fin (M + 1) → Bool) × (Fin R → Bool)) :=
        { toFun := fun q => (Fin.cons false q.1, q.2)
          map_add' := fun _p _q => Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
          map_smul' := fun c _p => Prod.ext (funext fun i => by
            refine Fin.cases ?_ (fun _ => rfl) i
            · cases c <;> rfl) rfl }
      let e0Vec : (Fin (M + 1) → Bool) × (Fin R → Bool) := (Pi.single 0 true, 0)
      let W : Submodule Bool ((Fin (M + 1) → Bool) × (Fin R → Bool)) :=
        Submodule.span Bool {e0Vec} ⊔ W'.map liftMap
      let β : (Fin (M + 1) → Bool) × (Fin R → Bool) := liftMap β'
      let S : Finset (Fin (M + 1)) := S'.image Fin.succ
      refine ⟨S, W, β, ?_, ?_, ?_⟩
      · intro q hq
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_sup] at hq
        obtain ⟨u, hu, w, hw, huw⟩ := hq
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu
        obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
        have hq_tail : (Fin.tail q.1, q.2) ∈ AffineSubspace.mk' β' W' := by
          rw [AffineSubspace.mem_mk', vsub_eq_sub]
          have hqt1 : Fin.tail q.1 - β'.1 = w'.1 := by
            funext j
            have h1 := congrArg (fun p => p.1 j.succ) huw
            have huc : u.1 j.succ = false := by
              rw [← hc]
              cases c
              · rfl
              · change ((true : Bool) • (Pi.single (0 : Fin (M + 1)) true : Fin (M + 1) → Bool))
                  j.succ = false
                rw [show (true : Bool) = 1 from rfl, one_smul,
                  Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
                rfl
            change u.1 j.succ + w'.1 j = q.1 j.succ - β'.1 j at h1
            rw [huc] at h1
            change q.1 j.succ - β'.1 j = w'.1 j
            rw [← h1]
            cases w'.1 j <;> rfl
          have hqt2 : q.2 - β'.2 = w'.2 := by
            have h2 := congrArg (fun p => p.2) huw
            have huc : u.2 = 0 := by
              rw [← hc]
              cases c <;> simp [e0Vec]
            change u.2 + w'.2 = q.2 - β'.2 at h2
            rw [huc, zero_add] at h2
            exact h2.symm
          have hqt_eq : (Fin.tail q.1, q.2) - β' = w' := Prod.ext hqt1 hqt2
          rw [hqt_eq]
          exact hw'
        obtain ⟨x', hx', hy'⟩ := hsub' hq_tail
        have hx'_img : x' ∈ piTail '' (AffineSubspace.mk' α V : Set (Block3 (M + 1) R)) :=
          (mem_mk'_image_iff piTail α V x').mpr hx'
        obtain ⟨x, hx, rfl⟩ := hx'_img
        by_cases hhead : g3 (x.1 0) = q.1 0
        · refine ⟨x, hx, ?_⟩
          have hz_snd : x.2 = q.2 := congrArg Prod.snd hy'
          refine Prod.ext (funext fun i => ?_) hz_snd
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hhead
          · exact congrArg (fun p => p.1 j) hy'
        · refine ⟨x + e_c0, ?_, ?_⟩
          · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hx ⊢
            have heq : x + e_c0 - α = (x - α) + e_c0 := by abel
            rw [heq]
            exact V.add_mem hx hc0
          · have hhead2 : g3 ((x + e_c0).1 0) = q.1 0 := by
              have h0 : (x + e_c0).1 0 0 = x.1 0 0 := by
                change xor (x.1 0 0) (e_c0.1 0 0) = x.1 0 0
                have he : e_c0.1 0 0 = false := rfl
                rw [he]
                simp
              have h1 : (x + e_c0).1 0 1 = x.1 0 1 := by
                change xor (x.1 0 1) (e_c0.1 0 1) = x.1 0 1
                have he : e_c0.1 0 1 = false := rfl
                rw [he]
                simp
              have h2 : (x + e_c0).1 0 2 = !(x.1 0 2) := by
                change xor (x.1 0 2) true = !(x.1 0 2)
                cases x.1 0 2 <;> rfl
              have hflip : g3 ((x + e_c0).1 0) = !(g3 (x.1 0)) := by
                simp only [g3, h0, h1, h2]
                cases x.1 0 0 <;> cases x.1 0 1 <;> cases x.1 0 2 <;> rfl
              rw [hflip]
              cases hgx : g3 (x.1 0) <;> cases hq0 : q.1 0 <;> simp_all
            have hz_snd : (x + e_c0).2 = q.2 := by
              have hz := congrArg Prod.snd hy'
              change x.2 + e_c0.2 = q.2
              have he02 : e_c0.2 = 0 := rfl
              rw [he02, add_zero]
              exact hz
            refine Prod.ext (funext fun i => ?_) hz_snd
            refine Fin.cases ?_ (fun j => ?_) i
            · exact hhead2
            · have hj := congrArg (fun p => p.1 j) hy'
              have hx0 : (e_c0.1 j.succ) = 0 := by simp [e_c0]
              change g3 ((x.1 j.succ) + (e_c0.1 j.succ)) = q.1 j.succ
              rw [hx0, add_zero]
              exact hj
      · intro i hi
        refine Fin.cases (fun _ => Submodule.mem_sup_left (Submodule.subset_span rfl))
          (fun j hj => ?_) i hi
        have hjS' : j ∉ S' := fun h => hj (Finset.mem_image.mpr ⟨j, h, rfl⟩)
        refine Submodule.mem_sup_right (Submodule.mem_map.mpr
          ⟨(Pi.single j true, 0), hbasis' j hjS', ?_⟩)
        refine Prod.ext (funext fun t => ?_) rfl
        refine Fin.cases ?_ (fun r => ?_) t
        · rfl
        · by_cases hrj : r = j
          · subst hrj; simp [liftMap]
          · simp [liftMap, hrj, show (0 : Bool) = false from rfl]
      · have hS_card : #S = #S' :=
          Finset.card_image_of_injective S' (Fin.succ_injective (n := M))
        have hinj : Function.Injective liftMap := fun p q hpq => Prod.ext
          (funext fun j => congrArg (fun x => x.1 j.succ) hpq)
          (by simpa [liftMap] using congrArg Prod.snd hpq)
        have hdim_map : finrank Bool (W'.map liftMap) = finrank Bool W' :=
          (Submodule.equivMapOfInjective liftMap hinj W').finrank_eq.symm
        have hdisj : Disjoint (Submodule.span Bool {e0Vec}) (W'.map liftMap) := by
          rw [Submodule.disjoint_def]
          rintro x hx1 hx2
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx1
          obtain ⟨w', -, hw'⟩ := Submodule.mem_map.mp hx2
          have h0 : x.1 0 = false := by rw [← hw']; rfl
          rw [← hc] at h0
          cases c
          · simp [show (false : Bool) = 0 from rfl] at hc; exact hc.symm
          · simp [e0Vec, show (true : Bool) = 1 from rfl] at h0
        have he0_ne : e0Vec ≠ 0 := by
          intro h0
          have := congrArg (fun p => p.1 0) h0
          simp [e0Vec] at this
        have hzero : (false : Bool) • e0Vec = 0 := zero_smul Bool e0Vec
        have hone : (true : Bool) • e0Vec = e0Vec := one_smul Bool e0Vec
        have hdim_span : finrank Bool (Submodule.span Bool {e0Vec}) = 1 := by
          let eSpan : BitString 1 ≃ₗ[Bool] ↥(Submodule.span Bool {e0Vec}) :=
            { toFun := fun b => ⟨b 0 • e0Vec,
              Submodule.smul_mem _ (b 0) (Submodule.subset_span rfl)⟩
              invFun := fun x => fun _ => decide (x.1 ≠ 0)
              left_inv := fun b => funext fun t => by
                rw [Fin.eq_zero t]
                cases hb : b 0 <;> simp [hb, hzero, hone, he0_ne]
              right_inv := fun ⟨x, hx⟩ => by
                obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
                apply Subtype.ext
                cases c
                · simp only [hzero] at hc; subst hc; simp [hzero]
                · simp only [hone] at hc; subst hc; simp [hone, he0_ne]
              map_add' := fun a b => Subtype.ext (add_smul (a 0) (b 0) e0Vec)
              map_smul' := fun c a => Subtype.ext (by
                change (c * a 0) • e0Vec = c • (a 0 • e0Vec)
                rw [mul_smul]) }
          rw [← eSpan.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        have hdim_W : finrank Bool W = 1 + finrank Bool W' := by
          let sumMap : (↥(Submodule.span Bool {e0Vec}) × ↥(W'.map liftMap)) →ₗ[Bool] ↥W :=
            { toFun := fun p => ⟨p.1.1 + p.2.1,
                show p.1.1 + p.2.1 ∈ W from
                  W.add_mem (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
              map_add' := fun p q => Subtype.ext (by
                change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
                abel)
              map_smul' := fun c p => Subtype.ext (by
                change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
                exact (smul_add c p.1.1 p.2.1).symm) }
          have hbij : Function.Bijective sumMap := by
            refine ⟨fun p q hpq => ?_, fun ⟨x, hx⟩ => ?_⟩
            · have heq : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
              have hdiff : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
                have := congrArg (· - q.1.1 - p.2.1) heq
                simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
              have hmem_inf : p.1.1 - q.1.1 ∈ Submodule.span Bool {e0Vec} ⊓ W'.map liftMap :=
                ⟨(Submodule.span Bool {e0Vec}).sub_mem p.1.2 q.1.2,
                  hdiff ▸ (W'.map liftMap).sub_mem q.2.2 p.2.2⟩
              rw [hdisj.eq_bot, Submodule.mem_bot] at hmem_inf
              have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hmem_inf)
              have h2 : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem_inf)).symm
              exact Prod.ext h1 h2
            · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
              exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
          have hcard_eq : Nat.card ↥W =
              Nat.card (↥(Submodule.span Bool {e0Vec}) × ↥(W'.map liftMap)) :=
            (Nat.card_congr (Equiv.ofBijective sumMap hbij)).symm
          rw [Nat.card_prod, natCard_pair_submodule W,
            natCard_pair_submodule (Submodule.span Bool {e0Vec}),
            natCard_pair_submodule (W'.map liftMap), hdim_span, hdim_map, ← pow_add] at hcard_eq
          exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard_eq
        have hcodim_pi := finrank_linear_image_codim_le_of_equiv
          (block3EquivFun (M + 1) R) (block3EquivFun M R) piTail hsurj V
        rw [finrank_block3, finrank_block3] at hcodim_pi
        have hW'_le : finrank Bool W' ≤ M + R := by
          simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le W'
        have hV_le : finrank Bool V ≤ 3 * (M + 1) + R :=
          (Submodule.finrank_le V).trans_eq (finrank_block3 (M + 1) R)
        have hW_le : finrank Bool W ≤ M + 1 + R := by omega
        omega
    · -- Case 2: `e_{c₀} ∉ V`
      obtain ⟨r, α', V', hU'_sub, hU'_a0, hcodim_U'', hV_lt⟩ := case2_reduce M R V α hc0
      obtain ⟨S', W', β', hsub', hbasis', hcost'⟩ :=
        ih (R + 1) (V'.map (case2Phi M R r)) (case2Phi M R r α')
      let psi : ((Fin M → Bool) × (Fin (R + 1) → Bool)) ≃ₗ[Bool]
          ((Fin (M + 1) → Bool) × (Fin R → Bool)) :=
        { toFun := fun q => (Fin.cons (q.2 0) q.1, Fin.tail q.2)
          invFun := fun p => (Fin.tail p.1, Fin.cons (p.1 0) p.2)
          left_inv := fun q => Prod.ext (by simp) (by simp)
          right_inv := fun p => Prod.ext (by simp [Fin.cons_self_tail]) (by simp)
          map_add' := fun _p _q => Prod.ext
            (funext fun i => Fin.cases rfl (fun _ => rfl) i)
            (funext fun _ => rfl)
          map_smul' := fun _c _p => Prod.ext
            (funext fun i => Fin.cases rfl (fun _ => rfl) i)
            (funext fun _ => rfl) }
      let W : Submodule Bool ((Fin (M + 1) → Bool) × (Fin R → Bool)) := W'.map psi.toLinearMap
      let β : (Fin (M + 1) → Bool) × (Fin R → Bool) := psi β'
      let S : Finset (Fin (M + 1)) := insert 0 (S'.image Fin.succ)
      refine ⟨S, W, β, ?_, ?_, ?_⟩
      · intro q hq
        have hq_img : q ∈ psi.toLinearMap '' (AffineSubspace.mk' β' W' : Set _) :=
          (mem_mk'_image_iff psi.toLinearMap β' W' q).mpr hq
        obtain ⟨q', hq', rfl⟩ := hq_img
        obtain ⟨x'', hx'', hy''⟩ := hsub' hq'
        have hx''_img : x'' ∈ (case2Phi M R r) '' (AffineSubspace.mk' α' V' : Set _) :=
          (mem_mk'_image_iff (case2Phi M R r) α' V' x'').mpr hx''
        obtain ⟨x, hx, rfl⟩ := hx''_img
        refine ⟨x, hU'_sub hx, ?_⟩
        have ha0 : x.1 0 0 = r := hU'_a0 x hx
        have hy_snd : (yMap M (R + 1) (case2Phi M R r x)).2 = q'.2 := congrArg Prod.snd hy''
        have hy_fst : (yMap M (R + 1) (case2Phi M R r x)).1 = q'.1 := congrArg Prod.fst hy''
        refine Prod.ext (funext fun i => ?_) ?_
        · refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrArg (fun f : Fin (R + 1) → Bool => f 0) hy_snd
            change xor (x.1 0 2) (r && x.1 0 1) = q'.2 0 at h0
            change g3 (x.1 0) = q'.2 0
            rw [← h0]
            simp only [g3, ha0]
          · have hj := congrFun hy_fst j
            change g3 (x.1 j.succ) = q'.1 j
            exact hj
        · funext j
          have hj := congrArg (fun f : Fin (R + 1) → Bool => f j.succ) hy_snd
          change x.2 j = Fin.tail q'.2 j
          exact hj
      · intro i hi
        refine Fin.cases (fun hi0 => absurd (Finset.mem_insert_self _ _) hi0)
          (fun j hj => ?_) i hi
        have hjS' : j ∉ S' := fun h => hj (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, h, rfl⟩))
        refine Submodule.mem_map.mpr ⟨(Pi.single j true, 0), hbasis' j hjS', ?_⟩
        refine Prod.ext (funext fun t => ?_) (funext fun _ => rfl)
        refine Fin.cases ?_ (fun s => ?_) t
        · simp [psi]
        · by_cases hsj : s = j
          · subst hsj; simp [psi]
          · simp [psi, hsj, show (0 : Bool) = false from rfl]
      · have h0_not : (0 : Fin (M + 1)) ∉ S'.image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro j _
          exact Fin.succ_ne_zero j
        have hS_card : #S = 1 + #S' := by
          rw [Finset.card_insert_of_notMem h0_not,
            Finset.card_image_of_injective S' (Fin.succ_injective (n := M)), add_comm]
        have hdim_W : finrank Bool W = finrank Bool W' := (psi.submoduleMap W').finrank_eq.symm
        have hV'_le : finrank Bool (V'.map (case2Phi M R r)) ≤ 3 * M + (R + 1) :=
          (Submodule.finrank_le _).trans_eq (finrank_block3 M (R + 1))
        have hW'_le : finrank Bool W' ≤ M + (R + 1) := by
          simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using
            Submodule.finrank_le W'
        have hW_le : finrank Bool W ≤ M + 1 + R := by omega
        omega

private noncomputable def pairEquivBlock (M : ℕ) :
    ((Fin M → Bool) × (Fin 0 → Bool)) ≃ₗ[Bool] BitString M where
  toFun p := p.1
  invFun x := (x, Fin.elim0)
  left_inv _ := Prod.ext rfl (funext fun i => i.elim0)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def block4Equiv3 (M : ℕ) :
    BitString (M * 4) →ₗ[Bool] Block3 M 0 where
  toFun x := (fun i => pi4to3 (fun j => x (finProdFinEquiv (i, j))), Fin.elim0)
  map_add' x y := Prod.ext (funext fun i =>
    pi4to3.map_add (fun j => x (finProdFinEquiv (i, j)))
      (fun j => y (finProdFinEquiv (i, j)))) (funext fun i => i.elim0)
  map_smul' c x := Prod.ext (funext fun i =>
    pi4to3.map_smul c (fun j => x (finProdFinEquiv (i, j)))) (funext fun i => i.elim0)

private theorem block4Equiv3_surjective (M : ℕ) : Function.Surjective (block4Equiv3 M) := by
  intro _p
  have hpre : ∀ i : Fin M, ∃ y : Fin 4 → Bool, pi4to3 y = _p.1 i :=
    fun i => pi4to3_surjective (_p.1 i)
  choose yi hyi using hpre
  refine ⟨fun t => yi (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun j => j.elim0)
  have hrow : (fun j : Fin 4 =>
      yi (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = yi i := by
    funext j
    rw [finProdFinEquiv.symm_apply_apply]
  change pi4to3 _ = _p.1 i
  rw [hrow]
  exact hyi i

private theorem minCertComplexity_le_of_subcube {n : ℕ} (f : BitString n → ℝ)
    (J : Finset (Fin n)) (b : BitString n)
    (hconst : ∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
      y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) → f x = f y) :
    minCertComplexity f ≤ #J := by
  classical
  refine Nat.sInf_le ⟨J, b, rfl, fun x y hx hy => hconst x y ?_ ?_⟩
  · convert hx
  · convert hy

/-- **Parity-kill composition theorem for `g4`** (related to [18]): for every Boolean function
`h : BitString M → Bool`, `C_min[h] + C_min^⊕[h] ≤ C_min^⊕[h ∘ g4^M]`. -/
theorem parityKillNumber_g4BlockMap {M : ℕ} (h : BitString M → Bool) :
    minCertComplexity (fun x => signVal (h x)) + parityKillNumber (fun x => signVal (h x)) ≤
      parityKillNumber (fun x => signVal (g4BlockMap h x)) := by
  obtain ⟨U, hUne, hcodim, hreg⟩ :=
    exists_affineSubspace_regularityCodim (fun x => signVal (g4BlockMap h x)) 0
  have hconst_U : ∀ x ∈ U, ∀ y ∈ U, signVal (g4BlockMap h x) = signVal (g4BlockMap h y) :=
    (isSubspaceRegular_zero_iff_const _ hUne).mp hreg
  obtain ⟨α, hα⟩ := hUne
  have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
  let L := block4Equiv3 M
  obtain ⟨S, W, β, hsub, hbasis, hcost⟩ :=
    image_contains_affine_subspace_psi M 0 (U.direction.map L) (L α)
  let W' : Submodule Bool (BitString M) := W.map (pairEquivBlock M).toLinearMap
  let β' : BitString M := pairEquivBlock M β
  let A : AffineSubspace Bool (BitString M) := AffineSubspace.mk' β' W'
  have hAne : (A : Set (BitString M)).Nonempty := AffineSubspace.mk'_nonempty β' W'
  have hA_const : ∀ z₁ ∈ A, ∀ z₂ ∈ A, signVal (h z₁) = signVal (h z₂) := by
    have himg_in_U : ∀ z ∈ A, ∃ x ∈ U, (fun i => g4 fun j => x (finProdFinEquiv (i, j))) = z := by
      intro z hz
      have hz_img : (z, (Fin.elim0 : Fin 0 → Bool)) ∈ AffineSubspace.mk' β W := by
        have hz' : (pairEquivBlock M).symm z ∈ (pairEquivBlock M).symm.toLinearMap ''
            (AffineSubspace.mk' β' W' : Set (BitString M)) :=
          Set.mem_image_of_mem _ hz
        rw [mem_mk'_image_iff] at hz'
        have heq_W : W'.map (pairEquivBlock M).symm.toLinearMap = W := by
          ext p; simp [W']
        have heq_β : (pairEquivBlock M).symm β' = β := (pairEquivBlock M).symm_apply_apply β
        simp only [LinearEquiv.coe_coe] at hz'
        rw [heq_W, heq_β] at hz'
        exact hz'
      obtain ⟨p, hp, hpq⟩ := hsub hz_img
      have hp_img : p ∈ L '' (AffineSubspace.mk' α U.direction : Set _) :=
        (mem_mk'_image_iff L α U.direction p).mpr hp
      obtain ⟨x, hx, rfl⟩ := hp_img
      refine ⟨x, hUeq ▸ hx, ?_⟩
      funext i
      have hi := congrArg (fun t => t.1 i) hpq
      simpa [yMap, L, block4Equiv3, g3_pi4to3] using hi
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨x₁, hx₁, hgx₁⟩ := himg_in_U z₁ hz₁
    obtain ⟨x₂, hx₂, hgx₂⟩ := himg_in_U z₂ hz₂
    have hg1 : g4BlockMap h x₁ = h z₁ := by simp [g4BlockMap, hgx₁]
    have hg2 : g4BlockMap h x₂ = h z₂ := by simp [g4BlockMap, hgx₂]
    rw [← hg1, ← hg2]
    exact hconst_U x₁ hx₁ x₂ hx₂
  have hA_reg : IsSubspaceRegular (fun x => signVal (h x)) A 0 :=
    (isSubspaceRegular_zero_iff_const _ hAne).mpr hA_const
  have hpk_le : parityKillNumber (fun x => signVal (h x)) ≤ M - finrank Bool W' := by
    have hle := regularityCodim_le_of_isSubspaceRegular hAne hA_reg
    rw [AffineSubspace.direction_mk', Fintype.card_fin] at hle
    exact hle
  have hsubcube_sub : (AffineSubspace.mk' β' (coordSubspace Sᶜ) : Set (BitString M)) ⊆ A := by
    intro z hz
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hz ⊢
    have hcoord_le : coordSubspace Sᶜ ≤ W' := by
      intro v hv
      have hv_eq : v = ∑ i ∈ Sᶜ, v i • Pi.single i true := by
        funext j
        rw [Finset.sum_apply]
        by_cases hj : j ∈ Sᶜ
        · rw [Finset.sum_eq_single j]
          · simp [Pi.smul_apply, smul_eq_mul]; cases v j <;> rfl
          · intro i _ hij
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm]
            cases v i <;> rfl
          · intro hj'; exact absurd hj hj'
        · rw [Finset.sum_eq_zero]
          · exact mem_coordSubspace.mp hv j hj
          · intro i hi
            have hij : j ≠ i := fun h => hj (h ▸ hi)
            rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij]
            cases v i <;> rfl
      rw [hv_eq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (v i) ?_
      have hiS : i ∉ S := Finset.mem_compl.mp hi
      refine Submodule.mem_map.mpr ⟨(Pi.single i true, 0), hbasis i hiS, rfl⟩
    exact hcoord_le hz
  have hmin_le : minCertComplexity (fun x => signVal (h x)) ≤ #S :=
    minCertComplexity_le_of_subcube _ S β' fun x y hx hy =>
      hA_const x (hsubcube_sub hx) y (hsubcube_sub hy)
  have hdimW' : finrank Bool W' = finrank Bool W :=
    ((pairEquivBlock M).submoduleMap W).finrank_eq.symm
  have hcodim_L := finrank_linear_image_codim_le_of_equiv
    (LinearEquiv.refl Bool _) (block3EquivFun M 0) L (block4Equiv3_surjective M) U.direction
  have hfin_B4 : finrank Bool (BitString (M * 4)) = M * 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfin_B3 : finrank Bool (Block3 M 0) = 3 * M := by simpa using finrank_block3 M 0
  rw [hfin_B4, hfin_B3] at hcodim_L
  have hpk_g4 : parityKillNumber (fun x => signVal (g4BlockMap h x)) =
      M * 4 - finrank Bool U.direction := by
    rw [parityKillNumber_eq_regularityCodim, ← hcodim, Fintype.card_fin]
  have hdimW_le : finrank Bool W ≤ M + 0 := by
    simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le W
  have hdir_le : finrank Bool U.direction ≤ M * 4 := by
    simpa [hfin_B4] using Submodule.finrank_le U.direction
  have hmap_le : finrank Bool (U.direction.map L) ≤ 3 * M := by
    simpa [hfin_B3] using Submodule.finrank_le (U.direction.map L)
  omega

private theorem g4_not_const_of_card_le_two (J : Finset (Fin 4)) (hJ : #J ≤ 2) (b : Fin 4 → Bool) :
    ∃ y₀ y₁ : Fin 4 → Bool,
      (∀ t ∈ J, y₀ t = b t) ∧ (∀ t ∈ J, y₁ t = b t) ∧ g4 y₀ = false ∧ g4 y₁ = true := by
  have hc_ge : 2 ≤ #Jᶜ := by
    have := Finset.card_compl_add_card J
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < #Jᶜ)
  let cand (u v : Bool) : Fin 4 → Bool := fun t => if t = p then u else if t = q then v else b t
  have h4false : ∀ p q : Fin 4, p ≠ q → ∀ b0 b1 b2 b3 : Bool,
      let f (u v : Bool) : Fin 4 → Bool := fun t =>
        if t = p then u else if t = q then v else
          match t with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      g4 (f false false) = false ∨ g4 (f false true) = false ∨
        g4 (f true false) = false ∨ g4 (f true true) = false := by decide
  have h4true : ∀ p q : Fin 4, p ≠ q → ∀ b0 b1 b2 b3 : Bool,
      let f (u v : Bool) : Fin 4 → Bool := fun t =>
        if t = p then u else if t = q then v else
          match t with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      g4 (f false false) = true ∨ g4 (f false true) = true ∨
        g4 (f true false) = true ∨ g4 (f true true) = true := by decide
  have hbm : ∀ t : Fin 4,
      (match t with | ⟨0, _⟩ => b 0 | ⟨1, _⟩ => b 1 | ⟨2, _⟩ => b 2 | ⟨3, _⟩ => b 3) = b t := by
    intro t; fin_cases t <;> rfl
  have hcand_eq (u v : Bool) :
      (fun t : Fin 4 => if t = p then u else if t = q then v else
        match t with | ⟨0, _⟩ => b 0 | ⟨1, _⟩ => b 1 | ⟨2, _⟩ => b 2 | ⟨3, _⟩ => b 3) =
      cand u v := funext fun t => by simp only [cand, hbm]
  have hf := h4false p q hpq (b 0) (b 1) (b 2) (b 3)
  have ht := h4true p q hpq (b 0) (b 1) (b 2) (b 3)
  dsimp only at hf ht
  rw [hcand_eq, hcand_eq, hcand_eq, hcand_eq] at hf ht
  have hagree (u v : Bool) : ∀ t ∈ J, cand u v t = b t := fun t htJ => by
    have htp : t ≠ p := fun h => Finset.mem_compl.mp hp (h ▸ htJ)
    have htq : t ≠ q := fun h => Finset.mem_compl.mp hq (h ▸ htJ)
    simp [cand, htp, htq]
  rcases hf with hf1 | hf2 | hf3 | hf4 <;> rcases ht with ht1 | ht2 | ht3 | ht4
  · exact ⟨cand false false, cand false false, hagree _ _, hagree _ _, hf1, ht1⟩
  · exact ⟨cand false false, cand false true, hagree _ _, hagree _ _, hf1, ht2⟩
  · exact ⟨cand false false, cand true false, hagree _ _, hagree _ _, hf1, ht3⟩
  · exact ⟨cand false false, cand true true, hagree _ _, hagree _ _, hf1, ht4⟩
  · exact ⟨cand false true, cand false false, hagree _ _, hagree _ _, hf2, ht1⟩
  · exact ⟨cand false true, cand false true, hagree _ _, hagree _ _, hf2, ht2⟩
  · exact ⟨cand false true, cand true false, hagree _ _, hagree _ _, hf2, ht3⟩
  · exact ⟨cand false true, cand true true, hagree _ _, hagree _ _, hf2, ht4⟩
  · exact ⟨cand true false, cand false false, hagree _ _, hagree _ _, hf3, ht1⟩
  · exact ⟨cand true false, cand false true, hagree _ _, hagree _ _, hf3, ht2⟩
  · exact ⟨cand true false, cand true false, hagree _ _, hagree _ _, hf3, ht3⟩
  · exact ⟨cand true false, cand true true, hagree _ _, hagree _ _, hf3, ht4⟩
  · exact ⟨cand true true, cand false false, hagree _ _, hagree _ _, hf4, ht1⟩
  · exact ⟨cand true true, cand false true, hagree _ _, hagree _ _, hf4, ht2⟩
  · exact ⟨cand true true, cand true false, hagree _ _, hagree _ _, hf4, ht3⟩
  · exact ⟨cand true true, cand true true, hagree _ _, hagree _ _, hf4, ht4⟩

/-- **Certificate complexity composition for `g4`**: `3 * C_min[h] ≤ C_min[h ∘ g4^M]`. -/
theorem minCertComplexity_g4BlockMap {M : ℕ} (h : BitString M → Bool) :
    3 * minCertComplexity (fun x => signVal (h x)) ≤
      minCertComplexity (fun x => signVal (g4BlockMap h x)) := by
  classical
  have hmem : Fintype.card (Fin (M * 4)) ∈
      { c : ℕ | ∃ (J : Finset (Fin (M * 4))) (b : BitString (M * 4)), #J = c ∧
        ∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
          y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
          signVal (g4BlockMap h x) = signVal (g4BlockMap h y) } := by
    refine ⟨Finset.univ, 0, Finset.card_univ, fun x y hx hy => ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] at hx hy
    have hx0 : x = 0 := funext fun i => mem_coordSubspace.mp hx i (by simp)
    have hy0 : y = 0 := funext fun i => mem_coordSubspace.mp hy i (by simp)
    simp [hx0, hy0]
  obtain ⟨J, b, hJ, hconst⟩ := Nat.sInf_mem ⟨_, hmem⟩
  let Ji : Fin M → Finset (Fin 4) := fun i => Finset.univ.filter fun j => finProdFinEquiv (i, j) ∈ J
  let S : Finset (Fin M) := Finset.univ.filter fun i => 3 ≤ #(Ji i)
  have hcard_sum : ∑ i : Fin M, #(Ji i) = #J := by
    have hpart : J = (Finset.univ : Finset (Fin M)).biUnion fun i =>
        (Ji i).map ⟨fun j => finProdFinEquiv (i, j),
          fun a b hab => (Prod.ext_iff.mp (finProdFinEquiv.injective hab)).2⟩ := by
      ext t
      rw [Finset.mem_biUnion]
      constructor
      · intro ht
        refine ⟨(finProdFinEquiv.symm t).1, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
        refine ⟨(finProdFinEquiv.symm t).2, ?_, finProdFinEquiv.apply_symm_apply t⟩
        simp only [Ji, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) = t :=
          finProdFinEquiv.apply_symm_apply t
        rwa [heq]
      · rintro ⟨i, _, ht⟩
        rw [Finset.mem_map] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        exact (Finset.mem_filter.mp hj).2
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => (Finset.card_map _).symm
    · intro i₁ _ i₂ _ hne s hs₁ hs₂ t ht
      obtain ⟨j₁, _, hj₁⟩ := Finset.mem_map.mp (hs₁ ht)
      obtain ⟨j₂, _, hj₂⟩ := Finset.mem_map.mp (hs₂ ht)
      have heq := finProdFinEquiv.injective (hj₁.trans hj₂.symm)
      exact absurd (Prod.ext_iff.mp heq).1 hne
  have h3S_le : 3 * #S ≤ #J := by
    calc
      3 * #S = ∑ _i ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, #(Ji i) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin M, #(Ji i) := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = #J := hcard_sum
  let b' : BitString M := fun i => g4 fun j => b (finProdFinEquiv (i, j))
  have hconst_h : ∀ w₁ w₂, w₁ ∈ AffineSubspace.mk' b' (coordSubspace Sᶜ) →
      w₂ ∈ AffineSubspace.mk' b' (coordSubspace Sᶜ) →
      signVal (h w₁) = signVal (h w₂) := by
    have hpre : ∀ w : BitString M, w ∈ AffineSubspace.mk' b' (coordSubspace Sᶜ) →
        ∃ x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ),
          (fun i => g4 fun j => x (finProdFinEquiv (i, j))) = w := by
      intro w hw
      rw [AffineSubspace.mem_mk', vsub_eq_sub] at hw
      have hchoice : ∀ i : Fin M, ∃ y : Fin 4 → Bool,
          (∀ j ∈ Ji i, y j = b (finProdFinEquiv (i, j))) ∧ g4 y = w i := by
        intro i
        by_cases hiS : i ∈ S
        · refine ⟨fun j => b (finProdFinEquiv (i, j)), fun _ _ => rfl, ?_⟩
          have hw_i := mem_coordSubspace.mp hw i (by simpa using hiS)
          have heq : (w - b') i = false ↔ w i = b' i := by
            rw [Pi.sub_apply]
            cases w i <;> cases b' i <;> decide
          exact (heq.mp hw_i).symm
        · have hlt : #(Ji i) ≤ 2 := by
            have := (Finset.mem_filter.not.mp hiS)
            simp only [Finset.mem_univ, true_and, not_le] at this
            omega
          obtain ⟨y₀, y₁, hy₀, hy₁, hg₀, hg₁⟩ :=
            g4_not_const_of_card_le_two (Ji i) hlt (fun j => b (finProdFinEquiv (i, j)))
          cases hwi : w i
          · exact ⟨y₀, hy₀, hg₀⟩
          · exact ⟨y₁, hy₁, hg₁⟩
      choose yi hyi_fix hyi_g4 using hchoice
      refine ⟨fun t => yi (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, ?_, ?_⟩
      · rw [AffineSubspace.mem_mk', vsub_eq_sub]
        intro t ht
        have htJ : t ∈ J := by simpa using ht
        let p := finProdFinEquiv.symm t
        have hp_eq : finProdFinEquiv p = t := finProdFinEquiv.apply_symm_apply t
        have hp_mem : p.2 ∈ Ji p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq ▸ htJ⟩
        have hfix := hyi_fix p.1 p.2 hp_mem
        rw [hp_eq] at hfix
        rw [Pi.sub_apply]
        cases h1 : yi p.1 p.2 <;> cases h2 : b t <;> simp_all <;> rfl
      · funext i
        have hrow : (fun j : Fin 4 =>
            yi (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
              (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = yi i := by
          funext j
          rw [finProdFinEquiv.symm_apply_apply]
        change g4 _ = w i
        rw [hrow]
        exact hyi_g4 i
    intro w₁ w₂ hw₁ hw₂
    obtain ⟨x₁, hx₁, hgx₁⟩ := hpre w₁ hw₁
    obtain ⟨x₂, hx₂, hgx₂⟩ := hpre w₂ hw₂
    have h1 : g4BlockMap h x₁ = h w₁ := by simp [g4BlockMap, hgx₁]
    have h2 : g4BlockMap h x₂ = h w₂ := by simp [g4BlockMap, hgx₂]
    rw [← h1, ← h2]
    exact hconst x₁ x₂ hx₁ hx₂
  have hc_le : minCertComplexity (fun x => signVal (h x)) ≤ #S :=
    minCertComplexity_le_of_subcube _ S b' hconst_h
  have hJ_eq : minCertComplexity (fun x => signVal (g4BlockMap h x)) = #J := by
    change sInf _ = #J
    refine (congrArg sInf ?_).trans hJ.symm
    ext c
    simp
  omega

private theorem minCertComplexity_g4Pow_zero :
    1 ≤ minCertComplexity (fun x => signVal (g4Pow 0 x)) := by
  have hne : ∀ (J : Finset (Fin (4 ^ 0))) (b : BitString (4 ^ 0)),
      (∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
        y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
        signVal (g4Pow 0 x) = signVal (g4Pow 0 y)) → 1 ≤ #J := by
    intro J b hconst
    by_contra h0
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJe
    have hmem0 : (0 : BitString (4 ^ 0)) ∈ AffineSubspace.mk' b (coordSubspace ∅ᶜ) := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      intro i hi
      simp only [Finset.compl_empty, Finset.mem_univ, not_true_eq_false] at hi
    have hmem1 : (fun _ => true : BitString (4 ^ 0)) ∈
        AffineSubspace.mk' b (coordSubspace ∅ᶜ) := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      intro i hi
      simp only [Finset.compl_empty, Finset.mem_univ, not_true_eq_false] at hi
    have heq := hconst 0 (fun _ => true) hmem0 hmem1
    norm_num [g4Pow, signVal] at heq
  have hmem : Fintype.card (Fin (4 ^ 0)) ∈
      { c : ℕ | ∃ (J : Finset (Fin (4 ^ 0))) (b : BitString (4 ^ 0)), #J = c ∧
        ∀ x y, x ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
          y ∈ AffineSubspace.mk' b (coordSubspace Jᶜ) →
          signVal (g4Pow 0 x) = signVal (g4Pow 0 y) } := by
    classical
    refine ⟨Finset.univ, 0, Finset.card_univ, fun x y hx hy => ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] at hx hy
    have hx0 : x = 0 := funext fun i =>
      mem_coordSubspace.mp hx i (by rw [Finset.compl_univ]; exact Finset.notMem_empty i)
    have hy0 : y = 0 := funext fun i =>
      mem_coordSubspace.mp hy i (by rw [Finset.compl_univ]; exact Finset.notMem_empty i)
    simp [hx0, hy0]
  obtain ⟨J, b, hJ, hconst⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hmin_eq : minCertComplexity (fun x => signVal (g4Pow 0 x)) = #J := by
    change sInf _ = #J
    refine (congrArg sInf ?_).trans hJ.symm
    ext c
    simp
  rw [hmin_eq]
  exact hne J b hconst

private theorem parityKillNumber_g4Pow_zero :
    1 ≤ parityKillNumber (fun x => signVal (g4Pow 0 x)) := by
  rw [parityKillNumber_eq_regularityCodim, le_regularityCodim_iff]
  intro U hUne hreg
  have hconst := (isSubspaceRegular_zero_iff_const _ hUne).mp hreg
  by_contra hlt
  have hdim : finrank Bool U.direction = 1 := by
    have hle : finrank Bool U.direction ≤ 1 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le U.direction
    rw [Fintype.card_fin] at hlt
    change ¬ 1 ≤ 1 - finrank Bool U.direction at hlt
    omega
  have hne_bot : U.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v, hv_dir, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_true : v 0 = true := by
    by_contra hfalse
    apply hv_ne
    funext i
    rw [Fin.eq_zero i]
    cases hv0 : v 0 with
    | false => rfl
    | true => exact absurd hv0 hfalse
  obtain ⟨α, hα⟩ := hUne
  have hαv : v +ᵥ α ∈ U := AffineSubspace.vadd_mem_of_mem_direction hv_dir hα
  have heq := hconst α hα (v +ᵥ α) hαv
  have hg : g4Pow 0 (v +ᵥ α) = !(g4Pow 0 α) := by
    change xor (v 0) (α 0) = !(α 0)
    rw [hv_true]
    cases α 0 <;> rfl
  rw [hg] at heq
  cases hα0 : g4Pow 0 α <;> rw [hα0] at heq <;> norm_num [signVal] at heq

/-- For every `k : ℕ`, `C_min[g4^{∘ k}] ≥ 3 ^ k` and `C_min^⊕[g4^{∘ k}] ≥ (3 ^ k + 1) / 2`. -/
theorem parityKillNumber_g4Pow (k : ℕ) :
    3 ^ k ≤ minCertComplexity (fun x => signVal (g4Pow k x)) ∧
      (3 ^ k + 1) / 2 ≤ parityKillNumber (fun x => signVal (g4Pow k x)) := by
  have h3_odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
  induction k with
  | zero => exact ⟨minCertComplexity_g4Pow_zero, parityKillNumber_g4Pow_zero⟩
  | succ k ih =>
    have hmin := minCertComplexity_g4BlockMap (g4Pow k)
    have hpk := parityKillNumber_g4BlockMap (g4Pow k)
    have hk_odd := h3_odd k
    constructor
    · change 3 ^ (k + 1) ≤ minCertComplexity (fun x => signVal (g4BlockMap (g4Pow k) x))
      rw [pow_succ']
      omega
    · change (3 ^ (k + 1) + 1) / 2 ≤
        parityKillNumber (fun x => signVal (g4BlockMap (g4Pow k) x))
      rw [pow_succ']
      omega

/-- **Lemma 31**: For every `0 < δ < 1 / 2`, there exists an explicit Boolean function `f` on
`n = 4 ^ k` variables such that `r(signVal ∘ f, δ) ≥ (1 / 6) * (log₂ (1 / δ)) ^ (log₂ 3)`. -/
theorem lemma31_explicit_power {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (n : ℕ) (f : BitString n → Bool),
      (1 / 6 : ℝ) * (Real.logb 2 (1 / δ)) ^ Real.logb 2 3 ≤
        (regularityCodim (fun x => signVal (f x)) δ : ℝ) := by
  have hinv_gt : 2 < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    linarith
  have hlog1 : 1 < Real.logb 2 (1 / δ) := by
    have hlt := Real.logb_lt_logb (b := (2 : ℝ)) (by norm_num) (by norm_num) hinv_gt
    rwa [Real.logb_self_eq_one (by norm_num)] at hlt
  have hlog2_pos : 0 < Real.logb 2 (Real.logb 2 (1 / δ)) :=
    Real.logb_pos (by norm_num) hlog1
  let k : ℕ := Nat.floor (Real.logb 2 (Real.logb 2 (1 / δ)))
  have hk_le : (k : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / δ)) := Nat.floor_le hlog2_pos.le
  have hk_lt : Real.logb 2 (Real.logb 2 (1 / δ)) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_le : ((2 : ℝ) ^ k) ≤ Real.logb 2 (1 / δ) := by
    have h1 : (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (1 / δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
    simpa [Real.rpow_natCast] using h1
  have h2k_lt : Real.logb 2 (1 / δ) < (2 : ℝ) ^ (k + 1) := by
    have h1 : (2 : ℝ) ^ Real.logb 2 (Real.logb 2 (1 / δ)) < (2 : ℝ) ^ ((k : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h1
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, ← pow_succ] at h1
    exact h1
  have h2k_pos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hexp_lt : ((2 ^ k - 1 : ℕ) : ℝ) < Real.logb 2 (1 / δ) := by
    have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub h2k_pos, Nat.cast_pow]
      norm_num
    linarith
  have hδ_lt : δ < ((2 : ℝ) ^ (2 ^ k - 1))⁻¹ := by
    have hpow_lt : (2 : ℝ) ^ (2 ^ k - 1) < 1 / δ := by
      have h1 : (2 : ℝ) ^ ((2 ^ k - 1 : ℕ) : ℝ) < (2 : ℝ) ^ Real.logb 2 (1 / δ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
      rwa [Real.rpow_natCast] at h1
    rw [lt_inv_comm₀ hδ0 (by positivity)]
    simpa [one_div] using hpow_lt
  have hreg_ge : parityKillNumber (fun x => signVal (g4Pow k x)) ≤
      regularityCodim (fun x => signVal (g4Pow k x)) δ := by
    rw [parityKillNumber_eq_regularityCodim, le_regularityCodim_iff]
    intro U hUne hreg
    have hreg0 := isSubspaceRegular_zero_of_mem_lowDegree (g4Pow k)
      (signVal_g4Pow_mem_lowDegree k) hUne hδ_lt hreg
    exact regularityCodim_le_of_isSubspaceRegular hUne hreg0
  have hpk_ge := (parityKillNumber_g4Pow k).2
  have hlb_nat : (3 ^ k + 1) / 2 ≤ regularityCodim (fun x => signVal (g4Pow k x)) δ :=
    hpk_ge.trans hreg_ge
  have hlb_real : ((3 : ℝ) ^ k) / 2 ≤ (regularityCodim (fun x => signVal (g4Pow k x)) δ : ℝ) := by
    have h1 : (3 : ℝ) ^ k ≤ 2 * (((3 ^ k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 ^ k ≤ 2 * ((3 ^ k + 1) / 2))
    have h2 : (((3 ^ k + 1) / 2 : ℕ) : ℝ) ≤
        (regularityCodim (fun x => signVal (g4Pow k x)) δ : ℝ) := by
      exact_mod_cast hlb_nat
    linarith
  have hpow3 : (1 / 3 : ℝ) * (Real.logb 2 (1 / δ)) ^ Real.logb 2 3 ≤ (3 : ℝ) ^ k := by
    have hbase : (1 / 2 : ℝ) * Real.logb 2 (1 / δ) ≤ (2 : ℝ) ^ k := by
      rw [pow_succ] at h2k_lt
      linarith
    have hlog_pos : 0 ≤ Real.logb 2 3 := (Real.logb_pos (by norm_num) (by norm_num)).le
    have hrpow : ((1 / 2 : ℝ) * Real.logb 2 (1 / δ)) ^ Real.logb 2 3 ≤
        ((2 : ℝ) ^ k) ^ Real.logb 2 3 :=
      Real.rpow_le_rpow (by positivity) hbase hlog_pos
    have hleft : ((1 / 2 : ℝ) * Real.logb 2 (1 / δ)) ^ Real.logb 2 3 =
        (1 / 3 : ℝ) * (Real.logb 2 (1 / δ)) ^ Real.logb 2 3 := by
      rw [Real.mul_rpow (by positivity) (by linarith)]
      have h2inv : (1 / 2 : ℝ) ^ Real.logb 2 3 = 1 / 3 := by
        rw [one_div, Real.inv_rpow (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), one_div]
      rw [h2inv]
    have hright : ((2 : ℝ) ^ k) ^ Real.logb 2 3 = (3 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
        Real.rpow_natCast]
    rw [← hleft, ← hright]
    exact hrpow
  refine ⟨4 ^ k, g4Pow k, ?_⟩
  linarith

end GadgetG4

end Papers.lipics_icalp_2023_83
