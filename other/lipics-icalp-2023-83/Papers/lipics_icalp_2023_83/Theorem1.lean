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
public import Papers.lipics_icalp_2023_83.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1: Upper Bound on Regularity Codimension for Bounded Low-Degree Functions

This module formalizes **Theorem 1** of Iyer and Whitmeyer (*Searching for Regularity in Bounded
Functions*, Section 3):

- `regConst`, `coeffC`, `theorem1LowerBound`: explicit constant `A = 64 e` and exponent sequence
  `C_0 = 0`, `C_d = C_{d-1} + 1 / d! < 2`;
- `theorem1_inductive`: inductive construction of an invertible `Bool`-linear transformation `M`,
  coordinate subset `I`, and shift `b ∈ span(Iᶜ)` such that `(f ∘ M)_{Iᶜ ← b}` is `δ`-regular and
  `|I| ≥ ⌊n^{1/d!} / (A^{C_{d-1} + 1} (log₂ (n / δ))^{C_d})⌋`;
- `theorem1_regularityCodim`: Theorem 1 (`r(f, δ) ≤ n - Ω(n^{1/d!} / (log (n / δ))^2)`).
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Cslib.BitString Finset Module
open scoped BigOperators

/-! ### Constants and exponents for Theorem 1 -/

section Constants

/-- Explicit multiplicative constant `64 * e` in the formalized Theorem 1 bound. -/
@[expose] noncomputable def regConst : ℝ :=
  64 * Real.exp 1

/-- Exponent sequence `C_d = ∑_{k=1}^d 1 / k!` (`C_0 = 0`, `C_d < 2`). -/
@[expose] noncomputable def coeffC : ℕ → ℝ
  | 0 => 0
  | d + 1 => coeffC d + 1 / ((d + 1).factorial : ℝ)

/-- Explicit dimension lower bound in Theorem 1. -/
@[expose] noncomputable def theorem1LowerBound (d n : ℕ) (δ : ℝ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / (d.factorial : ℝ)) /
    (regConst ^ (coeffC (d - 1) + 1) * (Real.logb 2 (n / δ)) ^ coeffC d)

theorem coeffC_nonneg (d : ℕ) : 0 ≤ coeffC d := by
  induction d with
  | zero => simp [coeffC]
  | succ d ih =>
    rw [coeffC]
    positivity

private theorem two_pow_le_succ_factorial (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ, Nat.factorial_succ]
    nlinarith

private theorem coeffC_le_two_sub (d : ℕ) (hd : 1 ≤ d) :
    coeffC d ≤ 2 - 1 / (2 : ℝ) ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · simp [coeffC]
      norm_num
    · have ih' := ih hd1
      have hfac_ge : (2 : ℝ) ^ d ≤ ((d + 1).factorial : ℝ) := by
        exact_mod_cast two_pow_le_succ_factorial d
      have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hinv : 1 / ((d + 1).factorial : ℝ) ≤ 1 / (2 : ℝ) ^ d :=
        one_div_le_one_div_of_le hpos_pow hfac_ge
      have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        calc
          (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1 + 1) := by congr 1; omega
          _ = 2 * (2 : ℝ) ^ (d - 1) := by rw [pow_succ]; ring
      have h2pow : 1 / (2 : ℝ) ^ (d - 1) = 2 * (1 / (2 : ℝ) ^ d) := by
        rw [hpow]
        field_simp
      rw [coeffC, Nat.add_sub_cancel]
      linarith

theorem coeffC_lt_two (d : ℕ) : coeffC d < 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [coeffC]
  · have h := coeffC_le_two_sub d hd
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (d - 1) := by positivity
    linarith

end Constants

/-! ### Subspace projection, lifting, and degree-splitting helpers -/

section SplittingAndLifting

private theorem signVal_add_bool (a b : Bool) : signVal (a + b) = signVal a * signVal b := by
  cases a <;> cases b <;>
    simp only [signVal, Bool.add_eq_xor, Bool.xor_false, Bool.xor_true] <;>
    norm_num

private theorem vecFourierCoeff_const_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {γ : ι → Bool} (hγ : γ ≠ 0) :
    vecFourierCoeff (fun _ => c) γ = 0 := by
  rw [vecFourierCoeff_eq_expect]
  have h1 : (𝔼 x : ι → Bool, c * vecChi γ x) = c * (𝔼 x : ι → Bool, vecChi γ x) := by
    rw [Finset.mul_expect]
  rw [h1]
  have hzero : (𝔼 x : ι → Bool, vecChi γ x) = 0 := by
    have hex : ∃ i₀ : ι, γ i₀ = true := by
      by_contra hnone
      apply hγ
      funext i
      exact Bool.eq_false_of_not_eq_true fun hi => hnone ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    let shift : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun x => x + Pi.single i₀ true
        invFun := fun x => x + Pi.single i₀ true
        left_inv := fun x => by simp [add_assoc, BitString.add_self]
        right_inv := fun x => by simp [add_assoc, BitString.add_self] }
    have hshift : (∑ x : ι → Bool, vecChi γ (shift x)) = ∑ x : ι → Bool, vecChi γ x :=
      Fintype.sum_equiv shift (fun x => vecChi γ (shift x)) (fun x => vecChi γ x) fun _ => rfl
    have hsum_neg : (∑ x : ι → Bool, vecChi γ x) = -(∑ x : ι → Bool, vecChi γ x) := by
      trans (∑ x : ι → Bool, vecChi γ (shift x))
      · exact hshift.symm
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        change vecChi γ (x + Pi.single i₀ true) = -vecChi γ x
        rw [vecChi_add_right, vecChi_eq_signVal γ (Pi.single i₀ true), dotProduct_single, hi₀,
          signVal_true]
        ring
    have hsum0 : (∑ x : ι → Bool, vecChi γ x) = 0 := by linarith
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hsum0, zero_div]
  rw [hzero, mul_zero]

private theorem vecFourierCoeff_sum_vecChi {m : ℕ} (S : Finset (BitString m))
    (c : BitString m → ℝ) (η' : BitString m) :
    vecFourierCoeff (fun y => ∑ η ∈ S, c η * vecChi η y) η' =
      if η' ∈ S then c η' else 0 := by
  rw [vecFourierCoeff_eq_expect]
  have hswap : (𝔼 y : BitString m, (∑ η ∈ S, c η * vecChi η y) * vecChi η' y) =
      ∑ η ∈ S, c η * (𝔼 y : BitString m, vecChi (η + η') y) := by
    rw [Finset.expect_eq_sum_div_card]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [vecChi_add_left]
    ring
  rw [hswap]
  have horth (η : BitString m) :
      (𝔼 y : BitString m, vecChi (η + η') y) = if η = η' then 1 else 0 := by
    by_cases heq : η = η'
    · subst heq
      simp [BitString.add_self]
    · simp only [heq, ↓reduceIte]
      have hne : η + η' ≠ 0 := fun h => heq (by
        have h1 := congrArg (· + η') h
        simpa [add_assoc, BitString.add_self] using h1)
      simpa [vecFourierCoeff_eq_expect] using vecFourierCoeff_const_eq_zero (1 : ℝ) hne
  have hsum_ite : ∑ η ∈ S, c η * (𝔼 y : BitString m, vecChi (η + η') y) =
      ∑ η ∈ S, (if η = η' then c η else 0) := by
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [horth η]
    split_ifs <;> ring
  rw [hsum_ite, Finset.sum_ite_eq']

private theorem card_weight_eq_choose {m D : ℕ} :
    #(Finset.univ.filter fun η : BitString m => weight η = D) = m.choose D := by
  classical
  let S := Finset.univ.filter fun η : BitString m => weight η = D
  change #S = m.choose D
  have hcard : m.choose D = #(Finset.powersetCard D (Finset.univ : Finset (Fin m))) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij (fun η _ => vecSupport η) ?_ ?_ ?_
  · intro η hη
    rw [Finset.mem_filter] at hη
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simpa [card_vecSupport] using hη.2⟩
  · intro η₁ _ η₂ _ h
    have := congrArg ofFinset h
    simpa using this
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    refine ⟨ofFinset A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, vecSupport_ofFinset A⟩
    rw [← card_vecSupport, vecSupport_ofFinset]
    exact hA.2

private theorem choose_le_pow {m D : ℕ} : (m.choose D : ℝ) ≤ (m : ℝ) ^ D := by
  have h : m.choose D ≤ m ^ D := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose m D
    have h2 := Nat.descFactorial_le_pow m D
    have hpos : 1 ≤ D.factorial := Nat.factorial_pos D
    nlinarith
  exact_mod_cast h

/-- Embed `BitString m` into `coordSubspace J` via `eJ : Fin m ≃ ↥J`. -/
private def embedFin {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J) :
    BitString m → BitString n :=
  fun y i => if h : i ∈ J then y (eJ.symm ⟨i, h⟩) else false

/-- Project `BitString n` onto `BitString m` along `eJ : Fin m ≃ ↥J`. -/
private def projFin {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J) :
    BitString n → BitString m :=
  fun x j => x (eJ j).1

private theorem embedFin_mem {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (y : BitString m) : embedFin J eJ y ∈ coordSubspace J := fun i hi => by
  simp [embedFin, hi]

private theorem projFin_embedFin {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (y : BitString m) : projFin J eJ (embedFin J eJ y) = y := by
  funext j
  simp [projFin, embedFin, (eJ j).2]

private theorem embedFin_projFin_piecewise {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (x b : BitString n) :
    J.piecewise x b = J.piecewise (embedFin J eJ (projFin J eJ x)) b := by
  funext i
  by_cases hi : i ∈ J
  · simp [embedFin, projFin, hi]
  · simp [hi]

private theorem embedFin_add {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (y₁ y₂ : BitString m) :
    embedFin J eJ (y₁ + y₂) = embedFin J eJ y₁ + embedFin J eJ y₂ := by
  funext i
  by_cases hi : i ∈ J
  · simp [embedFin, hi]
  · simp [embedFin, hi]
    rfl

private theorem embedFin_smul {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (c : Bool) (y : BitString m) :
    embedFin J eJ (c • y) = c • embedFin J eJ y := by
  funext i
  by_cases hi : i ∈ J
  · simp [embedFin, hi]
  · simp [embedFin, hi]
    cases c <;> rfl

private theorem weight_embedFin {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (η : BitString m) : weight (embedFin J eJ η) = weight η := by
  rw [← card_vecSupport, ← card_vecSupport]
  symm
  refine Finset.card_bij (fun j _ => (eJ j).1) ?_ ?_ ?_
  · intro j hj
    rw [mem_vecSupport] at hj ⊢
    simpa [embedFin, (eJ j).2] using hj
  · intro j₁ _ j₂ _ heq
    exact eJ.injective (Subtype.ext heq)
  · intro i hi
    rw [mem_vecSupport] at hi
    have hiJ : i ∈ J := by
      by_contra hnot
      simp [embedFin, hnot] at hi
    refine ⟨eJ.symm ⟨i, hiJ⟩, ?_, by simp⟩
    rw [mem_vecSupport]
    simpa [embedFin, hiJ] using hi

private theorem embedFin_inj {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J) :
    Function.Injective (embedFin J eJ) := by
  intro y₁ y₂ heq
  have := congrArg (projFin J eJ) heq
  simpa [projFin_embedFin] using this

private theorem embedFin_eq_zero_iff {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    {η : BitString m} : embedFin J eJ η = 0 ↔ η = 0 := by
  refine ⟨fun h => ?_, fun h => by
    subst h
    funext i
    by_cases hi : i ∈ J
    · simp [embedFin, hi]
    · simp [embedFin, hi]
      rfl⟩
  have h1 := congrArg (projFin J eJ) h
  rw [projFin_embedFin] at h1
  convert h1
  funext j
  simp [projFin, show (0 : Bool) = false from rfl]

private theorem vecFourierCoeff_comp_projFin {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (q : BitString m → ℝ) (γ : BitString n) :
    vecFourierCoeff (fun x => q (projFin J eJ x)) γ =
      if h : ∃ η : BitString m, embedFin J eJ η = γ then
        vecFourierCoeff q h.choose
      else 0 := by
  classical
  let e_split : BitString n ≃ BitString m × {z : BitString n // ∀ i, i ∈ J → z i = false} :=
    { toFun := fun x => (projFin J eJ x, ⟨fun i => if i ∈ J then false else x i,
        fun i hi => by simp [hi]⟩)
      invFun := fun p => embedFin J eJ p.1 + p.2.1
      left_inv := fun x => funext fun i => by
        by_cases hi : i ∈ J
        · simp [embedFin, projFin, hi]
          rfl
        · simp [embedFin, hi]
          rfl
      right_inv := fun p => Prod.ext (funext fun j => by
        simp [projFin, embedFin, (eJ j).2, p.2.2 (eJ j).1 (eJ j).2]
        cases p.1 j <;> rfl) (Subtype.ext <| funext fun i => by
        by_cases hi : i ∈ J
        · simp only [Pi.add_apply, embedFin, hi, ↓reduceDIte, p.2.2 i hi]
          rfl
        · simp [embedFin, hi]
          rfl) }
  have hchi_split : ∀ (η : BitString m) (z : {z : BitString n // ∀ i, i ∈ J → z i = false}),
      vecChi γ (embedFin J eJ η + z.1) =
        signVal (projFin J eJ γ ⬝ᵥ η) * signVal (γ ⬝ᵥ z.1) := fun η z => by
    rw [vecChi_eq_signVal, dotProduct_add, signVal_add_bool]
    congr 1
    congr 1
    rw [dotProduct, dotProduct]
    have hsub : ∑ i : Fin n, γ i * embedFin J eJ η i =
        ∑ i ∈ J, γ i * embedFin J eJ η i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi => ?_
      simp [embedFin, hi, show (false : Bool) = 0 from rfl]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun j _ => (eJ j).1) (fun j _ => (eJ j).2) ?_ ?_ ?_
    · intro j₁ _ j₂ _ heq; exact eJ.injective (Subtype.ext heq)
    · intro i hi
      exact ⟨eJ.symm ⟨i, hi⟩, Finset.mem_univ _, congrArg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)⟩
    · intro j _; simp [projFin, embedFin, (eJ j).2]
  have hsum_split :
      (∑ x : BitString n, q (projFin J eJ x) * vecChi γ x) =
        (∑ η : BitString m, q η * vecChi (projFin J eJ γ) η) *
          (∑ z : {z : BitString n // ∀ i, i ∈ J → z i = false}, signVal (γ ⬝ᵥ z.1)) := by
    rw [Fintype.sum_equiv e_split _ (fun p =>
        q (projFin J eJ (e_split.symm p)) * vecChi γ (e_split.symm p)) (fun _ => by simp)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ η : BitString m,
        (∑ z : {z : BitString n // ∀ i, i ∈ J → z i = false},
          q (projFin J eJ (e_split.symm (η, z))) * vecChi γ (e_split.symm (η, z))) =
        (q η * vecChi (projFin J eJ γ) η) *
          ∑ z : {z : BitString n // ∀ i, i ∈ J → z i = false}, signVal (γ ⬝ᵥ z.1) := by
      intro η
      have hproj : ∀ z : {z : BitString n // ∀ i, i ∈ J → z i = false},
          projFin J eJ (e_split.symm (η, z)) = η := fun z => by
        simpa [e_split] using congrArg Prod.fst (e_split.right_inv (η, z))
      simp_rw [hproj]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      change q η * vecChi γ (embedFin J eJ η + z.1) = _
      rw [hchi_split η z, vecChi_eq_signVal (projFin J eJ γ) η]
      ring
    simp_rw [hinner, ← Finset.sum_mul]
  let Z := {z : BitString n // ∀ i, i ∈ J → z i = false}
  have hcardZ : (Fintype.card (BitString m) : ℝ) * (Fintype.card Z : ℝ) =
      (Fintype.card (BitString n) : ℝ) := by
    have := Fintype.card_congr e_split
    rw [Fintype.card_prod] at this
    exact_mod_cast this.symm
  by_cases hγJ : γ ∈ coordSubspace J
  · have hex : ∃ η : BitString m, embedFin J eJ η = γ := ⟨projFin J eJ γ, funext fun i => by
      by_cases hi : i ∈ J
      · simp [embedFin, projFin, hi]
      · simp [embedFin, hi, mem_coordSubspace.mp hγJ i hi]⟩
    simp only [hex, ↓reduceDIte]
    have heq_eta : hex.choose = projFin J eJ γ := by
      apply embedFin_inj J eJ
      rw [hex.choose_spec]
      funext i
      by_cases hi : i ∈ J
      · simp [embedFin, projFin, hi]
      · simp [embedFin, hi, mem_coordSubspace.mp hγJ i hi]
    rw [heq_eta]
    have hZ_eq : ∀ z : Z, signVal (γ ⬝ᵥ z.1) = 1 := fun z => by
      have hdot0 : γ ⬝ᵥ z.1 = false := by
        rw [dotProduct]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ J
        · rw [z.2 i hi]; cases γ i <;> rfl
        · rw [mem_coordSubspace.mp hγJ i hi]; cases z.1 i <;> rfl
      rw [hdot0, signVal_false]
    have hsumZ : (∑ z : Z, signVal (γ ⬝ᵥ z.1)) = (Fintype.card Z : ℝ) := by
      simp [hZ_eq]
    rw [vecFourierCoeff_eq_expect, vecFourierCoeff_eq_expect, Finset.expect_eq_sum_div_card,
      Finset.expect_eq_sum_div_card, hsum_split, hsumZ]
    have hZ_ne : Nonempty Z := ⟨⟨0, fun _ _ => rfl⟩⟩
    have hm_pos : (0 : ℝ) < Fintype.card (BitString m) := by positivity
    have hZ_pos : (0 : ℝ) < Fintype.card Z :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hZ_ne)
    rw [Finset.card_univ, Finset.card_univ, ← hcardZ]
    field_simp
  · have hno : ¬ ∃ η : BitString m, embedFin J eJ η = γ := by
      rintro ⟨η, rfl⟩
      exact hγJ (embedFin_mem J eJ η)
    simp only [hno, ↓reduceDIte]
    have hz₀ : ∃ i₀, i₀ ∉ J ∧ γ i₀ = true := by
      rw [mem_coordSubspace] at hγJ
      push Not at hγJ
      obtain ⟨i₀, hi₀, hne⟩ := hγJ
      exact ⟨i₀, hi₀, Bool.eq_true_of_not_eq_false hne⟩
    obtain ⟨i₀, hi₀J, hγi₀⟩ := hz₀
    let z₀ : Z := ⟨Pi.single i₀ true, fun i hi => by
      have hne : i ≠ i₀ := fun h => hi₀J (h ▸ hi)
      simp [hne, show (0 : Bool) = false from rfl]⟩
    let shiftZ : Z ≃ Z :=
      { toFun := fun z => ⟨z.1 + z₀.1, fun i hi => by
          rw [Pi.add_apply, z.2 i hi, z₀.2 i hi]; rfl⟩
        invFun := fun z => ⟨z.1 + z₀.1, fun i hi => by
          rw [Pi.add_apply, z.2 i hi, z₀.2 i hi]; rfl⟩
        left_inv := fun z => Subtype.ext <| by simp [add_assoc, BitString.add_self]
        right_inv := fun z => Subtype.ext <| by simp [add_assoc, BitString.add_self] }
    have hdot_z₀ : γ ⬝ᵥ z₀.1 = true := by
      change γ ⬝ᵥ (Pi.single i₀ true : BitString n) = true
      rw [dotProduct_single, hγi₀]
    have hsumZ_zero : (∑ z : Z, signVal (γ ⬝ᵥ z.1)) = 0 := by
      have heq : (∑ z : Z, signVal (γ ⬝ᵥ z.1)) =
          ∑ z : Z, signVal (γ ⬝ᵥ (shiftZ z).1) :=
        (Fintype.sum_equiv shiftZ _ _ fun _ => rfl).symm
      have hneg : (∑ z : Z, signVal (γ ⬝ᵥ (shiftZ z).1)) =
          -(∑ z : Z, signVal (γ ⬝ᵥ z.1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        change signVal (γ ⬝ᵥ (z.1 + z₀.1)) = -signVal (γ ⬝ᵥ z.1)
        rw [dotProduct_add, hdot_z₀, signVal_add_bool, signVal_true]
        ring
      linarith
    rw [vecFourierCoeff_eq_expect, Finset.expect_eq_sum_div_card, hsum_split, hsumZ_zero,
      mul_zero, zero_div]

/-- Extend a `Bool`-linear equivalence on `BitString m` to `BitString n` fixing `Jᶜ`. -/
private def linearEquivExtend {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (M_sub : BitString m ≃ₗ[Bool] BitString m) :
    BitString n ≃ₗ[Bool] BitString n where
  toFun := fun x => embedFin J eJ (M_sub (projFin J eJ x)) +
    (fun i => if i ∈ J then false else x i)
  invFun := fun x => embedFin J eJ (M_sub.symm (projFin J eJ x)) +
    (fun i => if i ∈ J then false else x i)
  left_inv := fun x => funext fun i => by
    dsimp only
    have hproj : projFin J eJ (embedFin J eJ (M_sub (projFin J eJ x)) +
        fun i => if i ∈ J then false else x i) = M_sub (projFin J eJ x) := by
      funext j
      simp [projFin, embedFin, (eJ j).2]
      cases M_sub (projFin J eJ x) j <;> rfl
    rw [hproj, M_sub.symm_apply_apply]
    by_cases hi : i ∈ J
    · simp [embedFin, projFin, hi]
      cases x i <;> rfl
    · simp [embedFin, hi]
      cases x i <;> rfl
  right_inv := fun x => funext fun i => by
    dsimp only
    have hproj : projFin J eJ (embedFin J eJ (M_sub.symm (projFin J eJ x)) +
        fun i => if i ∈ J then false else x i) = M_sub.symm (projFin J eJ x) := by
      funext j
      simp [projFin, embedFin, (eJ j).2]
      cases M_sub.symm (projFin J eJ x) j <;> rfl
    rw [hproj, M_sub.apply_symm_apply]
    by_cases hi : i ∈ J
    · simp [embedFin, projFin, hi]
      cases x i <;> rfl
    · simp [embedFin, hi]
      cases x i <;> rfl
  map_add' := fun x y => funext fun i => by
    have hproj : projFin J eJ (x + y) = projFin J eJ x + projFin J eJ y := funext fun j => rfl
    rw [hproj, map_add, embedFin_add]
    by_cases hi : i ∈ J
    · simp [embedFin, hi, Pi.add_apply]
      cases M_sub (projFin J eJ x) (eJ.symm ⟨i, hi⟩) <;>
        cases M_sub (projFin J eJ y) (eJ.symm ⟨i, hi⟩) <;> rfl
    · simp [embedFin, hi, Pi.add_apply]
      cases x i <;> cases y i <;> rfl
  map_smul' := fun c x => funext fun i => by
    have hproj : projFin J eJ (c • x) = c • projFin J eJ x := funext fun j => rfl
    rw [hproj, map_smul, embedFin_smul]
    by_cases hi : i ∈ J
    · simp [embedFin, hi, Pi.smul_apply, smul_eq_mul]
      cases c <;> cases M_sub (projFin J eJ x) (eJ.symm ⟨i, hi⟩) <;> rfl
    · simp [embedFin, hi, Pi.smul_apply, smul_eq_mul]
      cases c <;> cases x i <;> rfl

private theorem linearEquivExtend_outside {n m : ℕ} (J : Finset (Fin n)) (eJ : Fin m ≃ ↥J)
    (M_sub : BitString m ≃ₗ[Bool] BitString m) (x : BitString n) {i : Fin n} (hi : i ∉ J) :
    linearEquivExtend J eJ M_sub x i = x i := by
  simp [linearEquivExtend, embedFin, hi]
  cases x i <;> rfl

private theorem mem_filter_coordSubspace_mp {n : ℕ} {S : Finset (Fin n)}
    {d : DecidablePred fun x : BitString n => ∀ i, i ∉ S → x i = false}
    {β : BitString n} (hβ : β ∈ @Finset.filter _ _ d Finset.univ) :
    β ∈ coordSubspace S :=
  ((@Finset.mem_filter (BitString n) _ d Finset.univ β).mp hβ).2

private theorem mem_filter_coordSubspace_mpr {n : ℕ} {S : Finset (Fin n)}
    {d : DecidablePred fun x : BitString n => ∀ i, i ∉ S → x i = false}
    {β : BitString n} (hβ : β ∈ coordSubspace S) :
    β ∈ @Finset.filter _ _ d Finset.univ :=
  (@Finset.mem_filter (BitString n) _ d Finset.univ β).mpr ⟨Finset.mem_univ β, hβ⟩

private theorem weight_add_of_disjoint' {n : ℕ} {β γ : BitString n}
    (hdisj : Disjoint (vecSupport β) (vecSupport γ)) :
    weight (β + γ) = weight β + weight γ := by
  have hu : symmDiff (vecSupport β) (vecSupport γ) = vecSupport β ∪ vecSupport γ := by
    ext i
    simp only [mem_symmDiff, Finset.mem_union]
    by_cases h1 : i ∈ vecSupport β
    · have h2 : i ∉ vecSupport γ := Finset.disjoint_left.mp hdisj h1
      simp only [h1, h2, not_false_eq_true, and_self, or_false, true_or]
    · by_cases h2 : i ∈ vecSupport γ <;> simp only [h1, h2, not_false_eq_true, and_self,
        false_and, or_false, or_true]
  rw [← card_vecSupport, vecSupport_add, hu, Finset.card_union_of_disjoint hdisj,
    card_vecSupport, card_vecSupport]

end SplittingAndLifting

/-! ### Theorem 1: Main Upper Bound on Regularity Codimension -/

section Theorem1

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

private theorem regConst_gt_128 : (128 : ℝ) < regConst := by
  rw [regConst]
  linarith [two_lt_exp_one]

private theorem theorem1_small_target_aux {n : ℕ} (f : BitString n → ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    IsSubspaceRegular (coordRestrict (fun x => f ((LinearEquiv.refl Bool (BitString n)) x))
      (∅ : Finset (Fin n))ᶜ 0) (⊤ : AffineSubspace Bool (BitString n)) δ := by
  rw [isSubspaceRegular_top_iff]
  intro γ hγ
  have hconst : coordRestrict (fun x => f ((LinearEquiv.refl Bool (BitString n)) x))
      (∅ : Finset (Fin n))ᶜ 0 = fun _ => f 0 := by
    funext x
    rw [coordRestrict_apply, compl_compl, Finset.piecewise_empty]
    rfl
  rw [hconst, vecFourierCoeff_const_eq_zero (f 0) hγ, abs_zero]
  exact hδ0.le

private theorem theorem1_inductive_aux : ∀ (d : ℕ), 1 ≤ d →
    ∀ {n : ℕ}, 2 ≤ n → ∀ (f : BitString n → ℝ), totalDegree f ≤ d →
      (∀ x, |f x| ≤ 1) → ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      ∃ (M : BitString n ≃ₗ[Bool] BitString n) (I : Finset (Fin n)) (b : BitString n),
        b ∈ coordSubspace Iᶜ ∧
        IsSubspaceRegular (coordRestrict (fun x => f (M x)) Iᶜ b)
          (⊤ : AffineSubspace Bool (BitString n)) δ ∧
        Nat.floor (theorem1LowerBound d n δ) ≤ #I := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    intro n hn f hdeg hf δ hδ0 hδ1
    let D := d + 1
    change ∃ (M : BitString n ≃ₗ[Bool] BitString n) (I : Finset (Fin n)) (b : BitString n),
      b ∈ coordSubspace Iᶜ ∧
      IsSubspaceRegular (coordRestrict (fun x => f (M x)) Iᶜ b)
        (⊤ : AffineSubspace Bool (BitString n)) δ ∧
      Nat.floor (theorem1LowerBound D n δ) ≤ #I
    let L : ℝ := Real.logb 2 ((n : ℝ) / δ)
    have hL_gt1 : 1 < L := by
      have h2_lt : (2 : ℝ) < (n : ℝ) / δ := by
        rw [lt_div_iff₀ hδ0]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      conv_lhs => rw [← h1]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) h2_lt
    have hL_pos : 0 < L := by linarith
    have hA_gt1 : 1 < regConst := by linarith [regConst_gt_128]
    by_cases hsmall : theorem1LowerBound D n δ < 1
    · refine ⟨LinearEquiv.refl Bool (BitString n), ∅, 0, (coordSubspace _).zero_mem,
        theorem1_small_target_aux f hδ0, ?_⟩
      rw [Nat.floor_eq_zero.mpr hsmall]
      exact Nat.zero_le _
    · have hxt_ge1 : 1 ≤ theorem1LowerBound D n δ := not_lt.mp hsmall
      have hdenom_pos : 0 < regConst ^ (coeffC (D - 1) + 1) * L ^ coeffC D := by
        positivity
      have hpow_le : regConst ^ (coeffC (D - 1) + 1) * L ^ coeffC D ≤
          (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) := by
        rwa [theorem1LowerBound, le_div_iff₀ hdenom_pos, one_mul] at hxt_ge1
      have hA_le_pow : regConst ≤ regConst ^ (coeffC (D - 1) + 1) := by
        have h1_le : 1 ≤ coeffC (D - 1) + 1 := by linarith [coeffC_nonneg (D - 1)]
        simpa using Real.rpow_le_rpow_of_exponent_le hA_gt1.le h1_le
      have hL_le_pow : 1 ≤ L ^ coeffC D :=
        Real.one_le_rpow hL_gt1.le (coeffC_nonneg D)
      have hn_rpow_geA : regConst ≤ (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) := by
        nlinarith
      have hn_ge_powfac : regConst ^ D.factorial ≤ (n : ℝ) := by
        have hfac_pos : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr (Nat.factorial_pos D)
        have h := Real.rpow_le_rpow (by linarith [regConst_gt_128]) hn_rpow_geA hfac_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hfac_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h
        exact h
      have hn_gt_128 : (128 : ℝ) < n := by
        have h128 : regConst ≤ regConst ^ D.factorial := by
          calc
            regConst = regConst ^ 1 := (pow_one _).symm
            _ ≤ regConst ^ D.factorial := pow_le_pow_right₀ hA_gt1.le (Nat.factorial_pos D)
        linarith [regConst_gt_128]
      have hn_ge_129 : 129 ≤ n := by
        by_contra hlt
        have h128 : n ≤ 128 := by omega
        have : (n : ℝ) ≤ 128 := by exact_mod_cast h128
        linarith
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · -- Base case: d = 0, so D = 1
        obtain ⟨M, J, b, hb_mem, hJ_lb, hdeg_g, hsmall_g⟩ :=
          lemma19_fourier_small (n := n) (d := 1) le_rfl (by omega) f hdeg hf hδ0 hδ1
        refine ⟨M, J, b, hb_mem, ?_, ?_⟩
        · rw [isSubspaceRegular_top_iff]
          intro γ hγ
          have hwt_pos : 1 ≤ weight γ := by
            by_contra h0
            apply hγ
            have hwt0 : #(vecSupport γ) = 0 := by
              simpa using Nat.lt_one_iff.mp (Nat.not_le.mp h0)
            rw [Finset.card_eq_zero] at hwt0
            simpa [hwt0] using (ofFinset_vecSupport γ).symm
          rcases eq_or_lt_of_le hwt_pos with hwt1 | hwt_gt1
          · exact hsmall_g γ hwt1.symm
          · rw [(totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg_g) γ hwt_gt1, abs_zero]
            exact hδ0.le
        · refine le_trans (Nat.floor_mono ?_) hJ_lb
          have h5_le : 5 / δ ≤ ((n : ℝ) / δ) ^ (2 : ℕ) := by
            have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
            have hnd : 1 ≤ (n : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith
            calc
              5 / δ ≤ (n : ℝ) / δ := div_le_div_of_nonneg_right hn5 hδ0.le
              _ = ((n : ℝ) / δ) * 1 := by ring
              _ ≤ ((n : ℝ) / δ) * ((n : ℝ) / δ) :=
                mul_le_mul_of_nonneg_left hnd (by positivity)
              _ = ((n : ℝ) / δ) ^ (2 : ℕ) := by ring
          have hlog_le : Real.logb 2 (5 / δ) ≤ 2 * L := by
            have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h5_le
            rw [Real.logb_pow] at h
            simpa [L] using h
          have hlog5_pos : 0 < Real.logb 2 (5 / δ) :=
            Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hδ0]; linarith)
          have hdiv_le : (n : ℝ) / (2 * L) ≤ (n : ℝ) / Real.logb 2 (5 / δ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlog5_pos hlog_le
          have hlb_eq : theorem1LowerBound (0 + 1) n δ =
              (n : ℝ) / (64 * Real.exp 1 * L) := by
            simp [theorem1LowerBound, regConst, coeffC, L]
          rw [hlb_eq, Nat.cast_one, div_one, Real.rpow_one]
          have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
          calc
            (n : ℝ) / (64 * Real.exp 1 * L)
              ≤ (n : ℝ) / (16 * Real.exp 1 * L) := by
                refine div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) ?_
                nlinarith
            _ = ((1 : ℝ) / (8 * Real.exp 1)) * ((n : ℝ) / (2 * L)) := by ring
            _ ≤ ((1 : ℝ) / (8 * Real.exp 1)) * ((n : ℝ) / Real.logb 2 (5 / δ)) :=
                mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      · -- Inductive step: D = d + 1 ≥ 2, d ≥ 1
        have hD_ge2 : 2 ≤ D := by omega
        have hD_le_fac : D ≤ D.factorial := Nat.self_le_factorial D
        have hD_le_n : D ≤ n := by
          have h2pow : (D : ℝ) ≤ (2 : ℝ) ^ D := by
            exact_mod_cast Nat.lt_two_pow_self.le
          have h2_le_A : (2 : ℝ) ^ D ≤ regConst ^ D :=
            pow_le_pow_left₀ (by norm_num) (by linarith [regConst_gt_128]) D
          have hA_pow : regConst ^ D ≤ regConst ^ D.factorial :=
            pow_le_pow_right₀ hA_gt1.le hD_le_fac
          have hDn : (D : ℝ) ≤ n := h2pow.trans (h2_le_A.trans (hA_pow.trans hn_ge_powfac))
          exact_mod_cast hDn
        let τ : ℝ := δ / (3 * (n : ℝ) ^ D)
        have hτ0 : 0 < τ := by positivity
        have hτ1 : τ < 1 := by
          rw [div_lt_one (by positivity)]
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ D := one_le_pow₀ hn1
          linarith
        obtain ⟨M₁, J, b₁, hb₁_mem, hJ_lb, hdeg_g, hsmall_g⟩ :=
          lemma19_fourier_small (n := n) (d := D) (by omega) hD_le_n f hdeg hf hτ0 hτ1
        have h5τ_le : 5 / τ ≤ ((n : ℝ) / δ) ^ (D + 1) := by
          have h5τ_eq : 5 / τ = 15 * (n : ℝ) ^ D / δ := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have hδne : δ ≠ 0 := hδ0.ne'
            dsimp only [τ]
            field_simp
            ring
          rw [h5τ_eq, div_pow, pow_succ]
          have h15_le : (15 : ℝ) ≤ n := by exact_mod_cast (by omega : 15 ≤ n)
          have hδD : δ ^ D ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
          rw [div_le_div_iff₀ hδ0 (by positivity)]
          calc
            15 * (n : ℝ) ^ D * (δ ^ D * δ) ≤ n * (n : ℝ) ^ D * (1 * δ) := by
              gcongr
            _ = (n : ℝ) ^ D * n * δ := by ring
        have hlogτ_le : Real.logb 2 (5 / τ) ≤ ((D + 1 : ℕ) : ℝ) * L := by
          have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h5τ_le
          rw [Real.logb_pow] at h
          simpa [L] using h
        have hlogτ_pos : 0 < Real.logb 2 (5 / τ) :=
          Real.logb_pos (by norm_num) (by
            have : (1 : ℝ) < 5 / τ := by rw [lt_div_iff₀ hτ0]; linarith
            exact this)
        have hD1_le_2pow : ((D + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ D := by
          exact_mod_cast (Nat.lt_two_pow_self : D < 2 ^ D)
        have hD1_rpow : ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / D) ≤ 2 := by
          have hD_pos : (0 : ℝ) < D := by positivity
          calc
            ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / D) ≤ ((2 : ℝ) ^ D) ^ ((1 : ℝ) / D) :=
              Real.rpow_le_rpow (by positivity) hD1_le_2pow (by positivity)
            _ = 2 := by
              rw [← Real.rpow_natCast 2 D, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel hD_pos.ne', Real.rpow_one]
        have hnL_ge : regConst ^ D ≤ (n : ℝ) / L := by
          have hfac_pos : (0 : ℝ) < D.factorial := Nat.cast_pos.mpr (Nat.factorial_pos D)
          have hpow_n : regConst ^ ((D.factorial : ℝ) * (coeffC d + 1)) *
              L ^ ((D.factorial : ℝ) * coeffC d + 1) ≤ (n : ℝ) := by
            have h := Real.rpow_le_rpow (by positivity) hpow_le hfac_pos.le
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hfac_pos.ne', Real.rpow_one] at h
            have hexp_A : (coeffC (D - 1) + 1) * (D.factorial : ℝ) =
                (D.factorial : ℝ) * (coeffC d + 1) := by
              simp [D, mul_comm]
            have hexp_L : coeffC D * (D.factorial : ℝ) =
                (D.factorial : ℝ) * coeffC d + 1 := by
              rw [show coeffC D = coeffC d + 1 / (D.factorial : ℝ) from rfl, add_mul,
                one_div_mul_cancel hfac_pos.ne', mul_comm (coeffC d) _]
            rwa [hexp_A, hexp_L] at h
          have hpow_fac_C : (D.factorial : ℝ) * coeffC D = (D.factorial : ℝ) * coeffC d + 1 := by
            rw [show coeffC D = coeffC d + 1 / (D.factorial : ℝ) from rfl, mul_add,
              mul_one_div_cancel hfac_pos.ne']
          have hL_pow_ge : L ≤ L ^ ((D.factorial : ℝ) * coeffC D) := by
            rw [hpow_fac_C, Real.rpow_add hL_pos, Real.rpow_one]
            exact le_mul_of_one_le_left hL_pos.le
              (Real.one_le_rpow hL_gt1.le (mul_nonneg hfac_pos.le (coeffC_nonneg d)))
          have h1 : regConst ^ D ≤ regConst ^ ((D.factorial : ℝ) * (coeffC d + 1)) := by
            have hle_exp : (D : ℝ) ≤ (D.factorial : ℝ) * (coeffC d + 1) := by
              have hD_le : (D : ℝ) ≤ D.factorial := by exact_mod_cast hD_le_fac
              have h1 : 1 ≤ coeffC d + 1 := by linarith [coeffC_nonneg d]
              nlinarith
            rw [← Real.rpow_natCast regConst D]
            exact Real.rpow_le_rpow_of_exponent_le hA_gt1.le hle_exp
          have hmul : regConst ^ D * L ≤ (n : ℝ) := by
            calc
              regConst ^ D * L
                ≤ regConst ^ ((D.factorial : ℝ) * (coeffC d + 1)) *
                    L ^ ((D.factorial : ℝ) * coeffC D) :=
                  mul_le_mul h1 hL_pow_ge hL_pos.le (by positivity)
              _ = regConst ^ ((D.factorial : ℝ) * (coeffC d + 1)) *
                    L ^ ((D.factorial : ℝ) * coeffC d + 1) := by rw [hpow_fac_C]
              _ ≤ (n : ℝ) := hpow_n
          exact (le_div_iff₀ hL_pos).mpr hmul
        have hnL_rpow_ge : regConst ≤ ((n : ℝ) / L) ^ ((1 : ℝ) / D) := by
          have hD_pos : (0 : ℝ) < D := by positivity
          have h := Real.rpow_le_rpow (by positivity) hnL_ge (by positivity : (0 : ℝ) ≤ (1 : ℝ) / D)
          rw [← Real.rpow_natCast regConst D, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hD_pos.ne', Real.rpow_one] at h
          exact h
        have hJ_real_lb : (1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) ≤
            (D : ℝ) / (8 * Real.exp 1) * ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / D) := by
          have hdiv1 : (n : ℝ) / (((D + 1 : ℕ) : ℝ) * L) ≤ (n : ℝ) / Real.logb 2 (5 / τ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) hlogτ_pos hlogτ_le
          have hrpow1 : ((n : ℝ) / (((D + 1 : ℕ) : ℝ) * L)) ^ ((1 : ℝ) / D) ≤
              ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / D) :=
            Real.rpow_le_rpow (by positivity) hdiv1 (by positivity)
          have hsplit : ((n : ℝ) / (((D + 1 : ℕ) : ℝ) * L)) ^ ((1 : ℝ) / D) =
              ((n : ℝ) / L) ^ ((1 : ℝ) / D) / ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / D) := by
            rw [show (n : ℝ) / (((D + 1 : ℕ) : ℝ) * L) = ((n : ℝ) / L) / ((D + 1 : ℕ) : ℝ) by
              ring, Real.div_rpow (by positivity) (by positivity)]
          have hD_real : (2 : ℝ) ≤ D := by exact_mod_cast hD_ge2
          have hge_half : ((n : ℝ) / L) ^ ((1 : ℝ) / D) / 2 ≤
              ((n : ℝ) / L) ^ ((1 : ℝ) / D) / ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / D) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hD1_rpow
          calc
            (1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D)
              = (2 / (8 * Real.exp 1)) * (((n : ℝ) / L) ^ ((1 : ℝ) / D) / 2) := by ring
            _ ≤ ((D : ℝ) / (8 * Real.exp 1)) *
                  (((n : ℝ) / L) ^ ((1 : ℝ) / D) / ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / D)) := by
                refine mul_le_mul (div_le_div_of_nonneg_right hD_real (by positivity)) hge_half
                  (by positivity) (by positivity)
            _ = (D : ℝ) / (8 * Real.exp 1) *
                  ((n : ℝ) / (((D + 1 : ℕ) : ℝ) * L)) ^ ((1 : ℝ) / D) := by rw [← hsplit]
            _ ≤ (D : ℝ) / (8 * Real.exp 1) *
                  ((n : ℝ) / Real.logb 2 (5 / τ)) ^ ((1 : ℝ) / D) :=
                mul_le_mul_of_nonneg_left hrpow1 (by positivity)
        have hge8 : 8 ≤ (1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) := by
          have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
          calc
            (8 : ℝ) = (1 / (8 * Real.exp 1)) * regConst := by
              rw [regConst]; field_simp; ring
            _ ≤ (1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) :=
              mul_le_mul_of_nonneg_left hnL_rpow_ge (by positivity)
        have hJ_half : (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) ≤ (#J : ℝ) := by
          have hfl : (Nat.floor ((1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D)) : ℝ) ≤
              #J := by
            exact_mod_cast (Nat.floor_mono hJ_real_lb).trans hJ_lb
          have hlt := Nat.lt_floor_add_one ((1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D))
          let X : ℝ := (1 / (8 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D)
          have hhalf : (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) = X / 2 := by
            dsimp only [X]; ring
          rw [hhalf]
          have hX8 : 8 ≤ X := hge8
          have hlt' : X < (#J : ℝ) + 1 := lt_of_lt_of_le hlt (by linarith)
          linarith
        -- Trim J to J_trim of size m = min #J (n / 3)
        let m : ℕ := min #J (n / 3)
        have hm_le_J : m ≤ #J := min_le_left _ _
        have hm_le_n3 : m ≤ n / 3 := min_le_right _ _
        have h3m_le_n : 3 * m ≤ n := by omega
        obtain ⟨J_trim, hJtrim_sub, hm_card⟩ := Finset.exists_subset_card_eq hm_le_J
        have hm_real_lb : (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) ≤ (m : ℝ) := by
          by_cases hm_eq : #J ≤ n / 3
          · have : m = #J := min_eq_left hm_eq
            simpa [this] using hJ_half
          · have hm_val : m = n / 3 := min_eq_right (le_of_not_ge hm_eq)
            have hn3_lb : (n : ℝ) / 3 - 1 ≤ (m : ℝ) := by
              rw [hm_val]
              have hmod : n < 3 * (n / 3) + 3 := by omega
              have : (n : ℝ) < 3 * ((n / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hmod
              linarith
            have hpow_le_nL : ((n : ℝ) / L) ^ ((1 : ℝ) / D) ≤ (n : ℝ) / L := by
              have hnL_ge1 : 1 ≤ (n : ℝ) / L := by
                have hA1 : 1 ≤ regConst ^ D := one_le_pow₀ hA_gt1.le
                linarith
              have hD_pos : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
              simpa using Real.rpow_le_rpow_of_exponent_le hnL_ge1
                (div_le_one_of_le₀ hD_pos (by positivity))
            have hexp_ge2 : 2 < Real.exp 1 := two_lt_exp_one
            have h16e_gt : 32 < 16 * Real.exp 1 := by linarith
            have hn129 : (129 : ℝ) ≤ n := by exact_mod_cast hn_ge_129
            have hrhs_le : (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) ≤
                (n : ℝ) / 32 := by
              calc
                (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D)
                  ≤ (1 / 32) * ((n : ℝ) / L) := by
                    refine mul_le_mul (one_div_le_one_div_of_le (by norm_num) h16e_gt.le)
                      hpow_le_nL (by positivity) (by positivity)
                _ ≤ (1 / 32) * (n : ℝ) := by
                    refine mul_le_mul_of_nonneg_left
                      (div_le_self (Nat.cast_nonneg n) hL_gt1.le) (by positivity)
                _ = (n : ℝ) / 32 := by ring
            linarith
        have hm_ge4 : 4 ≤ m := by
          have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
          have h4_le : (4 : ℝ) ≤ (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) := by
            calc
              (4 : ℝ) = (1 / (16 * Real.exp 1)) * regConst := by
                rw [regConst]; field_simp; ring
              _ ≤ (1 / (16 * Real.exp 1)) * ((n : ℝ) / L) ^ ((1 : ℝ) / D) :=
                mul_le_mul_of_nonneg_left hnL_rpow_ge (by positivity)
          have h4m : (4 : ℝ) ≤ m := h4_le.trans hm_real_lb
          exact_mod_cast h4m
        -- Construct eJ, restrict g to J_trim, pull back to p : BitString m → ℝ
        let eJ : Fin m ≃ ↥J_trim :=
          (Equiv.cast (congrArg Fin hm_card.symm)).trans (Finset.equivFin J_trim).symm
        let g_trim : BitString n → ℝ := coordRestrict (fun x => f (M₁ x)) J_trimᶜ b₁
        have hb₁_trim : b₁ ∈ coordSubspace J_trimᶜ := fun i hi =>
          mem_coordSubspace.mp hb₁_mem i fun h => hi (by
            rw [Finset.mem_compl] at h ⊢
            exact fun ht => h (hJtrim_sub ht))
        have hg_trim_eq : g_trim = coordRestrict (coordRestrict (fun x => f (M₁ x)) Jᶜ b₁)
            (J \ J_trim) 0 := by
          funext x
          dsimp only [g_trim]
          rw [coordRestrict_apply, coordRestrict_apply, coordRestrict_apply]
          congr 2
          funext i
          by_cases hiJ : i ∈ J
          · by_cases hiT : i ∈ J_trim
            · have hiTc : i ∈ J_trimᶜᶜ := by simpa using hiT
              have hiJc : i ∈ Jᶜᶜ := by simpa using hiJ
              have hid : i ∉ J \ J_trim := by simp [hiT]
              rw [Finset.piecewise_eq_of_mem _ _ _ hiTc, Finset.piecewise_eq_of_mem _ _ _ hiJc,
                Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.mpr hid)]
            · have hiTc : i ∉ J_trimᶜᶜ := by simpa using hiT
              have hiJc : i ∈ Jᶜᶜ := by simpa using hiJ
              have hid : i ∈ J \ J_trim := Finset.mem_sdiff.mpr ⟨hiJ, hiT⟩
              have hb1i : b₁ i = false := mem_coordSubspace.mp hb₁_mem i (by simpa using hiJ)
              rw [Finset.piecewise_eq_of_notMem _ _ _ hiTc, Finset.piecewise_eq_of_mem _ _ _ hiJc,
                Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.not.mpr (not_not.mpr hid)),
                hb1i]
              rfl
          · have hiTc : i ∉ J_trimᶜᶜ := fun h => hiJ (hJtrim_sub (by simpa using h))
            have hiJc : i ∉ Jᶜᶜ := by simpa using hiJ
            rw [Finset.piecewise_eq_of_notMem _ _ _ hiTc, Finset.piecewise_eq_of_notMem _ _ _ hiJc]
        let p : BitString m → ℝ := fun y => g_trim (embedFin J_trim eJ y)
        have hp_abs : ∀ y : BitString m, |p y| ≤ 1 := fun y => hf _
        have hg_trim_comp : ∀ x : BitString n, g_trim x = p (projFin J_trim eJ x) := fun x => by
          dsimp only [p, g_trim]
          rw [coordRestrict_apply, coordRestrict_apply, compl_compl, embedFin_projFin_piecewise]
        have hp_coeff : ∀ η : BitString m,
            vecFourierCoeff p η = vecFourierCoeff g_trim (embedFin J_trim eJ η) := fun η => by
          have heq := vecFourierCoeff_comp_projFin J_trim eJ p (embedFin J_trim eJ η)
          have hex : ∃ η' : BitString m, embedFin J_trim eJ η' = embedFin J_trim eJ η := ⟨η, rfl⟩
          simp only [hex, ↓reduceDIte] at heq
          have hchoose : hex.choose = η := embedFin_inj J_trim eJ hex.choose_spec
          rw [hchoose] at heq
          have hfn : (fun x => p (projFin J_trim eJ x)) = g_trim := funext fun x =>
            (hg_trim_comp x).symm
          rw [← hfn]
          exact heq.symm
        have hp_deg : totalDegree p ≤ D := by
          rw [totalDegree_le_iff_vecFourierCoeff_eq_zero]
          intro η hη
          rw [hp_coeff, hg_trim_eq]
          have hdeg_trim : totalDegree (coordRestrict (coordRestrict (fun x => f (M₁ x)) Jᶜ b₁)
              (J \ J_trim) 0) ≤ D := (totalDegree_coordRestrict_le _ _ _).trans hdeg_g
          exact (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg_trim) _
            (by simpa [weight_embedFin] using hη)
        have hp_small : ∀ η : BitString m, weight η = D → |vecFourierCoeff p η| ≤ τ := by
          intro η hη
          rw [hp_coeff, hg_trim_eq]
          have hγ_sub : embedFin J_trim eJ η ∈ coordSubspace J_trim :=
            embedFin_mem J_trim eJ η
          have hγ_sdiffc : embedFin J_trim eJ η ∈ coordSubspace (J \ J_trim)ᶜ := by
            rw [mem_coordSubspace_iff_vecSupport_subset]
            exact (mem_coordSubspace_iff_vecSupport_subset.mp hγ_sub).trans
              (Finset.subset_compl_iff_disjoint_left.mpr Finset.sdiff_disjoint)
          rw [vecFourierCoeff_coordRestrict _ (J \ J_trim) 0 hγ_sdiffc]
          refine le_trans (le_of_eq (congrArg (abs : ℝ → ℝ)
            (a₂ := vecFourierCoeff (coordRestrict (fun x => f (M₁ x)) Jᶜ b₁)
              (embedFin J_trim eJ η)) ?_)) ?_
          · trans vecFourierCoeff (coordRestrict (fun x => f (M₁ x)) Jᶜ b₁)
                ((0 : BitString n) + embedFin J_trim eJ η) * vecChi (0 : BitString n) 0
            · refine Finset.sum_eq_single_of_mem (0 : BitString n)
                (mem_filter_coordSubspace_mpr (coordSubspace (J \ J_trim)).zero_mem)
                fun β hβ hne => ?_
              have hβ_mem : β ∈ coordSubspace (J \ J_trim) := mem_filter_coordSubspace_mp hβ
              have hdisj : Disjoint (vecSupport β) (vecSupport (embedFin J_trim eJ η)) :=
                disjoint_compl_right.mono (mem_coordSubspace_iff_vecSupport_subset.mp hβ_mem)
                  (mem_coordSubspace_iff_vecSupport_subset.mp hγ_sdiffc)
              have hwt_sum : weight (β + embedFin J_trim eJ η) =
                  weight β + weight (embedFin J_trim eJ η) := weight_add_of_disjoint' hdisj
              have hβ_pos : 1 ≤ weight β := by
                by_contra h0
                apply hne
                have hwt0 : #(vecSupport β) = 0 := by
                  simpa using Nat.lt_one_iff.mp (Nat.not_le.mp h0)
                rw [Finset.card_eq_zero] at hwt0
                simpa [hwt0] using (ofFinset_vecSupport β).symm
              have hwt_emb : weight (embedFin J_trim eJ η) = D :=
                (weight_embedFin J_trim eJ η).trans hη
              rw [(totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hdeg_g) _ (by omega), zero_mul]
            · rw [zero_add, vecChi_zero, mul_one]
          · exact hsmall_g (embedFin J_trim eJ η) ((weight_embedFin J_trim eJ η).trans hη)
        -- Split p = p_lt + p_eq
        let S_D : Finset (BitString m) := Finset.univ.filter fun η : BitString m => weight η = D
        let p_eq : BitString m → ℝ := fun y => ∑ η ∈ S_D, vecFourierCoeff p η * vecChi η y
        let p_lt : BitString m → ℝ := fun y => p y - p_eq y
        have hp_eq_coeff : ∀ η' : BitString m,
            vecFourierCoeff p_eq η' = if η' ∈ S_D then vecFourierCoeff p η' else 0 :=
          vecFourierCoeff_sum_vecChi S_D (vecFourierCoeff p)
        have hp_lt_deg : totalDegree p_lt ≤ d := by
          rw [totalDegree_le_iff_vecFourierCoeff_eq_zero]
          intro η hη
          change vecFourierCoeff (p - p_eq) η = 0
          rw [vecFourierCoeff_sub, hp_eq_coeff]
          by_cases hwtD : weight η = D
          · have hmem : η ∈ S_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwtD⟩
            simp only [hmem, ↓reduceIte, sub_self]
          · have hmem : η ∉ S_D := fun h => hwtD (Finset.mem_filter.mp h).2
            have hwt_gtD : D < weight η := by omega
            simp only [hmem, ↓reduceIte,
              (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hp_deg) η hwt_gtD, sub_zero]
        have hp_eq_bound : ∀ y : BitString m, |p_eq y| ≤ δ / 3 := fun y => by
          have h1 : |p_eq y| ≤ ∑ η ∈ S_D, |vecFourierCoeff p η * vecChi η y| :=
            Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ η ∈ S_D, |vecFourierCoeff p η * vecChi η y| ≤ ∑ _η ∈ S_D, τ := by
            refine Finset.sum_le_sum fun η hη => ?_
            rw [abs_mul, abs_vecChi, mul_one]
            exact hp_small η (Finset.mem_filter.mp hη).2
          have h3 : (∑ _η ∈ S_D, τ) = (#S_D : ℝ) * τ := by
            rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_S : #S_D = m.choose D := card_weight_eq_choose
          have hm_le_n : m ≤ n := by omega
          have hchoose_le : (#S_D : ℝ) ≤ (n : ℝ) ^ D := by
            rw [hcard_S]
            exact choose_le_pow.trans (pow_le_pow_left₀ (Nat.cast_nonneg m)
              (by exact_mod_cast hm_le_n) D)
          calc
            |p_eq y| ≤ (#S_D : ℝ) * τ := h1.trans (h2.trans_eq h3)
            _ ≤ (n : ℝ) ^ D * τ := mul_le_mul_of_nonneg_right hchoose_le hτ0.le
            _ = δ / 3 := by
              have hn0 : (n : ℝ) ≠ 0 := by positivity
              dsimp only [τ]
              field_simp
        let δ' : ℝ := δ / 3
        have hδ'0 : 0 < δ' := by positivity
        have hδ'1 : δ' < 1 := by dsimp only [δ']; linarith
        let p_scaled : BitString m → ℝ := fun y => p_lt y / (1 + δ')
        have hp_scaled_deg : totalDegree p_scaled ≤ d := by
          have hfn : p_scaled = (1 / (1 + δ')) • p_lt := funext fun y => by
            dsimp only [p_scaled, Pi.smul_apply, smul_eq_mul]
            ring
          rw [hfn, totalDegree_le_iff_vecFourierCoeff_eq_zero]
          intro η hη
          rw [vecFourierCoeff_smul, (totalDegree_le_iff_vecFourierCoeff_eq_zero.mp hp_lt_deg) η hη,
            mul_zero]
        have hp_scaled_abs : ∀ y : BitString m, |p_scaled y| ≤ 1 := fun y => by
          have h1 : |p_lt y| ≤ 1 + δ' := by
            dsimp only [p_lt, δ']
            have hle : |p y - p_eq y| ≤ |p y| + |p_eq y| := abs_sub (p y) (p_eq y)
            have := hp_abs y
            have := hp_eq_bound y
            linarith
          have hden : 0 < 1 + δ' := by positivity
          rw [show p_scaled y = p_lt y / (1 + δ') from rfl, abs_div, abs_of_pos hden,
            div_le_one hden]
          exact h1
        -- Apply inductive hypothesis at (d, m, δ / 3)
        obtain ⟨M_sub, I_sub, b_sub, hb_sub_mem, hreg_sub, hI_sub_lb⟩ :=
          ih hd_pos (by omega) p_scaled hp_scaled_deg hp_scaled_abs hδ'0 hδ'1
        -- Lift back to BitString n
        let M_ext : BitString n ≃ₗ[Bool] BitString n := linearEquivExtend J_trim eJ M_sub
        let M' : BitString n ≃ₗ[Bool] BitString n := M_ext.trans M₁
        let I : Finset (Fin n) := I_sub.map ⟨fun j => (eJ j).1, fun j₁ j₂ h =>
          eJ.injective (Subtype.ext h)⟩
        let b' : BitString n := b₁ + embedFin J_trim eJ b_sub
        have hI_sub_Jtrim : I ⊆ J_trim := by
          intro i hi
          rw [Finset.mem_map] at hi
          obtain ⟨j, _, rfl⟩ := hi
          exact (eJ j).2
        have hb'_mem : b' ∈ coordSubspace Iᶜ := by
          intro i hi
          rw [Finset.mem_compl, not_not] at hi
          dsimp only [b']
          rw [Pi.add_apply]
          have hi_Jtrim : i ∈ J_trim := hI_sub_Jtrim hi
          have hb1_0 : b₁ i = false :=
            mem_coordSubspace.mp hb₁_mem i (by simpa using hJtrim_sub hi_Jtrim)
          have hj_in_Isub : eJ.symm ⟨i, hi_Jtrim⟩ ∈ I_sub := by
            rw [Finset.mem_map] at hi
            obtain ⟨j, hj, hj_eq⟩ := hi
            have : eJ j = ⟨i, hi_Jtrim⟩ := Subtype.ext hj_eq
            rw [← this, Equiv.symm_apply_apply]
            exact hj
          have hb_sub_0 : b_sub (eJ.symm ⟨i, hi_Jtrim⟩) = false :=
            mem_coordSubspace.mp hb_sub_mem _ (by simpa using hj_in_Isub)
          rw [hb1_0, show embedFin J_trim eJ b_sub i = false by simp [embedFin, hi_Jtrim, hb_sub_0]]
          rfl
        have hlift_eq : ∀ x : BitString n,
            coordRestrict (fun x => f (M' x)) Iᶜ b' x =
              coordRestrict (fun y => p (M_sub y)) I_subᶜ b_sub (projFin J_trim eJ x) := by
          intro x
          dsimp only [p, g_trim, M', LinearEquiv.trans_apply]
          simp only [coordRestrict_apply]
          congr 2
          funext i
          by_cases hi_Jtrim : i ∈ J_trim
          · have hiTc : i ∈ J_trimᶜᶜ := by simpa using hi_Jtrim
            rw [Finset.piecewise_eq_of_mem _ _ _ hiTc]
            have hMext : (M_ext (Iᶜᶜ.piecewise x b')) i =
                embedFin J_trim eJ (M_sub (projFin J_trim eJ (Iᶜᶜ.piecewise x b'))) i := by
              change (embedFin J_trim eJ (M_sub (projFin J_trim eJ (Iᶜᶜ.piecewise x b'))) +
                fun k => if k ∈ J_trim then false else (Iᶜᶜ.piecewise x b') k) i =
                embedFin J_trim eJ (M_sub (projFin J_trim eJ (Iᶜᶜ.piecewise x b'))) i
              rw [Pi.add_apply]
              simp only [hi_Jtrim, ↓reduceIte]
              cases (embedFin J_trim eJ (M_sub (projFin J_trim eJ (Iᶜᶜ.piecewise x b'))) i) <;> rfl
            rw [hMext]
            have hproj_pw : projFin J_trim eJ (Iᶜᶜ.piecewise x b') =
                I_subᶜᶜ.piecewise (projFin J_trim eJ x) b_sub := by
              funext j
              dsimp only [projFin]
              by_cases hj : j ∈ I_sub
              · have hjI : (eJ j).1 ∈ I := Finset.mem_map.mpr ⟨j, hj, rfl⟩
                rw [Finset.piecewise_eq_of_mem _ _ _ (by simpa using hjI),
                  Finset.piecewise_eq_of_mem _ _ _ (by simpa using hj)]
                rfl
              · have hjI : (eJ j).1 ∉ I := by
                  intro hmem
                  rw [Finset.mem_map] at hmem
                  obtain ⟨j', hj', hj'_eq⟩ := hmem
                  have := eJ.injective (Subtype.ext hj'_eq)
                  exact hj (this ▸ hj')
                have hb1_0 : b₁ (eJ j).1 = false :=
                  mem_coordSubspace.mp hb₁_mem _ (by simpa using hJtrim_sub (eJ j).2)
                have hemb_0 : embedFin J_trim eJ b_sub (eJ j).1 = b_sub j := by
                  simp [embedFin, (eJ j).2]
                rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hjI),
                  Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hj)]
                dsimp only [b']
                rw [Pi.add_apply, hb1_0, hemb_0]
                cases b_sub j <;> rfl
            simp only [hproj_pw, embedFin, hi_Jtrim, ↓reduceDIte]
          · have hiTc : i ∉ J_trimᶜᶜ := by simpa using hi_Jtrim
            have hiI : i ∉ I := fun h => hi_Jtrim (hI_sub_Jtrim h)
            have hiIc : i ∉ Iᶜᶜ := by simpa using hiI
            rw [Finset.piecewise_eq_of_notMem _ _ _ hiTc,
              linearEquivExtend_outside J_trim eJ M_sub _ hi_Jtrim,
              Finset.piecewise_eq_of_notMem _ _ _ hiIc]
            dsimp only [b']
            rw [Pi.add_apply, show embedFin J_trim eJ b_sub i = false by simp [embedFin, hi_Jtrim]]
            cases b₁ i <;> rfl
        have hreg_final : IsSubspaceRegular (coordRestrict (fun x => f (M' x)) Iᶜ b')
            (⊤ : AffineSubspace Bool (BitString n)) δ := by
          let p_sub : BitString m → ℝ := coordRestrict (fun y => p (M_sub y)) I_subᶜ b_sub
          let q_sub : BitString m → ℝ := coordRestrict (fun y => p_lt (M_sub y)) I_subᶜ b_sub
          let r_sub : BitString m → ℝ := coordRestrict (fun y => p_eq (M_sub y)) I_subᶜ b_sub
          have hp_sub_eq : p_sub = q_sub + r_sub := funext fun y => by
            dsimp only [p_sub, q_sub, r_sub, p_lt, Pi.add_apply]
            simp only [coordRestrict_apply]
            ring
          have hq_sub_small : ∀ η : BitString m, η ≠ 0 →
              |vecFourierCoeff q_sub η| ≤ (1 + δ') * δ' := by
            intro η hη
            rw [isSubspaceRegular_top_iff] at hreg_sub
            have hscaled := hreg_sub η hη
            have hq_eq : coordRestrict (fun y => p_scaled (M_sub y)) I_subᶜ b_sub =
                (1 / (1 + δ')) • q_sub := funext fun y => by
              dsimp only [p_scaled, q_sub, Pi.smul_apply, smul_eq_mul]
              simp only [coordRestrict_apply]
              ring
            rw [hq_eq, vecFourierCoeff_smul, abs_mul] at hscaled
            have hden_pos : 0 < 1 + δ' := by positivity
            rw [abs_of_pos (by positivity : 0 < 1 / (1 + δ')), one_div,
              inv_mul_le_iff₀ hden_pos] at hscaled
            linarith
          have hr_sub_small : ∀ η : BitString m, |vecFourierCoeff r_sub η| ≤ δ' := fun η => by
            rw [vecFourierCoeff_eq_expect]
            have habs_card : |(#(Finset.univ : Finset (BitString m)) : ℝ)| =
                #(Finset.univ : Finset (BitString m)) :=
              abs_of_nonneg (Nat.cast_nonneg _)
            have habs : |𝔼 y : BitString m, r_sub y * vecChi η y| ≤
                𝔼 y : BitString m, |r_sub y * vecChi η y| := by
              rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, abs_div,
                habs_card]
              exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
            refine habs.trans ?_
            rw [Finset.expect_eq_sum_div_card]
            have hsum_le : ∑ y : BitString m, |r_sub y * vecChi η y| ≤ ∑ _y : BitString m, δ' := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_vecChi, mul_one]
              exact hp_eq_bound _
            calc
              (∑ y : BitString m, |r_sub y * vecChi η y|) / #(Finset.univ : Finset (BitString m))
                ≤ (∑ _y : BitString m, δ') / #(Finset.univ : Finset (BitString m)) :=
                  div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
              _ = δ' := by
                have hc : (#(Finset.univ : Finset (BitString m)) : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_pos.ne'
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
          have hp_sub_small : ∀ η : BitString m, η ≠ 0 → |vecFourierCoeff p_sub η| ≤ δ := by
            intro η hη
            rw [hp_sub_eq, vecFourierCoeff_add]
            have h1 := abs_add_le (vecFourierCoeff q_sub η) (vecFourierCoeff r_sub η)
            have h2 := hq_sub_small η hη
            have h3 := hr_sub_small η
            have h4 : (1 + δ') * δ' + δ' ≤ δ := by
              dsimp only [δ']
              nlinarith
            linarith
          rw [isSubspaceRegular_top_iff]
          intro γ hγ
          have hfn_eq : coordRestrict (fun x => f (M' x)) Iᶜ b' =
              fun x => p_sub (projFin J_trim eJ x) :=
            funext hlift_eq
          rw [hfn_eq, vecFourierCoeff_comp_projFin]
          split_ifs with hex
          · have hne0 : hex.choose ≠ 0 := by
              intro h0
              apply hγ
              rw [← hex.choose_spec, h0]
              exact (embedFin_eq_zero_iff J_trim eJ).mpr rfl
            exact hp_sub_small hex.choose hne0
          · rw [abs_zero]
            exact hδ0.le
        refine ⟨M', I, b', hb'_mem, hreg_final, ?_⟩
        have hI_card : #I = #I_sub := Finset.card_map _
        rw [hI_card]
        refine le_trans (Nat.floor_mono ?_) hI_sub_lb
        have hlog_sub : Real.logb 2 ((m : ℝ) / δ') ≤ L := by
          have hm3_le : (m : ℝ) / δ' ≤ (n : ℝ) / δ := by
            have h3mn : (3 * m : ℝ) ≤ n := by exact_mod_cast h3m_le_n
            dsimp only [δ']
            rw [div_div_eq_mul_div, mul_comm (m : ℝ) 3]
            exact div_le_div_of_nonneg_right h3mn hδ0.le
          have hmδ_pos : (0 : ℝ) < (m : ℝ) / δ' :=
            div_pos (by exact_mod_cast (by omega : 0 < m)) hδ'0
          exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmδ_pos hm3_le
        have hlog_sub_gt1 : 1 < Real.logb 2 ((m : ℝ) / δ') := by
          have hm2 : (2 : ℝ) < (m : ℝ) / δ' := by
            rw [lt_div_iff₀ hδ'0]
            have : (4 : ℝ) ≤ m := by exact_mod_cast hm_ge4
            linarith
          have h1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
          conv_lhs => rw [← h1]
          exact Real.logb_lt_logb (by norm_num) (by norm_num) hm2
        have hlog_sub_pos : 0 < Real.logb 2 ((m : ℝ) / δ') := by linarith
        have hfac_eq : (D.factorial : ℝ) = (D : ℝ) * (d.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ d
        have hinv_D_fac : ((1 : ℝ) / D) * ((1 : ℝ) / (d.factorial : ℝ)) =
            (1 : ℝ) / (D.factorial : ℝ) := by
          rw [hfac_eq]
          ring
        have hm_rpow_lb : (1 / (16 * Real.exp 1)) ^ ((1 : ℝ) / (d.factorial : ℝ)) *
            ((n : ℝ) / L) ^ ((1 : ℝ) / (D.factorial : ℝ)) ≤
            (m : ℝ) ^ ((1 : ℝ) / (d.factorial : ℝ)) := by
          have h1 := Real.rpow_le_rpow (by positivity) hm_real_lb
            (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (d.factorial : ℝ))
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            hinv_D_fac] at h1
          exact h1
        have hinv_rpow : (1 / regConst) ^ ((1 : ℝ) / (d.factorial : ℝ)) ≤
            (1 / (16 * Real.exp 1)) ^ ((1 : ℝ) / (d.factorial : ℝ)) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          refine one_div_le_one_div_of_le (by positivity) ?_
          rw [regConst]
          linarith [two_lt_exp_one]
        have hnL_split : ((n : ℝ) / L) ^ ((1 : ℝ) / (D.factorial : ℝ)) =
            (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) / L ^ ((1 : ℝ) / (D.factorial : ℝ)) :=
          Real.div_rpow (Nat.cast_nonneg n) hL_pos.le _
        have hA_pow_eq : regConst ^ (coeffC (d - 1) + 1) *
            regConst ^ ((1 : ℝ) / (d.factorial : ℝ)) =
            regConst ^ (coeffC (D - 1) + 1) := by
          have hd_sub : coeffC (D - 1) + 1 =
              (coeffC (d - 1) + 1) + (1 : ℝ) / (d.factorial : ℝ) := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
            have hD1 : D - 1 = k + 1 := by omega
            have hd1 : d - 1 = k := by omega
            rw [hD1, hd1, coeffC, hk]
            ring
          rw [hd_sub, Real.rpow_add (by positivity) (coeffC (d - 1) + 1)]
        have hL_pow_le :
            (Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d * L ^ ((1 : ℝ) / (D.factorial : ℝ)) ≤
              L ^ coeffC D := by
          have h1 : (Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d ≤ L ^ coeffC d :=
            Real.rpow_le_rpow hlog_sub_pos.le hlog_sub (coeffC_nonneg d)
          have h2 : L ^ coeffC d * L ^ ((1 : ℝ) / (D.factorial : ℝ)) = L ^ coeffC D := by
            rw [← Real.rpow_add hL_pos]
            rfl
          calc
            (Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d * L ^ ((1 : ℝ) / (D.factorial : ℝ))
              ≤ L ^ coeffC d * L ^ ((1 : ℝ) / (D.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = L ^ coeffC D := h2
        have hnum_ge : (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
            (regConst ^ ((1 : ℝ) / (d.factorial : ℝ)) * L ^ ((1 : ℝ) / (D.factorial : ℝ))) ≤
            (m : ℝ) ^ ((1 : ℝ) / (d.factorial : ℝ)) := by
          have hinvA : (1 / regConst) ^ ((1 : ℝ) / (d.factorial : ℝ)) =
              1 / regConst ^ ((1 : ℝ) / (d.factorial : ℝ)) := by
            rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
          calc
            (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
                (regConst ^ ((1 : ℝ) / (d.factorial : ℝ)) * L ^ ((1 : ℝ) / (D.factorial : ℝ)))
              = (1 / regConst) ^ ((1 : ℝ) / (d.factorial : ℝ)) *
                  ((n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
                    L ^ ((1 : ℝ) / (D.factorial : ℝ))) := by
                rw [hinvA]
                ring
            _ = (1 / regConst) ^ ((1 : ℝ) / (d.factorial : ℝ)) *
                  ((n : ℝ) / L) ^ ((1 : ℝ) / (D.factorial : ℝ)) := by rw [hnL_split]
            _ ≤ (1 / (16 * Real.exp 1)) ^ ((1 : ℝ) / (d.factorial : ℝ)) *
                  ((n : ℝ) / L) ^ ((1 : ℝ) / (D.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right hinv_rpow (by positivity)
            _ ≤ (m : ℝ) ^ ((1 : ℝ) / (d.factorial : ℝ)) := hm_rpow_lb
        unfold theorem1LowerBound
        calc
          (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
              (regConst ^ (coeffC (D - 1) + 1) * L ^ coeffC D)
            ≤ (n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
                ((regConst ^ (coeffC (d - 1) + 1) * regConst ^ ((1 : ℝ) / (d.factorial : ℝ))) *
                  ((Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d *
                    L ^ ((1 : ℝ) / (D.factorial : ℝ)))) := by
                refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                rw [hA_pow_eq]
                exact mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
          _ = ((n : ℝ) ^ ((1 : ℝ) / (D.factorial : ℝ)) /
                  (regConst ^ ((1 : ℝ) / (d.factorial : ℝ)) * L ^ ((1 : ℝ) / (D.factorial : ℝ)))) /
                (regConst ^ (coeffC (d - 1) + 1) * (Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d) := by
              ring
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / (d.factorial : ℝ)) /
                (regConst ^ (coeffC (d - 1) + 1) * (Real.logb 2 ((m : ℝ) / δ')) ^ coeffC d) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)

/-- **Theorem 1 (inductive coordinate-restriction form)**: Every bounded `f : 𝔽₂ⁿ → [-1, 1]` of
degree at most `d ≥ 1` becomes `δ`-regular after a linear change of variables `M` and restricting
all coordinates outside a set `I` of size at least
`⌊n^{1 / d!} / (A^{C_{d-1} + 1} (log₂ (n / δ))^{C_d})⌋`. -/
theorem theorem1_inductive {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (f : BitString n → ℝ)
    (hdeg : totalDegree f ≤ d) (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (M : BitString n ≃ₗ[Bool] BitString n) (I : Finset (Fin n)) (b : BitString n),
      b ∈ coordSubspace Iᶜ ∧
      IsSubspaceRegular (coordRestrict (fun x => f (M x)) Iᶜ b)
        (⊤ : AffineSubspace Bool (BitString n)) δ ∧
      Nat.floor (theorem1LowerBound d n δ) ≤ #I :=
  theorem1_inductive_aux d hd hn f hdeg hf hδ0 hδ1

/-- **Theorem 1**: For every bounded `f : 𝔽₂ⁿ → [-1, 1]` (`n ≥ 2`) of degree at most `d ≥ 1` and
every `δ ∈ (0, 1)`,
`r(f, δ) ≤ n - ⌊n^{1 / d!} / (A^{C_{d-1} + 1} (log₂ (n / δ))^{C_d})⌋`, matching
`n - Ω(n^{1 / d!} / (log (n / δ))^2)`. -/
theorem theorem1_regularityCodim {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (f : BitString n → ℝ)
    (hdeg : totalDegree f ≤ d) (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Nat.floor (theorem1LowerBound d n δ) ≤ n - regularityCodim f δ := by
  obtain ⟨M, I, b, hb_mem, hreg, hI_lb⟩ := theorem1_inductive hd hn f hdeg hf hδ0 hδ1
  have hI_le : #I ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hex : ∃ (U : AffineSubspace Bool (BitString n)), (U : Set (BitString n)).Nonempty ∧
      finrank Bool U.direction = #I ∧ IsSubspaceRegular f U δ :=
    (exists_affineSubspace_regular_iff_coordRestrict f
      (by simpa [Fintype.card_fin] using hI_le) hδ0.le).mpr ⟨M, I, b, rfl, hb_mem, hreg⟩
  obtain ⟨U, hUne, hdim, hUreg⟩ := hex
  have hcodim := regularityCodim_le_of_isSubspaceRegular hUne hUreg
  rw [Fintype.card_fin, hdim] at hcodim
  omega

end Theorem1

end Papers.lipics_icalp_2023_83
