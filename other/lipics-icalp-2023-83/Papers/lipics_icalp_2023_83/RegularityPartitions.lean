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
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regularity Partitions and Density-Increment Bounds

This module formalizes the regularity-partition and density-increment bounds from Section 1 and
Appendix A.1 of Iyer and Whitmeyer:

- **Proposition 5** (`regularityCodim_le_inv`: `r(f, δ) ≤ 1 / δ`);
- **Proposition 4** (`exists_affinePartition_regular`: Girish et al. greedy affine partition);
- **Proposition 3** (`green_regularity_lemma`: Green's `𝔽₂ⁿ` regularity lemma with tower bound).
-/

public section

namespace Papers.lipics_icalp_2023_83

open Cslib Finset Module Cslib.BitString
open scoped BigOperators

/-! ### Subspace splitting, Parseval, and Proposition 5 -/

section SubspaceSplitting

private theorem bit_vsub_eq_add {ι : Type*} (x y : ι → Bool) : x -ᵥ y = x + y := by
  funext i
  rw [vsub_eq_sub, Pi.sub_apply, Pi.add_apply]
  cases x i <;> cases y i <;> rfl

private theorem finrank_span_singleton_bool {n : ℕ} {v : BitString n}
    (hv : v ≠ 0) : finrank Bool (Submodule.span Bool ({v} : Set (BitString n))) = 1 := by
  rw [← finrank_submoduleZModIso]
  change finrank (ZMod 2) ((submoduleZModIso (Fin n)) (Submodule.span Bool {v})) = 1
  have hsp : (submoduleZModIso (Fin n)) (Submodule.span Bool {v}) =
      Submodule.span (ZMod 2) {toZModSpace (Fin n) v} := by
    ext z
    calc z ∈ (submoduleZModIso (Fin n)) (Submodule.span Bool {v})
        ↔ (toZModSpace (Fin n)).symm z ∈ Submodule.span Bool {v} := by
            conv_lhs => rw [← (toZModSpace (Fin n)).apply_symm_apply z,
              toZModSpace_mem_submoduleZModIso]
      _ ↔ ∃ c : Bool, c • v = (toZModSpace (Fin n)).symm z := Submodule.mem_span_singleton
      _ ↔ ∃ c : ZMod 2, c • toZModSpace (Fin n) v = z := by
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨bif c then (1 : ZMod 2) else 0, ?_⟩
          have hzc : z = toZModSpace (Fin n) (c • v) := by
            rw [hc, (toZModSpace (Fin n)).apply_symm_apply]
          rw [hzc]
          cases c
          · change (0 : ZMod 2) • toZModSpace (Fin n) v = toZModSpace (Fin n) ((false : Bool) • v)
            rw [show (false : Bool) = 0 from rfl, zero_smul, zero_smul, LinearEquiv.map_zero]
          · change (1 : ZMod 2) • toZModSpace (Fin n) v = toZModSpace (Fin n) ((true : Bool) • v)
            rw [show (true : Bool) = 1 from rfl, one_smul, one_smul]
        · rintro ⟨c, rfl⟩
          have hc : c = 0 ∨ c = 1 := by
            rcases c with ⟨k, hlt⟩
            interval_cases k
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hc with rfl | rfl
          · exact ⟨false, by
              rw [show (false : Bool) = 0 from rfl, zero_smul, zero_smul,
                LinearEquiv.map_zero]⟩
          · exact ⟨true, by
              rw [show (true : Bool) = 1 from rfl, one_smul, one_smul,
                LinearEquiv.symm_apply_apply]⟩
      _ ↔ z ∈ Submodule.span (ZMod 2) {toZModSpace (Fin n) v} := Submodule.mem_span_singleton.symm
  rw [hsp, finrank_span_singleton]
  intro h0
  exact hv ((toZModSpace (Fin n)).injective (by rw [h0, LinearEquiv.map_zero]))

/-- Kernel of `x ↦ γ ⬝ᵥ x` inside `V`. -/
@[expose] def restrictKernel {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool))
    (γ : ι → Bool) : Submodule Bool (ι → Bool) where
  carrier := { x ∈ V | γ ⬝ᵥ x = false }
  zero_mem' := ⟨V.zero_mem, by rw [dotProduct_zero]; rfl⟩
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, by
    rw [dotProduct_add, hx.2, hy.2]
    rfl⟩
  smul_mem' c x hx := by
    cases c
    · change false • x ∈ { x ∈ V | γ ⬝ᵥ x = false }
      rw [show (false : Bool) = 0 from rfl, zero_smul]
      exact ⟨V.zero_mem, by rw [dotProduct_zero]⟩
    · change true • x ∈ { x ∈ V | γ ⬝ᵥ x = false }
      rw [show (true : Bool) = 1 from rfl, one_smul]
      exact hx

theorem mem_restrictKernel {ι : Type*} [Fintype ι] {V : Submodule Bool (ι → Bool)}
    {γ x : ι → Bool} : x ∈ restrictKernel V γ ↔ x ∈ V ∧ γ ⬝ᵥ x = false :=
  Iff.rfl

theorem restrictKernel_le {ι : Type*} [Fintype ι] (V : Submodule Bool (ι → Bool))
    (γ : ι → Bool) : restrictKernel V γ ≤ V := fun _ hx => hx.1

theorem exists_add_mem_of_notMem_orthogonal {ι : Type*} [Fintype ι]
    {V : Submodule Bool (ι → Bool)} {γ : ι → Bool} (hγ : γ ∉ orthogonal V) :
    ∃ v₀ ∈ V, γ ⬝ᵥ v₀ = true := by
  rw [mem_orthogonal] at hγ
  push Not at hγ
  obtain ⟨v₀, hv₀, hdot⟩ := hγ
  refine ⟨v₀, hv₀, Bool.eq_true_of_not_eq_false ?_⟩
  simpa [dotProduct_comm, show (0 : Bool) = false from rfl] using hdot

theorem finrank_restrictKernel {ι : Type*} [Fintype ι]
    {V : Submodule Bool (ι → Bool)} {γ : ι → Bool} (hγ : γ ∉ orthogonal V) :
    finrank Bool (restrictKernel V γ) + 1 = finrank Bool V := by
  classical
  obtain ⟨v₀, hv₀, hdot⟩ := exists_add_mem_of_notMem_orthogonal hγ
  let K := restrictKernel V γ
  let L : Submodule Bool (ι → Bool) := Submodule.span Bool {v₀}
  have hv₀_ne : v₀ ≠ 0 := by
    rintro rfl
    simp at hdot
  have hdisj : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxK, hxL⟩
    change x ∈ Submodule.span Bool {v₀} at hxL
    rw [Submodule.mem_span_singleton] at hxL
    obtain ⟨c, rfl⟩ := hxL
    cases c
    · simp [show (false : Bool) = 0 from rfl]
    · exfalso
      have hf : γ ⬝ᵥ v₀ = false := by simpa [show (true : Bool) = 1 from rfl] using hxK.2
      simp [hdot] at hf
  have hsup : K ⊔ L = V := by
    apply le_antisymm
    · exact sup_le (restrictKernel_le V γ) (Submodule.span_le.mpr (by simpa using hv₀))
    · intro x hx
      by_cases hdx : γ ⬝ᵥ x = false
      · exact Submodule.mem_sup_left ⟨hx, hdx⟩
      · have htrue : γ ⬝ᵥ x = true := Bool.eq_true_of_not_eq_false hdx
        have hsum_mem : x + v₀ ∈ K := by
          refine ⟨V.add_mem hx hv₀, ?_⟩
          rw [dotProduct_add, htrue, hdot]
          rfl
        have hvL : v₀ ∈ L := Submodule.subset_span (by simp)
        have hmem := Submodule.add_mem_sup hsum_mem hvL
        simpa [add_assoc, BitString.add_self] using hmem
  have hdimL : finrank Bool L = 1 := by
    rw [← finrank_submoduleZModIso]
    change finrank (ZMod 2) ((submoduleZModIso ι) (Submodule.span Bool {v₀})) = 1
    have hsp : (submoduleZModIso ι) (Submodule.span Bool {v₀}) =
        Submodule.span (ZMod 2) {toZModSpace ι v₀} := by
      ext z
      calc z ∈ (submoduleZModIso ι) (Submodule.span Bool {v₀})
          ↔ (toZModSpace ι).symm z ∈ Submodule.span Bool {v₀} := by
              conv_lhs => rw [← (toZModSpace ι).apply_symm_apply z,
                toZModSpace_mem_submoduleZModIso]
        _ ↔ ∃ c : Bool, c • v₀ = (toZModSpace ι).symm z := Submodule.mem_span_singleton
        _ ↔ ∃ c : ZMod 2, c • toZModSpace ι v₀ = z := by
          constructor
          · rintro ⟨c, hc⟩
            refine ⟨bif c then (1 : ZMod 2) else 0, ?_⟩
            have hzc : z = toZModSpace ι (c • v₀) := by rw [hc, (toZModSpace ι).apply_symm_apply]
            rw [hzc]
            cases c
            · change (0 : ZMod 2) • toZModSpace ι v₀ = toZModSpace ι ((false : Bool) • v₀)
              rw [show (false : Bool) = 0 from rfl, zero_smul, zero_smul, LinearEquiv.map_zero]
            · change (1 : ZMod 2) • toZModSpace ι v₀ = toZModSpace ι ((true : Bool) • v₀)
              rw [show (true : Bool) = 1 from rfl, one_smul, one_smul]
          · rintro ⟨c, rfl⟩
            have hc : c = 0 ∨ c = 1 := by
              rcases c with ⟨k, hlt⟩
              interval_cases k
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hc with rfl | rfl
            · exact ⟨false, by
                rw [show (false : Bool) = 0 from rfl, zero_smul, zero_smul,
                  LinearEquiv.map_zero]⟩
            · exact ⟨true, by
                rw [show (true : Bool) = 1 from rfl, one_smul, one_smul,
                  LinearEquiv.symm_apply_apply]⟩
        _ ↔ z ∈ Submodule.span (ZMod 2) {toZModSpace ι v₀} := Submodule.mem_span_singleton.symm
    rw [hsp, finrank_span_singleton]
    intro h0
    exact hv₀_ne ((toZModSpace ι).injective (by rw [h0, LinearEquiv.map_zero]))
  have hsum := finrank_sup_add_finrank_inf_bool K L
  rw [hsup, hdisj, finrank_bot, add_zero, hdimL] at hsum
  exact hsum.symm

theorem expect_split_restrictKernel {ι : Type*} [Fintype ι]
    {V : Submodule Bool (ι → Bool)} {γ v₀ : ι → Bool} (hv₀ : v₀ ∈ V)
    (hdot : γ ⬝ᵥ v₀ = true) (g : (ι → Bool) → ℝ) :
    (submoduleFinset V).expect g =
      ((submoduleFinset (restrictKernel V γ)).expect g +
        (submoduleFinset (restrictKernel V γ)).expect (fun x => g (x + v₀))) / 2 := by
  classical
  let K := restrictKernel V γ
  have hdisj : Disjoint (submoduleFinset K) ((submoduleFinset K).image (· + v₀)) := by
    rw [Finset.disjoint_left]
    intro x hxK hxim
    rw [mem_submoduleFinset] at hxK
    rw [Finset.mem_image] at hxim
    obtain ⟨y, hyK, rfl⟩ := hxim
    rw [mem_submoduleFinset] at hyK
    have h1 := hxK.2
    rw [dotProduct_add, hyK.2, hdot] at h1
    cases h1
  have hunion : submoduleFinset K ∪ (submoduleFinset K).image (· + v₀) = submoduleFinset V := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_submoduleFinset]
    constructor
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact hx.1
      · exact V.add_mem hy.1 hv₀
    · intro hx
      by_cases hdx : γ ⬝ᵥ x = false
      · exact Or.inl ⟨hx, hdx⟩
      · refine Or.inr ⟨x + v₀, ⟨V.add_mem hx hv₀, ?_⟩, by simp [add_assoc, BitString.add_self]⟩
        rw [dotProduct_add, Bool.eq_true_of_not_eq_false hdx, hdot]
        rfl
  have him_sum : ∑ x ∈ (submoduleFinset K).image (· + v₀), g x =
      ∑ x ∈ submoduleFinset K, g (x + v₀) := by
    refine Finset.sum_image fun a _ b _ hab => ?_
    simpa [add_assoc] using congrArg (· + v₀) hab
  have hcard_eq : #(submoduleFinset V) = 2 * #(submoduleFinset K) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
      (fun a b hab => by simpa [add_assoc] using congrArg (· + v₀) hab), two_mul]
  have hpos : (#(submoduleFinset K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (submoduleFinset_nonempty K)).ne'
  dsimp only [K] at hdisj hunion him_sum hcard_eq hpos
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, hcard_eq, ← hunion, Finset.sum_union hdisj, him_sum]
  push_cast
  field_simp

theorem subspaceFourierCoeff_split_kernel {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {V : Submodule Bool (ι → Bool)} (α : ι → Bool) {γ v₀ : ι → Bool}
    (hv₀ : v₀ ∈ V) (hdot : γ ⬝ᵥ v₀ = true) :
    subspaceFourierCoeff f V α 0 =
      (subspaceFourierCoeff f (restrictKernel V γ) α 0 +
        subspaceFourierCoeff f (restrictKernel V γ) (α + v₀) 0) / 2 ∧
    subspaceFourierCoeff f V α γ =
      (subspaceFourierCoeff f (restrictKernel V γ) α 0 -
        subspaceFourierCoeff f (restrictKernel V γ) (α + v₀) 0) / 2 := by
  let K := restrictKernel V γ
  have h0 : subspaceFourierCoeff f V α 0 =
      (subspaceFourierCoeff f K α 0 + subspaceFourierCoeff f K (α + v₀) 0) / 2 := by
    simp only [subspaceFourierCoeff_eq_expect]
    rw [expect_split_restrictKernel hv₀ hdot]
    congr 2
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [vecChi_zero, vecChi_zero, add_assoc, add_comm v₀ α]
  have hg : subspaceFourierCoeff f V α γ =
      (subspaceFourierCoeff f K α 0 - subspaceFourierCoeff f K (α + v₀) 0) / 2 := by
    simp only [subspaceFourierCoeff_eq_expect]
    rw [expect_split_restrictKernel hv₀ hdot]
    have h1 : (submoduleFinset K).expect (fun x => f (x + α) * vecChi γ x) =
        (submoduleFinset K).expect (fun x => f (x + α) * vecChi 0 x) := by
      refine Finset.expect_congr rfl fun x hx => ?_
      rw [mem_submoduleFinset, mem_restrictKernel] at hx
      rw [vecChi_zero, vecChi_eq_signVal, hx.2, signVal_false]
    have h2 : (submoduleFinset K).expect (fun x => f (x + v₀ + α) * vecChi γ (x + v₀)) =
        -((submoduleFinset K).expect (fun x => f (x + (α + v₀)) * vecChi 0 x)) := by
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← neg_div,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mem_submoduleFinset, mem_restrictKernel] at hx
      rw [vecChi_eq_signVal, dotProduct_add, hx.2, hdot, show (false + true : Bool) = true from rfl,
        signVal_true, mul_neg_one, vecChi_zero, mul_one, add_assoc, add_comm v₀ α]
    rw [h1, h2, sub_eq_add_neg]
  exact ⟨h0, hg⟩

private theorem regularityCodim_le_of_bias_aux {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (V : Submodule Bool (ι → Bool)) (α : ι → Bool),
      finrank Bool V = k →
      regularityCodim f δ ≤
        (Fintype.card ι - finrank Bool V) +
          Nat.floor ((1 - |subspaceFourierCoeff f V α 0|) / δ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V α hk
    let U := AffineSubspace.mk' α V
    have hUne : (U : Set (ι → Bool)).Nonempty := AffineSubspace.mk'_nonempty α V
    by_cases hreg : IsSubspaceRegular f U δ
    · have hle := regularityCodim_le_of_isSubspaceRegular hUne hreg
      rw [AffineSubspace.direction_mk'] at hle
      exact hle.trans (Nat.le_add_right _ _)
    · simp only [isSubspaceRegular_iff, not_forall, not_le] at hreg
      obtain ⟨γ, hγ, α', hα', hlt⟩ := hreg
      rw [AffineSubspace.direction_mk'] at hγ hlt
      rw [abs_subspaceFourierCoeff_congr hα'] at hlt
      obtain ⟨v₀, hv₀, hdot⟩ := exists_add_mem_of_notMem_orthogonal hγ
      let V' := restrictKernel V γ
      have hdim' : finrank Bool V' + 1 = k := by
        rw [← hk]
        exact finrank_restrictKernel hγ
      have hk' : finrank Bool V' < k := by omega
      obtain ⟨h0_eq, hg_eq⟩ := subspaceFourierCoeff_split_kernel f α hv₀ hdot
      set a := subspaceFourierCoeff f V' α 0
      set b := subspaceFourierCoeff f V' (α + v₀) 0
      have hmax : |subspaceFourierCoeff f V α 0| + |subspaceFourierCoeff f V α γ| ≤
          max |a| |b| := by
        rw [h0_eq, hg_eq]
        rcases abs_cases ((a + b) / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases ((a - b) / 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
          rw [h1, h2]
        · exact le_max_of_le_left (by linarith [le_abs_self a])
        · exact le_max_of_le_right (by linarith [le_abs_self b])
        · exact le_max_of_le_right (by linarith [neg_le_abs b])
        · exact le_max_of_le_left (by linarith [neg_le_abs a])
      have hrec : ∃ α₀ : ι → Bool,
          |subspaceFourierCoeff f V α 0| + δ < |subspaceFourierCoeff f V' α₀ 0| := by
        rcases le_or_gt |a| |b| with h | h
        · rw [max_eq_right h] at hmax
          exact ⟨α + v₀, by linarith⟩
        · rw [max_eq_left h.le] at hmax
          exact ⟨α, by linarith⟩
      obtain ⟨α₀, hα₀⟩ := hrec
      have ih_step := ih (finrank Bool V') hk' V' α₀ rfl
      have hle1 : |subspaceFourierCoeff f V' α₀ 0| ≤ 1 :=
        abs_subspaceFourierCoeff_le_one hf V' α₀ 0
      have hfloor : Nat.floor ((1 - |subspaceFourierCoeff f V' α₀ 0|) / δ) + 1 ≤
          Nat.floor ((1 - |subspaceFourierCoeff f V α 0|) / δ) := by
        have hstep_div :
            (1 - |subspaceFourierCoeff f V' α₀ 0|) / δ + 1 ≤
              (1 - |subspaceFourierCoeff f V α 0|) / δ := by
          have : (1 - |subspaceFourierCoeff f V' α₀ 0|) + δ <
              1 - |subspaceFourierCoeff f V α 0| := by linarith
          calc
            (1 - |subspaceFourierCoeff f V' α₀ 0|) / δ + 1
              = ((1 - |subspaceFourierCoeff f V' α₀ 0|) + δ) / δ := by field_simp
            _ ≤ (1 - |subspaceFourierCoeff f V α 0|) / δ :=
              div_le_div_of_nonneg_right this.le hδ.le
        have hnn : 0 ≤ (1 - |subspaceFourierCoeff f V' α₀ 0|) / δ :=
          div_nonneg (sub_nonneg.mpr hle1) hδ.le
        rw [← Nat.floor_add_one hnn]
        exact Nat.floor_mono hstep_div
      have hdim_le : finrank Bool V ≤ Fintype.card ι := by
        simpa [← finrank_submoduleZModIso] using
          Submodule.finrank_le (submoduleZModIso ι V)
      have hcodim : Fintype.card ι - finrank Bool V' = (Fintype.card ι - finrank Bool V) + 1 := by
        omega
      omega

/-- **Proposition 5 (Folklore)**: For any `f : (ι → Bool) → [-1, 1]` and `δ > 0`,
`r(f, δ) ≤ 1 / δ`. -/
theorem regularityCodim_le_inv {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    (regularityCodim f δ : ℝ) ≤ 1 / δ := by
  have hle := regularityCodim_le_of_bias_aux f hf hδ
    (finrank Bool (⊤ : Submodule Bool (ι → Bool))) ⊤ 0 rfl
  have htop_dim : finrank Bool (⊤ : Submodule Bool (ι → Bool)) = Fintype.card ι := by
    rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [htop_dim, Nat.sub_self, zero_add] at hle
  have hnn : 0 ≤ (1 - |subspaceFourierCoeff f ⊤ 0 0|) / δ :=
    div_nonneg (sub_nonneg.mpr (abs_subspaceFourierCoeff_le_one hf ⊤ 0 0)) hδ.le
  calc
    (regularityCodim f δ : ℝ)
      ≤ (Nat.floor ((1 - |subspaceFourierCoeff f ⊤ 0 0|) / δ) : ℝ) := by exact_mod_cast hle
    _ ≤ (1 - |subspaceFourierCoeff f ⊤ 0 0|) / δ := Nat.floor_le hnn
    _ ≤ 1 / δ := div_le_div_of_nonneg_right
        (sub_le_self 1 (abs_nonneg _)) hδ.le

end SubspaceSplitting

/-! ### Proposition 4: Girish–Holmgren–Mittal–Raz–Zhan Affine Partition -/

section GreedyPartition

private noncomputable def affineBiasSq {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    (U : AffineSubspace Bool (ι → Bool)) : ℝ := by
  classical
  exact ((Finset.univ.filter (· ∈ U)).expect f) ^ 2

private theorem affineBiasSq_le_one {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (U : AffineSubspace Bool (ι → Bool))
    (hU : (U : Set (ι → Bool)).Nonempty) :
    affineBiasSq f U ≤ 1 := by
  classical
  obtain ⟨α, hα⟩ := hU
  have hUeq : AffineSubspace.mk' α U.direction = U := AffineSubspace.mk'_eq hα
  have hcoef : |subspaceFourierCoeff f U.direction α 0| ≤ 1 :=
    abs_subspaceFourierCoeff_le_one hf U.direction α 0
  have heq : (Finset.univ.filter (· ∈ U)).expect f =
      subspaceFourierCoeff f U.direction α 0 := by
    have h12 := subspaceFourierCoeff_eq_signVal_mul_expect f U.direction α 0
    rw [hUeq, vecChi_zero, one_mul] at h12
    rw [h12]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [vecChi_zero, mul_one]
  rw [affineBiasSq, heq, sq_le_one_iff_abs_le_one]
  exact hcoef

private theorem affineBiasSq_split {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {V : Submodule Bool (ι → Bool)} (α : ι → Bool) {γ v₀ : ι → Bool}
    (hv₀ : v₀ ∈ V) (hdot : γ ⬝ᵥ v₀ = true) :
    (affineBiasSq f (AffineSubspace.mk' α (restrictKernel V γ)) +
      affineBiasSq f (AffineSubspace.mk' (α + v₀) (restrictKernel V γ))) / 2 -
      affineBiasSq f (AffineSubspace.mk' α V) =
      (subspaceFourierCoeff f V α γ) ^ 2 := by
  classical
  have heq_sub (W : Submodule Bool (ι → Bool)) (β : ι → Bool) :
      (Finset.univ.filter (· ∈ AffineSubspace.mk' β W)).expect f =
        subspaceFourierCoeff f W β 0 := by
    have h12 := subspaceFourierCoeff_eq_signVal_mul_expect f W β 0
    rw [vecChi_zero, one_mul] at h12
    rw [h12]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [vecChi_zero, mul_one]
  simp only [affineBiasSq, heq_sub]
  obtain ⟨h0, hg⟩ := subspaceFourierCoeff_split_kernel f α hv₀ hdot
  rw [h0, hg]
  ring

private theorem exists_notMem_orthogonal_of_pos_finrank {ι : Type*} [Fintype ι]
    {V : Submodule Bool (ι → Bool)} (hpos : 0 < finrank Bool V) :
    ∃ γ : ι → Bool, γ ∉ orthogonal V := by
  by_contra h
  push Not at h
  have horth_top : orthogonal V = ⊤ := eq_top_iff.mpr fun γ _ => h γ
  have hsum := finrank_orthogonal_add_finrank_bool V
  have htop_dim : finrank Bool (⊤ : Submodule Bool (ι → Bool)) = Fintype.card ι := by
    rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [horth_top, htop_dim] at hsum
  omega

private structure GreedyPartitionState (n : ℕ) (f : BitString n → ℝ) (δ : ℝ) where
  t : ℕ
  parts : Finset (AffineSubspace Bool (BitString n))
  ne_parts : ∀ π ∈ parts, (π : Set (BitString n)).Nonempty
  dim_eq : ∀ π ∈ parts, finrank Bool π.direction = n - t
  t_le : t ≤ n
  cover : ∀ x : BitString n, ∃! π ∈ parts, x ∈ π
  card_pos : 0 < #parts
  potential : (t : ℝ) * δ ^ 3 ≤ parts.expect (affineBiasSq f)

private theorem greedyPartition_step {n : ℕ} (f : BitString n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (st : GreedyPartitionState n f δ)
    [DecidablePred fun π => ¬ IsSubspaceRegular f π δ]
    (hbad : δ * (#st.parts : ℝ) ≤
      (#(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ)) :
    ∃ st' : GreedyPartitionState n f δ, st'.t = st.t + 1 := by
  classical
  have hbad_ne : (st.parts.filter fun π => ¬ IsSubspaceRegular f π δ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hbad
    have hpos : (0 : ℝ) < δ * (#st.parts : ℝ) := mul_pos hδ (Nat.cast_pos.mpr st.card_pos)
    linarith
  have ht_lt : st.t < n := by
    obtain ⟨π₀, hπ₀⟩ := hbad_ne
    rw [Finset.mem_filter] at hπ₀
    by_contra hge
    have hdim0 : finrank Bool π₀.direction = 0 := by
      have := st.dim_eq π₀ hπ₀.1
      omega
    have hdir0 : π₀.direction = ⊥ := by
      rw [← (submoduleZModIso (Fin n)).injective.eq_iff, map_bot]
      exact Submodule.finrank_eq_zero.mp (by simpa [finrank_submoduleZModIso] using hdim0)
    obtain ⟨α₀, hα₀⟩ := st.ne_parts π₀ hπ₀.1
    have hUeq : AffineSubspace.mk' α₀ (⊥ : Submodule Bool (BitString n)) = π₀ := by
      rw [← hdir0]
      exact AffineSubspace.mk'_eq hα₀
    exact hπ₀.2 (hUeq ▸ isSubspaceRegular_singleton f α₀ δ)
  have hchoice : ∀ π ∈ st.parts, ∃ α ∈ π, ∃ γ : BitString n, γ ∉ orthogonal π.direction ∧
      (¬ IsSubspaceRegular f π δ → δ < |subspaceFourierCoeff f π.direction α γ|) := by
    intro π hπ
    obtain ⟨α, hα⟩ := st.ne_parts π hπ
    by_cases hreg : IsSubspaceRegular f π δ
    · have hpos : 0 < finrank Bool π.direction := by
        have := st.dim_eq π hπ
        omega
      obtain ⟨γ, hγ⟩ := exists_notMem_orthogonal_of_pos_finrank hpos
      exact ⟨α, hα, γ, hγ, fun h => absurd hreg h⟩
    · simp only [isSubspaceRegular_iff, not_forall, not_le] at hreg
      obtain ⟨γ, hγ, α', hα', hlt⟩ := hreg
      have hcongr : |subspaceFourierCoeff f π.direction α' γ| =
          |subspaceFourierCoeff f π.direction α γ| := by
        have hmk : AffineSubspace.mk' α π.direction = π := AffineSubspace.mk'_eq hα
        exact abs_subspaceFourierCoeff_congr (hmk.symm ▸ hα')
      exact ⟨α, hα, γ, hγ, fun _ => hcongr ▸ hlt⟩
  choose αOf hαOf γOf hγOf_not hγOf_gt using hchoice
  have hv₀Of : ∀ π (hπ : π ∈ st.parts),
      ∃ v₀ ∈ π.direction, γOf π hπ ⬝ᵥ v₀ = true :=
    fun π hπ => exists_add_mem_of_notMem_orthogonal (hγOf_not π hπ)
  choose v₀Of hv₀Of_mem hv₀Of_dot using hv₀Of
  let child0 : ∀ π ∈ st.parts, AffineSubspace Bool (BitString n) := fun π hπ =>
    AffineSubspace.mk' (αOf π hπ) (restrictKernel π.direction (γOf π hπ))
  let child1 : ∀ π ∈ st.parts, AffineSubspace Bool (BitString n) := fun π hπ =>
    AffineSubspace.mk' (αOf π hπ + v₀Of π hπ) (restrictKernel π.direction (γOf π hπ))
  have hchild_sub0 : ∀ π hπ x, x ∈ child0 π hπ → x ∈ π := fun π hπ x hx => by
    rw [AffineSubspace.mem_mk'] at hx
    have hmem : x -ᵥ αOf π hπ ∈ π.direction := restrictKernel_le _ _ hx
    simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (hαOf π hπ)
  have hchild_sub1 : ∀ π hπ x, x ∈ child1 π hπ → x ∈ π := fun π hπ x hx => by
    rw [AffineSubspace.mem_mk'] at hx
    have hmem : x -ᵥ (αOf π hπ + v₀Of π hπ) ∈ π.direction := restrictKernel_le _ _ hx
    have hvadd : (x -ᵥ (αOf π hπ + v₀Of π hπ)) +ᵥ (αOf π hπ + v₀Of π hπ) ∈ π :=
      AffineSubspace.vadd_mem_of_mem_direction hmem
        (by
          have hmem2 : v₀Of π hπ ∈ π.direction := hv₀Of_mem π hπ
          simpa [add_comm] using AffineSubspace.vadd_mem_of_mem_direction hmem2 (hαOf π hπ))
    simpa using hvadd
  have hchild_disj : ∀ π hπ x, ¬ (x ∈ child0 π hπ ∧ x ∈ child1 π hπ) := by
    intro π hπ x ⟨hx0, hx1⟩
    rw [AffineSubspace.mem_mk', bit_vsub_eq_add] at hx0 hx1
    have hd0 := hx0.2
    have hd1 := hx1.2
    have hsum : γOf π hπ ⬝ᵥ (x + αOf π hπ + (x + (αOf π hπ + v₀Of π hπ))) =
        γOf π hπ ⬝ᵥ v₀Of π hπ := by
      congr 1
      funext i
      simp only [Pi.add_apply]
      cases x i <;> cases αOf π hπ i <;> cases v₀Of π hπ i <;> rfl
    rw [dotProduct_add, hd0, hd1, hv₀Of_dot π hπ] at hsum
    cases hsum
  have hchild_cover : ∀ π hπ x, x ∈ π → x ∈ child0 π hπ ∨ x ∈ child1 π hπ := by
    intro π hπ x hx
    have hmem : x + αOf π hπ ∈ π.direction := by
      have hmem' : x -ᵥ αOf π hπ ∈ π.direction :=
        AffineSubspace.vsub_mem_direction hx (hαOf π hπ)
      rwa [bit_vsub_eq_add] at hmem'
    by_cases hdx : γOf π hπ ⬝ᵥ (x + αOf π hπ) = false
    · left
      rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
      exact ⟨hmem, hdx⟩
    · right
      rw [AffineSubspace.mem_mk', bit_vsub_eq_add]
      refine ⟨?_, ?_⟩
      · have : x + (αOf π hπ + v₀Of π hπ) = (x + αOf π hπ) + v₀Of π hπ := by abel
        rw [this]
        exact π.direction.add_mem hmem (hv₀Of_mem π hπ)
      · have : x + (αOf π hπ + v₀Of π hπ) = (x + αOf π hπ) + v₀Of π hπ := by abel
        rw [this, dotProduct_add, Bool.eq_true_of_not_eq_false hdx, hv₀Of_dot π hπ]
        rfl
  let parts' : Finset (AffineSubspace Bool (BitString n)) :=
    st.parts.attach.biUnion fun ⟨π, hπ⟩ => {child0 π hπ, child1 π hπ}
  have hne01 : ∀ π hπ, child0 π hπ ≠ child1 π hπ := fun π hπ heq => by
    have hmem0 : αOf π hπ ∈ child0 π hπ := AffineSubspace.self_mem_mk' _ _
    rw [heq] at hmem0
    exact hchild_disj π hπ (αOf π hπ) ⟨AffineSubspace.self_mem_mk' _ _, hmem0⟩
  have hdisj_pair : ∀ p₁ ∈ st.parts.attach, ∀ p₂ ∈ st.parts.attach, p₁ ≠ p₂ →
      Disjoint ({child0 p₁.1 p₁.2, child1 p₁.1 p₁.2} : Finset (AffineSubspace Bool (BitString n)))
        {child0 p₂.1 p₂.2, child1 p₂.1 p₂.2} := by
    intro ⟨π₁, h₁⟩ _ ⟨π₂, h₂⟩ _ hne
    rw [Finset.disjoint_left]
    intro C hC1 hC2
    have hCne : (C : Set (BitString n)).Nonempty := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC1
      rcases hC1 with rfl | rfl <;> exact AffineSubspace.mk'_nonempty _ _
    obtain ⟨x, hx⟩ := hCne
    have hx1 : x ∈ π₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC1
      rcases hC1 with rfl | rfl
      · exact hchild_sub0 π₁ h₁ x hx
      · exact hchild_sub1 π₁ h₁ x hx
    have hx2 : x ∈ π₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC2
      rcases hC2 with rfl | rfl
      · exact hchild_sub0 π₂ h₂ x hx
      · exact hchild_sub1 π₂ h₂ x hx
    have huniq := (st.cover x).unique ⟨h₁, hx1⟩ ⟨h₂, hx2⟩
    exact hne (Subtype.ext huniq)
  have hcard_parts' : #parts' = 2 * #st.parts := by
    rw [Finset.card_biUnion hdisj_pair]
    have h2 : ∀ p ∈ st.parts.attach,
        ({child0 p.1 p.2, child1 p.1 p.2} : Finset _).card = 2 := fun p _ =>
      Finset.card_pair (hne01 p.1 p.2)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
  have hsum_pot :
      ∑ C ∈ parts', affineBiasSq f C =
        ∑ p ∈ st.parts.attach, (affineBiasSq f (child0 p.1 p.2) +
          affineBiasSq f (child1 p.1 p.2)) := by
    rw [Finset.sum_biUnion hdisj_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_pair (hne01 p.1 p.2)
  have hexpect_pot :
      parts'.expect (affineBiasSq f) =
        st.parts.expect (fun π => affineBiasSq f π) +
          st.parts.attach.expect (fun p => (subspaceFourierCoeff f p.1.direction
            (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2) := by
    rw [Finset.expect_eq_sum_div_card, hsum_pot, hcard_parts']
    have hstep_sum : ∑ p ∈ st.parts.attach,
        (affineBiasSq f (child0 p.1 p.2) + affineBiasSq f (child1 p.1 p.2)) =
        2 * (∑ π ∈ st.parts, affineBiasSq f π +
          ∑ p ∈ st.parts.attach,
            (subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2) := by
      have hterm (p : { π // π ∈ st.parts }) :
          affineBiasSq f (child0 p.1 p.2) + affineBiasSq f (child1 p.1 p.2) =
            2 * (affineBiasSq f p.1 +
              (subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2) := by
        have hmk : AffineSubspace.mk' (αOf p.1 p.2) p.1.direction = p.1 :=
          AffineSubspace.mk'_eq (hαOf p.1 p.2)
        have hsp := affineBiasSq_split f (αOf p.1 p.2) (hv₀Of_mem p.1 p.2) (hv₀Of_dot p.1 p.2)
        rw [hmk] at hsp
        linarith
      rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 2
      exact Finset.sum_attach st.parts (fun π => affineBiasSq f π)
    rw [hstep_sum]
    push_cast
    have hpos : (#st.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr st.card_pos.ne'
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach]
    field_simp
  have hgain : δ ^ 3 ≤ st.parts.attach.expect (fun p =>
      (subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2) := by
    let bad := st.parts.attach.filter fun p => ¬ IsSubspaceRegular f p.1 δ
    have hbad_card : #bad = #(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      congr 1
      ext π
      simp [bad, and_comm]
    have hsum_ge :
        ∑ p ∈ st.parts.attach, (subspaceFourierCoeff f p.1.direction
          (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2 ≥
          ∑ _p ∈ bad, δ ^ 2 := by
      calc
        ∑ p ∈ st.parts.attach, (subspaceFourierCoeff f p.1.direction
            (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2
          ≥ ∑ p ∈ bad, (subspaceFourierCoeff f p.1.direction
              (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => sq_nonneg _
        _ ≥ ∑ _p ∈ bad, δ ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hnotreg : ¬ IsSubspaceRegular f p.1 δ := (Finset.mem_filter.mp hp).2
            have hlt : δ < |subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2)| :=
              hγOf_gt p.1 p.2 hnotreg
            nlinarith [sq_abs (subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2))]
    rw [Finset.expect_eq_sum_div_card, Finset.card_attach]
    have hbad_sum : ∑ _p ∈ bad, δ ^ 2 = (#bad : ℝ) * δ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hbad_sum, hbad_card] at hsum_ge
    have hpos : (0 : ℝ) < (#st.parts : ℝ) := Nat.cast_pos.mpr st.card_pos
    rw [le_div_iff₀ hpos]
    calc
      δ ^ 3 * (#st.parts : ℝ) = (δ * (#st.parts : ℝ)) * δ ^ 2 := by ring
      _ ≤ (#(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ) * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hbad (sq_nonneg δ)
      _ ≤ ∑ p ∈ st.parts.attach,
          (subspaceFourierCoeff f p.1.direction (αOf p.1 p.2) (γOf p.1 p.2)) ^ 2 := hsum_ge
  refine ⟨{
    t := st.t + 1
    parts := parts'
    ne_parts := by
      intro C hC
      simp only [parts', Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hC
      obtain ⟨⟨π, hπ⟩, rfl | rfl⟩ := hC <;> exact AffineSubspace.mk'_nonempty _ _
    dim_eq := by
      intro C hC
      simp only [parts', Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hC
      obtain ⟨⟨π, hπ⟩, rfl | rfl⟩ := hC
      · dsimp only [child0]
        rw [AffineSubspace.direction_mk']
        have h1 := finrank_restrictKernel (hγOf_not π hπ)
        have h2 := st.dim_eq π hπ
        omega
      · dsimp only [child1]
        rw [AffineSubspace.direction_mk']
        have h1 := finrank_restrictKernel (hγOf_not π hπ)
        have h2 := st.dim_eq π hπ
        omega
    t_le := by omega
    cover := by
      intro x
      obtain ⟨π, ⟨hπ, hxπ⟩, huniq⟩ := st.cover x
      have hmem_of : ∀ C ∈ parts', x ∈ C → C = child0 π hπ ∨ C = child1 π hπ := by
        intro C hC hxC
        simp only [parts', Finset.mem_biUnion, Finset.mem_attach, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hC
        obtain ⟨⟨π', hπ'⟩, hC'⟩ := hC
        have hxπ' : x ∈ π' := by
          rcases hC' with rfl | rfl
          · exact hchild_sub0 π' hπ' x hxC
          · exact hchild_sub1 π' hπ' x hxC
        have heqπ : π' = π := huniq π' ⟨hπ', hxπ'⟩
        subst heqπ
        exact hC'
      rcases hchild_cover π hπ x hxπ with hx0 | hx1
      · refine ⟨child0 π hπ, ⟨?_, hx0⟩, fun C ⟨hC, hxC⟩ => ?_⟩
        · simp only [parts', Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨⟨π, hπ⟩, Or.inl rfl⟩
        · rcases hmem_of C hC hxC with rfl | rfl
          · rfl
          · exact absurd ⟨hx0, hxC⟩ (hchild_disj π hπ x)
      · refine ⟨child1 π hπ, ⟨?_, hx1⟩, fun C ⟨hC, hxC⟩ => ?_⟩
        · simp only [parts', Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨⟨π, hπ⟩, Or.inr rfl⟩
        · rcases hmem_of C hC hxC with rfl | rfl
          · exact absurd ⟨hxC, hx1⟩ (hchild_disj π hπ x)
          · rfl
    card_pos := by rw [hcard_parts']; exact Nat.mul_pos (by omega) st.card_pos
    potential := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hexpect_pot]
      exact add_le_add st.potential hgain
  }, rfl⟩

/-- **Proposition 4 (Girish et al., Proposition A.1 in [8])**: For any `f : 𝔽₂ⁿ → [0, 1]` and
`δ > 0`, there exists a partition `P` of `𝔽₂ⁿ` into affine subspaces of codimension at most
`1 / δ ^ 3` such that all but at most a `δ`-fraction of the parts are `δ`-regular. -/
theorem exists_affinePartition_regular {n : ℕ} (f : BitString n → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset (AffineSubspace Bool (BitString n)),
      (∀ π ∈ P, (π : Set (BitString n)).Nonempty) ∧
      (∀ x : BitString n, ∃! π ∈ P, x ∈ π) ∧
      (∀ π ∈ P, ((n - finrank Bool π.direction : ℕ) : ℝ) ≤ 1 / δ ^ 3) ∧
      ((#(@Finset.filter _ (fun π => ¬ IsSubspaceRegular f π δ)
        (fun _ => Classical.propDecidable _) P) : ℝ) / (#P : ℝ) ≤ δ) := by
  classical
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hf x).1], (hf x).2⟩
  let st₀ : GreedyPartitionState n f δ :=
    { t := 0
      parts := {⊤}
      ne_parts := fun π hπ => by
        rw [Finset.mem_singleton.mp hπ]
        exact ⟨0, AffineSubspace.mem_top Bool (BitString n) 0⟩
      dim_eq := fun π hπ => by
        rw [Finset.mem_singleton.mp hπ, AffineSubspace.direction_top,
          ← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin, Nat.sub_zero]
      t_le := Nat.zero_le n
      cover := fun x => ⟨⊤, ⟨Finset.mem_singleton_self ⊤,
          AffineSubspace.mem_top Bool (BitString n) x⟩,
        fun π ⟨hπ, _⟩ => Finset.mem_singleton.mp hπ⟩
      card_pos := by simp
      potential := by
        rw [Nat.cast_zero, zero_mul, Finset.expect_singleton]
        exact sq_nonneg _ }
  let M := Nat.floor (1 / δ ^ 3)
  have hloop : ∀ k : ℕ, ∀ st : GreedyPartitionState n f δ, M - st.t ≤ k →
      ∃ st' : GreedyPartitionState n f δ, (st'.t : ℝ) ≤ 1 / δ ^ 3 ∧
        (#(st'.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ) ≤
          δ * (#st'.parts : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro st hkst
      by_cases hbad : δ * (#st.parts : ℝ) ≤
          (#(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ)
      · obtain ⟨st', hst'⟩ := greedyPartition_step f hδ st hbad
        have hpot_le : st'.parts.expect (affineBiasSq f) ≤ 1 := by
          rw [Finset.expect_eq_sum_div_card]
          have hsum : ∑ π ∈ st'.parts, affineBiasSq f π ≤ (#st'.parts : ℝ) := by
            calc
              ∑ π ∈ st'.parts, affineBiasSq f π ≤ ∑ _π ∈ st'.parts, (1 : ℝ) :=
                Finset.sum_le_sum fun π hπ => affineBiasSq_le_one hf_abs π (st'.ne_parts π hπ)
              _ = (#st'.parts : ℝ) := by simp
          exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)
        have hlt_floor : (M + 1 : ℝ) * δ ^ 3 ≤ 1 := by
          have hst_M : M ≤ st.t := by omega
          have h1 : (M + 1 : ℝ) ≤ st'.t := by
            rw [hst']
            exact_mod_cast Nat.succ_le_succ hst_M
          have h2 : (st'.t : ℝ) * δ ^ 3 ≤ 1 := st'.potential.trans hpot_le
          nlinarith [pow_pos hδ 3]
        have hM_lt : (M : ℝ) + 1 ≤ 1 / δ ^ 3 := by
          rw [le_div_iff₀ (pow_pos hδ 3)]
          exact hlt_floor
        exfalso
        have := Nat.lt_floor_add_one (1 / δ ^ 3)
        linarith
      · have hpot_le : st.parts.expect (affineBiasSq f) ≤ 1 := by
          rw [Finset.expect_eq_sum_div_card]
          have hsum : ∑ π ∈ st.parts, affineBiasSq f π ≤ (#st.parts : ℝ) := by
            calc
              ∑ π ∈ st.parts, affineBiasSq f π ≤ ∑ _π ∈ st.parts, (1 : ℝ) :=
                Finset.sum_le_sum fun π hπ => affineBiasSq_le_one hf_abs π (st.ne_parts π hπ)
              _ = (#st.parts : ℝ) := by simp
          exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)
        have htle : (st.t : ℝ) ≤ 1 / δ ^ 3 := by
          rw [le_div_iff₀ (pow_pos hδ 3)]
          exact st.potential.trans hpot_le
        exact ⟨st, htle, le_of_not_ge hbad⟩
    | succ k ih =>
      intro st hkst
      by_cases hbad : δ * (#st.parts : ℝ) ≤
          (#(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ)
      · obtain ⟨st', hst'⟩ := greedyPartition_step f hδ st hbad
        exact ih st' (by omega)
      · have hpot_le : st.parts.expect (affineBiasSq f) ≤ 1 := by
          rw [Finset.expect_eq_sum_div_card]
          have hsum : ∑ π ∈ st.parts, affineBiasSq f π ≤ (#st.parts : ℝ) := by
            calc
              ∑ π ∈ st.parts, affineBiasSq f π ≤ ∑ _π ∈ st.parts, (1 : ℝ) :=
                Finset.sum_le_sum fun π hπ => affineBiasSq_le_one hf_abs π (st.ne_parts π hπ)
              _ = (#st.parts : ℝ) := by simp
          exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)
        have htle : (st.t : ℝ) ≤ 1 / δ ^ 3 := by
          rw [le_div_iff₀ (pow_pos hδ 3)]
          exact st.potential.trans hpot_le
        exact ⟨st, htle, le_of_not_ge hbad⟩
  obtain ⟨st, htle, hgood⟩ := hloop M st₀ (by simp [st₀])
  refine ⟨st.parts, st.ne_parts, st.cover, ?_, ?_⟩
  · intro π hπ
    have hdim := st.dim_eq π hπ
    have hle_t : n - finrank Bool π.direction = st.t := by
      have := st.t_le
      omega
    rw [hle_t]
    exact htle
  · convert (by rw [div_le_iff₀ (Nat.cast_pos.mpr st.card_pos)]; linarith :
      (#(st.parts.filter fun π => ¬ IsSubspaceRegular f π δ) : ℝ) / (#st.parts : ℝ) ≤ δ)

end GreedyPartition

/-! ### Proposition 3: Green's Regularity Lemma in `𝔽₂ⁿ` -/

section GreenRegularity

/-- Exponential tower of 2's: `twr 0 = 1`, `twr (k + 1) = 2 ^ twr k`. -/
@[expose] def twr : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ twr k

theorem twr_pos (k : ℕ) : 0 < twr k := by
  cases k with
  | zero => exact one_pos
  | succ k => simp [twr]

private theorem twr_step_ineq (k : ℕ) : twr k - 1 + 2 ^ (twr k - 1) ≤ twr (k + 1) - 1 := by
  have hm : ∀ m : ℕ, 1 ≤ m → m + 2 ^ (m - 1) ≤ 2 ^ m := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hm1) with h0 | hm_pos
      · subst h0; decide
      · have ih' := ih hm_pos
        have hle : m + 1 ≤ 2 ^ m := by
          have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
          omega
        calc
          m + 1 + 2 ^ m ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_right hle _
          _ = 2 ^ (m + 1) := by ring
  have hk := hm (twr k) (twr_pos k)
  have htwr1 : 1 ≤ 2 ^ twr k := Nat.one_le_two_pow
  change twr k - 1 + 2 ^ (twr k - 1) ≤ 2 ^ twr k - 1
  have h1 := twr_pos k
  omega

private theorem expect_sq_subspace_eq_sum_sq {ι : Type*} [Fintype ι] (g : (ι → Bool) → ℝ)
    {V W : Submodule Bool (ι → Bool)} (hVW : IsCompl W (orthogonal V)) (α : ι → Bool) :
    (submoduleFinset V).expect (fun x => g (x + α) ^ 2) =
      ∑ γ ∈ submoduleFinset W, (subspaceFourierCoeff g V α γ) ^ 2 := by
  have hexp (x : ι → Bool) (hx : x ∈ submoduleFinset V) :
      g (x + α) = ∑ γ ∈ submoduleFinset W, subspaceFourierCoeff g V α γ * vecChi γ x :=
    (sum_subspaceFourierCoeff_mul_vecChi g hVW α (mem_submoduleFinset.mp hx)).symm
  have hsq : (submoduleFinset V).expect (fun x => g (x + α) ^ 2) =
      (submoduleFinset V).expect (fun x =>
        ∑ γ₁ ∈ submoduleFinset W, ∑ γ₂ ∈ submoduleFinset W,
          (subspaceFourierCoeff g V α γ₁ * subspaceFourierCoeff g V α γ₂) *
            (vecChi γ₁ x * vecChi γ₂ x)) := by
    refine Finset.expect_congr rfl fun x hx => ?_
    rw [sq, hexp x hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    ring
  rw [hsq, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun γ₁ hγ₁ => ?_
  rw [Finset.expect_sum_comm]
  have hinner : ∑ γ₂ ∈ submoduleFinset W,
      (submoduleFinset V).expect (fun x =>
        (subspaceFourierCoeff g V α γ₁ * subspaceFourierCoeff g V α γ₂) *
          (vecChi γ₁ x * vecChi γ₂ x)) =
      (subspaceFourierCoeff g V α γ₁) ^ 2 := by
    have hterm (γ₂ : ι → Bool) (hγ₂ : γ₂ ∈ submoduleFinset W) :
        (submoduleFinset V).expect (fun x =>
          (subspaceFourierCoeff g V α γ₁ * subspaceFourierCoeff g V α γ₂) *
            (vecChi γ₁ x * vecChi γ₂ x)) =
          if γ₁ = γ₂ then (subspaceFourierCoeff g V α γ₁) ^ 2 else 0 := by
      rw [← Finset.mul_expect,
        expect_vecChi_mul_vecChi_of_disjoint hVW.disjoint
          (mem_submoduleFinset.mp hγ₁) (mem_submoduleFinset.mp hγ₂)]
      split_ifs with h
      · subst h; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [hγ₁]
  exact hinner

private theorem subspaceFourierCoeff_avg_sub {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ)
    {V V' : Submodule Bool (ι → Bool)} (hsub : V' ≤ V) (α : ι → Bool) {γ : ι → Bool}
    (hγ : γ ∈ orthogonal V') :
    subspaceFourierCoeff (fun y => subspaceFourierCoeff f V' y 0) V α γ =
      subspaceFourierCoeff f V α γ := by
  simp only [subspaceFourierCoeff_eq_expect]
  have hswap : (submoduleFinset V).expect (fun r =>
      (submoduleFinset V').expect (fun x => f (x + (r + α)) * vecChi 0 x) * vecChi γ r) =
      (submoduleFinset V').expect (fun x =>
        (submoduleFinset V).expect (fun r => f (r + x + α) * vecChi γ (r + x))) := by
    have hrewrite (r : ι → Bool) :
        (submoduleFinset V').expect (fun x => f (x + (r + α)) * vecChi 0 x) * vecChi γ r =
          (submoduleFinset V').expect (fun x => f (r + x + α) * vecChi γ (r + x)) := by
      rw [Finset.expect_mul]
      refine Finset.expect_congr rfl fun x hx => ?_
      rw [mem_submoduleFinset] at hx
      have hchi0 : vecChi (0 : ι → Bool) x = 1 := vecChi_zero x
      have hchix : vecChi γ x = 1 := by
        rw [vecChi_eq_signVal, dotProduct_comm, mem_orthogonal.mp hγ x hx,
          show (0 : Bool) = false from rfl, signVal_false]
      rw [hchi0, mul_one, vecChi_add_right, hchix, mul_one, add_comm r x, add_assoc]
    simp only [hrewrite]
    rw [Finset.expect_comm]
  rw [hswap]
  have hconst (x : ι → Bool) (hx : x ∈ submoduleFinset V') :
      (submoduleFinset V).expect (fun r => f (r + x + α) * vecChi γ (r + x)) =
        (submoduleFinset V).expect (fun y => f (y + α) * vecChi γ y) := by
    have hxV : x ∈ V := hsub (mem_submoduleFinset.mp hx)
    refine Finset.expect_bij (fun r _ => r + x) ?_ (fun _ _ => rfl) ?_ ?_
    · intro r hr
      rw [mem_submoduleFinset] at hr ⊢
      exact V.add_mem hr hxV
    · intro a _ b _ hab
      simpa [add_assoc] using congrArg (· + x) hab
    · intro y hy
      rw [mem_submoduleFinset] at hy
      refine ⟨y + x, mem_submoduleFinset.mpr (V.add_mem hy hxV), ?_⟩
      simp [add_assoc, BitString.add_self]
  calc
    (submoduleFinset V').expect (fun x =>
        (submoduleFinset V).expect (fun r => f (r + x + α) * vecChi γ (r + x)))
      = (submoduleFinset V').expect (fun _ =>
          (submoduleFinset V).expect (fun y => f (y + α) * vecChi γ y)) :=
        Finset.expect_congr rfl hconst
    _ = (submoduleFinset V).expect (fun y => f (y + α) * vecChi γ y) :=
        Finset.expect_const (submoduleFinset_nonempty V') _

private theorem expect_univ_split_compl {n : ℕ} {W V : Submodule Bool (BitString n)}
    (hWV : IsCompl W V) (g : BitString n → ℝ) :
    (Finset.univ : Finset (BitString n)).expect g =
      (submoduleFinset W).expect (fun α => (submoduleFinset V).expect (fun r => g (r + α))) := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hexpV : ∑ α ∈ submoduleFinset W, (submoduleFinset V).expect (fun r => g (r + α)) =
      (∑ α ∈ submoduleFinset W, ∑ r ∈ submoduleFinset V, g (r + α)) /
        (#(submoduleFinset V) : ℝ) := by
    simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hexpV, div_div]
  have hsum : (Finset.univ : Finset (BitString n)).sum g =
      ∑ α ∈ submoduleFinset W, ∑ r ∈ submoduleFinset V, g (r + α) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.2 + p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨α₁, r₁⟩ h₁ ⟨α₂, r₂⟩ h₂ heq
      rw [Finset.mem_product, mem_submoduleFinset, mem_submoduleFinset] at h₁ h₂
      have heq' : (Submodule.prodEquivOfIsCompl W V hWV) (⟨α₁, h₁.1⟩, ⟨r₁, h₁.2⟩) =
          (Submodule.prodEquivOfIsCompl W V hWV) (⟨α₂, h₂.1⟩, ⟨r₂, h₂.2⟩) := by
        change α₁ + r₁ = α₂ + r₂
        rw [add_comm α₁ r₁, add_comm α₂ r₂]
        exact heq
      have hinj := (Submodule.prodEquivOfIsCompl W V hWV).injective heq'
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hinj))
        (congrArg Subtype.val (congrArg Prod.snd hinj))
    · intro x _
      let p := (Submodule.prodEquivOfIsCompl W V hWV).symm x
      have hsum_x : p.1.1 + p.2.1 = x :=
        (Submodule.prodEquivOfIsCompl W V hWV).apply_symm_apply x
      refine ⟨(p.1.1, p.2.1), Finset.mem_product.mpr
        ⟨mem_submoduleFinset.mpr p.1.2, mem_submoduleFinset.mpr p.2.2⟩, ?_⟩
      dsimp only
      rw [add_comm, hsum_x]
  have hcard : #(Finset.univ : Finset (BitString n)) =
      #(submoduleFinset W) * #(submoduleFinset V) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      card_submoduleFinset, card_submoduleFinset, ← pow_add]
    have hsum_dim := finrank_sup_add_finrank_inf_bool W V
    have htop_dim : finrank Bool (⊤ : Submodule Bool (BitString n)) = n := by
      rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    rw [hWV.codisjoint.eq_top, hWV.disjoint.eq_bot, finrank_bot, add_zero, htop_dim] at hsum_dim
    exact congrArg (2 ^ ·) hsum_dim
  rw [hsum, hcard, Nat.cast_mul, mul_comm (#(submoduleFinset W) : ℝ)]

private theorem expect_univ_subspaceBiasSq {n : ℕ} (f : BitString n → ℝ)
    {V W : Submodule Bool (BitString n)} (hVW : IsCompl W V) :
    (Finset.univ : Finset (BitString n)).expect (fun x => subspaceFourierCoeff f V x 0 ^ 2) =
      (submoduleFinset W).expect (fun α => subspaceFourierCoeff f V α 0 ^ 2) := by
  rw [expect_univ_split_compl hVW]
  refine Finset.expect_congr rfl fun α _ => ?_
  have hconst (r : BitString n) (hr : r ∈ submoduleFinset V) :
      subspaceFourierCoeff f V (r + α) 0 ^ 2 = subspaceFourierCoeff f V α 0 ^ 2 := by
    have hmem : r + α ∈ AffineSubspace.mk' α V := by
      rw [AffineSubspace.mem_mk', bit_vsub_eq_add, add_assoc, BitString.add_self, add_zero]
      exact mem_submoduleFinset.mp hr
    have hcon := abs_subspaceFourierCoeff_congr (f := f) (γ := 0) hmem
    rw [← sq_abs (subspaceFourierCoeff f V (r + α) 0), hcon, sq_abs]
  rw [Finset.expect_congr rfl hconst, Finset.expect_const (submoduleFinset_nonempty V)]

private theorem green_step {n : ℕ} (f : BitString n → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (V : Submodule Bool (BitString n))
    [DecidablePred fun α : BitString n => ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ]
    (hbad : δ * (2 ^ n : ℝ) ≤
      (#(Finset.univ.filter fun α : BitString n =>
        ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ) : ℝ)) :
    ∃ V' : Submodule Bool (BitString n), V' ≤ V ∧
      (n - finrank Bool V') ≤ (n - finrank Bool V) + 2 ^ (n - finrank Bool V) ∧
      (Finset.univ : Finset (BitString n)).expect (fun x => subspaceFourierCoeff f V x 0 ^ 2) +
        δ ^ 3 ≤
        (Finset.univ : Finset (BitString n)).expect
          (fun x => subspaceFourierCoeff f V' x 0 ^ 2) := by
  classical
  obtain ⟨W_cos, hW_cos⟩ := exists_isCompl_bool V
  obtain ⟨W_dual, hW_dual⟩ := exists_isCompl_bool (orthogonal V)
  have hcos_card : (#(submoduleFinset W_cos) : ℝ) = 2 ^ (n - finrank Bool V) := by
    rw [card_submoduleFinset]
    have hsum := finrank_sup_add_finrank_inf_bool W_cos V
    have htop_dim : finrank Bool (⊤ : Submodule Bool (BitString n)) = n := by
      rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    rw [hW_cos.symm.codisjoint.eq_top, hW_cos.symm.disjoint.eq_bot, finrank_bot, add_zero,
      htop_dim] at hsum
    have : finrank Bool W_cos = n - finrank Bool V := Nat.eq_sub_of_add_eq hsum.symm
    rw [this]
    norm_cast
  have hfrac_cos :
      δ * (#(submoduleFinset W_cos) : ℝ) ≤
        (#((submoduleFinset W_cos).filter fun α =>
          ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ) : ℝ) := by
    have hbad_eq :
        #(Finset.univ.filter fun α : BitString n =>
          ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ) =
          #(submoduleFinset V) *
            #((submoduleFinset W_cos).filter fun α =>
              ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ) := by
      let S_univ := Finset.univ.filter fun α : BitString n =>
        ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ
      let S_cos := (submoduleFinset W_cos).filter fun α =>
        ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ
      have hcard_prod : #(S_cos ×ˢ submoduleFinset V) = #S_univ := by
        refine Finset.card_bij (fun p _ => p.1 + p.2) ?_ ?_ ?_
        · rintro ⟨α, r⟩ hp
          rw [Finset.mem_product, Finset.mem_filter, mem_submoduleFinset,
            mem_submoduleFinset] at hp
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun hreg => hp.1.2 ?_⟩
          have heq : AffineSubspace.mk' (α + r) V = AffineSubspace.mk' α V := by
            have hmem : α + r ∈ AffineSubspace.mk' α V := by
              rw [AffineSubspace.mem_mk', bit_vsub_eq_add, add_comm α r, add_assoc,
                BitString.add_self, add_zero]
              exact hp.2
            simpa [AffineSubspace.direction_mk'] using AffineSubspace.mk'_eq hmem
          exact heq ▸ hreg
        · rintro ⟨α₁, r₁⟩ h₁ ⟨α₂, r₂⟩ h₂ heq
          rw [Finset.mem_product, Finset.mem_filter, mem_submoduleFinset,
            mem_submoduleFinset] at h₁ h₂
          have happ1 : Submodule.prodEquivOfIsCompl W_cos V hW_cos.symm (⟨α₁, h₁.1.1⟩, ⟨r₁, h₁.2⟩) =
              α₁ + r₁ := rfl
          have happ2 : Submodule.prodEquivOfIsCompl W_cos V hW_cos.symm (⟨α₂, h₂.1.1⟩, ⟨r₂, h₂.2⟩) =
              α₂ + r₂ := rfl
          have hinj := (Submodule.prodEquivOfIsCompl W_cos V hW_cos.symm).injective
            (happ1.trans (heq.trans happ2.symm))
          exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hinj))
            (congrArg Subtype.val (congrArg Prod.snd hinj))
        · intro x hx
          rw [Finset.mem_filter] at hx
          let p := (Submodule.prodEquivOfIsCompl W_cos V hW_cos.symm).symm x
          have hsum : p.1.1 + p.2.1 = x :=
            (Submodule.prodEquivOfIsCompl W_cos V hW_cos.symm).apply_symm_apply x
          refine ⟨(p.1.1, p.2.1), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_submoduleFinset.mpr p.1.2, fun hreg => hx.2 ?_⟩,
            mem_submoduleFinset.mpr p.2.2⟩, hsum⟩
          dsimp only at hreg
          have heq : AffineSubspace.mk' x V = AffineSubspace.mk' p.1.1 V := by
            have hmem : x ∈ AffineSubspace.mk' p.1.1 V := by
              rw [AffineSubspace.mem_mk', bit_vsub_eq_add, ← hsum, add_comm p.1.1 p.2.1,
                add_assoc, BitString.add_self, add_zero]
              exact p.2.2
            simpa [AffineSubspace.direction_mk'] using AffineSubspace.mk'_eq hmem
          exact heq ▸ hreg
      rw [← hcard_prod, Finset.card_product, mul_comm]
    rw [hbad_eq, Nat.cast_mul] at hbad
    have hprod_card : #(submoduleFinset W_cos) * #(submoduleFinset V) = 2 ^ n := by
      have hcardV : #(submoduleFinset V) = 2 ^ finrank Bool V := card_submoduleFinset V
      have hsum := finrank_sup_add_finrank_inf_bool W_cos V
      have htop_dim : finrank Bool (⊤ : Submodule Bool (BitString n)) = n := by
        rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin]
      rw [hW_cos.symm.codisjoint.eq_top, hW_cos.symm.disjoint.eq_bot, finrank_bot, add_zero,
        htop_dim] at hsum
      rw [card_submoduleFinset, hcardV, ← pow_add]
      congr 1
      exact hsum.symm
    have hV_pos : (0 : ℝ) < #(submoduleFinset V) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (submoduleFinset_nonempty V))
    have h2n : (2 ^ n : ℝ) = (#(submoduleFinset W_cos) : ℝ) * #(submoduleFinset V) := by
      exact_mod_cast hprod_card.symm
    rw [h2n] at hbad
    nlinarith
  let badCos := (submoduleFinset W_cos).filter fun α =>
    ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ
  have hbad_pick : ∀ α ∈ badCos, ∃ γ ∈ W_dual, γ ≠ 0 ∧
      δ < |subspaceFourierCoeff f V α γ| := by
    intro α hα
    have hnot : ¬ IsSubspaceRegular f (AffineSubspace.mk' α V) δ := (Finset.mem_filter.mp hα).2
    rw [isSubspaceRegular_iff_forall_mem_compl hW_dual.symm] at hnot
    push Not at hnot
    exact hnot
  choose γBad hγBad_mem hγBad_ne hγBad_gt using hbad_pick
  let S_gens : Finset (BitString n) := badCos.attach.image fun p => γBad p.1 p.2
  let B : Submodule Bool (BitString n) := Submodule.span Bool (S_gens : Set (BitString n))
  let V' : Submodule Bool (BitString n) := V ⊓ orthogonal B
  have hV'_le : V' ≤ V := inf_le_left
  have hB_le_orth : B ≤ orthogonal V' := by
    rw [Submodule.span_le]
    intro γ hγ
    rw [SetLike.mem_coe, mem_orthogonal]
    intro x hx
    rw [dotProduct_comm]
    exact mem_orthogonal.mp hx.2 γ (Submodule.subset_span hγ)
  have hdim_codim : n - finrank Bool V' ≤ (n - finrank Bool V) + 2 ^ (n - finrank Bool V) := by
    have horth_sum := finrank_orthogonal_add_finrank_bool V
    have horth_sum' := finrank_orthogonal_add_finrank_bool V'
    rw [Fintype.card_fin] at horth_sum horth_sum'
    have hle_orth : orthogonal V' ≤ orthogonal V ⊔ B := by
      have hdual : (V ⊓ orthogonal B) = orthogonal (orthogonal V ⊔ B) := by
        ext x
        rw [Submodule.mem_inf, mem_orthogonal, mem_orthogonal]
        constructor
        · rintro ⟨hxV, hxB⟩ w hw
          rw [Submodule.mem_sup] at hw
          rcases hw with ⟨u, hu, b, hb, rfl⟩
          have hxVV : x ∈ orthogonal (orthogonal V) := by
            rwa [orthogonal_orthogonal_bool V]
          rw [add_dotProduct, mem_orthogonal.mp hxVV u hu, hxB b hb]
          rfl
        · intro h
          refine ⟨?_, fun b hb => h b (Submodule.mem_sup_right hb)⟩
          rw [← orthogonal_orthogonal_bool V, mem_orthogonal]
          intro u hu
          exact h u (Submodule.mem_sup_left hu)
      rw [show V' = orthogonal (orthogonal V ⊔ B) from hdual, orthogonal_orthogonal_bool]
    have hfin_sup :
        finrank Bool (orthogonal V') ≤ finrank Bool (orthogonal V) + finrank Bool B := by
      have h1 : finrank Bool (orthogonal V') ≤ finrank Bool ↥(orthogonal V ⊔ B) := by
        simpa [← finrank_submoduleZModIso] using
          Submodule.finrank_mono ((submoduleZModIso (Fin n)).monotone hle_orth)
      have h2 := finrank_sup_add_finrank_inf_bool (orthogonal V) B
      exact h1.trans ((Nat.le_add_right _ _).trans_eq h2)
    have hfin_span : ∀ T : Finset (BitString n),
        finrank Bool (Submodule.span Bool (T : Set (BitString n))) ≤ #T := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.coe_empty, Submodule.span_empty, finrank_bot, Finset.card_empty]
      | @insert a T ha ih =>
        rw [Finset.coe_insert, Submodule.span_insert, Finset.card_insert_of_notMem ha]
        have h1 : finrank Bool ↥(Bool ∙ a) ≤ 1 := by
          by_cases ha0 : a = 0
          · subst ha0
            rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
            exact Nat.zero_le 1
          · exact (finrank_span_singleton_bool ha0).le
        have hsup := finrank_sup_add_finrank_inf_bool
          (Bool ∙ a) (Submodule.span Bool (T : Set (BitString n)))
        exact (Nat.le_add_right _ _).trans
          (hsup.le.trans ((Nat.add_le_add h1 ih).trans_eq (Nat.add_comm 1 #T)))
    have hfin_B : finrank Bool B ≤ #S_gens := hfin_span S_gens
    have hS_card : #S_gens ≤ 2 ^ (n - finrank Bool V) := by
      calc
        #S_gens ≤ #badCos.attach := Finset.card_image_le
        _ = #badCos := Finset.card_attach
        _ ≤ #(submoduleFinset W_cos) := Finset.card_filter_le _ _
        _ = 2 ^ (n - finrank Bool V) := by exact_mod_cast hcos_card
    have horthV : n - finrank Bool V = finrank Bool (orthogonal V) := by
      calc
        n - finrank Bool V = (finrank Bool (orthogonal V) + finrank Bool V) - finrank Bool V := by
          rw [horth_sum]
        _ = finrank Bool (orthogonal V) := Nat.add_sub_cancel _ _
    have horthV' : n - finrank Bool V' = finrank Bool (orthogonal V') := by
      calc
        n - finrank Bool V' =
            (finrank Bool (orthogonal V') + finrank Bool V') - finrank Bool V' := by
          rw [horth_sum']
        _ = finrank Bool (orthogonal V') := Nat.add_sub_cancel _ _
    rw [horthV, horthV']
    exact hfin_sup.trans (Nat.add_le_add_left (hfin_B.trans (horthV ▸ hS_card)) _)
  have hpot_inc :
      (Finset.univ : Finset (BitString n)).expect (fun x => subspaceFourierCoeff f V x 0 ^ 2) +
        δ ^ 3 ≤
      (Finset.univ : Finset (BitString n)).expect (fun x => subspaceFourierCoeff f V' x 0 ^ 2) := by
    rw [expect_univ_subspaceBiasSq f hW_cos.symm, expect_univ_split_compl hW_cos.symm]
    have hpoint (α : BitString n) :
        (submoduleFinset V).expect (fun r => subspaceFourierCoeff f V' (r + α) 0 ^ 2) ≥
          subspaceFourierCoeff f V α 0 ^ 2 +
            if hα : α ∈ badCos then
              (subspaceFourierCoeff f V α (γBad α hα)) ^ 2
            else 0 := by
      have hpars := expect_sq_subspace_eq_sum_sq (fun y => subspaceFourierCoeff f V' y 0)
        hW_dual.symm α
      rw [hpars]
      have hterm0 : subspaceFourierCoeff (fun y => subspaceFourierCoeff f V' y 0) V α 0 =
          subspaceFourierCoeff f V α 0 :=
        subspaceFourierCoeff_avg_sub f hV'_le α (orthogonal V').zero_mem
      split_ifs with hα
      · have hne0 : γBad α hα ≠ 0 := hγBad_ne α hα
        have hmemW : γBad α hα ∈ W_dual := hγBad_mem α hα
        have hterm1 :
            subspaceFourierCoeff (fun y => subspaceFourierCoeff f V' y 0) V α (γBad α hα) =
              subspaceFourierCoeff f V α (γBad α hα) := by
          refine subspaceFourierCoeff_avg_sub f hV'_le α (hB_le_orth (Submodule.subset_span ?_))
          exact Finset.mem_image.mpr ⟨⟨α, hα⟩, Finset.mem_attach _ _, rfl⟩
        have hpair_sub : ({0, γBad α hα} : Finset (BitString n)) ⊆ submoduleFinset W_dual := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_submoduleFinset]
          rcases hx with rfl | rfl
          · exact W_dual.zero_mem
          · exact hmemW
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun γ => subspaceFourierCoeff (fun y => subspaceFourierCoeff f V' y 0) V α γ ^ 2)
          hpair_sub fun _ _ _ => sq_nonneg _
        rw [Finset.sum_pair hne0.symm, hterm0, hterm1] at hle
        exact hle
      · rw [add_zero]
        have h0_sub : ({0} : Finset (BitString n)) ⊆ submoduleFinset W_dual := by
          intro x hx
          rw [Finset.mem_singleton.mp hx, mem_submoduleFinset]
          exact W_dual.zero_mem
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun γ => subspaceFourierCoeff (fun y => subspaceFourierCoeff f V' y 0) V α γ ^ 2)
          h0_sub fun _ _ _ => sq_nonneg _
        simpa [hterm0] using hle
    have hsum_ge :
        (submoduleFinset W_cos).expect (fun α =>
          (submoduleFinset V).expect (fun r => subspaceFourierCoeff f V' (r + α) 0 ^ 2)) ≥
          (submoduleFinset W_cos).expect (fun α => subspaceFourierCoeff f V α 0 ^ 2) +
            (submoduleFinset W_cos).expect (fun α =>
              if α ∈ badCos then δ ^ 2 else 0) := by
      rw [← Finset.expect_add_distrib, Finset.expect_eq_sum_div_card,
        Finset.expect_eq_sum_div_card]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun α _ => ?_) (Nat.cast_nonneg _)
      have hp := hpoint α
      split_ifs at hp ⊢ with hα
      · have hlt : δ < |subspaceFourierCoeff f V α (γBad α hα)| := hγBad_gt α hα
        have hsq : δ ^ 2 ≤ subspaceFourierCoeff f V α (γBad α hα) ^ 2 := by
          nlinarith [sq_abs (subspaceFourierCoeff f V α (γBad α hα))]
        linarith
      · linarith
    have hbad_exp :
        (submoduleFinset W_cos).expect (fun α => if α ∈ badCos then δ ^ 2 else (0 : ℝ)) ≥
          δ ^ 3 := by
      rw [Finset.expect_eq_sum_div_card]
      have hfilt : ∑ α ∈ submoduleFinset W_cos, (if α ∈ badCos then δ ^ 2 else (0 : ℝ)) =
          (#badCos : ℝ) * δ ^ 2 := by
        rw [← Finset.sum_filter]
        have hsub : (submoduleFinset W_cos).filter (· ∈ badCos) = badCos := by
          ext α
          simp [badCos]
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      have hW_pos : (0 : ℝ) < #(submoduleFinset W_cos) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (submoduleFinset_nonempty W_cos))
      rw [ge_iff_le, le_div_iff₀ hW_pos]
      nlinarith [sq_nonneg δ]
    linarith
  exact ⟨V', hV'_le, hdim_codim, hpot_inc⟩

/-- **Proposition 3 (Green, Theorem 2.1 in [9])**: For any `f : BitString n → Bool` and `δ > 0`,
there exists a subspace `V` of codimension at most `twr ⌈1 / δ^3⌉` such that all but at most a
`δ`-fraction of cosets `α + V` are `δ`-regular. -/
theorem green_regularity_lemma {n : ℕ} (f : BitString n → Bool) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Submodule Bool (BitString n),
      n - finrank Bool V ≤ twr (Nat.ceil (1 / δ ^ 3)) ∧
      ((#(@Finset.filter _ (fun α : BitString n =>
          ¬ IsSubspaceRegular (fun x => if f x then (1 : ℝ) else 0)
            (AffineSubspace.mk' α V) δ)
        (fun _ => Classical.propDecidable _) Finset.univ) : ℝ) / (2 ^ n : ℝ) ≤ δ) := by
  classical
  let g : BitString n → ℝ := fun x => if f x then (1 : ℝ) else 0
  have hg : ∀ x, |g x| ≤ 1 := fun x => by cases hfx : f x <;> simp [g, hfx]
  let M := Nat.floor (1 / δ ^ 3)
  have hloop : ∀ k : ℕ, ∀ t : ℕ, M - t ≤ k →
      ∀ V : Submodule Bool (BitString n),
      n - finrank Bool V ≤ twr t - 1 →
      (t : ℝ) * δ ^ 3 ≤
        (Finset.univ : Finset (BitString n)).expect (fun x => subspaceFourierCoeff g V x 0 ^ 2) →
      ∃ V' : Submodule Bool (BitString n),
        n - finrank Bool V' ≤ twr M ∧
        (#(Finset.univ.filter fun α : BitString n =>
          ¬ IsSubspaceRegular g (AffineSubspace.mk' α V') δ) : ℝ) / (2 ^ n : ℝ) ≤ δ := by
    intro k
    induction k with
    | zero =>
      intro t hkt V hcodim hpot
      by_cases hbad : δ * (2 ^ n : ℝ) ≤
          (#(Finset.univ.filter fun α : BitString n =>
            ¬ IsSubspaceRegular g (AffineSubspace.mk' α V) δ) : ℝ)
      · obtain ⟨V', _, _, hpot'⟩ := green_step g hδ V hbad
        have hpot_le :
            (Finset.univ : Finset (BitString n)).expect
              (fun x => subspaceFourierCoeff g V' x 0 ^ 2) ≤ 1 := by
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          have hsum : ∑ x : BitString n, subspaceFourierCoeff g V' x 0 ^ 2 ≤ ((2 ^ n : ℕ) : ℝ) := by
            calc
              ∑ x : BitString n, subspaceFourierCoeff g V' x 0 ^ 2 ≤
                  ∑ _x : BitString n, (1 : ℝ) := by
                refine Finset.sum_le_sum fun x _ => ?_
                rw [sq_le_one_iff_abs_le_one]
                exact abs_subspaceFourierCoeff_le_one hg V' x 0
              _ = ((2 ^ n : ℕ) : ℝ) := by simp
          exact div_le_one_of_le₀ hsum (by positivity)
        have hM_le : M ≤ t := by omega
        have hlt_floor : ((M + 1 : ℕ) : ℝ) * δ ^ 3 ≤ 1 := by
          have h1 : ((M + 1 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ hM_le
          have h2 : ((t : ℝ) + 1) * δ ^ 3 ≤
              (Finset.univ : Finset (BitString n)).expect
                (fun x => subspaceFourierCoeff g V' x 0 ^ 2) := by
            linarith
          exact (mul_le_mul_of_nonneg_right h1 (pow_pos hδ 3).le).trans (h2.trans hpot_le)
        have hM_lt : (M : ℝ) + 1 ≤ 1 / δ ^ 3 := by
          rw [le_div_iff₀ (pow_pos hδ 3)]
          push_cast at hlt_floor
          exact hlt_floor
        exfalso
        have := Nat.lt_floor_add_one (1 / δ ^ 3)
        linarith
      · have htM : t ≤ M := by
          have hpot_le :
              (Finset.univ : Finset (BitString n)).expect
                (fun x => subspaceFourierCoeff g V x 0 ^ 2) ≤ 1 := by
            rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin]
            have hsum :
                ∑ x : BitString n, subspaceFourierCoeff g V x 0 ^ 2 ≤ ((2 ^ n : ℕ) : ℝ) := by
              calc
                ∑ x : BitString n, subspaceFourierCoeff g V x 0 ^ 2 ≤
                    ∑ _x : BitString n, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  rw [sq_le_one_iff_abs_le_one]
                  exact abs_subspaceFourierCoeff_le_one hg V x 0
                _ = ((2 ^ n : ℕ) : ℝ) := by simp
            exact div_le_one_of_le₀ hsum (by positivity)
          have htle_r : (t : ℝ) ≤ 1 / δ ^ 3 := by
            rw [le_div_iff₀ (pow_pos hδ 3)]
            exact hpot.trans hpot_le
          exact Nat.le_floor htle_r
        have htwr_mono : ∀ a b : ℕ, a ≤ b → twr a ≤ twr b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step b _ ih =>
            refine ih.trans ?_
            change twr b ≤ 2 ^ twr b
            exact Nat.le_of_lt Nat.lt_two_pow_self
        refine ⟨V, hcodim.trans ((Nat.sub_le _ _).trans (htwr_mono t M htM)), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith [le_of_not_ge hbad]
    | succ k ih =>
      intro t hkt V hcodim hpot
      by_cases hbad : δ * (2 ^ n : ℝ) ≤
          (#(Finset.univ.filter fun α : BitString n =>
            ¬ IsSubspaceRegular g (AffineSubspace.mk' α V) δ) : ℝ)
      · obtain ⟨V', _, hdim', hpot'⟩ := green_step g hδ V hbad
        have hcodim' : n - finrank Bool V' ≤ twr (t + 1) - 1 := by
          calc
            n - finrank Bool V' ≤ (n - finrank Bool V) + 2 ^ (n - finrank Bool V) := hdim'
            _ ≤ (twr t - 1) + 2 ^ (twr t - 1) :=
              Nat.add_le_add hcodim (Nat.pow_le_pow_right (by omega) hcodim)
            _ ≤ twr (t + 1) - 1 := twr_step_ineq t
        exact ih (t + 1) (by omega) V' hcodim' (by push_cast; linarith)
      · have htM : t ≤ M := by
          have hpot_le :
              (Finset.univ : Finset (BitString n)).expect
                (fun x => subspaceFourierCoeff g V x 0 ^ 2) ≤ 1 := by
            rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin]
            have hsum :
                ∑ x : BitString n, subspaceFourierCoeff g V x 0 ^ 2 ≤ ((2 ^ n : ℕ) : ℝ) := by
              calc
                ∑ x : BitString n, subspaceFourierCoeff g V x 0 ^ 2 ≤
                    ∑ _x : BitString n, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  rw [sq_le_one_iff_abs_le_one]
                  exact abs_subspaceFourierCoeff_le_one hg V x 0
                _ = ((2 ^ n : ℕ) : ℝ) := by simp
            exact div_le_one_of_le₀ hsum (by positivity)
          have htle_r : (t : ℝ) ≤ 1 / δ ^ 3 := by
            rw [le_div_iff₀ (pow_pos hδ 3)]
            exact hpot.trans hpot_le
          exact Nat.le_floor htle_r
        have htwr_mono : ∀ a b : ℕ, a ≤ b → twr a ≤ twr b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step b _ ih =>
            refine ih.trans ?_
            change twr b ≤ 2 ^ twr b
            exact Nat.le_of_lt Nat.lt_two_pow_self
        refine ⟨V, hcodim.trans ((Nat.sub_le _ _).trans (htwr_mono t M htM)), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith [le_of_not_ge hbad]
  have htop_codim : n - finrank Bool (⊤ : Submodule Bool (BitString n)) ≤ twr 0 - 1 := by
    rw [← finrank_submoduleZModIso, map_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Nat.sub_self]
    exact Nat.zero_le _
  obtain ⟨V, hcodimV, hfracV⟩ := hloop M 0 (by simp) ⊤ htop_codim (by
    rw [Nat.cast_zero, zero_mul, Finset.expect_eq_sum_div_card]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have htwr_mono : ∀ a b : ℕ, a ≤ b → twr a ≤ twr b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b _ ih =>
      refine ih.trans ?_
      change twr b ≤ 2 ^ twr b
      exact Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨V, hcodimV.trans (htwr_mono M (Nat.ceil (1 / δ ^ 3))
    (Nat.floor_le_ceil (1 / δ ^ 3))), ?_⟩
  convert hfracV

end GreenRegularity

end Papers.lipics_icalp_2023_83
