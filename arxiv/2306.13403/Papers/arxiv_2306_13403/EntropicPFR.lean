module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.Combinatorics.Additive.PFRConjecture

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Papers.arxiv_2306_13403.RandomVariablesToSets
import Papers.arxiv_2306_13403.SmallEntropicDoubling

/-!
# Entropic Formulation of PFR over `𝔽₂`

This module formalizes Section 8 (Proposition 1.10 and Proposition 8.1) of Green–Manners–Tao,
*Sumsets and entropy revisited* (`arXiv:2306.13403`), establishing the equivalence between the
Polynomial Freiman–Ruzsa conjecture over `𝔽₂` and its entropic formulation, together with the
quantitative subgroup-approximation bound in terms of any `𝔽₂`-PFR covering exponent.

## Main declarations

- `Papers.arxiv_2306_13403.one_le_of_hasF2PFRCoveringExponent`: every `𝔽₂`-PFR covering exponent
  `c` satisfies `1 ≤ c`.
- `Papers.arxiv_2306_13403.exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent`:
  quantitative subgroup approximation from any `𝔽₂`-PFR covering exponent `c`: there exists
  `C > 0` such that any finitely supported `𝔽₂^D`-valued random variables `p, q` admit a finite
  subgroup `H ≤ Fin D → ZMod 2` within distance `C * k * (1 + k ^ (c - 1))` of both `p` and `q`,
  where `k = d_ent(p, q)`.
- `Papers.arxiv_2306_13403.f2PFRConjecture_iff_entropic`: full equivalence between
  `Finset.F2PFRConjecture` and linear entropic subgroup approximation over `𝔽₂^D`.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Section 1 & Section 8 (`\label{pfr-f2-prop}`, Proposition 1.10):
  `f2PFRConjecture_iff_entropic`.
- Section 8 (`\label{combined}`, Proposition 8.1):
  `exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent` (together with
  `one_le_of_hasF2PFRCoveringExponent`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Filter Finset MeasureTheory Set Topology InformationTheory

namespace Papers.arxiv_2306_13403

section Helpers

private lemma neg_eq_self_zmod2 {D : ℕ} (x : Fin D → ZMod 2) : -x = x := by
  ext i
  change -(x i) = x i
  have h : ∀ z : ZMod 2, -z = z := by decide
  exact h (x i)

private lemma addSubgroup_finset_eq {D : ℕ} (H : AddSubgroup (Fin D → ZMod 2)) :
    ∃ (H_fin : Finset (Fin D → ZMod 2)),
      (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2)) ∧ H_fin.Nonempty := by
  classical
  refine ⟨(Finset.univ : Finset (Fin D → ZMod 2)).filter (· ∈ H), ?_, ?_⟩
  · ext x; simp
  · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩⟩

private lemma exists_addSubgroup_le_and_coset_cover_zmod2 {D : ℕ}
    (U : AddSubgroup (Fin D → ZMod 2)) {M : ℕ} (hM1 : 1 ≤ M) (hMU : M < Nat.card U) :
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (R : Finset (Fin D → ZMod 2)),
      H ≤ U ∧ Nat.card H ≤ M ∧ M < 2 * Nat.card H ∧ #R * Nat.card H ≤ Nat.card U ∧
      (U : Set (Fin D → ZMod 2)) ⊆ (R : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Usub : Submodule (ZMod 2) (Fin D → ZMod 2) :=
    { carrier := (U : Set (Fin D → ZMod 2)), add_mem' := fun ha hb ↦ U.add_mem ha hb,
      zero_mem' := U.zero_mem, smul_mem' := fun c x hx ↦ by
        fin_cases c
        · change (0 : ZMod 2) • x ∈ U; rw [zero_smul]; exact U.zero_mem
        · change (1 : ZMod 2) • x ∈ U; rw [one_smul]; exact hx }
  let d : ℕ := Module.finrank (ZMod 2) Usub
  let e : Usub ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) Usub).equivFun
  have hcard_fin : ∀ k : ℕ, Nat.card (Fin k → ZMod 2) = 2 ^ k := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  have hU_card : Nat.card U = 2 ^ d := by
    change Nat.card Usub = 2 ^ d; rw [Nat.card_congr e.toEquiv, hcard_fin]
  let r : ℕ := Nat.log 2 M
  have h2r_le : 2 ^ r ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : M < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hr_lt_d : r < d := by
    by_contra hge; push Not at hge
    have : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge; omega
  let H : AddSubgroup (Fin D → ZMod 2) :=
    { carrier := { x : Fin D → ZMod 2 | ∃ hx : x ∈ U, ∀ i : Fin d, r ≤ i.1 → e ⟨x, hx⟩ i = 0 }
      zero_mem' := ⟨U.zero_mem, fun i _ ↦ by change e 0 i = 0; rw [map_zero]; rfl⟩
      add_mem' := fun {a b} ⟨ha, ha0⟩ ⟨hb, hb0⟩ ↦ ⟨U.add_mem ha hb, fun i hi ↦ by
        change e (⟨a, ha⟩ + ⟨b, hb⟩) i = 0
        rw [map_add, Pi.add_apply, ha0 i hi, hb0 i hi, add_zero]⟩
      neg_mem' := fun {a} ⟨ha, ha0⟩ ↦ ⟨U.neg_mem ha, fun i hi ↦ by
        change e (-⟨a, ha⟩) i = 0; rw [map_neg, Pi.neg_apply, ha0 i hi, neg_zero]⟩ }
  let eH : H ≃ (Fin r → ZMod 2) :=
    { toFun := fun x i ↦ e ⟨x.1, x.2.1⟩ ⟨i.1, by omega⟩
      invFun := fun w ↦
        ⟨(e.symm (fun i : Fin d ↦ if h : i.1 < r then w ⟨i.1, h⟩ else 0) : Fin D → ZMod 2),
          ⟨(e.symm _).2, fun i hi ↦ by
            have hnot : ¬ i.1 < r := by omega
            change e (e.symm _) i = 0; rw [LinearEquiv.apply_symm_apply]; simp [hnot]⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; change (e.symm _ : Fin D → ZMod 2) = x.1
        have hEq : e.symm (fun i : Fin d ↦
            if h : i.1 < r then e ⟨x.1, x.2.1⟩ ⟨i.1, by omega⟩ else 0) = ⟨x.1, x.2.1⟩ := by
          apply e.injective; rw [LinearEquiv.apply_symm_apply]; ext i
          by_cases hi : i.1 < r <;> [simp [hi]; simp [hi, x.2.2 i (by omega)]]
        exact congrArg Subtype.val hEq
      right_inv := fun w ↦ by
        ext i; change e (e.symm _) ⟨i.1, _⟩ = w i
        rw [LinearEquiv.apply_symm_apply]; simp [i.isLt] }
  have hH_card : Nat.card H = 2 ^ r := by rw [Nat.card_congr eH, hcard_fin]
  let s : (Fin (d - r) → ZMod 2) → (Fin D → ZMod 2) := fun y ↦
    (e.symm (fun i : Fin d ↦ if h : r ≤ i.1 then y ⟨i.1 - r, by omega⟩ else 0) : Fin D → ZMod 2)
  let R : Finset (Fin D → ZMod 2) := univ.image s
  have hR_card : #R ≤ 2 ^ (d - r) :=
    card_image_le.trans_eq (by rw [card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin])
  refine ⟨H, R, fun _ hx ↦ hx.1, hH_card.trans_le h2r_le,
    by rw [hH_card, ← pow_succ']; exact hM_lt, ?_, fun x hx ↦ ?_⟩
  · rw [hH_card, hU_card]
    exact (Nat.mul_le_mul_right _ hR_card).trans_eq
      (by rw [← Nat.pow_add, Nat.sub_add_cancel hr_lt_d.le])
  · let y : Fin (d - r) → ZMod 2 := fun j ↦ e ⟨x, hx⟩ ⟨r + j.1, by omega⟩
    have hdiff_H : x - s y ∈ H := by
      refine ⟨U.sub_mem hx (e.symm _).2, fun i hi ↦ ?_⟩
      have hsub_eq : (⟨x - s y, U.sub_mem hx (e.symm _).2⟩ : Usub) = (⟨x, hx⟩ : Usub) -
          e.symm (fun j : Fin d ↦ if h : r ≤ j.1 then y ⟨j.1 - r, by omega⟩ else 0) :=
        Subtype.ext rfl
      rw [hsub_eq, map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply]
      simp only [hi, ↓reduceDIte, y]
      have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin d) = i := by
        apply Fin.ext; change r + (i.1 - r) = i.1; omega
      rw [hidx, sub_self]
    exact ⟨s y, mem_coe.mpr (mem_image_of_mem s (mem_univ y)),
      x - s y, hdiff_H, add_sub_cancel (s y) x⟩

end Helpers

section ExponentLowerBound

/-- Every `𝔽₂`-PFR covering exponent `c` satisfies `1 ≤ c`. -/
theorem one_le_of_hasF2PFRCoveringExponent {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) : 1 ≤ c := by
  classical
  obtain ⟨C, hC_pos, hcov⟩ := hc
  by_contra hc_lt
  push Not at hc_lt
  have hbound : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) * Real.log 2 - Real.log ((k : ℝ) + 1) ≤
        C * (1 + ((k : ℝ) * Real.log 2) ^ c) := by
    intro k hk2
    let D : ℕ := 2 ^ k
    have hD_pos : 0 < D := Nat.pow_pos (by decide)
    let e : Fin D → (Fin D → ZMod 2) := fun i ↦ Pi.single i (1 : ZMod 2)
    have he_inj : Function.Injective e := by
      intro i j hij
      have hval : e i i = e j i := congrFun hij i
      by_contra hne
      have h10 : (1 : ZMod 2) = 0 := by simp [e, hne] at hval
      exact one_ne_zero h10
    let A : Finset (Fin D → ZMod 2) := (Finset.univ : Finset (Fin D)).image e
    have hA_card : #A = D := by
      rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hAe
      have h0 : #A = 0 := by rw [hAe, Finset.card_empty]
      omega
    have hK1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    have hAA : (#(A + A) : ℝ) ≤ (D : ℝ) * (#A : ℝ) := by
      have hle : #(A + A) ≤ #A * #A := Finset.card_add_le
      have hle' : #(A + A) ≤ D * #A := by simpa [hA_card] using hle
      exact_mod_cast hle'
    obtain ⟨H, instH, F, hH_le, hF_le, hA_cov⟩ := hcov D A (D : ℝ) hA_ne hK1 hAA
    let S : (Fin D → ZMod 2) → Finset (Fin D) :=
      fun f ↦ (Finset.univ : Finset (Fin D)).filter fun i ↦ e i - f ∈ H
    have hS_card : ∀ f : Fin D → ZMod 2, #(S f) ≤ k + 1 := by
      intro f
      by_cases hSne : (S f).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hSne
        have hi₀_H : e i₀ - f ∈ H := (Finset.mem_filter.mp hi₀).2
        let T : Finset (Fin D) := (S f).erase i₀
        let g : { I : Finset (Fin D) // I ⊆ T } → H := fun I ↦
          ⟨∑ r ∈ I.1, (e r - e i₀), H.sum_mem fun r hr ↦ by
            have hrT : r ∈ T := I.2 hr
            have hrS : r ∈ S f := (Finset.mem_erase.mp hrT).2
            have hr_H : e r - f ∈ H := (Finset.mem_filter.mp hrS).2
            have heq : e r - e i₀ = (e r - f) - (e i₀ - f) := by abel
            rw [heq]
            exact H.sub_mem hr_H hi₀_H⟩
        have hg_inj : Function.Injective g := by
          intro I₁ I₂ hI
          apply Subtype.ext
          ext j
          have hval : (g I₁).1 j = (g I₂).1 j := congrFun (congrArg Subtype.val hI) j
          have hsum_eval : ∀ (I : { I : Finset (Fin D) // I ⊆ T }),
              j ∈ T → (g I).1 j = if j ∈ I.1 then (1 : ZMod 2) else 0 := by
            intro I hjT
            have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hjT).1
            change (∑ r ∈ I.1, (e r - e i₀)) j = _
            rw [Finset.sum_apply]
            have hterm : ∀ r ∈ I.1, (e r - e i₀) j = if r = j then (1 : ZMod 2) else 0 := by
              intro r _
              have hei₀ : e i₀ j = 0 := by
                change Pi.single (M := fun _ ↦ ZMod 2) i₀ 1 j = 0
                rw [Pi.single_apply, ite_eq_right (fun h ↦ hj_ne h)]
              change e r j - e i₀ j = _
              rw [hei₀, sub_zero]
              change Pi.single (M := fun _ ↦ ZMod 2) r 1 j = _
              rw [Pi.single_apply]
              by_cases hrj : r = j
              · rw [ite_eq_left hrj.symm, ite_eq_left hrj]
              · rw [ite_eq_right (fun h ↦ hrj h.symm), ite_eq_right hrj]
            rw [Finset.sum_congr rfl hterm]
            simp
          constructor
          · intro hj₁
            have hjT : j ∈ T := I₁.2 hj₁
            have h1 : (g I₁).1 j = 1 := by rw [hsum_eval I₁ hjT, ite_eq_left hj₁]
            have h2 : (g I₂).1 j = 1 := hval.symm.trans h1
            rw [hsum_eval I₂ hjT] at h2
            by_contra hj₂
            rw [ite_eq_right hj₂] at h2
            exact zero_ne_one h2
          · intro hj₂
            have hjT : j ∈ T := I₂.2 hj₂
            have h2 : (g I₂).1 j = 1 := by rw [hsum_eval I₂ hjT, ite_eq_left hj₂]
            have h1 : (g I₁).1 j = 1 := hval.trans h2
            rw [hsum_eval I₁ hjT] at h1
            by_contra hj₁
            rw [ite_eq_right hj₁] at h1
            exact zero_ne_one h1
        have hpow_le : 2 ^ #T ≤ Fintype.card H := by
          have hle := Fintype.card_le_of_injective g hg_inj
          have hcard_pow : Fintype.card { I : Finset (Fin D) // I ⊆ T } = 2 ^ #T := by
            have h1 : Fintype.card { I : Finset (Fin D) // I ⊆ T } = #T.powerset := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr ?_
              exact
                { toFun := fun I ↦ ⟨I.1, Finset.mem_powerset.mpr I.2⟩
                  invFun := fun I ↦ ⟨I.1, Finset.mem_powerset.mp I.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            rw [h1, Finset.card_powerset]
          rwa [hcard_pow] at hle
        have hT_le : #T ≤ k := by
          have hle_D : 2 ^ #T ≤ 2 ^ k := hpow_le.trans (hH_le.trans_eq hA_card)
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_D
        have hS_eq : #(S f) = #T + 1 := by
          rw [Finset.card_erase_add_one hi₀]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; omega
    have hcov_univ : (Finset.univ : Finset (Fin D)) ⊆ F.biUnion S := by
      intro i _
      have heiA : e i ∈ (A : Set (Fin D → ZMod 2)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_univ i))
      obtain ⟨f, hfF, h, hhH, hfh⟩ := Set.mem_add.mp (hA_cov heiA)
      refine Finset.mem_biUnion.mpr
        ⟨f, Finset.mem_coe.mp hfF, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      have heq : e i - f = h := by rw [← hfh, add_sub_cancel_left]
      rwa [heq]
    have hD_le : D ≤ #F * (k + 1) := by
      calc D = #(Finset.univ : Finset (Fin D)) := (Finset.card_fin D).symm
        _ ≤ #(F.biUnion S) := Finset.card_le_card hcov_univ
        _ ≤ ∑ f ∈ F, #(S f) := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ F, (k + 1) := Finset.sum_le_sum fun f _ ↦ hS_card f
        _ = #F * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hD_real : (2 : ℝ) ^ k ≤ (#F : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hD_le
    have hdiv_le : (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ (#F : ℝ) :=
      (div_le_iff₀ hk_pos).mpr hD_real
    have hle_exp : (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ Real.exp (C * (1 + (Real.log (D : ℝ)) ^ c)) :=
      hdiv_le.trans hF_le
    have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ k / ((k : ℝ) + 1) := by positivity
    have hlog_le := Real.log_le_log hpos_lhs hle_exp
    rw [Real.log_exp, Real.log_div (by positivity) hk_pos.ne', Real.log_pow] at hlog_le
    have hlogD : Real.log (D : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp [D]
      push_cast
      rw [Real.log_pow]
    rwa [hlogD] at hlog_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htend : Tendsto (fun k : ℕ ↦
      ((k : ℝ) * Real.log 2 - Real.log ((k : ℝ) + 1)) -
        C * (1 + ((k : ℝ) * Real.log 2) ^ c)) atTop atTop := by
    have htend_x : Tendsto (fun x : ℝ ↦
        (x - Real.log (x / Real.log 2 + 1)) - C * (1 + x ^ c)) atTop atTop := by
      have h_mul : Tendsto (fun x : ℝ ↦
          x * (1 - Real.log (x / Real.log 2 + 1) / x - C / x - C * x ^ (c - 1))) atTop atTop := by
        have h1 : Tendsto (fun x : ℝ ↦ Real.log (x / Real.log 2 + 1) / x) atTop (𝓝 0) := by
          have hscale : Tendsto (fun x : ℝ ↦ x / Real.log 2 + 1) atTop atTop :=
            (tendsto_id.atTop_div_const hlog2_pos).atTop_add tendsto_const_nhds
          have hcomp := (Real.isLittleO_log_id_atTop.comp_tendsto hscale).tendsto_div_nhds_zero
          have hratio : Tendsto (fun x : ℝ ↦ (x / Real.log 2 + 1) / x) atTop
              (𝓝 (1 / Real.log 2)) := by
            have hev : ∀ᶠ x : ℝ in atTop,
                (x / Real.log 2 + 1) / x = 1 / Real.log 2 + x⁻¹ := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              field_simp [hx.ne', hlog2_pos.ne']
            rw [tendsto_congr' hev]
            have hsum := tendsto_const_nhds (x := 1 / Real.log 2) |>.add tendsto_inv_atTop_zero
            simpa only [add_zero] using hsum
          have hprod := hcomp.mul hratio
          have hev2 : ∀ᶠ x : ℝ in atTop,
              ((Real.log ∘ fun y : ℝ ↦ y / Real.log 2 + 1) x /
                (id ∘ fun y : ℝ ↦ y / Real.log 2 + 1) x) * ((x / Real.log 2 + 1) / x) =
                Real.log (x / Real.log 2 + 1) / x := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hden : x / Real.log 2 + 1 ≠ 0 := by positivity
            simp only [Function.comp_apply, id_eq]
            field_simp [hden, hx.ne']
          rw [tendsto_congr' hev2] at hprod
          simpa only [zero_mul] using hprod
        have h2 : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) := by
          have hmul := (tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero
          simpa only [mul_zero, ← div_eq_mul_inv] using hmul
        have h3 : Tendsto (fun x : ℝ ↦ C * x ^ (c - 1)) atTop (𝓝 0) := by
          have hrpow : Tendsto (fun x : ℝ ↦ x ^ (c - 1)) atTop (𝓝 0) := by
            have h0 := tendsto_rpow_neg_atTop (by linarith : 0 < 1 - c)
            simpa only [neg_sub] using h0
          have hmul := (tendsto_const_nhds (x := C)).mul hrpow
          simpa only [mul_zero] using hmul
        have hcoef : Tendsto (fun x : ℝ ↦
            1 - Real.log (x / Real.log 2 + 1) / x - C / x - C * x ^ (c - 1)) atTop (𝓝 1) := by
          have hsub := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2).sub h3
          simpa only [sub_zero] using hsub
        exact tendsto_id.atTop_mul_pos zero_lt_one hcoef
      have hev_eq : ∀ᶠ x : ℝ in atTop,
          x * (1 - Real.log (x / Real.log 2 + 1) / x - C / x - C * x ^ (c - 1)) =
            (x - Real.log (x / Real.log 2 + 1)) - C * (1 + x ^ c) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hpow : x * x ^ (c - 1) = x ^ c := by
          calc x * x ^ (c - 1) = x ^ (1 : ℝ) * x ^ (c - 1) := by rw [Real.rpow_one]
            _ = x ^ (1 + (c - 1)) := (Real.rpow_add hx 1 (c - 1)).symm
            _ = x ^ c := by ring_nf
        calc x * (1 - Real.log (x / Real.log 2 + 1) / x - C / x - C * x ^ (c - 1))
            = x - x * (Real.log (x / Real.log 2 + 1) / x) - x * (C / x) -
                C * (x * x ^ (c - 1)) := by ring
          _ = x - Real.log (x / Real.log 2 + 1) - C - C * x ^ c := by
              rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne', hpow]
          _ = (x - Real.log (x / Real.log 2 + 1)) - C * (1 + x ^ c) := by ring
      exact h_mul.congr' hev_eq
    have hnat_scale : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hlog2_pos
    have hcomp := htend_x.comp hnat_scale
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    simp only [Function.comp_apply]
    have hdiv : (k : ℝ) * Real.log 2 / Real.log 2 + 1 = (k : ℝ) + 1 := by
      field_simp [hlog2_pos.ne']
    rw [hdiv]
  obtain ⟨K₀, hK₀⟩ := (tendsto_atTop.mp htend 1).exists_forall_of_atTop
  let k := max K₀ 2
  have hk2 : 2 ≤ k := le_max_right K₀ 2
  have hkK₀ : K₀ ≤ k := le_max_left K₀ 2
  have h1 := hK₀ k hkK₀
  have h2 := hbound k hk2
  linarith

end ExponentLowerBound

section EntropicPFR

private lemma exists_subgroup_entropicRuzsaDist_le_of_large_dist {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) (hc1 : 1 ≤ c) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ (D : ℕ) (p q : PMF (Fin D → ZMod 2)),
      p.support.Finite → q.support.Finite → ε₀ ≤ entropicRuzsaDist p q →
      ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
        (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
        entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤
          C * entropicRuzsaDist p q * (1 + entropicRuzsaDist p q ^ (c - 1)) ∧
        entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤
          C * entropicRuzsaDist p q * (1 + entropicRuzsaDist p q ^ (c - 1)) := by
  classical
  obtain ⟨C₀, hC₀_pos, hcov⟩ := hc
  let B₁ : ℝ := Real.log 4 / ε₀ + 12
  have hB₁_pos : 0 < B₁ := by positivity
  let C : ℝ := 7 + Real.log 2 / ε₀ + C₀ / ε₀ + C₀ * B₁ ^ c
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun D p q hp hq hk_ge ↦ ?_⟩
  let k := entropicRuzsaDist p q
  have hk_pos : 0 < k := hε₀.trans_le hk_ge
  obtain ⟨S, hS, hUS_q, _, hSS_card⟩ :=
    exists_finset_entropicRuzsaDist_le_six_mul_add_log_two hq hp
  rw [entropicRuzsaDist_comm q p] at hUS_q hSS_card
  have hSS_eq : S - S = S + S := by
    ext z
    simp only [Finset.mem_sub, Finset.mem_add]
    exact ⟨fun ⟨a, ha, b, hb, hz⟩ ↦
        ⟨a, ha, b, hb, by simpa [sub_eq_add_neg, neg_eq_self_zmod2] using hz⟩,
      fun ⟨a, ha, b, hb, hz⟩ ↦
        ⟨a, ha, b, hb, by simpa [sub_eq_add_neg, neg_eq_self_zmod2] using hz⟩⟩
  rw [hSS_eq] at hSS_card
  let K : ℝ := 4 * Real.exp (12 * k)
  have hK_ge4 : 4 ≤ K := by
    dsimp [K]
    have h1 : 1 ≤ Real.exp (12 * k) := Real.one_le_exp (by positivity)
    linarith
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨H, instH, F, hH_le, hF_le, hS_cov⟩ := hcov D S K hS hK1 hSS_card
  obtain ⟨H_fin, hH_coe, hH_ne⟩ := addSubgroup_finset_eq H
  have hH_card_eq : #H_fin = Fintype.card H := by
    have h1 : Fintype.card H = Fintype.card H_fin :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hH_coe]; exact x.2⟩
          invFun := fun x ↦ ⟨x.1, by rw [← SetLike.mem_coe, hH_coe, Finset.mem_coe]; exact x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Fintype.card_coe]
  have hF_ne : F.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨f, hf, _⟩ := Set.mem_add.mp (hS_cov (Finset.mem_coe.mpr hs))
    exact ⟨f, Finset.mem_coe.mp hf⟩
  have hSH_sub : S - H_fin ⊆ F + H_fin := by
    intro z hz
    obtain ⟨s, hs, h, hh, rfl⟩ := Finset.mem_sub.mp hz
    have hs_cov : s ∈ (F : Set (Fin D → ZMod 2)) + (H : Set (Fin D → ZMod 2)) :=
      hS_cov (Finset.mem_coe.mpr hs)
    obtain ⟨f, hf, h', hh', hfh'⟩ := Set.mem_add.mp hs_cov
    have hh_H : h ∈ H := by
      have : h ∈ (H : Set (Fin D → ZMod 2)) := by rw [hH_coe]; exact Finset.mem_coe.mpr hh
      exact this
    have hdiff_H : h' - h ∈ H := H.sub_mem hh' hh_H
    have hdiff_fin : h' - h ∈ H_fin := by
      have : h' - h ∈ (H_fin : Set (Fin D → ZMod 2)) := by rw [← hH_coe]; exact hdiff_H
      exact Finset.mem_coe.mp this
    refine Finset.mem_add.mpr ⟨f, Finset.mem_coe.mp hf, h' - h, hdiff_fin, ?_⟩
    rw [← hfh']
    abel
  have hSH_card : #(S - H_fin) ≤ #F * #H_fin :=
    (Finset.card_le_card hSH_sub).trans Finset.card_add_le
  have hH_le_S : #H_fin ≤ #S := hH_card_eq.symm ▸ hH_le
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hH_pos : (0 : ℝ) < #H_fin := Nat.cast_pos.mpr hH_ne.card_pos
  have hF_pos : (0 : ℝ) < #F := Nat.cast_pos.mpr hF_ne.card_pos
  have hSH_pos : (0 : ℝ) < #(S - H_fin) := Nat.cast_pos.mpr (hS.sub hH_ne).card_pos
  have hH_le_sqrt : (#H_fin : ℝ) ≤ Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) := by
    have hH_S : (#H_fin : ℝ) ≤ #S := by exact_mod_cast hH_le_S
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hdiv_le_F : (#(S - H_fin) : ℝ) / Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) ≤ (#F : ℝ) := by
    have h1 : (#(S - H_fin) : ℝ) ≤ (#F : ℝ) * (#H_fin : ℝ) := by exact_mod_cast hSH_card
    have h2 : (#(S - H_fin) : ℝ) ≤ (#F : ℝ) * Real.sqrt ((#S : ℝ) * (#H_fin : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left hH_le_sqrt hF_pos.le)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hH_pos))).mpr h2
  have hdUS_H : entropicRuzsaDist (PMF.uniformFinset S hS) (PMF.uniformFinset H_fin hH_ne) ≤
      C₀ * (1 + (Real.log K) ^ c) := by
    have h1 := entropicRuzsaDist_uniformFinset_le_addRuzsaDist hS hH_ne
    rw [Finset.addRuzsaDist_def] at h1
    have hlog_le : Real.log ((#(S - H_fin) : ℝ) / Real.sqrt ((#S : ℝ) * (#H_fin : ℝ))) ≤
        Real.log (#F : ℝ) :=
      Real.log_le_log (div_pos hSH_pos (Real.sqrt_pos.mpr (mul_pos hS_pos hH_pos))) hdiv_le_F
    have hlogF : Real.log (#F : ℝ) ≤ C₀ * (1 + (Real.log K) ^ c) := by
      have h := Real.log_le_log hF_pos hF_le
      rwa [Real.log_exp] at h
    exact h1.trans (hlog_le.trans hlogF)
  have hlogK_le : Real.log K ≤ B₁ * k := by
    have hlogK_eq : Real.log K = Real.log 4 + 12 * k := by
      dsimp [K]
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog4_le : Real.log 4 ≤ (Real.log 4 / ε₀) * k := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc Real.log 4 = (Real.log 4 / ε₀) * ε₀ := by field_simp [hε₀.ne']
        _ ≤ (Real.log 4 / ε₀) * k := mul_le_mul_of_nonneg_left hk_ge (by positivity)
    dsimp [B₁]
    linarith
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hpow_le : (Real.log K) ^ c ≤ B₁ ^ c * k ^ c := by
    calc (Real.log K) ^ c ≤ (B₁ * k) ^ c :=
          Real.rpow_le_rpow hlogK_nn hlogK_le (by linarith)
      _ = B₁ ^ c * k ^ c := Real.mul_rpow hB₁_pos.le hk_pos.le
  have hkc_eq : k ^ c = k * k ^ (c - 1) := by
    calc k ^ c = k ^ (1 + (c - 1)) := by ring_nf
      _ = k ^ (1 : ℝ) * k ^ (c - 1) := Real.rpow_add hk_pos 1 (c - 1)
      _ = k * k ^ (c - 1) := by rw [Real.rpow_one]
  have h1_le_k : 1 ≤ (1 / ε₀) * k := by
    calc (1 : ℝ) = (1 / ε₀) * ε₀ := by field_simp [hε₀.ne']
      _ ≤ (1 / ε₀) * k := mul_le_mul_of_nonneg_left hk_ge (by positivity)
  have hd_pH : entropicRuzsaDist p (PMF.uniformFinset H_fin hH_ne) ≤
      (6 * k + Real.log 2) + C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1))) := by
    have htri := entropicRuzsaDist_triangle hp (PMF.finite_support_uniformFinset S hS)
      (PMF.finite_support_uniformFinset H_fin hH_ne)
    rw [entropicRuzsaDist_comm p (PMF.uniformFinset S hS)] at htri
    have hC₀_bound : C₀ * (1 + (Real.log K) ^ c) ≤
        C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1))) := by
      apply mul_le_mul_of_nonneg_left _ hC₀_pos.le
      rw [← hkc_eq]
      exact add_le_add h1_le_k hpow_le
    exact htri.trans (add_le_add hUS_q (hdUS_H.trans hC₀_bound))
  have hd_qH : entropicRuzsaDist q (PMF.uniformFinset H_fin hH_ne) ≤
      k + entropicRuzsaDist p (PMF.uniformFinset H_fin hH_ne) := by
    have htri := entropicRuzsaDist_triangle hq hp (PMF.finite_support_uniformFinset H_fin hH_ne)
    rw [entropicRuzsaDist_comm q p] at htri
    exact htri
  have hkc_nn : 0 ≤ k ^ (c - 1) := Real.rpow_nonneg hk_pos.le (c - 1)
  have hlog2_le : Real.log 2 ≤ (Real.log 2 / ε₀) * k := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.log 2 = (Real.log 2 / ε₀) * ε₀ := by field_simp [hε₀.ne']
      _ ≤ (Real.log 2 / ε₀) * k := mul_le_mul_of_nonneg_left hk_ge (by positivity)
  have hk_le_k1 : k ≤ k * (1 + k ^ (c - 1)) := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * (1 + k ^ (c - 1)) := mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
  have hkk_le : k * k ^ (c - 1) ≤ k * (1 + k ^ (c - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
  have hc1_nn : 0 ≤ 6 + Real.log 2 / ε₀ + C₀ / ε₀ := by positivity
  have hc2_nn : 0 ≤ C₀ * B₁ ^ c := by positivity
  have hc3_nn : 0 ≤ 7 + Real.log 2 / ε₀ + C₀ / ε₀ := by positivity
  have hk1_nn : 0 ≤ k * (1 + k ^ (c - 1)) := mul_nonneg hk_pos.le (by linarith)
  have hrhs_p : (6 * k + Real.log 2) + C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1))) ≤
      C * k * (1 + k ^ (c - 1)) := by
    calc (6 * k + Real.log 2) + C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1)))
        ≤ (6 * k + (Real.log 2 / ε₀) * k) +
            C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1))) := by gcongr
      _ = (6 + Real.log 2 / ε₀ + C₀ / ε₀) * k + (C₀ * B₁ ^ c) * (k * k ^ (c - 1)) := by ring
      _ ≤ (6 + Real.log 2 / ε₀ + C₀ / ε₀) * (k * (1 + k ^ (c - 1))) +
            (C₀ * B₁ ^ c) * (k * (1 + k ^ (c - 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hk_le_k1 hc1_nn)
            (mul_le_mul_of_nonneg_left hkk_le hc2_nn)
      _ = (6 + Real.log 2 / ε₀ + C₀ / ε₀ + C₀ * B₁ ^ c) * (k * (1 + k ^ (c - 1))) := by ring
      _ ≤ C * (k * (1 + k ^ (c - 1))) := by
          apply mul_le_mul_of_nonneg_right _ hk1_nn
          dsimp [C]; linarith
      _ = C * k * (1 + k ^ (c - 1)) := by ring
  have hrhs_q : k + ((6 * k + Real.log 2) + C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1)))) ≤
      C * k * (1 + k ^ (c - 1)) := by
    calc k + ((6 * k + Real.log 2) + C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1))))
        ≤ k + ((6 * k + (Real.log 2 / ε₀) * k) +
            C₀ * ((1 / ε₀) * k + B₁ ^ c * (k * k ^ (c - 1)))) := by gcongr
      _ = (7 + Real.log 2 / ε₀ + C₀ / ε₀) * k + (C₀ * B₁ ^ c) * (k * k ^ (c - 1)) := by ring
      _ ≤ (7 + Real.log 2 / ε₀ + C₀ / ε₀) * (k * (1 + k ^ (c - 1))) +
            (C₀ * B₁ ^ c) * (k * (1 + k ^ (c - 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left hk_le_k1 hc3_nn)
            (mul_le_mul_of_nonneg_left hkk_le hc2_nn)
      _ = (7 + Real.log 2 / ε₀ + C₀ / ε₀ + C₀ * B₁ ^ c) * (k * (1 + k ^ (c - 1))) := by ring
      _ = C * k * (1 + k ^ (c - 1)) := by dsimp [C]; ring
  refine ⟨H, H_fin, hH_coe, hH_ne, hd_pH.trans hrhs_p, ?_⟩
  exact hd_qH.trans ((add_le_add_right hd_pH k).trans hrhs_q)

private lemma subConv_uniformFinset_apply_toReal {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {U_fin : Finset (Fin D → ZMod 2)} (hU_ne : U_fin.Nonempty)
    (x₀ : Fin D → ZMod 2) :
    ((PMF.uniformFinset A hA).subConv (PMF.uniformFinset U_fin hU_ne) x₀).toReal =
      (#(A.filter fun a ↦ a - x₀ ∈ U_fin) : ℝ) / ((#A : ℝ) * (#U_fin : ℝ)) := by
  let uA : PMF (Fin D → ZMod 2) := PMF.uniformFinset A hA
  let uU : PMF (Fin D → ZMod 2) := PMF.uniformFinset U_fin hU_ne
  let U_coset : Finset (Fin D → ZMod 2) := A.filter fun a ↦ a - x₀ ∈ U_fin
  have htsum : uA.subConv uU x₀ =
      ∑ a ∈ A, if a - x₀ ∈ U_fin then (#A : ℝ≥0∞)⁻¹ * (#U_fin : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.subConv_apply, tsum_eq_sum (s := A) fun a ha ↦ by
      simp [uA, (uA.apply_eq_zero_iff a).2 (by simpa [uA] using ha)]]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [PMF.uniformFinset_apply_of_mem hA ha]
    by_cases hax : a - x₀ ∈ U_fin
    · rw [ite_eq_left hax, PMF.uniformFinset_apply_of_mem hU_ne hax]
    · rw [ite_eq_right hax, PMF.uniformFinset_apply_of_notMem hU_ne hax, mul_zero]
  have hcard : uA.subConv uU x₀ = (#U_coset : ℝ≥0∞) * ((#A : ℝ≥0∞)⁻¹ * (#U_fin : ℝ≥0∞)⁻¹) := by
    rw [htsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_inv, ← div_eq_mul_inv]

private lemma exists_x0_subConv_lower_bound {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {K C₀ : ℝ}
    (U_fin : Finset (Fin D → ZMod 2)) (hU_ne : U_fin.Nonempty)
    (hd_AU_K : entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset U_fin hU_ne) ≤
      C₀ * Real.log K) :
    ∃ x₀ : Fin D → ZMod 2,
      Real.exp (-C₀ * Real.log K) / Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) ≤
        (#(A.filter fun a ↦ a - x₀ ∈ U_fin) : ℝ) / ((#A : ℝ) * (#U_fin : ℝ)) := by
  let uA : PMF (Fin D → ZMod 2) := PMF.uniformFinset A hA
  have huA_fin : uA.support.Finite := PMF.finite_support_uniformFinset A hA
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hU_pos : (0 : ℝ) < #U_fin := Nat.cast_pos.mpr hU_ne.card_pos
  let diff := uA.subConv (PMF.uniformFinset U_fin hU_ne)
  have hdiff_fin : diff.support.Finite :=
    PMF.finite_support_subConv huA_fin (PMF.finite_support_uniformFinset U_fin hU_ne)
  obtain ⟨x₀, _, hx₀_ge⟩ := exists_exp_neg_pmfEntropy_le hdiff_fin
  have hHdiff : pmfEntropy diff ≤
      C₀ * Real.log K + (Real.log #A + Real.log #U_fin) / 2 := by
    have heq : entropicRuzsaDist uA (PMF.uniformFinset U_fin hU_ne) =
        pmfEntropy diff - (Real.log #A + Real.log #U_fin) / 2 := by
      rw [entropicRuzsaDist_def, pmfEntropy_uniformFinset A hA,
        pmfEntropy_uniformFinset U_fin hU_ne]
    linarith
  have hx₀_lb : Real.exp (-C₀ * Real.log K) / Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) ≤
      (diff x₀).toReal := by
    have hsqrt_eq : Real.exp (-((Real.log #A + Real.log #U_fin) / 2)) =
        (Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)))⁻¹ := by
      have hlog_mul : Real.log #A + Real.log #U_fin = Real.log ((#A : ℝ) * (#U_fin : ℝ)) :=
        (Real.log_mul hA_pos.ne' hU_pos.ne').symm
      rw [hlog_mul, ← Real.log_sqrt (mul_nonneg hA_pos.le hU_pos.le),
        Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (mul_pos hA_pos hU_pos))]
    have hexp_le : Real.exp (-(C₀ * Real.log K + (Real.log #A + Real.log #U_fin) / 2)) ≤
        Real.exp (-pmfEntropy diff) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsum_neg : -C₀ * Real.log K + -((Real.log #A + Real.log #U_fin) / 2) =
        -(C₀ * Real.log K + (Real.log #A + Real.log #U_fin) / 2) := by ring
    calc Real.exp (-C₀ * Real.log K) / Real.sqrt ((#A : ℝ) * (#U_fin : ℝ))
        = Real.exp (-C₀ * Real.log K) * Real.exp (-((Real.log #A + Real.log #U_fin) / 2)) := by
          rw [hsqrt_eq, div_eq_mul_inv]
      _ = Real.exp (-(C₀ * Real.log K + (Real.log #A + Real.log #U_fin) / 2)) := by
          rw [← Real.exp_add, hsum_neg]
      _ ≤ Real.exp (-pmfEntropy diff) := hexp_le
      _ ≤ (diff x₀).toReal := hx₀_ge
  exact ⟨x₀, hx₀_lb.trans_eq (subConv_uniformFinset_apply_toReal hA hU_ne x₀)⟩

private lemma exists_coset_lower_bound_of_entropicRuzsaDist {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {K C₀ : ℝ}
    (U_fin : Finset (Fin D → ZMod 2)) (hU_ne : U_fin.Nonempty)
    (hd_AU_K : entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset U_fin hU_ne) ≤
      C₀ * Real.log K)
    (hdiff_ent : |Real.log #A - Real.log #U_fin| ≤ 2 * C₀ * Real.log K) :
    ∃ (x₀ : Fin D → ZMod 2) (U_coset : Finset (Fin D → ZMod 2)),
      U_coset ⊆ A ∧ (∀ a ∈ U_coset, a - x₀ ∈ U_fin) ∧ U_coset.Nonempty ∧
      Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) ≤ (#U_coset : ℝ) := by
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hU_pos : (0 : ℝ) < #U_fin := Nat.cast_pos.mpr hU_ne.card_pos
  obtain ⟨x₀, h1⟩ := exists_x0_subConv_lower_bound hA U_fin hU_ne hd_AU_K
  let U_coset : Finset (Fin D → ZMod 2) := A.filter fun a ↦ a - x₀ ∈ U_fin
  have hU_coset_ne : U_coset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    have h0 : (#U_coset : ℝ) / ((#A : ℝ) * (#U_fin : ℝ)) = 0 := by
      rw [h_empty, Finset.card_empty]; simp
    have hpos : 0 < Real.exp (-C₀ * Real.log K) / Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) := by
      positivity
    linarith
  have hmul : Real.exp (-C₀ * Real.log K) * Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) ≤
      (#U_coset : ℝ) := by
    have hden_pos : (0 : ℝ) < (#A : ℝ) * (#U_fin : ℝ) := mul_pos hA_pos hU_pos
    have hmul_den := mul_le_mul_of_nonneg_right h1 hden_pos.le
    have hsqrt_ne : Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hden_pos).ne'
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul_den
    have hmul_eq : Real.exp (-C₀ * Real.log K) * Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) =
        Real.exp (-C₀ * Real.log K) / Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) *
          ((#A : ℝ) * (#U_fin : ℝ)) := by
      have hsq : Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) * Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) =
          (#A : ℝ) * (#U_fin : ℝ) := Real.mul_self_sqrt hden_pos.le
      rw [div_mul_eq_mul_div, eq_div_iff hsqrt_ne, mul_assoc, hsq]
    exact hmul_eq ▸ hmul_den
  have hAU_ratio : Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) ≤ (#A : ℝ) := by
    rw [abs_le] at hdiff_ent
    have hlog : Real.log #U_fin - 2 * C₀ * Real.log K ≤ Real.log #A := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_sub, Real.exp_log hU_pos, Real.exp_log hA_pos] at hexp
    have hneg_eq : -2 * C₀ * Real.log K = -(2 * C₀ * Real.log K) := by ring
    calc Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ)
        = (#U_fin : ℝ) / Real.exp (2 * C₀ * Real.log K) := by
          rw [hneg_eq, Real.exp_neg, div_eq_mul_inv, mul_comm]
      _ ≤ (#A : ℝ) := hexp
  have hsqrt_lb : Real.exp (-C₀ * Real.log K) * (#U_fin : ℝ) ≤
      Real.sqrt ((#A : ℝ) * (#U_fin : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have h2eq : (Real.exp (-C₀ * Real.log K)) ^ 2 = Real.exp (-2 * C₀ * Real.log K) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hpow_eq : (Real.exp (-C₀ * Real.log K) * (#U_fin : ℝ)) ^ 2 =
        Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) * (#U_fin : ℝ) := by
      calc (Real.exp (-C₀ * Real.log K) * (#U_fin : ℝ)) ^ 2
          = Real.exp (-C₀ * Real.log K) ^ 2 * (#U_fin : ℝ) ^ 2 := mul_pow _ _ 2
        _ = Real.exp (-2 * C₀ * Real.log K) * ((#U_fin : ℝ) * (#U_fin : ℝ)) := by rw [h2eq, sq]
        _ = Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) * (#U_fin : ℝ) := (mul_assoc _ _ _).symm
    exact hpow_eq.trans_le (mul_le_mul_of_nonneg_right hAU_ratio hU_pos.le)
  have hsum_exp : Real.exp (-C₀ * Real.log K) * Real.exp (-C₀ * Real.log K) =
      Real.exp (-2 * C₀ * Real.log K) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlb : Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) ≤ (#U_coset : ℝ) := by
    have hmul_assoc : Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) =
        Real.exp (-C₀ * Real.log K) * (Real.exp (-C₀ * Real.log K) * (#U_fin : ℝ)) := by
      rw [← mul_assoc, hsum_exp]
    exact hmul_assoc.trans_le
      ((mul_le_mul_of_nonneg_left hsqrt_lb (Real.exp_pos _).le).trans hmul)
  exact ⟨x₀, U_coset, Finset.filter_subset _ _, fun a ha ↦ (Finset.mem_filter.mp ha).2,
    hU_coset_ne, hlb⟩

private lemma card_add_le_exp_mul_of_coset_lb {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {K C₀ : ℝ} (hK_pos : 0 < K) (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ))
    {U_fin U_coset : Finset (Fin D → ZMod 2)} (hU_ne : U_fin.Nonempty)
    (hdiff_ent : |Real.log #A - Real.log #U_fin| ≤ 2 * C₀ * Real.log K)
    (hU_coset_sub : U_coset ⊆ A)
    (hU_coset_lb : Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) ≤ (#U_coset : ℝ)) :
    (#(A + U_coset) : ℝ) ≤ (K * Real.exp (4 * C₀ * Real.log K)) * (#U_coset : ℝ) := by
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hU_pos : (0 : ℝ) < #U_fin := Nat.cast_pos.mpr hU_ne.card_pos
  have hUA_add : (#(A + U_coset) : ℝ) ≤ K * (#A : ℝ) := by
    have hsub : A + U_coset ⊆ A + A := Finset.add_subset_add_left hU_coset_sub
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hAK
  have h1 : (#U_fin : ℝ) ≤ Real.exp (2 * C₀ * Real.log K) * (#U_coset : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hU_coset_lb
      (Real.exp_pos (2 * C₀ * Real.log K)).le
    have hcancel : Real.exp (2 * C₀ * Real.log K) * Real.exp (-2 * C₀ * Real.log K) = 1 := by
      have h0 : 2 * C₀ * Real.log K + -2 * C₀ * Real.log K = 0 := by ring
      rw [← Real.exp_add, h0, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have h2 : (#A : ℝ) ≤ Real.exp (2 * C₀ * Real.log K) * (#U_fin : ℝ) := by
    rw [abs_le] at hdiff_ent
    have hlog : Real.log #A ≤ 2 * C₀ * Real.log K + Real.log #U_fin := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hA_pos, Real.exp_add, Real.exp_log hU_pos] at hexp
    exact hexp
  have h4eq : Real.exp (2 * C₀ * Real.log K) * Real.exp (2 * C₀ * Real.log K) =
      Real.exp (4 * C₀ * Real.log K) := by
    rw [← Real.exp_add]; congr 1; ring
  have h_pos_A : (#A : ℝ) ≤ Real.exp (4 * C₀ * Real.log K) * (#U_coset : ℝ) := by
    have hstep := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * C₀ * Real.log K)).le
    rw [← mul_assoc, h4eq] at hstep
    exact h2.trans hstep
  have hle := mul_le_mul_of_nonneg_left h_pos_A hK_pos.le
  rw [← mul_assoc] at hle
  exact hUA_add.trans hle

private lemma subset_add_addSubgroup_of_cov {D : ℕ}
    {A F₁ U_fin U_coset : Finset (Fin D → ZMod 2)}
    (U : AddSubgroup (Fin D → ZMod 2))
    (hU_coe : (U : Set (Fin D → ZMod 2)) = (U_fin : Set (Fin D → ZMod 2)))
    {x₀ : Fin D → ZMod 2}
    (hU_coset_mem : ∀ a ∈ U_coset, a - x₀ ∈ U_fin)
    (hA_cov_F₁ : A ⊆ F₁ + (U_coset - U_coset)) :
    (A : Set (Fin D → ZMod 2)) ⊆
      (F₁ : Set (Fin D → ZMod 2)) + (U : Set (Fin D → ZMod 2)) := by
  intro a ha
  have ha_fin : a ∈ F₁ + (U_coset - U_coset) := hA_cov_F₁ (Finset.mem_coe.mp ha)
  obtain ⟨f, hf, d, hd, hfd⟩ := Finset.mem_add.mp ha_fin
  obtain ⟨u₁, hu₁, u₂, hu₂, hud⟩ := Finset.mem_sub.mp hd
  have hu₁U : u₁ - x₀ ∈ U := by
    have hmem : u₁ - x₀ ∈ (U_fin : Set (Fin D → ZMod 2)) :=
      Finset.mem_coe.mpr (hU_coset_mem u₁ hu₁)
    rwa [← hU_coe] at hmem
  have hu₂U : u₂ - x₀ ∈ U := by
    have hmem : u₂ - x₀ ∈ (U_fin : Set (Fin D → ZMod 2)) :=
      Finset.mem_coe.mpr (hU_coset_mem u₂ hu₂)
    rwa [← hU_coe] at hmem
  have hsubU : u₁ - u₂ ∈ U := by
    have heq : u₁ - u₂ = (u₁ - x₀) - (u₂ - x₀) := by abel
    rw [heq]
    exact U.sub_mem hu₁U hu₂U
  refine Set.mem_add.mpr ⟨f, Finset.mem_coe.mpr hf, u₁ - u₂, hsubU, ?_⟩
  rw [hud, hfd]

private lemma exp_add_one_mul_log {K C₀ : ℝ} (hK_pos : 0 < K) :
    K * Real.exp (4 * C₀ * Real.log K) = Real.exp ((4 * C₀ + 1) * Real.log K) := by
  calc K * Real.exp (4 * C₀ * Real.log K)
      = Real.exp (Real.log K) * Real.exp (4 * C₀ * Real.log K) := by rw [Real.exp_log hK_pos]
    _ = Real.exp (Real.log K + 4 * C₀ * Real.log K) := (Real.exp_add _ _).symm
    _ = Real.exp ((4 * C₀ + 1) * Real.log K) := by congr 1; ring

private lemma exists_ruzsa_coset_cover_core {D : ℕ}
    {A : Finset (Fin D → ZMod 2)}
    (U : AddSubgroup (Fin D → ZMod 2)) (U_fin : Finset (Fin D → ZMod 2))
    (hU_coe : (U : Set (Fin D → ZMod 2)) = (U_fin : Set (Fin D → ZMod 2)))
    {x₀ : Fin D → ZMod 2} {U_coset : Finset (Fin D → ZMod 2)}
    (hU_coset_mem : ∀ a ∈ U_coset, a - x₀ ∈ U_fin)
    (hU_coset_ne : U_coset.Nonempty)
    {M : ℝ} (hUU_cov : (#(A + U_coset) : ℝ) ≤ M * (#U_coset : ℝ)) :
    ∃ F₁ : Finset (Fin D → ZMod 2),
      (#F₁ : ℝ) ≤ M ∧
      (A : Set (Fin D → ZMod 2)) ⊆
        (F₁ : Set (Fin D → ZMod 2)) + (U : Set (Fin D → ZMod 2)) := by
  obtain ⟨F₁, _, hF₁_card, hA_cov_F₁⟩ := Finset.ruzsa_covering_add hU_coset_ne hUU_cov
  exact ⟨F₁, hF₁_card, subset_add_addSubgroup_of_cov U hU_coe hU_coset_mem hA_cov_F₁⟩

private lemma exists_ruzsa_coset_cover_of_lb {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {K C₀ : ℝ} (hK_pos : 0 < K) (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ))
    (U : AddSubgroup (Fin D → ZMod 2)) (U_fin : Finset (Fin D → ZMod 2))
    (hU_coe : (U : Set (Fin D → ZMod 2)) = (U_fin : Set (Fin D → ZMod 2)))
    (hU_ne : U_fin.Nonempty)
    (hdiff_ent : |Real.log #A - Real.log #U_fin| ≤ 2 * C₀ * Real.log K)
    {x₀ : Fin D → ZMod 2} {U_coset : Finset (Fin D → ZMod 2)}
    (hU_coset_sub : U_coset ⊆ A) (hU_coset_mem : ∀ a ∈ U_coset, a - x₀ ∈ U_fin)
    (hU_coset_ne : U_coset.Nonempty)
    (hU_coset_lb : Real.exp (-2 * C₀ * Real.log K) * (#U_fin : ℝ) ≤ (#U_coset : ℝ)) :
    ∃ F₁ : Finset (Fin D → ZMod 2),
      (#F₁ : ℝ) ≤ Real.exp ((4 * C₀ + 1) * Real.log K) ∧
      (A : Set (Fin D → ZMod 2)) ⊆
        (F₁ : Set (Fin D → ZMod 2)) + (U : Set (Fin D → ZMod 2)) := by
  have hUU_cov : (#(A + U_coset) : ℝ) ≤
      (K * Real.exp (4 * C₀ * Real.log K)) * (#U_coset : ℝ) :=
    card_add_le_exp_mul_of_coset_lb hA hK_pos hAK hU_ne hdiff_ent hU_coset_sub hU_coset_lb
  rw [exp_add_one_mul_log hK_pos] at hUU_cov
  exact exists_ruzsa_coset_cover_core U U_fin hU_coe hU_coset_mem hU_coset_ne hUU_cov

private lemma exists_coset_cover_of_entropicRuzsaDist {D : ℕ}
    {A : Finset (Fin D → ZMod 2)} (hA : A.Nonempty)
    {K C₀ : ℝ} (hK_pos : 0 < K) (hAK : (#(A + A) : ℝ) ≤ K * (#A : ℝ))
    (U : AddSubgroup (Fin D → ZMod 2)) (U_fin : Finset (Fin D → ZMod 2))
    (hU_coe : (U : Set (Fin D → ZMod 2)) = (U_fin : Set (Fin D → ZMod 2)))
    (hU_ne : U_fin.Nonempty)
    (hd_AU_K : entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset U_fin hU_ne) ≤
      C₀ * Real.log K) :
    |Real.log #A - Real.log #U_fin| ≤ 2 * C₀ * Real.log K ∧
      ∃ F₁ : Finset (Fin D → ZMod 2),
        (#F₁ : ℝ) ≤ Real.exp ((4 * C₀ + 1) * Real.log K) ∧
        (A : Set (Fin D → ZMod 2)) ⊆
          (F₁ : Set (Fin D → ZMod 2)) + (U : Set (Fin D → ZMod 2)) := by
  have hdiff_ent : |Real.log #A - Real.log #U_fin| ≤ 2 * C₀ * Real.log K := by
    have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist
      (PMF.finite_support_uniformFinset A hA) (PMF.finite_support_uniformFinset U_fin hU_ne)
    rw [pmfEntropy_uniformFinset A hA, pmfEntropy_uniformFinset U_fin hU_ne] at habs
    have hmul := mul_le_mul_of_nonneg_left hd_AU_K (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_assoc] at hmul
    exact habs.trans hmul
  obtain ⟨_, U_coset, hsub, hmem, hU_coset_ne, hU_coset_lb⟩ :=
    exists_coset_lower_bound_of_entropicRuzsaDist hA U_fin hU_ne hd_AU_K hdiff_ent
  exact ⟨hdiff_ent, exists_ruzsa_coset_cover_of_lb hA hK_pos hAK U U_fin hU_coe hU_ne hdiff_ent
    hsub hmem hU_coset_ne hU_coset_lb⟩

/-- If every pair of finitely supported `𝔽₂^D`-valued random variables `p, q` lies within
entropic Ruzsa distance `C * d_ent(p, q)` of some uniform subgroup distribution `U_H`, then
`Finset.F2PFRConjecture` holds. -/
theorem f2PFRConjecture_of_entropic :
    (∃ C > 0, ∀ (D : ℕ) (p q : PMF (Fin D → ZMod 2)),
      p.support.Finite → q.support.Finite →
      ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
        (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
        entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤ C * entropicRuzsaDist p q ∧
        entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤ C * entropicRuzsaDist p q) →
    Finset.F2PFRConjecture := by
  classical
  rintro ⟨C₀, hC₀_pos, hent⟩
  rw [Finset.f2PFRConjecture_def, Finset.hasF2PFRCoveringExponent_iff_two_le zero_le_one]
  let C : ℝ := 6 * C₀ + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun D A K hA hK2 hAK ↦ ?_⟩
  have hK_pos : 0 < K := by linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
  let uA : PMF (Fin D → ZMod 2) := PMF.uniformFinset A hA
  have huA_fin : uA.support.Finite := PMF.finite_support_uniformFinset A hA
  have hneg_uA : uA.map Neg.neg = uA := by
    have hneg_id : (Neg.neg : (Fin D → ZMod 2) → (Fin D → ZMod 2)) = id :=
      funext neg_eq_self_zmod2
    rw [hneg_id, PMF.map_id]
  have hd_uA : entropicRuzsaDist uA uA ≤ Real.log K := by
    have hdoub : entropicDoublingFinset A hA ≤ (σ[A] : ℝ) := entropicDoublingFinset_le_addConst hA
    have hσ_le : (σ[A] : ℝ) ≤ K := by
      have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
      have hσ_eq : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
      rw [hσ_eq]
      exact (div_le_iff₀ hA_pos).mpr hAK
    have heq : entropicDoublingFinset A hA = Real.exp (entropicRuzsaDist uA uA) := by
      rw [entropicDoublingFinset_def, entropicDoubling_eq_exp_entropicRuzsaDist_neg, hneg_uA]
    have hle_exp : Real.exp (entropicRuzsaDist uA uA) ≤ K := heq ▸ (hdoub.trans hσ_le)
    have hlog := Real.log_le_log (Real.exp_pos _) hle_exp
    rwa [Real.log_exp] at hlog
  obtain ⟨U, U_fin, hU_coe, hU_ne, hd_AU, _⟩ := hent D uA uA huA_fin huA_fin
  have hd_AU_K : entropicRuzsaDist uA (PMF.uniformFinset U_fin hU_ne) ≤ C₀ * Real.log K :=
    hd_AU.trans (mul_le_mul_of_nonneg_left hd_uA hC₀_pos.le)
  obtain ⟨hdiff_ent, F₁, hF₁_exp, hA_cov_U⟩ :=
    exists_coset_cover_of_entropicRuzsaDist hA hK_pos hAK U U_fin hU_coe hU_ne hd_AU_K
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hU_pos : (0 : ℝ) < #U_fin := Nat.cast_pos.mpr hU_ne.card_pos
  have hUA_ratio : (#U_fin : ℝ) ≤ Real.exp (2 * C₀ * Real.log K) * (#A : ℝ) := by
    rw [abs_le] at hdiff_ent
    have hlog : Real.log #U_fin ≤ 2 * C₀ * Real.log K + Real.log #A := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hU_pos, Real.exp_add, Real.exp_log hA_pos] at hexp
  have hU_natCard : Nat.card U = #U_fin := by
    have h1 : Fintype.card U = Fintype.card U_fin :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hU_coe]; exact x.2⟩
          invFun := fun x ↦ ⟨x.1, by rw [← SetLike.mem_coe, hU_coe, Finset.mem_coe]; exact x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [Nat.card_eq_fintype_card, h1, Fintype.card_coe]
  rcases le_or_gt (Nat.card U) #A with hU_le | hA_lt_U
  · let instU : Fintype U := Fintype.ofFinite U
    refine ⟨U, instU, F₁, ?_, ?_, hA_cov_U⟩
    · rwa [← Nat.card_eq_fintype_card (α := U)]
    · refine hF₁_exp.trans (Real.exp_le_exp.mpr ?_)
      rw [Real.rpow_one]
      have hC_ge : 4 * C₀ + 1 ≤ C := by dsimp [C]; linarith
      exact mul_le_mul_of_nonneg_right hC_ge hlogK_pos.le
  · obtain ⟨H, R, _, hH_le, hA_lt_2H, hRH_le, hU_cov⟩ :=
      exists_addSubgroup_le_and_coset_cover_zmod2 U hA.card_pos hA_lt_U
    let instH : Fintype H := Fintype.ofFinite H
    have hR_card : (#R : ℝ) ≤ 2 * Real.exp (2 * C₀ * Real.log K) := by
      have h1 : (#R : ℝ) * (#A : ℝ) ≤ 2 * (#U_fin : ℝ) := by
        have hA2H : (#A : ℝ) ≤ 2 * (Nat.card H : ℝ) := by exact_mod_cast hA_lt_2H.le
        have hRH : (#R : ℝ) * (Nat.card H : ℝ) ≤ (Nat.card U : ℝ) := by exact_mod_cast hRH_le
        rw [← hU_natCard]
        linarith [mul_le_mul_of_nonneg_left hA2H (Nat.cast_nonneg #R)]
      have h2 : (#R : ℝ) * (#A : ℝ) ≤ 2 * Real.exp (2 * C₀ * Real.log K) * (#A : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right h2 hA_pos
    have hcov_H : (A : Set (Fin D → ZMod 2)) ⊆
        ((F₁ + R : Finset (Fin D → ZMod 2)) : Set (Fin D → ZMod 2)) +
          (H : Set (Fin D → ZMod 2)) := by
      intro a ha
      obtain ⟨f, hf, u, hu, rfl⟩ := hA_cov_U ha
      obtain ⟨ρ, hρ, h, hh, rfl⟩ := hU_cov hu
      exact ⟨f + ρ, Finset.mem_coe.mpr (Finset.add_mem_add (Finset.mem_coe.mp hf)
        (Finset.mem_coe.mp hρ)), h, hh, add_assoc f ρ h⟩
    refine ⟨H, instH, F₁ + R, ?_, ?_, hcov_H⟩
    · rwa [← Nat.card_eq_fintype_card (α := H)]
    · have hcard_add : (#(F₁ + R) : ℝ) ≤ (#F₁ : ℝ) * (#R : ℝ) := by
        exact_mod_cast Finset.card_add_le
      have h2_le_K : (2 : ℝ) ≤ Real.exp (Real.log K) := by rwa [Real.exp_log hK_pos]
      calc (#(F₁ + R) : ℝ) ≤ (#F₁ : ℝ) * (#R : ℝ) := hcard_add
        _ ≤ Real.exp ((4 * C₀ + 1) * Real.log K) * (2 * Real.exp (2 * C₀ * Real.log K)) :=
            mul_le_mul hF₁_exp hR_card (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp ((4 * C₀ + 1) * Real.log K) *
              (Real.exp (Real.log K) * Real.exp (2 * C₀ * Real.log K)) := by
            gcongr
        _ = Real.exp (C * (Real.log K) ^ (1 : ℝ)) := by
            rw [Real.rpow_one, ← Real.exp_add, ← Real.exp_add]
            congr 1; dsimp [C]; ring

/-- Given any `𝔽₂`-PFR covering exponent `c`, there exists an absolute constant `C > 0`
(depending on `c`) such that for every `D : ℕ` and any finitely supported `𝔽₂^D`-valued random
variables `p, q` with `k = d_ent(p, q)`, there exists a finite subgroup `H ≤ Fin D → ZMod 2` such
that both `d_ent(p, U_H)` and `d_ent(q, U_H)` are at most `C * k * (1 + k ^ (c - 1))`. -/
theorem exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) :
    ∃ C > 0, ∀ (D : ℕ) (p q : PMF (Fin D → ZMod 2)),
      p.support.Finite → q.support.Finite →
      let k := entropicRuzsaDist p q
      ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
        (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
        entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤ C * k * (1 + k ^ (c - 1)) ∧
        entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤ C * k * (1 + k ^ (c - 1)) := by
  have hc1 : 1 ≤ c := one_le_of_hasF2PFRCoveringExponent hc
  obtain ⟨ε₀, hε₀_pos, hsmall⟩ := exists_eps_subgroup_entropicRuzsaDist_le_twelve_mul
  obtain ⟨C₁, hC₁_pos, hlarge⟩ :=
    exists_subgroup_entropicRuzsaDist_le_of_large_dist hc hc1 hε₀_pos
  let C : ℝ := max 12 C₁
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 12 C₁)
  refine ⟨C, hC_pos, fun D p q hp hq ↦ ?_⟩
  dsimp only
  let k := entropicRuzsaDist p q
  have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hp hq
  have hkc_nn : 0 ≤ k ^ (c - 1) := Real.rpow_nonneg hk_nn (c - 1)
  have h1_le : 1 ≤ 1 + k ^ (c - 1) := by linarith
  rcases le_or_gt k ε₀ with hk_le | hk_gt
  · obtain ⟨H, H_fin, hH_coe, hH_ne, hpH, hqH⟩ := hsmall hp hq hk_le
    have h12_le : 12 * k ≤ C * k * (1 + k ^ (c - 1)) := by
      have hC12 : (12 : ℝ) ≤ C := le_max_left 12 C₁
      calc 12 * k = 12 * k * 1 := by ring
        _ ≤ C * k * (1 + k ^ (c - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC12 hk_nn) h1_le zero_le_one
              (mul_nonneg hC_pos.le hk_nn)
    exact ⟨H, H_fin, hH_coe, hH_ne, hpH.trans h12_le, hqH.trans h12_le⟩
  · obtain ⟨H, H_fin, hH_coe, hH_ne, hpH, hqH⟩ := hlarge D p q hp hq hk_gt.le
    have hC₁_le : C₁ * k * (1 + k ^ (c - 1)) ≤ C * k * (1 + k ^ (c - 1)) := by
      have hC_ge : C₁ ≤ C := le_max_right 12 C₁
      have hk1_nn : 0 ≤ k * (1 + k ^ (c - 1)) := mul_nonneg hk_nn (by linarith)
      calc C₁ * k * (1 + k ^ (c - 1)) = C₁ * (k * (1 + k ^ (c - 1))) := by ring
        _ ≤ C * (k * (1 + k ^ (c - 1))) := mul_le_mul_of_nonneg_right hC_ge hk1_nn
        _ = C * k * (1 + k ^ (c - 1)) := by ring
    exact ⟨H, H_fin, hH_coe, hH_ne, hpH.trans hC₁_le, hqH.trans hC₁_le⟩

/-- The Polynomial Freiman–Ruzsa conjecture over `𝔽₂` (`Finset.F2PFRConjecture`) is equivalent
to the existence of an absolute constant `C > 0` such that any two finitely supported
`𝔽₂^D`-valued random variables `p, q` satisfy `d_ent(p, U_H) ≤ C * d_ent(p, q)` and
`d_ent(q, U_H) ≤ C * d_ent(p, q)` for some subgroup `H ≤ Fin D → ZMod 2`. -/
theorem f2PFRConjecture_iff_entropic :
    Finset.F2PFRConjecture ↔
      ∃ C > 0, ∀ (D : ℕ) (p q : PMF (Fin D → ZMod 2)),
        p.support.Finite → q.support.Finite →
        ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
          (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
          entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤ C * entropicRuzsaDist p q ∧
          entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤ C * entropicRuzsaDist p q := by
  constructor
  · intro hpfr
    rw [Finset.f2PFRConjecture_def] at hpfr
    obtain ⟨C, hC_pos, hbound⟩ :=
      exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent hpfr
    refine ⟨2 * C, by linarith, fun D p q hp hq ↦ ?_⟩
    obtain ⟨H, H_fin, hH_coe, hH_ne, hpH, hqH⟩ := hbound D p q hp hq
    have hpow0 : (entropicRuzsaDist p q) ^ ((1 : ℝ) - 1) = 1 := by
      rw [sub_self, Real.rpow_zero]
    rw [hpow0] at hpH hqH
    have heq : C * entropicRuzsaDist p q * (1 + 1) = 2 * C * entropicRuzsaDist p q := by ring
    exact ⟨H, H_fin, hH_coe, hH_ne, hpH.trans_eq heq, hqH.trans_eq heq⟩
  · exact f2PFRConjecture_of_entropic

end EntropicPFR


end Papers.arxiv_2306_13403

end
