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

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_13403.NearUniformCoupling
import Papers.arxiv_2306_13403.RandomVariablesToSets

/-!
# Very Small Entropic Doubling and Subgroup Approximation

This module formalizes Lemma 5.2 and Proposition 1.3 of Green–Manners–Tao, *Sumsets and entropy
revisited* (`arXiv:2306.13403`), showing that finitely supported group-valued random variables with
sufficiently small entropic Ruzsa distance are close in entropic Ruzsa distance to the uniform
distribution on a finite subgroup.

## Main declarations

- `Papers.arxiv_2306_13403.log_card_sub_pmfEntropy_le_two_mul_entropicRuzsaDist`:
  subgroup-supported entropy deficit bound `log |H| - H(X) ≤ 2 d_ent(X, X)` when
  `H(X) ≥ log |H| - 1 / 8`.
- `Papers.arxiv_2306_13403.prop13Const`, `Papers.arxiv_2306_13403.prop13Const_pos`,
  `Papers.arxiv_2306_13403.exists_subgroup_entropicRuzsaDist_le_six_mul`,
  `Papers.arxiv_2306_13403.exists_subgroup_entropicRuzsaDist_le_twelve_mul`, and
  `Papers.arxiv_2306_13403.exists_eps_subgroup_entropicRuzsaDist_le_twelve_mul`: subgroup
  approximation for random variables at small entropic Ruzsa distance.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Lemma 5.2: `log_card_sub_pmfEntropy_le_two_mul_entropicRuzsaDist`.
- Proposition 1.3: `prop13Const`, `prop13Const_pos`,
  `exists_subgroup_entropicRuzsaDist_le_six_mul`,
  `exists_subgroup_entropicRuzsaDist_le_twelve_mul`,
  `exists_eps_subgroup_entropicRuzsaDist_le_twelve_mul`.

## Formalization Notes

- In the proof of Proposition 1.3 (`main.tex` line 708), if `H ≠ H'` and one subgroup is strictly
  contained in the other (e.g. `H' < H`), then `H + H'` coincides with the larger subgroup and
  `d_ent(U_H, U_{H'}) ≥ (1 / 2) * log 2` (rather than `log 2`; see `ErrataCounterexamples.lean`),
  which still suffices to contradict `d_ent(U_H, U_{H'}) ≤ 25 * ε` and conclude `H = H'`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section Helpers

private lemma sum_toReal_eq_one_of_supp_subset {α : Type*} {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) : ∑ x ∈ s, (p x).toReal = 1 := by
  have h1 : ∑ x ∈ s, p x = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)).symm
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]

private lemma binEntropy_le_mul_log_inv_add {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1 / 2) :
    Real.binEntropy u ≤ u * Real.log (1 / u) + u := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_le : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    rw [Real.log_inv] at h
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
    linarith
  have hterm2 : -(1 - u) * Real.log (1 - u) ≤ u := by
    have : -(1 - u) * Real.log (1 - u) = (1 - u) * (-Real.log (1 - u)) := by ring
    rw [this]
    calc (1 - u) * (-Real.log (1 - u)) ≤ (1 - u) * (u / (1 - u)) :=
          mul_le_mul_of_nonneg_left hlog_le h1mu_pos.le
      _ = u := mul_div_cancel₀ u h1mu_pos.ne'
  rw [one_div, Real.log_inv]; linarith

end Helpers

section SubgroupSupport

variable {G : Type*} [AddCommGroup G]

/-- **Subgroup-supported entropy deficit bound**: if $H \le G$ is a finite subgroup and $X$ is a
$G$-valued random variable supported on $H$ with $H(X) \ge \log |H| - \frac{1}{8}$, then
$\log |H| - H(X) \le 2\, d_{\mathrm{ent}}(X, X)$. -/
theorem log_card_sub_pmfEntropy_le_two_mul_entropicRuzsaDist (H : AddSubgroup G)
    (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty)
    {X : PMF G} (hX_supp : X.support ⊆ (H_fin : Set G))
    (hX_ent : Real.log #H_fin - 1 / 8 ≤ pmfEntropy X) :
    Real.log #H_fin - pmfEntropy X ≤ 2 * entropicRuzsaDist X X := by
  classical
  let _ : Fintype H := Fintype.subtype H_fin fun x ↦ by
    rw [← Finset.mem_coe, ← hH, SetLike.mem_coe]
  have hcard_eq : Fintype.card H = #H_fin := Fintype.subtype_card H_fin _
  have hX_fin : X.support.Finite := H_fin.finite_toSet.subset hX_supp
  let eH : H ≃ H_fin :=
    ⟨fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hH]; exact x.2⟩,
     fun g ↦ ⟨g.1, by rw [← SetLike.mem_coe, hH, Finset.mem_coe]; exact g.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_H : ∑ x : H, X x.1 = 1 := by
    have h1 : ∑ x ∈ H_fin, X x = 1 := by
      rw [← X.tsum_coe]
      exact (tsum_eq_sum fun x hx ↦ (X.apply_eq_zero_iff x).2 fun h ↦ hx (hX_supp h)).symm
    rw [← h1, ← Finset.sum_coe_sort H_fin]
    exact eH.sum_comp fun g : H_fin ↦ X g.1
  let pX : PMF H := PMF.ofFintype (fun x : H ↦ X x.1) hsum_H
  let uH_fin : PMF G := PMF.uniformFinset H_fin hHne
  let uH : PMF H := PMF.uniformFintype H
  have htv_G : ∑ g ∈ H_fin, |(X g).toReal - (uH_fin g).toReal| ≤ 1 / 2 := by
    have hu_supp : uH_fin.support = (H_fin : Set G) := PMF.support_uniformFinset H_fin hHne
    have hpinsk := sum_abs_sub_le_sqrt_two_mul_pmfKLDiv hX_supp hu_supp.le (hu_supp ▸ hX_supp)
    rw [pmfKLDiv_uniformFinset hHne hX_supp] at hpinsk
    have hle_quart : 2 * (Real.log #H_fin - pmfEntropy X) ≤ 1 / 4 := by linarith
    have hsqrt : Real.sqrt (2 * (Real.log #H_fin - pmfEntropy X)) ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hle_quart).trans_eq (by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    exact hpinsk.trans hsqrt
  have htv_H : ∑ x : H, |(pX x).toReal - (uH x).toReal| ≤ 1 / 2 := by
    have heq : ∑ x : H, |(pX x).toReal - (uH x).toReal| =
        ∑ g ∈ H_fin, |(X g).toReal - (uH_fin g).toReal| := by
      rw [← Finset.sum_coe_sort H_fin,
        ← eH.sum_comp fun g : H_fin ↦ |(X g.1).toReal - (uH_fin g.1).toReal|]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_mem : x.1 ∈ H_fin := by rw [← Finset.mem_coe, ← hH]; exact x.2
      change |(pX x).toReal - (uH x).toReal| = |(X x.1).toReal - (uH_fin x.1).toReal|
      dsimp only [pX, uH, uH_fin]
      rw [PMF.ofFintype_apply, PMF.uniformFintype_apply, PMF.uniformFinset_apply_of_mem hHne hx_mem,
        hcard_eq]
    rw [heq]; exact htv_G
  have hsum_l1 : (∑ x : H, |(pX x).toReal - (uH x).toReal|) +
      (∑ x : H, |(pX x).toReal - (uH x).toReal|) +
      (∑ x : H, |(uH x).toReal - (uH x).toReal|) ≤ 1 := by
    have h0 : ∑ x : H, |(uH x).toReal - (uH x).toReal| = 0 := by simp
    linarith
  obtain ⟨π, h1, h2, hdiff⟩ := exists_coupling_of_sum_l1_le_one hsum_l1
  let ι : H × H → G × G := Prod.map Subtype.val Subtype.val
  let πG : PMF (G × G) := π.map ι
  have hmap_val : ∀ (q : PMF H) (Q : PMF G) (hQ_supp : Q.support ⊆ (H_fin : Set G))
      (hval : ∀ x : H, q x = Q x.1), q.map Subtype.val = Q := fun q Q hQ_supp hval ↦ by
    ext g; rw [PMF.map_apply]
    by_cases hg : g ∈ H_fin
    · have hgH : g ∈ H := by rw [← SetLike.mem_coe, hH, Finset.mem_coe]; exact hg
      rw [tsum_eq_single (⟨g, hgH⟩ : H) fun x hx ↦ by
        simp [show g ≠ x.1 from fun h ↦ hx (Subtype.ext h.symm)]]
      simp [hval]
    · have hgH : g ∉ H := fun h ↦ hg (by rw [← Finset.mem_coe, ← hH]; exact h)
      rw [(tsum_congr fun x ↦ by
          simp [show g ≠ x.1 from fun h ↦ hgH (h ▸ x.2)]).trans tsum_zero,
        (Q.apply_eq_zero_iff g).2 fun h ↦ hg (hQ_supp h)]
  have hpX_map : pX.map Subtype.val = X := hmap_val pX X hX_supp fun _ ↦ rfl
  have huH_map : uH.map Subtype.val = uH_fin :=
    hmap_val uH uH_fin (by simp [uH_fin]) fun x ↦ by
      have hx_mem : x.1 ∈ H_fin := by rw [← Finset.mem_coe, ← hH]; exact x.2
      dsimp only [uH, uH_fin]
      rw [PMF.uniformFintype_apply, PMF.uniformFinset_apply_of_mem hHne hx_mem, hcard_eq]
  have hπG_fst : πG.map Prod.fst = X := by
    dsimp only [πG]; rw [PMF.map_comp, show Prod.fst ∘ ι = Subtype.val ∘ Prod.fst from rfl,
      ← PMF.map_comp, h1, hpX_map]
  have hπG_snd : πG.map Prod.snd = X := by
    dsimp only [πG]; rw [PMF.map_comp, show Prod.snd ∘ ι = Subtype.val ∘ Prod.snd from rfl,
      ← PMF.map_comp, h2, hpX_map]
  have hπG_diff : πG.map (fun xy ↦ xy.1 - xy.2) = uH_fin := by
    dsimp only [πG]; rw [PMF.map_comp, show (fun xy : G × G ↦ xy.1 - xy.2) ∘ ι =
      Subtype.val ∘ fun xy : H × H ↦ xy.1 - xy.2 from rfl, ← PMF.map_comp, hdiff, huH_map]
  have hcoup := coupling_sub_le_maxEntropicRuzsaDist hX_fin hX_fin hπG_fst hπG_snd
  rw [hπG_diff, show pmfEntropy uH_fin = Real.log #H_fin from pmfEntropy_uniformFinset H_fin hHne]
    at hcoup
  have htri := maxEntropicRuzsaDist_le_add hX_fin hX_fin hX_fin
  linarith

end SubgroupSupport

section SmallEntropicDoubling

/-- Explicit threshold $\varepsilon_0 = 10^{-14} > 0$ for subgroup approximation at small entropic
Ruzsa distance. -/
def prop13Const : ℝ := 1 / 10 ^ 14

/-- Definitional unfolding of `prop13Const`. -/
lemma prop13Const_def : prop13Const = 1 / 10 ^ 14 := rfl

/-- The threshold constant `prop13Const` is strictly positive. -/
theorem prop13Const_pos : 0 < prop13Const := by norm_num [prop13Const_def]

variable {G : Type*} [AddCommGroup G]

private lemma fiber_row0_bounds {X' : PMF G} (hX' : X'.support.Finite) (H : AddSubgroup G)
    (hy0_ne : X'.map (QuotientAddGroup.mk' H) 0 ≠ 0)
    (hQ0_lb : 1 - (1 / 20 : ℝ) ≤ (X'.map (QuotientAddGroup.mk' H) 0).toReal) :
    let π := QuotientAddGroup.mk' H
    let Q := X'.map π
    let S := (hX'.image π).toFinset
    let X₀ := X'.fiberCond π 0 hy0_ne
    pmfEntropy Q ≤ 2 * entropicRuzsaDist Q Q ∧
      (∑ y₂ ∈ S, (if hy₂ : Q y₂ ≠ 0 then
        (Q y₂).toReal * entropicRuzsaDist X₀ (X'.fiberCond π y₂ hy₂) else 0)) ≤
        (11 / 10 : ℝ) * entropicRuzsaDist X' X' ∧
      entropicRuzsaDist X₀ X₀ ≤ (121 / 100 : ℝ) * entropicRuzsaDist X' X' := by
  classical
  intro π Q S X₀
  have hQ0_10_11 : (10 / 11 : ℝ) ≤ (Q 0).toReal := by dsimp only [Q]; linarith
  have hQ_fin : Q.support.Finite := by rw [PMF.support_map]; exact hX'.image π
  have hQ_supp : Q.support ⊆ (S : Set (G ⧸ H)) := by simp [Q, S, PMF.support_map]
  have h0_mem : (0 : G ⧸ H) ∈ S := hQ_supp ((Q.mem_support_iff 0).2 hy0_ne)
  have hproj := entropicRuzsaDist_addMonoidHom_ge_sum π hX' hX'
  have hX₀_fin : X₀.support.Finite :=
    hX'.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
  let rowTerm : G ⧸ H → ℝ := fun y₂ ↦
    if hy₂ : Q y₂ ≠ 0 then (Q y₂).toReal * entropicRuzsaDist X₀ (X'.fiberCond π y₂ hy₂) else 0
  have hrowTerm_nn : ∀ y₂, 0 ≤ rowTerm y₂ := fun y₂ ↦ by
    dsimp only [rowTerm]; split_ifs with hy₂
    · exact mul_nonneg ENNReal.toReal_nonneg (entropicRuzsaDist_nonneg hX₀_fin
        (hX'.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)))
    · exact le_rfl
  have hterm_nn : ∀ y₁ y₂ : G ⧸ H, 0 ≤ (if hy₁ : Q y₁ ≠ 0 then if hy₂ : Q y₂ ≠ 0 then
      (Q y₁).toReal * (Q y₂).toReal *
        entropicRuzsaDist (X'.fiberCond π y₁ hy₁) (X'.fiberCond π y₂ hy₂) else 0 else 0) :=
    fun y₁ y₂ ↦ by
      split_ifs with hy₁ hy₂
      · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (entropicRuzsaDist_nonneg
            (hX'.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2))
            (hX'.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)))
      · exact le_rfl
      · exact le_rfl
  have hdouble_nn : 0 ≤ ∑ y₁ ∈ S, ∑ y₂ ∈ S, (if hy₁ : Q y₁ ≠ 0 then if hy₂ : Q y₂ ≠ 0 then
      (Q y₁).toReal * (Q y₂).toReal *
        entropicRuzsaDist (X'.fiberCond π y₁ hy₁) (X'.fiberCond π y₂ hy₂) else 0 else 0) :=
    Finset.sum_nonneg fun y₁ _ ↦ Finset.sum_nonneg fun y₂ _ ↦ hterm_nn y₁ y₂
  have hQ_ent : pmfEntropy Q ≤ 2 * entropicRuzsaDist Q Q :=
    pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom hQ_fin (x₀ := 0) (by linarith)
  have hrow0_prod : (Q 0).toReal * ∑ y₂ ∈ S, rowTerm y₂ ≤ entropicRuzsaDist X' X' := by
    let rowFn : G ⧸ H → ℝ := fun y₁ ↦ ∑ y₂ ∈ S, (if hy₁ : Q y₁ ≠ 0 then if hy₂ : Q y₂ ≠ 0 then
      (Q y₁).toReal * (Q y₂).toReal *
        entropicRuzsaDist (X'.fiberCond π y₁ hy₁) (X'.fiberCond π y₂ hy₂) else 0 else 0)
    have hsingle : rowFn 0 ≤ ∑ y₁ ∈ S, rowFn y₁ :=
      Finset.single_le_sum (fun y₁ _ ↦ Finset.sum_nonneg fun y₂ _ ↦ hterm_nn y₁ y₂) h0_mem
    have hrow0_eq : rowFn 0 = (Q 0).toReal * ∑ y₂ ∈ S, rowTerm y₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      dsimp only [rowTerm]
      by_cases hy₂ : Q y₂ ≠ 0
      · rw [dite_eq_left hy0_ne, dite_eq_left hy₂, dite_eq_left hy₂]; ring
      · rw [dite_eq_left hy0_ne, dite_eq_right hy₂, dite_eq_right hy₂, mul_zero]
    rw [← hrow0_eq]
    have hQ_nn : 0 ≤ entropicRuzsaDist Q Q := entropicRuzsaDist_nonneg hQ_fin hQ_fin
    dsimp only [rowFn, Q, S] at *; linarith
  have hsum_row0_le : ∑ y₂ ∈ S, rowTerm y₂ ≤ (11 / 10 : ℝ) * entropicRuzsaDist X' X' := by
    have h1 := (mul_le_mul_of_nonneg_right hQ0_10_11 (Finset.sum_nonneg fun y₂ _ ↦ hrowTerm_nn y₂))
      |>.trans hrow0_prod
    linarith
  have hX₀_self_le : entropicRuzsaDist X₀ X₀ ≤ (121 / 100 : ℝ) * entropicRuzsaDist X' X' := by
    have hsingle0 : (Q 0).toReal * entropicRuzsaDist X₀ X₀ ≤ ∑ y₂ ∈ S, rowTerm y₂ := by
      have h0 := Finset.single_le_sum (fun y₂ _ ↦ hrowTerm_nn y₂) h0_mem
      dsimp only [rowTerm] at h0; rwa [dite_eq_left hy0_ne] at h0
    have hmul := (mul_le_mul_of_nonneg_right hQ0_10_11 (entropicRuzsaDist_nonneg hX₀_fin hX₀_fin))
      |>.trans (hsingle0.trans hsum_row0_le)
    linarith
  exact ⟨hQ_ent, hsum_row0_le, hX₀_self_le⟩

private lemma entropicRuzsaDist_le_six_mul_of_weak_subgroup {X : PMF G} (hX : X.support.Finite)
    (hXX : entropicRuzsaDist X X ≤ 1 / 100) (H : AddSubgroup G) (H_fin : Finset G)
    (hH : (H : Set G) = (H_fin : Set G)) (hHne : H_fin.Nonempty)
    (hweak : entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 1 / 40) :
    entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 6 * entropicRuzsaDist X X := by
  classical
  let uH := PMF.uniformFinset H_fin hHne
  let π := QuotientAddGroup.mk' H
  have hquot_fin : (X.map π).support.Finite := by rw [PMF.support_map]; exact hX.image π
  have hquot_ent : pmfEntropy (X.map π) ≤ 2 * (1 / 40 : ℝ) := by
    have h := pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hX H H_fin hH hHne
    linarith
  obtain ⟨y₀, _, hy₀_exp⟩ := exists_exp_neg_pmfEntropy_le hquot_fin
  have hy₀_lb : 1 - (1 / 20 : ℝ) ≤ ((X.map π) y₀).toReal := by
    have hexp1 : 1 - (1 / 20 : ℝ) ≤ Real.exp (-2 * (1 / 40 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
    have hexp2 : Real.exp (-2 * (1 / 40 : ℝ)) ≤ Real.exp (-pmfEntropy (X.map π)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk_surjective y₀
  let X' := X.map (· + (-g₀))
  have hX'_fin : X'.support.Finite := by rw [PMF.support_map]; exact hX.image _
  have hX'_eq_dist : entropicRuzsaDist X' X' = entropicRuzsaDist X X :=
    entropicRuzsaDist_map_add_right X X (-g₀) (-g₀)
  have huH_shift : uH.map (· + (0 : G)) = uH := by
    have hid : (· + (0 : G)) = id := funext add_zero
    rw [hid, PMF.map_id]
  have hX'_uH_dist : entropicRuzsaDist X' uH = entropicRuzsaDist X uH := by
    calc entropicRuzsaDist X' uH
        = entropicRuzsaDist (X.map (· + (-g₀))) (uH.map (· + 0)) := by rw [huH_shift]
      _ = entropicRuzsaDist X uH := entropicRuzsaDist_map_add_right X uH (-g₀) 0
  suffices hmain : entropicRuzsaDist X' uH ≤ 6 * entropicRuzsaDist X' X' by
    rwa [hX'_uH_dist, hX'_eq_dist] at hmain
  let Q := X'.map π
  have hQ0_eq : Q 0 = (X.map π) y₀ := by
    dsimp only [Q, X']
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    have hiff : 0 = π (x + -g₀) ↔ y₀ = π x := by
      rw [map_add, map_neg, show π g₀ = y₀ from hg₀, eq_comm, add_neg_eq_zero, eq_comm]
    dsimp only [Function.comp_apply]
    by_cases h : y₀ = π x
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  have hQ0_lb : 1 - (1 / 20 : ℝ) ≤ (Q 0).toReal := by rwa [hQ0_eq]
  have hQ0_pos : 0 < (Q 0).toReal := by linarith
  have hy0_ne : Q 0 ≠ 0 := fun h ↦ by simp [h] at hQ0_pos
  have hQ_fin : Q.support.Finite := by rw [PMF.support_map]; exact hX'_fin.image π
  let S := (hX'_fin.image π).toFinset
  have hQ_supp : Q.support ⊆ (S : Set (G ⧸ H)) := by simp [Q, S, PMF.support_map]
  have hQ_sum1 : ∑ y ∈ S, (Q y).toReal = 1 := sum_toReal_eq_one_of_supp_subset hQ_supp
  let X₀ := X'.fiberCond π 0 hy0_ne
  have hX₀_fin : X₀.support.Finite :=
    hX'_fin.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
  obtain ⟨hQ_ent_le_dist, hsum_row0_le, hX₀_self_le⟩ :=
    fiber_row0_bounds hX'_fin H hy0_ne hQ0_lb
  have hproj_dist : entropicRuzsaDist Q Q ≤ entropicRuzsaDist X' X' :=
    entropicRuzsaDist_map_addMonoidHom_le π hX'_fin hX'_fin
  have hQ_ent_le : pmfEntropy Q ≤ 2 * entropicRuzsaDist X' X' :=
    hQ_ent_le_dist.trans (by linarith)
  have hX'_group := pmfEntropy_grouping hX'_fin π hQ_supp
  have hcond_diff : |pmfEntropy X' - pmfEntropy Q - pmfEntropy X₀| ≤
      (22 / 10 : ℝ) * entropicRuzsaDist X' X' := by
    have hdiff_eq : pmfEntropy X' - pmfEntropy Q - pmfEntropy X₀ = ∑ y ∈ S, (if hy : Q y ≠ 0 then
        (Q y).toReal * (pmfEntropy (X'.fiberCond π y hy) - pmfEntropy X₀) else 0) := by
      have h1 : pmfEntropy X' - pmfEntropy Q = ∑ y ∈ S, (if hy : Q y ≠ 0 then
          (Q y).toReal * pmfEntropy (X'.fiberCond π y hy) else 0) := by linarith
      rw [h1]
      conv_lhs => rhs; rw [← one_mul (pmfEntropy X₀), ← hQ_sum1, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : Q y ≠ 0
        · rw [dite_eq_left hy, dite_eq_left hy]; ring
        · push Not at hy; rw [dite_eq_right (not_not.mpr hy), dite_eq_right (not_not.mpr hy),
            hy, ENNReal.toReal_zero, zero_mul, sub_self]
    rw [hdiff_eq]
    calc |∑ y ∈ S, _|
        ≤ ∑ y ∈ S, |if hy : Q y ≠ 0 then
            (Q y).toReal * (pmfEntropy (X'.fiberCond π y hy) - pmfEntropy X₀) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S, (if hy : Q y ≠ 0 then
            (Q y).toReal * (2 * entropicRuzsaDist X₀ (X'.fiberCond π y hy)) else 0) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : Q y ≠ 0
          · rw [dite_eq_left hy, dite_eq_left hy, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            have hf_fin : (X'.fiberCond π y hy).support.Finite :=
              hX'_fin.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
            have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hf_fin hX₀_fin
            rw [entropicRuzsaDist_comm] at habs
            exact mul_le_mul_of_nonneg_left habs ENNReal.toReal_nonneg
          · rw [dite_eq_right hy, dite_eq_right hy, abs_zero]
      _ = 2 * ∑ y ∈ S, (if hy : Q y ≠ 0 then
            (Q y).toReal * entropicRuzsaDist X₀ (X'.fiberCond π y hy) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by
            by_cases hy : Q y ≠ 0
            · rw [dite_eq_left hy, dite_eq_left hy]; ring
            · rw [dite_eq_right hy, dite_eq_right hy, mul_zero]
      _ ≤ (22 / 10 : ℝ) * entropicRuzsaDist X' X' := by linarith
  have hQ_nn : 0 ≤ pmfEntropy Q := pmfEntropy_nonneg Q
  have hX_X₀_diff : |pmfEntropy X' - pmfEntropy X₀| ≤ (42 / 10 : ℝ) * entropicRuzsaDist X' X' := by
    rw [abs_le] at hcond_diff ⊢; constructor <;> linarith
  have hX'_uH_weak : entropicRuzsaDist X' uH ≤ 1 / 40 := by linarith
  have hX'_log_deficit : Real.log #H_fin - pmfEntropy X' ≤ 2 * (1 / 40 : ℝ) := by
    have heq := entropicRuzsaDist_uniformOfSubgroup hX'_fin H H_fin hH hHne
    change entropicRuzsaDist X' uH = pmfEntropy Q + (Real.log #H_fin - pmfEntropy X') / 2 at heq
    linarith
  have hX₀_supp : X₀.support ⊆ (H_fin : Set G) := fun g hg ↦ by
    rw [PMF.support_fiberCond] at hg; rw [← hH]; exact (QuotientAddGroup.eq_zero_iff g).1 hg.1
  have hX₀_ent_lb : Real.log #H_fin - 1 / 8 ≤ pmfEntropy X₀ := by
    rw [abs_le] at hX_X₀_diff; linarith [hX'_eq_dist]
  have hX₀_lem12 := log_card_sub_pmfEntropy_le_two_mul_entropicRuzsaDist H H_fin hH hHne
    hX₀_supp hX₀_ent_lb
  have hX'_deficit_ub : Real.log #H_fin - pmfEntropy X' ≤
      (662 / 100 : ℝ) * entropicRuzsaDist X' X' := by
    rw [abs_le] at hX_X₀_diff; linarith
  have heq_final := entropicRuzsaDist_uniformOfSubgroup hX'_fin H H_fin hH hHne
  change entropicRuzsaDist X' uH = pmfEntropy Q + (Real.log #H_fin - pmfEntropy X') / 2 at heq_final
  linarith

private lemma weak_subgroup_of_finset [DecidableEq G] {X : PMF G} (hX : X.support.Finite)
    {S : Finset G} (hS : S.Nonempty) (hlt : (#(S - S) : ℝ) < (3 / 2 : ℝ) * (#S : ℝ))
    (hsum : entropicRuzsaDist X (PMF.uniformFinset S hS) +
      (1 / 2 : ℝ) * Real.log ((#(S - S) : ℝ) / (#S : ℝ)) ≤ 1 / 40) :
    ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
      (hHne : H_fin.Nonempty),
      entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 1 / 40 := by
  obtain ⟨H, hH, hS_coset⟩ := freiman_addSubgroup_of_card_sub_lt hS hlt
  have hSSne : (S - S).Nonempty := hS.sub hS
  have huS_fin := PMF.finite_support_uniformFinset S hS
  have huH_fin := PMF.finite_support_uniformFinset (S - S) hSSne
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr hSSne.card_pos
  have hd_SH : entropicRuzsaDist (PMF.uniformFinset S hS) (PMF.uniformFinset (S - S) hSSne) =
      (1 / 2 : ℝ) * Real.log ((#(S - S) : ℝ) / (#S : ℝ)) := by
    rw [entropicRuzsaDist_uniformOfSubgroup huS_fin H (S - S) hH hSSne, hS_coset,
      pmfEntropy_uniformFinset S hS, ← Real.log_div hSS_pos.ne' hS_pos.ne']
    ring
  have htri := entropicRuzsaDist_triangle hX huS_fin huH_fin
  exact ⟨H, S - S, hH, hSSne, by linarith⟩

private lemma weak_subgroup_of_entropicRuzsaDist_zero {X : PMF G} (hX : X.support.Finite)
    (hXX : entropicRuzsaDist X X = 0) :
    ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
      (hHne : H_fin.Nonempty),
      entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 1 / 40 := by
  classical
  obtain ⟨S, hS, hdstar, hlog⟩ :=
    exists_finset_maxEntropicRuzsaDist_and_sub_le (C := 2000) (by norm_num) hX hX
  rw [hXX, mul_zero, zero_add] at hdstar hlog
  rw [show (1 : ℝ) - 2 / 2000 = 1 - 1 / 1000 by norm_num, Real.binEntropy_one_sub] at hdstar hlog
  have hbin_ub : Real.binEntropy (1 / 1000 : ℝ) ≤ 8 / 1000 := by
    have h1 := binEntropy_le_mul_log_inv_add (u := 1 / 1000) (by norm_num) (by norm_num)
    have hlog1000 : Real.log (1000 : ℝ) ≤ 10 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    rw [show (1 : ℝ) / (1 / 1000) = 1000 by norm_num] at h1; linarith
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr (hS.sub hS).card_pos
  have hlog_lt : Real.log ((#(S - S) : ℝ) / (#S : ℝ)) < Real.log (3 / 2 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
  have hlt : (#(S - S) : ℝ) < (3 / 2 : ℝ) * (#S : ℝ) :=
    (div_lt_iff₀ hS_pos).1 ((Real.log_lt_log_iff (div_pos hSS_pos hS_pos) (by norm_num)).1 hlog_lt)
  have hd_XS : entropicRuzsaDist X (PMF.uniformFinset S hS) ≤ 8 / 1000 := by
    rw [entropicRuzsaDist_comm]
    have hu := entropicRuzsaDist_le_maxEntropicRuzsaDist (PMF.finite_support_uniformFinset S hS) hX
    linarith
  exact weak_subgroup_of_finset hX hS hlt (by linarith)

private lemma weak_subgroup_of_entropicRuzsaDist_pos {X : PMF G} (hX : X.support.Finite)
    (hpos : 0 < entropicRuzsaDist X X) (hXX : entropicRuzsaDist X X ≤ 2 * prop13Const) :
    ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
      (hHne : H_fin.Nonempty),
      entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 1 / 40 := by
  classical
  let ε := entropicRuzsaDist X X
  rw [prop13Const_def] at hXX
  have hε_le16 : ε ≤ 1 / 16 := by dsimp only [ε]; linarith
  obtain ⟨S, hS, hUS_X, _, hSS_card⟩ :=
    exists_finset_entropicRuzsaDist_small hX hX (ε := ε) rfl hpos hε_le16
  let s := Real.sqrt ε; have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let r := Real.sqrt s; have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hr_fourth : r ^ 4 = ε := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq, Real.sq_sqrt hpos.le]
  have hr_le : r ≤ 1 / 1920 := by
    have hpow : r ^ 4 ≤ (1 / 1920 : ℝ) ^ 4 := by rw [hr_fourth]; dsimp only [ε]; linarith
    by_contra hgt; push Not at hgt
    have : (1 / 1920 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hlog_inv : Real.log (1 / ε) ≤ 4 / r := by
    rw [show 1 / ε = (1 / r) ^ 4 by rw [div_pow, one_pow, hr_fourth], Real.log_pow, Nat.cast_ofNat]
    have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos hr_pos)
    calc (4 : ℝ) * Real.log (1 / r) ≤ 4 * (1 / r - 1) := by linarith
      _ ≤ 4 / r := by rw [mul_sub, mul_one, mul_one_div]; linarith
  have ht_ub : s * Real.log (1 / ε) ≤ 4 * r := by
    calc s * Real.log (1 / ε) = r ^ 2 * Real.log (1 / ε) := by rw [hr_sq]
      _ ≤ r ^ 2 * (4 / r) := mul_le_mul_of_nonneg_left hlog_inv (sq_nonneg r)
      _ = 4 * r := by field_simp [hr_pos.ne']
  have ht_le : s * Real.log (1 / ε) ≤ 1 / 480 := by linarith
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr (hS.sub hS).card_pos
  have hlt : (#(S - S) : ℝ) < (3 / 2 : ℝ) * (#S : ℝ) := by
    have ht_lt : 1 + 20 * s * Real.log (1 / ε) < 3 / 2 := by linarith
    exact hSS_card.trans_lt (mul_lt_mul_of_pos_right ht_lt hS_pos)
  have hlog_le : Real.log ((#(S - S) : ℝ) / (#S : ℝ)) ≤ 20 * (s * Real.log (1 / ε)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hSS_pos hS_pos)
    have h2 : (#(S - S) : ℝ) / (#S : ℝ) ≤ 1 + 20 * (s * Real.log (1 / ε)) := by
      rw [div_le_iff₀ hS_pos]; linarith
    linarith
  rw [entropicRuzsaDist_comm] at hUS_X
  exact weak_subgroup_of_finset hX hS hlt (by linarith)

/-- **Symmetric small entropic doubling structure theorem**: if $X$ is a finitely supported
$G$-valued random variable satisfying $d_{\mathrm{ent}}(X, X) \le 2\,\varepsilon_0$ (where
$\varepsilon_0 = \text{\texttt{prop13Const}}$), then there exists a finite subgroup $H \le G$
such that $d_{\mathrm{ent}}(X, U_H) \le 6\, d_{\mathrm{ent}}(X, X)$. -/
theorem exists_subgroup_entropicRuzsaDist_le_six_mul
    {X : PMF G} (hX : X.support.Finite) (hXX : entropicRuzsaDist X X ≤ 2 * prop13Const) :
    ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
      (hHne : H_fin.Nonempty),
      entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 6 * entropicRuzsaDist X X := by
  have hXX_nn : 0 ≤ entropicRuzsaDist X X := entropicRuzsaDist_nonneg hX hX
  have hXX_100 : entropicRuzsaDist X X ≤ 1 / 100 := by rw [prop13Const_def] at hXX; linarith
  rcases eq_or_lt_of_le hXX_nn with hzero | hpos
  · obtain ⟨H, H_fin, hH, hHne, hweak⟩ := weak_subgroup_of_entropicRuzsaDist_zero hX hzero.symm
    exact ⟨H, H_fin, hH, hHne,
      entropicRuzsaDist_le_six_mul_of_weak_subgroup hX hXX_100 H H_fin hH hHne hweak⟩
  · obtain ⟨H, H_fin, hH, hHne, hweak⟩ := weak_subgroup_of_entropicRuzsaDist_pos hX hpos hXX
    exact ⟨H, H_fin, hH, hHne,
      entropicRuzsaDist_le_six_mul_of_weak_subgroup hX hXX_100 H H_fin hH hHne hweak⟩

private lemma coe_sup_eq_add [DecidableEq G]
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (H' : AddSubgroup G) (H'_fin : Finset G) (hH' : (H' : Set G) = (H'_fin : Set G)) :
    ((H ⊔ H' : AddSubgroup G) : Set G) = ((H_fin + H'_fin : Finset G) : Set G) := by
  ext x
  rw [SetLike.mem_coe, AddSubgroup.mem_sup, Finset.mem_coe, Finset.mem_add]
  exact ⟨fun ⟨h, hh, h', hh', hx⟩ ↦
      ⟨h, by rw [← Finset.mem_coe, ← hH]; exact hh,
        h', by rw [← Finset.mem_coe, ← hH']; exact hh', hx⟩,
    fun ⟨h, hh, h', hh', hx⟩ ↦
      ⟨h, by rw [← SetLike.mem_coe, hH, Finset.mem_coe]; exact hh,
        h', by rw [← SetLike.mem_coe, hH', Finset.mem_coe]; exact hh', hx⟩⟩

private lemma uniformFinset_subConv_subgroup_eq [DecidableEq G]
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (hHne : H_fin.Nonempty)
    (H' : AddSubgroup G) (H'_fin : Finset G) (hH' : (H' : Set G) = (H'_fin : Set G))
    (hH'ne : H'_fin.Nonempty) :
    (PMF.uniformFinset H_fin hHne).subConv (PMF.uniformFinset H'_fin hH'ne) =
      PMF.uniformFinset (H_fin + H'_fin) (hHne.add hH'ne) := by
  let K : AddSubgroup G := H ⊔ H'
  let K_fin : Finset G := H_fin + H'_fin
  have hKne : K_fin.Nonempty := hHne.add hH'ne
  have hK : (K : Set G) = (K_fin : Set G) := coe_sup_eq_add H H_fin hH H' H'_fin hH'
  let uH := PMF.uniformFinset H_fin hHne
  let uH' := PMF.uniformFinset H'_fin hH'ne
  have hsupp_sub : (uH.subConv uH').support ⊆ (K_fin : Set G) := by
    intro x hx
    rw [PMF.support_subConv, PMF.support_uniformFinset, PMF.support_uniformFinset] at hx
    obtain ⟨h, hh, h', hh', rfl⟩ := Set.mem_sub.1 hx
    have hmemK : h - h' ∈ K := K.sub_mem (le_sup_left (a := H) (b := H') (by
      rwa [← SetLike.mem_coe, hH])) (le_sup_right (a := H) (b := H') (by
      rwa [← SetLike.mem_coe, hH']))
    rwa [← SetLike.mem_coe, hK] at hmemK
  let c := ∑' d : G, uH d * uH' d
  have hconst : ∀ x ∈ K_fin, uH.subConv uH' x = c := fun x hx ↦ by
    obtain ⟨h₀, hh₀, y₀, hy₀, hxy⟩ := AddSubgroup.mem_sup.1 (by
      rw [← SetLike.mem_coe, hK, Finset.mem_coe]; exact hx)
    rw [← hxy, show h₀ + y₀ = h₀ - (-y₀) by abel, PMF.subConv_apply, ← (Equiv.addLeft h₀).tsum_eq]
    refine tsum_congr fun d ↦ ?_
    simp only [Equiv.coe_addLeft, show h₀ + d - (h₀ - (-y₀)) = d + (-y₀) by abel]
    have h1 : h₀ + d ∈ H_fin ↔ d ∈ H_fin := by
      rw [← Finset.mem_coe, ← hH, ← Finset.mem_coe, ← hH, SetLike.mem_coe, SetLike.mem_coe]
      exact H.add_mem_cancel_left hh₀
    have h2 : d + (-y₀) ∈ H'_fin ↔ d ∈ H'_fin := by
      rw [← Finset.mem_coe, ← hH', ← Finset.mem_coe, ← hH', SetLike.mem_coe, SetLike.mem_coe]
      exact H'.add_mem_cancel_right (H'.neg_mem hy₀)
    by_cases hd1 : d ∈ H_fin <;> by_cases hd2 : d ∈ H'_fin <;> simp [uH, uH', hd1, hd2, h1, h2]
  have hsum1 : ∑ x ∈ K_fin, uH.subConv uH' x = 1 := by
    rw [← (uH.subConv uH').tsum_coe]
    exact (tsum_eq_sum fun x hx ↦
      ((uH.subConv uH').apply_eq_zero_iff x).2 fun h ↦ hx (hsupp_sub h)).symm
  have hcard_c : (#K_fin : ℝ≥0∞) * c = 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← hsum1]
    exact Finset.sum_congr rfl fun x hx ↦ (hconst x hx).symm
  have hc_eq : c = (#K_fin : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hKne.card_pos.ne')
      (ENNReal.natCast_ne_top _)] at hcard_c
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hKne.card_pos.ne')
      (ENNReal.natCast_ne_top _)).1 hcard_c
  ext x
  by_cases hx : x ∈ K_fin
  · rw [hconst x hx, hc_eq, PMF.uniformFinset_apply_of_mem hKne hx]
  · rw [((uH.subConv uH').apply_eq_zero_iff x).2 fun h ↦ hx (hsupp_sub h),
      PMF.uniformFinset_apply_of_notMem hKne hx]

private lemma half_log_two_le_entropicRuzsaDist_subgroups
    (H : AddSubgroup G) (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G))
    (hHne : H_fin.Nonempty)
    (H' : AddSubgroup G) (H'_fin : Finset G) (hH' : (H' : Set G) = (H'_fin : Set G))
    (hH'ne : H'_fin.Nonempty) (hne : H ≠ H') :
    (1 / 2 : ℝ) * Real.log 2 ≤
      entropicRuzsaDist (PMF.uniformFinset H_fin hHne) (PMF.uniformFinset H'_fin hH'ne) := by
  classical
  let K : AddSubgroup G := H ⊔ H'
  let K_fin : Finset G := H_fin + H'_fin
  have hKne : K_fin.Nonempty := hHne.add hH'ne
  have hK : (K : Set G) = (K_fin : Set G) := coe_sup_eq_add H H_fin hH H' H'_fin hH'
  have hsubConv_eq := uniformFinset_subConv_subgroup_eq H H_fin hH hHne H' H'_fin hH' hH'ne
  have hH_le_K : #H_fin ≤ #K_fin := Finset.card_le_card fun x hx ↦ by
    have hxK : x ∈ K := le_sup_left (a := H) (b := H') (by rwa [← SetLike.mem_coe, hH])
    rwa [← SetLike.mem_coe, hK, Finset.mem_coe] at hxK
  have hH'_le_K : #H'_fin ≤ #K_fin := Finset.card_le_card fun x hx ↦ by
    have hxK : x ∈ K := le_sup_right (a := H) (b := H') (by rwa [← SetLike.mem_coe, hH'])
    rwa [← SetLike.mem_coe, hK, Finset.mem_coe] at hxK
  have hproper_double : ∀ {L : AddSubgroup G} {L_fin : Finset G},
      (L : Set G) = (L_fin : Set G) → L ≤ K → L ≠ K → 2 * #L_fin ≤ #K_fin := by
    intro L L_fin hL hLK hLne
    have hnot_le : ¬ K ≤ L := fun hKL ↦ hLne (le_antisymm hLK hKL)
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨k, hkK, hkL⟩ := hnot_le
    let L_shift := L_fin.image (k + ·)
    have hdisj : Disjoint L_fin L_shift := Finset.disjoint_left.2 fun x hxL hx_shift ↦ by
      obtain ⟨y, hyL, rfl⟩ := Finset.mem_image.1 hx_shift
      have hksub := L.sub_mem (by rw [← SetLike.mem_coe, hL]; exact hxL)
        (by rw [← SetLike.mem_coe, hL]; exact hyL)
      exact hkL (by rwa [add_sub_cancel_right] at hksub)
    have hsub : L_fin ∪ L_shift ⊆ K_fin := Finset.union_subset
      (fun x hx ↦ by
        rw [← Finset.mem_coe, ← hK]
        exact hLK (by rw [← SetLike.mem_coe, hL]; exact Finset.mem_coe.2 hx))
      (fun x hx ↦ by
        obtain ⟨y, hyL, rfl⟩ := Finset.mem_image.1 hx
        have hkyK := K.add_mem hkK (hLK (by rw [← SetLike.mem_coe, hL, Finset.mem_coe]; exact hyL))
        rwa [← SetLike.mem_coe, hK, Finset.mem_coe] at hkyK)
    calc 2 * #L_fin = #L_fin + #L_shift := by
          rw [Finset.card_image_of_injective L_fin (add_right_injective k)]; ring
      _ = #(L_fin ∪ L_shift) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #K_fin := Finset.card_le_card hsub
  have hdist_eq : entropicRuzsaDist (PMF.uniformFinset H_fin hHne)
      (PMF.uniformFinset H'_fin hH'ne) =
      (1 / 2 : ℝ) * (Real.log #K_fin - Real.log #H_fin) +
      (1 / 2 : ℝ) * (Real.log #K_fin - Real.log #H'_fin) := by
    rw [entropicRuzsaDist_def, hsubConv_eq, pmfEntropy_uniformFinset K_fin hKne,
      pmfEntropy_uniformFinset H_fin hHne, pmfEntropy_uniformFinset H'_fin hH'ne]
    ring
  have hlog_ge : ∀ {L_fin : Finset G}, L_fin.Nonempty → #L_fin ≤ #K_fin →
      0 ≤ Real.log #K_fin - Real.log #L_fin := fun {_} hLne hle ↦
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hLne.card_pos) (Nat.cast_le.mpr hle))
  have hlog_double : ∀ {L_fin : Finset G}, L_fin.Nonempty → 2 * #L_fin ≤ #K_fin →
      Real.log 2 ≤ Real.log #K_fin - Real.log #L_fin := fun {L_fin} hLne h2 ↦ by
    have hL_pos : (0 : ℝ) < #L_fin := Nat.cast_pos.mpr hLne.card_pos
    have hmul : (2 : ℝ) * #L_fin ≤ #K_fin := by exact_mod_cast h2
    have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hL_pos) hmul
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at hlog; linarith
  have hlog_ge1 := hlog_ge hHne hH_le_K
  have hlog_ge2 := hlog_ge hH'ne hH'_le_K
  rw [hdist_eq]
  by_cases hHK : H = K
  · have hlog2 := hlog_double hH'ne
      (hproper_double hH' (le_sup_right (a := H) (b := H')) fun h ↦ hne (hHK.trans h.symm))
    linarith
  · have hlog2 := hlog_double hHne (hproper_double hH (le_sup_left (a := H) (b := H')) hHK)
    linarith

/-- **Subgroup approximation at small entropic Ruzsa distance**: for any finitely supported
$G$-valued random variables $X, Y$ satisfying $d_{\mathrm{ent}}(X, Y) \le \varepsilon_0$ (where
$\varepsilon_0 = \text{\texttt{prop13Const}}$), there exists a finite subgroup $H \le G$ such that
$d_{\mathrm{ent}}(X, U_H) \le 12\, d_{\mathrm{ent}}(X, Y)$ and
$d_{\mathrm{ent}}(Y, U_H) \le 12\, d_{\mathrm{ent}}(X, Y)$. -/
theorem exists_subgroup_entropicRuzsaDist_le_twelve_mul
    {X Y : PMF G} (hX : X.support.Finite) (hY : Y.support.Finite)
    (hXY : entropicRuzsaDist X Y ≤ prop13Const) :
    ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
      (hHne : H_fin.Nonempty),
      entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist X Y ∧
      entropicRuzsaDist Y (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist X Y := by
  have hXX : entropicRuzsaDist X X ≤ 2 * entropicRuzsaDist X Y := by
    have h := entropicRuzsaDist_triangle hX hY hX; rw [entropicRuzsaDist_comm Y X] at h; linarith
  have hYY : entropicRuzsaDist Y Y ≤ 2 * entropicRuzsaDist X Y := by
    have h := entropicRuzsaDist_triangle hY hX hY; rw [entropicRuzsaDist_comm Y X] at h; linarith
  obtain ⟨H, H_fin, hH, hHne, hX_uH⟩ :=
    exists_subgroup_entropicRuzsaDist_le_six_mul hX (by linarith)
  obtain ⟨H', H'_fin, hH', hH'ne, hY_uH'⟩ :=
    exists_subgroup_entropicRuzsaDist_le_six_mul hY (by linarith)
  have hHH' : H = H' := by
    by_contra hne
    have huH_fin := PMF.finite_support_uniformFinset H_fin hHne
    have huH'_fin := PMF.finite_support_uniformFinset H'_fin hH'ne
    have htri1 := entropicRuzsaDist_triangle huH_fin hX huH'_fin
    have htri2 := entropicRuzsaDist_triangle hX hY huH'_fin
    rw [entropicRuzsaDist_comm (PMF.uniformFinset H_fin hHne) X] at htri1
    have hub : entropicRuzsaDist (PMF.uniformFinset H_fin hHne)
        (PMF.uniformFinset H'_fin hH'ne) ≤ 25 * prop13Const := by linarith
    have hlb := half_log_two_le_entropicRuzsaDist_subgroups H H_fin hH hHne H' H'_fin hH' hH'ne hne
    have hlog2 := Real.log_two_gt_d9
    rw [prop13Const_def] at hub
    linarith
  subst hHH'
  have hfin_eq : H'_fin = H_fin := by rw [← Finset.coe_inj, ← hH', ← hH]
  subst hfin_eq
  exact ⟨H, H'_fin, hH, hH'ne, by linarith, by linarith⟩

end SmallEntropicDoubling

section SmallEntropicDoublingExistential

/-- **Existential form of subgroup approximation at small entropic Ruzsa distance**: there exists an
absolute constant $\varepsilon_0 > 0$ such that any finitely supported $G$-valued random variables
$X, Y$ with $d_{\mathrm{ent}}(X, Y) \le \varepsilon_0$ admit a finite subgroup $H \le G$ with
$d_{\mathrm{ent}}(X, U_H), d_{\mathrm{ent}}(Y, U_H) \le 12\, d_{\mathrm{ent}}(X, Y)$. -/
theorem exists_eps_subgroup_entropicRuzsaDist_le_twelve_mul :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {G : Type*} [AddCommGroup G] {X Y : PMF G},
      X.support.Finite → Y.support.Finite → entropicRuzsaDist X Y ≤ ε₀ →
      ∃ (H : AddSubgroup G) (H_fin : Finset G) (_ : (H : Set G) = (H_fin : Set G))
        (hHne : H_fin.Nonempty),
        entropicRuzsaDist X (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist X Y ∧
        entropicRuzsaDist Y (PMF.uniformFinset H_fin hHne) ≤ 12 * entropicRuzsaDist X Y :=
  ⟨prop13Const, prop13Const_pos, fun hX hY hXY ↦
    exists_subgroup_entropicRuzsaDist_le_twelve_mul hX hY hXY⟩

end SmallEntropicDoublingExistential

end Papers.arxiv_2306_13403

end
