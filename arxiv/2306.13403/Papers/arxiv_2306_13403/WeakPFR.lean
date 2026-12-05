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
public import Papers.arxiv_2306_13403.EntropicPFR

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2306_13403.ModTwoLatticeReduction
import Papers.arxiv_2306_13403.RandomVariablesToSets

/-!
# Dimension and the Weak PFR Conjecture

This module formalizes Section 9 (Lemmas 9.1–9.2 and Theorem 9.3) together with Theorem 1.11,
the unconditional Sanders–Konyagin bound, and Corollary 1.12 of Green–Manners–Tao, *Sumsets and
entropy revisited* (`arXiv:2306.13403`).

## Main declarations

- `Papers.arxiv_2306_13403.f2PFRSubgroupDistConst`: fixed subgroup-approximation constant `C ≥ 1`
  associated with an `𝔽₂`-PFR covering exponent `c`.
- `Papers.arxiv_2306_13403.exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half`: single-step
  quotient reduction (`\label{lem54}`, Lemma 9.2) halving `H(X) + H(Y)` via a nontrivial subgroup.
- `Papers.arxiv_2306_13403.exists_addSubgroup_quotient_pmfEntropy_le`: iterative quotient
  reduction (`\label{iterative-small}`, Lemma 9.1) locating `H ≤ 𝔽₂^D` with
  `log |H| ≤ 2 (H(X) + H(Y))` and `H(ψ(X)) + H(ψ(Y)) ≤ 8 C k (1 + k^(c - 1))`.
- `Papers.arxiv_2306_13403.exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent`:
  bipartite dimension-reduction theorem (`\label{thm83}`, Theorem 9.3) with explicit dimension
  constant `40 / log 2` independent of `c`.
- `exists_subset_realAffineDim_le_of_addConst_le_of_hasF2PFRCoveringExponent` (in
  `Papers.arxiv_2306_13403`): improved dimension-density bound (`\label{manners-thm-new}`,
  Theorem 1.11) with density exponent `2 - 1 / c`.
- `Papers.arxiv_2306_13403.exists_subset_realAffineDim_le_of_addConst_le_of_three_lt` and
  `Papers.arxiv_2306_13403.exists_subset_realAffineDim_le_of_addConst_le_sandersKonyagin`:
  unconditional Sanders–Konyagin density bounds (`2 - 1 / c` for `c > 3`, and `5 / 3 + ε` for all
  `ε > 0`).
- `Papers.arxiv_2306_13403.weakPFRIntConjecture_of_f2PFRConjecture`: conditional implication
  `Finset.F2PFRConjecture → Finset.WeakPFRIntConjecture` (`\label{pfr-weak-pfr}`, Corollary 1.12).

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Lemma 9.2: `exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half`.
- Lemma 9.1: `exists_addSubgroup_quotient_pmfEntropy_le`.
- Theorem 9.3:
  `exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent`.
- Theorem 1.11:
  `exists_subset_realAffineDim_le_of_addConst_le_of_hasF2PFRCoveringExponent`.
- Unconditional Sanders–Konyagin bound (Section 1.2, lines 352–353):
  `exists_subset_realAffineDim_le_of_addConst_le_of_three_lt`,
  `exists_subset_realAffineDim_le_of_addConst_le_sandersKonyagin`.
- Corollary 1.12: `weakPFRIntConjecture_of_f2PFRConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section Section9Constants

/-- Canonical constant `C ≥ 1` witnessing entropic subgroup approximation over `𝔽₂^D` for an
`𝔽₂`-PFR covering exponent `c`. -/
def f2PFRSubgroupDistConst {c : ℝ} (hc : Finset.HasF2PFRCoveringExponent c) : ℝ :=
  max 1 (Classical.choose (exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent hc))

/-- Definitional unfolding of `f2PFRSubgroupDistConst`. -/
lemma f2PFRSubgroupDistConst_def {c : ℝ} (hc : Finset.HasF2PFRCoveringExponent c) :
    f2PFRSubgroupDistConst hc =
      max 1 (Classical.choose
        (exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent hc)) := rfl

/-- The constant `f2PFRSubgroupDistConst hc` satisfies `1 ≤ f2PFRSubgroupDistConst hc`. -/
theorem one_le_f2PFRSubgroupDistConst {c : ℝ} (hc : Finset.HasF2PFRCoveringExponent c) :
    1 ≤ f2PFRSubgroupDistConst hc :=
  le_max_left _ _

/-- The constant `f2PFRSubgroupDistConst hc` is strictly positive. -/
theorem f2PFRSubgroupDistConst_pos {c : ℝ} (hc : Finset.HasF2PFRCoveringExponent c) :
    0 < f2PFRSubgroupDistConst hc :=
  lt_of_lt_of_le zero_lt_one (one_le_f2PFRSubgroupDistConst hc)

/-- Subgroup approximation for finitely supported `𝔽₂^D`-valued random variables with explicit
constant `f2PFRSubgroupDistConst hc`. -/
theorem exists_subgroup_entropicRuzsaDist_le_const {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) (D : ℕ) (p q : PMF (Fin D → ZMod 2))
    (hp : p.support.Finite) (hq : q.support.Finite) :
    let C := f2PFRSubgroupDistConst hc
    let k := entropicRuzsaDist p q
    ∃ (H : AddSubgroup (Fin D → ZMod 2)) (H_fin : Finset (Fin D → ZMod 2))
      (_ : (H : Set (Fin D → ZMod 2)) = (H_fin : Set (Fin D → ZMod 2))) (hH : H_fin.Nonempty),
      entropicRuzsaDist p (PMF.uniformFinset H_fin hH) ≤ C * k * (1 + k ^ (c - 1)) ∧
      entropicRuzsaDist q (PMF.uniformFinset H_fin hH) ≤ C * k * (1 + k ^ (c - 1)) := by
  have hspec :=
    (Classical.choose_spec (exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent hc)).2
  let C₀ := Classical.choose (exists_subgroup_entropicRuzsaDist_le_of_hasF2PFRCoveringExponent hc)
  have hC₀_le : C₀ ≤ f2PFRSubgroupDistConst hc := le_max_right _ _
  obtain ⟨H, H_fin, hH_coe, hH_ne, hpH, hqH⟩ := hspec D p q hp hq
  let k := entropicRuzsaDist p q
  have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hp hq
  have hk1_nn : 0 ≤ k * (1 + k ^ (c - 1)) :=
    mul_nonneg hk_nn (by linarith [Real.rpow_nonneg hk_nn (c - 1)])
  have hC_mul : C₀ * k * (1 + k ^ (c - 1)) ≤
      f2PFRSubgroupDistConst hc * k * (1 + k ^ (c - 1)) := by
    calc C₀ * k * (1 + k ^ (c - 1)) = C₀ * (k * (1 + k ^ (c - 1))) := by ring
      _ ≤ f2PFRSubgroupDistConst hc * (k * (1 + k ^ (c - 1))) :=
          mul_le_mul_of_nonneg_right hC₀_le hk1_nn
      _ = f2PFRSubgroupDistConst hc * k * (1 + k ^ (c - 1)) := by ring
  exact ⟨H, H_fin, hH_coe, hH_ne, hpH.trans hC_mul, hqH.trans hC_mul⟩

end Section9Constants

section QuotientIteration

private lemma natCard_addSubgroup_eq_card_finset {G : Type*} [AddGroup G] (H : AddSubgroup G)
    (H_fin : Finset G) (hH : (H : Set G) = (H_fin : Set G)) : Nat.card H = #H_fin := by
  classical
  let instH : Fintype H := Fintype.subtype H_fin fun x ↦ by
    rw [← Finset.mem_coe, ← hH, SetLike.mem_coe]
  have h1 : Fintype.card H = Fintype.card H_fin :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, ← hH]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by rw [← SetLike.mem_coe, hH, Finset.mem_coe]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, h1, Fintype.card_coe]

/-- **Single-step quotient entropy-halving lemma**: let $X, Y$ be $\mathbb{F}_2^n$-valued random
variables with $k = d_{\mathrm{ent}}(X, Y)$ satisfying $H(X) + H(Y) > 8 C k (1 + k^{c - 1})$, where
$C = \text{\texttt{f2PFRSubgroupDistConst}}\,hc$. Then there exists a nontrivial subgroup
$H \le \mathbb{F}_2^n$ such that $\log |H| \le H(X) + H(Y)$ and
$H(\psi(X)) + H(\psi(Y)) \le \frac{1}{2}(H(X) + H(Y))$ for the quotient projection
$\psi : \mathbb{F}_2^n \to \mathbb{F}_2^n / H$. -/
theorem exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) {n : ℕ} (X Y : PMF (Fin n → ZMod 2))
    (h_hyp :
      let C := f2PFRSubgroupDistConst hc
      let k := entropicRuzsaDist X Y
      8 * C * k * (1 + k ^ (c - 1)) < pmfEntropy X + pmfEntropy Y) :
    ∃ H : AddSubgroup (Fin n → ZMod 2), H ≠ ⊥ ∧
      let ψ := QuotientAddGroup.mk' H
      Real.log (Nat.card H : ℝ) ≤ pmfEntropy X + pmfEntropy Y ∧
      pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
        (1 / 2 : ℝ) * (pmfEntropy X + pmfEntropy Y) := by
  dsimp only at h_hyp
  let C := f2PFRSubgroupDistConst hc
  let k := entropicRuzsaDist X Y
  have hX_fin : X.support.Finite := Set.toFinite _
  have hY_fin : Y.support.Finite := Set.toFinite _
  obtain ⟨H, H_fin, hH_coe, hH_ne, hdX, hdY⟩ :=
    exists_subgroup_entropicRuzsaDist_le_const hc n X Y hX_fin hY_fin
  let ψ := QuotientAddGroup.mk' H
  have hqX_le : pmfEntropy (X.map ψ) ≤ 2 * (C * k * (1 + k ^ (c - 1))) :=
    (pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hX_fin H H_fin hH_coe hH_ne).trans
      (mul_le_mul_of_nonneg_left hdX (by norm_num))
  have hqY_le : pmfEntropy (Y.map ψ) ≤ 2 * (C * k * (1 + k ^ (c - 1))) :=
    (pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hY_fin H H_fin hH_coe hH_ne).trans
      (mul_le_mul_of_nonneg_left hdY (by norm_num))
  have h_hyp' : 8 * (C * k * (1 + k ^ (c - 1))) < pmfEntropy X + pmfEntropy Y := by
    have hmul : 8 * C * k * (1 + k ^ (c - 1)) = 8 * (C * k * (1 + k ^ (c - 1))) := by ring
    dsimp only [C, k]
    linarith [h_hyp, hmul]
  have hq_sum_le : pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
      (1 / 2 : ℝ) * (pmfEntropy X + pmfEntropy Y) := by
    linarith [hqX_le, hqY_le, h_hyp']
  have hcard_H : Nat.card H = #H_fin := natCard_addSubgroup_eq_card_finset H H_fin hH_coe
  have hlogX : Real.log #H_fin - pmfEntropy X ≤ 2 * (C * k * (1 + k ^ (c - 1))) := by
    have heq := entropicRuzsaDist_uniformOfSubgroup hX_fin H H_fin hH_coe hH_ne
    have hnn := pmfEntropy_nonneg (X.map ψ)
    change entropicRuzsaDist X (PMF.uniformFinset H_fin hH_ne) =
      pmfEntropy (X.map ψ) + (Real.log #H_fin - pmfEntropy X) / 2 at heq
    linarith
  have hlogY : Real.log #H_fin - pmfEntropy Y ≤ 2 * (C * k * (1 + k ^ (c - 1))) := by
    have heq := entropicRuzsaDist_uniformOfSubgroup hY_fin H H_fin hH_coe hH_ne
    have hnn := pmfEntropy_nonneg (Y.map ψ)
    change entropicRuzsaDist Y (PMF.uniformFinset H_fin hH_ne) =
      pmfEntropy (Y.map ψ) + (Real.log #H_fin - pmfEntropy Y) / 2 at heq
    linarith
  have hlog_le : Real.log (Nat.card H : ℝ) ≤ pmfEntropy X + pmfEntropy Y := by
    have hC_nn : 0 ≤ C := (f2PFRSubgroupDistConst_pos hc).le
    have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hX_fin hY_fin
    have hk1_nn : 0 ≤ 1 + k ^ (c - 1) := by linarith [Real.rpow_nonneg hk_nn (c - 1)]
    have hCk_nn : 0 ≤ C * k * (1 + k ^ (c - 1)) :=
      mul_nonneg (mul_nonneg hC_nn hk_nn) hk1_nn
    rw [hcard_H]
    linarith [hlogX, hlogY, h_hyp', hCk_nn]
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      have hsub : -x + y ∈ (⊥ : AddSubgroup (Fin n → ZMod 2)) :=
        hbot ▸ (QuotientAddGroup.eq.mp hxy)
      rw [AddSubgroup.mem_bot, neg_add_eq_zero] at hsub
      exact hsub
    have hX_eq : pmfEntropy (X.map ψ) = pmfEntropy X := pmfEntropy_map_of_injOn hψ_inj.injOn
    have hY_eq : pmfEntropy (Y.map ψ) = pmfEntropy Y := pmfEntropy_map_of_injOn hψ_inj.injOn
    rw [hX_eq, hY_eq] at hq_sum_le
    have hC_pos := f2PFRSubgroupDistConst_pos hc
    have hk_nn := entropicRuzsaDist_nonneg hX_fin hY_fin
    have hkc_nn := Real.rpow_nonneg hk_nn (c - 1)
    have hrhs_nn : 0 ≤ 8 * C * k * (1 + k ^ (c - 1)) := by
      have hk1 : 0 ≤ k * (1 + k ^ (c - 1)) := mul_nonneg hk_nn (by linarith)
      nlinarith
    have hsum_nn : 0 ≤ pmfEntropy X + pmfEntropy Y :=
      add_nonneg (pmfEntropy_nonneg X) (pmfEntropy_nonneg Y)
    linarith
  exact ⟨H, hH_ne_bot, hlog_le, hq_sum_le⟩

private lemma exists_addSubgroup_quotient_pmfEntropy_le_aux {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) {D : ℕ} (X Y : PMF (Fin D → ZMod 2)) :
    ∀ (N : ℕ) (H : AddSubgroup (Fin D → ZMod 2)),
      Nat.card ((Fin D → ZMod 2) ⧸ H) ≤ N →
      ∃ H' : AddSubgroup (Fin D → ZMod 2), H ≤ H' ∧
        let ψ := QuotientAddGroup.mk' H
        let ψ' := QuotientAddGroup.mk' H'
        let k' := entropicRuzsaDist (X.map ψ') (Y.map ψ')
        Real.log ((Nat.card H' : ℝ) / (Nat.card H : ℝ)) ≤
          2 * (pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ)) ∧
        pmfEntropy (X.map ψ') + pmfEntropy (Y.map ψ') ≤
          8 * f2PFRSubgroupDistConst hc * k' * (1 + k' ^ (c - 1)) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro H hN
    let ψ := QuotientAddGroup.mk' H
    let k := entropicRuzsaDist (X.map ψ) (Y.map ψ)
    let C := f2PFRSubgroupDistConst hc
    by_cases hstop :
        pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤ 8 * C * k * (1 + k ^ (c - 1))
    · refine ⟨H, le_rfl, ?_, hstop⟩
      have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      rw [div_self hH_pos.ne', Real.log_one]
      exact mul_nonneg (by norm_num) (add_nonneg (pmfEntropy_nonneg _) (pmfEntropy_nonneg _))
    · push Not at hstop
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let Hsub : Submodule (ZMod 2) (Fin D → ZMod 2) :=
        { carrier := (H : Set (Fin D → ZMod 2))
          add_mem' := fun ha hb ↦ H.add_mem ha hb
          zero_mem' := H.zero_mem
          smul_mem' := fun a x hx ↦ by
            fin_cases a
            · change (0 : ZMod 2) • x ∈ H; rw [zero_smul]; exact H.zero_mem
            · change (1 : ZMod 2) • x ∈ H; rw [one_smul]; exact hx }
      let d : ℕ := Module.finrank (ZMod 2) ((Fin D → ZMod 2) ⧸ Hsub)
      let eB := (Module.finBasis (ZMod 2) ((Fin D → ZMod 2) ⧸ Hsub)).equivFun
      let fQ : (Fin D → ZMod 2) →+ (Fin d → ZMod 2) :=
        (eB.toLinearMap.comp Hsub.mkQ).toAddMonoidHom
      have hfQ_surj : Function.Surjective fQ :=
        eB.surjective.comp (Submodule.mkQ_surjective Hsub)
      have hfQ_ker : fQ.ker = H := by
        ext x
        simp only [AddMonoidHom.mem_ker, fQ, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
          LinearEquiv.coe_coe, Function.comp_apply, EmbeddingLike.map_eq_zero_iff,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      let e : ((Fin D → ZMod 2) ⧸ H) ≃+ (Fin d → ZMod 2) :=
        (QuotientAddGroup.quotientAddEquivOfEq hfQ_ker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective fQ hfQ_surj)
      let Xbar : PMF (Fin d → ZMod 2) := (X.map ψ).map e
      let Ybar : PMF (Fin d → ZMod 2) := (Y.map ψ).map e
      have hXbar_ent : pmfEntropy Xbar = pmfEntropy (X.map ψ) :=
        pmfEntropy_map_of_injOn e.injective.injOn
      have hYbar_ent : pmfEntropy Ybar = pmfEntropy (Y.map ψ) :=
        pmfEntropy_map_of_injOn e.injective.injOn
      have hdist_bar : entropicRuzsaDist Xbar Ybar = k := by
        dsimp only [Xbar, Ybar, k]
        rw [entropicRuzsaDist_def, entropicRuzsaDist_def,
          ← PMF.map_subConv_hom (fun x y ↦ map_sub e x y),
          pmfEntropy_map_of_injOn e.injective.injOn,
          pmfEntropy_map_of_injOn e.injective.injOn,
          pmfEntropy_map_of_injOn e.injective.injOn]
      have h_hyp_bar : 8 * C * entropicRuzsaDist Xbar Ybar *
          (1 + entropicRuzsaDist Xbar Ybar ^ (c - 1)) < pmfEntropy Xbar + pmfEntropy Ybar := by
        rw [hXbar_ent, hYbar_ent, hdist_bar]; exact hstop
      obtain ⟨Kbar, hKbar_ne_bot, hlog_Kbar, hq_Kbar_le⟩ :=
        exists_nontrivial_addSubgroup_quotient_pmfEntropy_le_half hc Xbar Ybar h_hyp_bar
      let φ₁ : (Fin D → ZMod 2) →+ (Fin d → ZMod 2) := e.toAddMonoidHom.comp ψ
      have hφ₁_surj : Function.Surjective φ₁ :=
        e.surjective.comp (QuotientAddGroup.mk'_surjective H)
      let H₁ : AddSubgroup (Fin D → ZMod 2) := Kbar.comap φ₁
      have hH_le_H₁ : H ≤ H₁ := fun x hx ↦ by
        change φ₁ x ∈ Kbar
        have hψ0 : ψ x = 0 := (QuotientAddGroup.eq_zero_iff x).2 hx
        change e (ψ x) ∈ Kbar
        rw [hψ0, map_zero]
        exact Kbar.zero_mem
      let πK : (Fin d → ZMod 2) →+ ((Fin d → ZMod 2) ⧸ Kbar) := QuotientAddGroup.mk' Kbar
      let g : (Fin D → ZMod 2) →+ ((Fin d → ZMod 2) ⧸ Kbar) := πK.comp φ₁
      have hg_surj : Function.Surjective g := (QuotientAddGroup.mk'_surjective Kbar).comp hφ₁_surj
      have hg_ker : g.ker = H₁ := by
        ext x
        simp only [AddMonoidHom.mem_ker, g, AddMonoidHom.comp_apply, πK,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        rfl
      let qEquiv : ((Fin D → ZMod 2) ⧸ H₁) ≃+ ((Fin d → ZMod 2) ⧸ Kbar) :=
        (QuotientAddGroup.quotientAddEquivOfEq hg_ker.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj)
      have hq₁_map_X : (X.map (QuotientAddGroup.mk' H₁)).map qEquiv = Xbar.map πK := by
        dsimp only [Xbar]
        rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
      have hq₁_map_Y : (Y.map (QuotientAddGroup.mk' H₁)).map qEquiv = Ybar.map πK := by
        dsimp only [Ybar]
        rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
      have hH₁_ent : pmfEntropy (X.map (QuotientAddGroup.mk' H₁)) +
          pmfEntropy (Y.map (QuotientAddGroup.mk' H₁)) ≤
          (1 / 2 : ℝ) * (pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ)) := by
        rw [← pmfEntropy_map_of_injOn qEquiv.injective.injOn (p := X.map (QuotientAddGroup.mk' H₁)),
          ← pmfEntropy_map_of_injOn qEquiv.injective.injOn (p := Y.map (QuotientAddGroup.mk' H₁)),
          hq₁_map_X, hq₁_map_Y]
        have h := hq_Kbar_le
        rw [hXbar_ent, hYbar_ent] at h
        exact h
      have hKbar_gt1 : 1 < Nat.card Kbar := by
        have hpos : 0 < Nat.card Kbar := Nat.card_pos
        have hne1 : Nat.card Kbar ≠ 1 := by
          intro h1
          have hsub : Subsingleton Kbar := (Nat.card_eq_one_iff_unique.mp h1).1
          apply hKbar_ne_bot
          rw [eq_bot_iff]
          intro w hw
          have := Subsingleton.elim (⟨w, hw⟩ : Kbar) (0 : Kbar)
          exact congrArg Subtype.val this
        omega
      have hcard_q1 : Nat.card ((Fin D → ZMod 2) ⧸ H₁) =
          Nat.card ((Fin d → ZMod 2) ⧸ Kbar) := Nat.card_congr qEquiv.toEquiv
      have hcard_q : Nat.card ((Fin D → ZMod 2) ⧸ H) = Nat.card (Fin d → ZMod 2) :=
        Nat.card_congr e.toEquiv
      have hprod_d : Nat.card (Fin d → ZMod 2) =
          Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Kbar
      have hq1_pos : 0 < Nat.card ((Fin d → ZMod 2) ⧸ Kbar) := Nat.card_pos
      have hcard_lt : Nat.card ((Fin D → ZMod 2) ⧸ H₁) < N := by
        have hlt_d : Nat.card ((Fin d → ZMod 2) ⧸ Kbar) < Nat.card (Fin d → ZMod 2) := by
          calc Nat.card ((Fin d → ZMod 2) ⧸ Kbar)
              = Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * 1 := (mul_one _).symm
            _ < Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar :=
                Nat.mul_lt_mul_of_pos_left hKbar_gt1 hq1_pos
            _ = Nat.card (Fin d → ZMod 2) := hprod_d.symm
        rw [hcard_q1]
        linarith [hcard_q]
      have hprod_D : Nat.card (Fin D → ZMod 2) =
          Nat.card ((Fin D → ZMod 2) ⧸ H) * Nat.card H :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      have hprod_D1 : Nat.card (Fin D → ZMod 2) =
          Nat.card ((Fin D → ZMod 2) ⧸ H₁) * Nat.card H₁ :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H₁
      have hcard_H₁_eq : Nat.card H₁ = Nat.card Kbar * Nat.card H := by
        have heq_mul : Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card H₁ =
            Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * (Nat.card Kbar * Nat.card H) := by
          calc Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card H₁
              = Nat.card ((Fin D → ZMod 2) ⧸ H₁) * Nat.card H₁ := by rw [hcard_q1]
            _ = Nat.card (Fin D → ZMod 2) := hprod_D1.symm
            _ = Nat.card ((Fin D → ZMod 2) ⧸ H) * Nat.card H := hprod_D
            _ = Nat.card (Fin d → ZMod 2) * Nat.card H := by rw [hcard_q]
            _ = (Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * Nat.card Kbar) * Nat.card H := by
                rw [hprod_d]
            _ = Nat.card ((Fin d → ZMod 2) ⧸ Kbar) * (Nat.card Kbar * Nat.card H) := by ring
        exact Nat.mul_left_cancel hq1_pos heq_mul
      obtain ⟨H', hH₁_le_H', hlog_H', hstop_H'⟩ :=
        ih (Nat.card ((Fin D → ZMod 2) ⧸ H₁)) hcard_lt H₁ le_rfl
      refine ⟨H', hH_le_H₁.trans hH₁_le_H', ?_, hstop_H'⟩
      have hH_pos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hH₁_pos : (0 : ℝ) < (Nat.card H₁ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hH'_pos : (0 : ℝ) < (Nat.card H' : ℝ) := Nat.cast_pos.mpr Nat.card_pos
      have hlog_step1 : Real.log ((Nat.card H₁ : ℝ) / (Nat.card H : ℝ)) ≤
          pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) := by
        have hdiv_eq : (Nat.card H₁ : ℝ) / (Nat.card H : ℝ) = (Nat.card Kbar : ℝ) := by
          rw [hcard_H₁_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hH_pos.ne']
        rw [hdiv_eq]
        rw [hXbar_ent, hYbar_ent] at hlog_Kbar
        exact hlog_Kbar
      have hlog_add : Real.log ((Nat.card H' : ℝ) / (Nat.card H : ℝ)) =
          Real.log ((Nat.card H' : ℝ) / (Nat.card H₁ : ℝ)) +
            Real.log ((Nat.card H₁ : ℝ) / (Nat.card H : ℝ)) := by
        rw [Real.log_div hH'_pos.ne' hH_pos.ne', Real.log_div hH'_pos.ne' hH₁_pos.ne',
          Real.log_div hH₁_pos.ne' hH_pos.ne']
        ring
      linarith

/-- **Iterative quotient reduction**: given any `𝔽₂`-PFR covering exponent `c` and
$\mathbb{F}_2^D$-valued random variables $X, Y$, there exists a subgroup $H \le \mathbb{F}_2^D$
such that, writing $\psi : \mathbb{F}_2^D \to \mathbb{F}_2^D / H$ for the quotient projection and
$k = d_{\mathrm{ent}}(\psi(X), \psi(Y))$, we have $\log |H| \le 2(H(X) + H(Y))$ and
$H(\psi(X)) + H(\psi(Y)) \le 8 C k (1 + k^{c - 1})$, where
$C = \text{\texttt{f2PFRSubgroupDistConst}}\,hc$. -/
theorem exists_addSubgroup_quotient_pmfEntropy_le {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) {D : ℕ} (X Y : PMF (Fin D → ZMod 2)) :
    ∃ H : AddSubgroup (Fin D → ZMod 2),
      let ψ := QuotientAddGroup.mk' H
      let k := entropicRuzsaDist (X.map ψ) (Y.map ψ)
      Real.log (Nat.card H : ℝ) ≤ 2 * (pmfEntropy X + pmfEntropy Y) ∧
      pmfEntropy (X.map ψ) + pmfEntropy (Y.map ψ) ≤
        8 * f2PFRSubgroupDistConst hc * k * (1 + k ^ (c - 1)) := by
  obtain ⟨H', _, hlog, hstop⟩ :=
    exists_addSubgroup_quotient_pmfEntropy_le_aux hc X Y
      (Nat.card ((Fin D → ZMod 2) ⧸ (⊥ : AddSubgroup (Fin D → ZMod 2)))) ⊥ le_rfl
  have hbot_card : Nat.card (⊥ : AddSubgroup (Fin D → ZMod 2)) = 1 := by simp
  have hψbot_inj : Function.Injective (QuotientAddGroup.mk' (⊥ : AddSubgroup (Fin D → ZMod 2))) :=
    fun x y hxy ↦ by
      have hsub := QuotientAddGroup.eq.mp hxy
      rw [AddSubgroup.mem_bot, neg_add_eq_zero] at hsub
      exact hsub
  rw [hbot_card, Nat.cast_one, div_one,
    pmfEntropy_map_of_injOn hψbot_inj.injOn, pmfEntropy_map_of_injOn hψbot_inj.injOn] at hlog
  exact ⟨H', hlog, hstop⟩

end QuotientIteration

section Section9MainTheorems

private lemma log_div_add_log_div_add {α : Type*} {A₁ A₂ A₃ : Finset α}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) :
    Real.log ((#A₃ : ℝ) / (#A₁ : ℝ)) =
      Real.log ((#A₂ : ℝ) / (#A₁ : ℝ)) + Real.log ((#A₃ : ℝ) / (#A₂ : ℝ)) := by
  have hp₁ : (0 : ℝ) < #A₁ := Nat.cast_pos.mpr h₁.card_pos
  have hp₂ : (0 : ℝ) < #A₂ := Nat.cast_pos.mpr h₂.card_pos
  have hp₃ : (0 : ℝ) < #A₃ := Nat.cast_pos.mpr h₃.card_pos
  rw [Real.log_div hp₃.ne' hp₁.ne', Real.log_div hp₂.ne' hp₁.ne', Real.log_div hp₃.ne' hp₂.ne']
  ring

private lemma interpolate_entropy_bound {c C M d k : ℝ} (hc1 : 1 ≤ c) (hC1 : 1 ≤ C)
    (hM_nn : 0 ≤ M) (hd_nn : 0 ≤ d) (hk_nn : 0 ≤ k)
    (hM_dist : M ≤ 8 * C * d * (1 + d ^ (c - 1))) (hM_k : M ≤ 20 * k) :
    M ≤ 20 * C * (1 + k ^ (1 - 1 / c)) * d := by
  let γ : ℝ := 1 / c
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hγ_pos : 0 < γ := div_pos zero_lt_one hc_pos
  have hγ_le1 : γ ≤ 1 := div_le_one_of_le₀ hc1 hc_pos.le
  have h1mγ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hM_trivial : 0 ≤ 20 * C * (1 + k ^ (1 - γ)) * d := by
    have hk_pow : 0 ≤ k ^ (1 - γ) := Real.rpow_nonneg hk_nn (1 - γ)
    have h1 : 0 ≤ 1 + k ^ (1 - γ) := by linarith
    positivity
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · exact hM0 ▸ hM_trivial
  rcases lt_or_ge d 1 with hd_lt1 | hd_ge1
  · have hdc_le1 : d ^ (c - 1) ≤ 1 := by
      rcases eq_or_lt_of_le hd_nn with rfl | hd_pos
      · rcases eq_or_lt_of_le hc1 with rfl | hc_gt1
        · norm_num
        · rw [Real.zero_rpow (by linarith)]; norm_num
      · exact Real.rpow_le_one hd_nn hd_lt1.le (by linarith)
    have h1 : M ≤ 16 * C * d := by
      have h2 : 8 * C * d * (1 + d ^ (c - 1)) ≤ 8 * C * d * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h2 : 16 * C * d ≤ 20 * C * (1 + k ^ (1 - γ)) * d := by
      have h3 : 1 ≤ 1 + k ^ (1 - γ) := by linarith [Real.rpow_nonneg hk_nn (1 - γ)]
      have h4 : 16 * C ≤ 20 * C * (1 + k ^ (1 - γ)) := by nlinarith
      exact mul_le_mul_of_nonneg_right h4 hd_nn
    exact h1.trans h2
  · have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge1
    have hk_pos : 0 < k := by linarith
    have hdc_ge1 : 1 ≤ d ^ (c - 1) := Real.one_le_rpow hd_ge1 (by linarith)
    have hM_16 : M ≤ 16 * C * d ^ c := by
      have h1 : 1 + d ^ (c - 1) ≤ 2 * d ^ (c - 1) := by linarith
      have h2 : 8 * C * d * (1 + d ^ (c - 1)) ≤ 8 * C * d * (2 * d ^ (c - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpow : d * d ^ (c - 1) = d ^ c := by
        calc d * d ^ (c - 1) = d ^ (1 : ℝ) * d ^ (c - 1) := by rw [Real.rpow_one]
          _ = d ^ (1 + (c - 1)) := (Real.rpow_add hd_pos 1 (c - 1)).symm
          _ = d ^ c := by ring_nf
      calc M ≤ 8 * C * d * (1 + d ^ (c - 1)) := hM_dist
        _ ≤ 8 * C * d * (2 * d ^ (c - 1)) := h2
        _ = 16 * C * (d * d ^ (c - 1)) := by ring
        _ = 16 * C * d ^ c := by rw [hpow]
    have hM_γ : M ^ γ ≤ (16 * C) ^ γ * d := by
      have hpow_le := Real.rpow_le_rpow hM_pos.le hM_16 hγ_pos.le
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hd_pos.le c),
        ← Real.rpow_mul hd_pos.le, show c * γ = 1 by dsimp [γ]; field_simp [hc_pos.ne'],
        Real.rpow_one] at hpow_le
      exact hpow_le
    have hM_1mγ : M ^ (1 - γ) ≤ (20 : ℝ) ^ (1 - γ) * k ^ (1 - γ) := by
      have hpow_le := Real.rpow_le_rpow hM_pos.le hM_k h1mγ_nn
      rwa [Real.mul_rpow (by norm_num) hk_pos.le] at hpow_le
    have hconst_le : (16 * C) ^ γ * (20 : ℝ) ^ (1 - γ) ≤ 20 * C := by
      have h16 : (16 * C) ^ γ ≤ (20 * C) ^ γ :=
        Real.rpow_le_rpow (by positivity) (by linarith) hγ_pos.le
      have h20 : (20 : ℝ) ^ (1 - γ) ≤ (20 * C) ^ (1 - γ) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) h1mγ_nn
      calc (16 * C) ^ γ * (20 : ℝ) ^ (1 - γ)
          ≤ (20 * C) ^ γ * (20 * C) ^ (1 - γ) :=
            mul_le_mul h16 h20 (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (by positivity) _)
        _ = (20 * C) ^ (γ + (1 - γ)) := (Real.rpow_add (by positivity) γ (1 - γ)).symm
        _ = 20 * C := by rw [show γ + (1 - γ) = 1 by ring, Real.rpow_one]
    have hM_split : M = M ^ γ * M ^ (1 - γ) := by
      rw [← Real.rpow_add hM_pos, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
    have hprod_le : M ≤ ((16 * C) ^ γ * (20 : ℝ) ^ (1 - γ)) * (d * k ^ (1 - γ)) := by
      calc M = M ^ γ * M ^ (1 - γ) := hM_split
        _ ≤ ((16 * C) ^ γ * d) * ((20 : ℝ) ^ (1 - γ) * k ^ (1 - γ)) :=
            mul_le_mul hM_γ hM_1mγ (Real.rpow_nonneg hM_pos.le _)
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) hd_pos.le)
        _ = ((16 * C) ^ γ * (20 : ℝ) ^ (1 - γ)) * (d * k ^ (1 - γ)) := by ring
    have hfin : M ≤ 20 * C * (d * k ^ (1 - γ)) :=
      hprod_le.trans (mul_le_mul_of_nonneg_right hconst_le
        (mul_nonneg hd_pos.le (Real.rpow_nonneg hk_pos.le _)))
    calc M ≤ 20 * C * (d * k ^ (1 - γ)) := hfin
      _ = 20 * C * k ^ (1 - γ) * d := by ring
      _ ≤ 20 * C * (1 + k ^ (1 - γ)) * d := by nlinarith

private lemma exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent_aux
    {c : ℝ} (hc : Finset.HasF2PFRCoveringExponent c) :
    let C₁ : ℝ := 20 * f2PFRSubgroupDistConst hc
    let C₂ : ℝ := 40 / Real.log 2
    ∀ (N : ℕ) (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      #A + #B ≤ N →
      let k := entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB)
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) ≤
          C₁ * k * (1 + k ^ (1 - 1 / c)) ∧
        (Finset.realAffineDim A' : ℝ) ≤ C₂ * k ∧
        (Finset.realAffineDim B' : ℝ) ≤ C₂ * k := by
  intro C₁ C₂ N
  have hc1 : 1 ≤ c := one_le_of_hasF2PFRCoveringExponent hc
  have hC_ge1 : 1 ≤ f2PFRSubgroupDistConst hc := one_le_f2PFRSubgroupDistConst hc
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
  have h1mc_nn : 0 ≤ 1 - 1 / c := by
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hdiv : 1 / c ≤ 1 := div_le_one_of_le₀ hc1 hc_pos.le
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₂_nn : 0 ≤ C₂ := div_nonneg (by norm_num) hlog2_pos.le
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro D A B hA hB hN k
    obtain ⟨D', A₁, B₁, hA₁, hB₁, ι, a₀, b₀, hι_inj, hA₁_card, hB₁_card,
        hA₁_img, hB₁_img, hspan, hdist_eq⟩ :=
      exists_lattice_reduction hA hB
    suffices hred :
        let k₁ := entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁)
        ∃ A₁' ⊆ A₁, ∃ B₁' ⊆ B₁, A₁'.Nonempty ∧ B₁'.Nonempty ∧
          Real.log ((#A₁ : ℝ) / (#A₁' : ℝ)) + Real.log ((#B₁ : ℝ) / (#B₁' : ℝ)) ≤
            C₁ * k₁ * (1 + k₁ ^ (1 - 1 / c)) ∧
          (Finset.realAffineDim A₁' : ℝ) ≤ C₂ * k₁ ∧
          (Finset.realAffineDim B₁' : ℝ) ≤ C₂ * k₁ by
      obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_bd, hdimA₁', hdimB₁'⟩ := hred
      have hA_sub : (a₀ +ᵥ A₁'.image ι) ⊆ A := by
        intro z hz
        rw [Finset.mem_vadd_finset] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hy_img : y ∈ A₁.image ι := Finset.image_subset_image hA₁'sub hy
        rw [hA₁_img, Finset.mem_vadd_finset] at hy_img
        obtain ⟨a, ha, ha_eq⟩ := hy_img
        have hza : a₀ + y = a := by
          have := congrArg (a₀ + ·) ha_eq
          simpa [vadd_eq_add, add_assoc] using this.symm
        rwa [vadd_eq_add, hza]
      have hB_sub : (b₀ +ᵥ B₁'.image ι) ⊆ B := by
        intro z hz
        rw [Finset.mem_vadd_finset] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hy_img : y ∈ B₁.image ι := Finset.image_subset_image hB₁'sub hy
        rw [hB₁_img, Finset.mem_vadd_finset] at hy_img
        obtain ⟨b, hb, hb_eq⟩ := hy_img
        have hzb : b₀ + y = b := by
          have := congrArg (b₀ + ·) hb_eq
          simpa [vadd_eq_add, add_assoc] using this.symm
        rwa [vadd_eq_add, hzb]
      refine ⟨a₀ +ᵥ A₁'.image ι, hA_sub, b₀ +ᵥ B₁'.image ι, hB_sub,
        (hA₁'ne.image ι).vadd_finset, (hB₁'ne.image ι).vadd_finset, ?_, ?_, ?_⟩
      · rw [Finset.card_vadd_finset, Finset.card_vadd_finset,
          Finset.card_image_of_injective A₁' hι_inj,
          Finset.card_image_of_injective B₁' hι_inj,
          ← hA₁_card, ← hB₁_card]
        dsimp only [k]; rw [← hdist_eq]; exact hlog_bd
      · rw [Finset.realAffineDim_vadd, Finset.realAffineDim_image_addMonoidHom_of_injective hι_inj]
        exact hdimA₁'.trans_eq (by rw [hdist_eq])
      · rw [Finset.realAffineDim_vadd, Finset.realAffineDim_image_addMonoidHom_of_injective hι_inj]
        exact hdimB₁'.trans_eq (by rw [hdist_eq])
    dsimp only
    rw [hdist_eq]
    have huA₁_fin := PMF.finite_support_uniformFinset A₁ hA₁
    have huB₁_fin := PMF.finite_support_uniformFinset B₁ hB₁
    have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg
      (PMF.finite_support_uniformFinset A hA) (PMF.finite_support_uniformFinset B hB)
    have hk1_nn : 0 ≤ 1 + k ^ (1 - 1 / c) := by linarith [Real.rpow_nonneg hk_nn (1 - 1 / c)]
    by_cases hD' : D' = 0
    · subst hD'
      refine ⟨A₁, Finset.Subset.rfl, B₁, Finset.Subset.rfl, hA₁, hB₁, ?_, ?_, ?_⟩
      · have hA₁pos : (#A₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA₁.card_pos).ne'
        have hB₁pos : (#B₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB₁.card_pos).ne'
        rw [div_self hA₁pos, div_self hB₁pos, Real.log_one, zero_add]
        exact mul_nonneg (mul_nonneg hC₁_pos.le hk_nn) hk1_nn
      · have hdim0 : Finset.realAffineDim A₁ = 0 :=
          Nat.eq_zero_of_le_zero (Finset.realAffineDim_le_dim A₁)
        rw [hdim0, Nat.cast_zero]
        exact mul_nonneg hC₂_nn hk_nn
      · have hdim0 : Finset.realAffineDim B₁ = 0 :=
          Nat.eq_zero_of_le_zero (Finset.realAffineDim_le_dim B₁)
        rw [hdim0, Nat.cast_zero]
        exact mul_nonneg hC₂_nn hk_nn
    · let φ : (Fin D' → ℤ) →+ (Fin D' → ZMod 2) := phiModTwo
      let uA₁ := PMF.uniformFinset A₁ hA₁
      let uB₁ := PMF.uniformFinset B₁ hB₁
      let qA := uA₁.map φ
      let qB := uB₁.map φ
      have hqA_fin : qA.support.Finite := Set.toFinite _
      have hqB_fin : qB.support.Finite := Set.toFinite _
      have hlem72 := pmfEntropy_map_phiModTwo_le huA₁_fin huB₁_fin
      rw [hdist_eq] at hlem72
      obtain ⟨H, hlog_H, hdist_proj⟩ := exists_addSubgroup_quotient_pmfEntropy_le hc qA qB
      let πH := QuotientAddGroup.mk' H
      let ψ : (Fin D' → ℤ) →+ ((Fin D' → ZMod 2) ⧸ H) := πH.comp φ
      have hψA : uA₁.map ψ = qA.map πH := by dsimp only [ψ, qA]; rw [PMF.map_comp]; rfl
      have hψB : uB₁.map ψ = qB.map πH := by dsimp only [ψ, qB]; rw [PMF.map_comp]; rfl
      let d := entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ)
      have hd_eq : entropicRuzsaDist (qA.map πH) (qB.map πH) = d := by rw [← hψA, ← hψB]
      have hdist_proj' : pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) ≤
          8 * f2PFRSubgroupDistConst hc * d * (1 + d ^ (c - 1)) := by
        change pmfEntropy (qA.map πH) + pmfEntropy (qB.map πH) ≤
          8 * f2PFRSubgroupDistConst hc * entropicRuzsaDist (qA.map πH) (qB.map πH) *
            (1 + entropicRuzsaDist (qA.map πH) (qB.map πH) ^ (c - 1)) at hdist_proj
        rw [← hψA, ← hψB] at hdist_proj
        exact hdist_proj
      have hd_nn : 0 ≤ d := entropicRuzsaDist_nonneg (Set.toFinite _) (Set.toFinite _)
      have hM_le_20k : pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) ≤ 20 * k := by
        have h1 : pmfEntropy (qA.map πH) ≤ pmfEntropy qA := pmfEntropy_map_le hqA_fin πH
        have h2 : pmfEntropy (qB.map πH) ≤ pmfEntropy qB := pmfEntropy_map_le hqB_fin πH
        rw [hψA, hψB]
        linarith [hlem72.1, hlem72.2]
      have hM_nn : 0 ≤ pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) :=
        add_nonneg (pmfEntropy_nonneg _) (pmfEntropy_nonneg _)
      have hM_bd : pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) ≤
          (C₁ * (1 + k ^ (1 - 1 / c))) * d := by
        have hinterp := interpolate_entropy_bound hc1 hC_ge1 hM_nn hd_nn hk_nn hdist_proj' hM_le_20k
        dsimp only [C₁]
        linarith
      by_cases hH_top : H = ⊤
      · have hH_card : Nat.card H = 2 ^ D' := by
          have heq_univ : Nat.card H = Nat.card (Fin D' → ZMod 2) := by
            refine Nat.card_congr ?_
            exact
              { toFun := fun x ↦ x.1
                invFun := fun x ↦ ⟨x, hH_top ▸ trivial⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [heq_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
        have hD'_le : (D' : ℝ) ≤ C₂ * k := by
          have hlog_eq : Real.log (Nat.card H : ℝ) = (D' : ℝ) * Real.log 2 := by
            rw [hH_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have h40 : (D' : ℝ) * Real.log 2 ≤ 40 * k := by
            rw [← hlog_eq]
            linarith [hlog_H, hlem72.1, hlem72.2]
          dsimp [C₂]
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          linarith
        refine ⟨A₁, Finset.Subset.rfl, B₁, Finset.Subset.rfl, hA₁, hB₁, ?_, ?_, ?_⟩
        · have hA₁pos : (#A₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA₁.card_pos).ne'
          have hB₁pos : (#B₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB₁.card_pos).ne'
          rw [div_self hA₁pos, div_self hB₁pos, Real.log_one, zero_add]
          exact mul_nonneg (mul_nonneg hC₁_pos.le hk_nn) hk1_nn
        · exact (Nat.cast_le.mpr (Finset.realAffineDim_le_dim A₁)).trans hD'_le
        · exact (Nat.cast_le.mpr (Finset.realAffineDim_le_dim B₁)).trans hD'_le
      · have hψ_nontriv : ∃ v : Fin D' → ℤ, ψ v ≠ 0 := by
          have hne_top : ∃ w : Fin D' → ZMod 2, w ∉ H := by
            by_contra hall
            push Not at hall
            exact hH_top (eq_top_iff.mpr fun w _ ↦ hall w)
          obtain ⟨w, hw⟩ := hne_top
          obtain ⟨v, rfl⟩ := phiModTwo_surjective D' w
          refine ⟨v, fun h0 ↦ hw ?_⟩
          change πH (φ v) = 0 at h0
          exact (QuotientAddGroup.eq_zero_iff (φ v)).1 h0
        have hM_pos : 0 < pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) :=
          add_pmfEntropy_map_pos_of_span_top hA₁ hB₁ hspan ψ hψ_nontriv
        have hd_pos : 0 < d := by
          have hk1_pos : 0 < 1 + k ^ (1 - 1 / c) := by
            linarith [Real.rpow_nonneg hk_nn (1 - 1 / c)]
          have hfac_pos : 0 < C₁ * (1 + k ^ (1 - 1 / c)) := mul_pos hC₁_pos hk1_pos
          nlinarith
        obtain ⟨Ax, By, hx, hy, hAx_sub, hBy_sub, hcard_lt, hk'_le, hlog_step⟩ :=
          manners_fiber_step hA₁ hB₁ hspan ψ hψ_nontriv hd_pos hM_bd
        rw [hdist_eq] at hk'_le hlog_step
        let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
        have hk'_nn : 0 ≤ k' := entropicRuzsaDist_nonneg
          (PMF.finite_support_uniformFinset Ax hx) (PMF.finite_support_uniformFinset By hy)
        have hN_lt : #Ax + #By < N := lt_of_lt_of_le hcard_lt (by omega)
        obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_ih, hdimA₁', hdimB₁'⟩ :=
          ih (#Ax + #By) hN_lt D' Ax By hx hy le_rfl
        refine ⟨A₁', hA₁'sub.trans hAx_sub, B₁', hB₁'sub.trans hBy_sub,
          hA₁'ne, hB₁'ne, ?_, ?_, ?_⟩
        · rw [log_div_add_log_div_add hA₁'ne hx hA₁, log_div_add_log_div_add hB₁'ne hy hB₁]
          have hpow_le : k' ^ (1 - 1 / c) ≤ k ^ (1 - 1 / c) :=
            Real.rpow_le_rpow hk'_nn hk'_le h1mc_nn
          have hf_step : C₁ * k' * (1 + k' ^ (1 - 1 / c)) ≤
              C₁ * k * (1 + k ^ (1 - 1 / c)) -
                C₁ * (1 + k ^ (1 - 1 / c)) * (k - k') := by
            have h1 : C₁ * k' * (1 + k' ^ (1 - 1 / c)) ≤
                C₁ * k' * (1 + k ^ (1 - 1 / c)) := by
              have hck : 0 ≤ C₁ * k' := mul_nonneg hC₁_pos.le hk'_nn
              exact mul_le_mul_of_nonneg_left (by linarith) hck
            linarith
          change Real.log ((#Ax : ℝ) / (#A₁' : ℝ)) + Real.log ((#By : ℝ) / (#B₁' : ℝ)) ≤
            C₁ * k' * (1 + k' ^ (1 - 1 / c)) at hlog_ih
          linarith
        · exact hdimA₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₂_nn)
        · exact hdimB₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₂_nn)

/-- **Bipartite dimension-reduction bound for `𝔽₂`-PFR exponents**: given any `𝔽₂`-PFR covering
exponent `c`, there exists `C₁ > 0` (depending on `c`) such that for any nonempty finite
`A, B ⊆ Fin D → ℤ` with `k = d_ent(U_A, U_B)`, there exist nonempty `A' ⊆ A`, `B' ⊆ B` with
`log (#A / #A') + log (#B / #B') ≤ C₁ * k * (1 + k ^ (1 - 1 / c))` and
`realAffineDim A', realAffineDim B' ≤ (40 / Real.log 2) * k` (with dimension constant `40 / log 2`
independent of `c`). -/
theorem exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) :
    ∃ C₁ > (0 : ℝ), ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      let k := entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB)
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) ≤
          C₁ * k * (1 + k ^ (1 - 1 / c)) ∧
        (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * k ∧
        (Finset.realAffineDim B' : ℝ) ≤ (40 / Real.log 2) * k := by
  let C₁ : ℝ := 20 * f2PFRSubgroupDistConst hc
  have hC₁_pos : 0 < C₁ := mul_pos (by norm_num) (f2PFRSubgroupDistConst_pos hc)
  exact ⟨C₁, hC₁_pos, fun D A B hA hB ↦
    exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent_aux hc
      (#A + #B) D A B hA hB le_rfl⟩

/-- **Improved dimension-density bound for `𝔽₂`-PFR exponents**: given any `𝔽₂`-PFR covering
exponent `c`, there exists `C > 0` (depending on `c`) such that every nonempty finite
`A ⊆ Fin D → ℤ` with doubling `σ[A] ≤ K` (`K ≥ 1`) admits a nonempty subset `A' ⊆ A` with
`exp (-C * (log K) ^ (2 - 1 / c)) * #A ≤ #A'` and
`realAffineDim A' ≤ (40 / Real.log 2) * log K`. -/
theorem exists_subset_realAffineDim_le_of_addConst_le_of_hasF2PFRCoveringExponent {c : ℝ}
    (hc : Finset.HasF2PFRCoveringExponent c) :
    ∃ C > (0 : ℝ), ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → 1 ≤ K → (σ[A] : ℝ) ≤ K →
      ∃ A' ⊆ A, A'.Nonempty ∧
        Real.exp (-C * (Real.log K) ^ (2 - 1 / c)) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * Real.log K := by
  obtain ⟨C₁, hC₁_pos, hbil⟩ :=
    exists_subsets_card_and_realAffineDim_le_of_hasF2PFRCoveringExponent hc
  have hc1 : 1 ≤ c := one_le_of_hasF2PFRCoveringExponent hc
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have h1mc_nn : 0 ≤ 1 - 1 / c := by
    have hdiv : 1 / c ≤ 1 := div_le_one_of_le₀ hc1 hc_pos.le
    linarith
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B₀ : ℝ := (1 / Real.log (3 / 2 : ℝ)) ^ (1 - 1 / c) + 1
  have hB₀_pos : 0 < B₀ := by
    have h1 : 0 ≤ (1 / Real.log (3 / 2 : ℝ)) ^ (1 - 1 / c) :=
      Real.rpow_nonneg (one_div_nonneg.mpr hlog32_pos.le) _
    linarith
  let C : ℝ := C₁ * B₀
  have hC_pos : 0 < C := mul_pos hC₁_pos hB₀_pos
  refine ⟨C, hC_pos, fun D A K hA hK1 hσK ↦ ?_⟩
  rcases lt_or_ge K (3 / 2 : ℝ) with hK_small | hK_ge
  · have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hσ_def : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
    have hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ) := by
      rw [hσ_def, div_le_iff₀ hA_pos] at hσK
      exact hσK.trans_lt (mul_lt_mul_of_pos_right hK_small hA_pos)
    obtain ⟨a, rfl⟩ := exists_eq_singleton_of_card_add_lt_three_halves hA hlt
    refine ⟨{a}, Finset.Subset.rfl, Finset.singleton_nonempty a, ?_, ?_⟩
    · have hexp_le1 : Real.exp (-C * (Real.log K) ^ (2 - 1 / c)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpow_nn : 0 ≤ (Real.log K) ^ (2 - 1 / c) :=
          Real.rpow_nonneg (Real.log_nonneg hK1) _
        nlinarith
      exact (mul_le_mul_of_nonneg_right hexp_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    · rw [Finset.realAffineDim_singleton, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hlog2_pos.le) (Real.log_nonneg hK1)
  · have hlogK_ge : Real.log (3 / 2 : ℝ) ≤ Real.log K := Real.log_le_log (by norm_num) hK_ge
    have hlogK_pos : 0 < Real.log K := hlog32_pos.trans_le hlogK_ge
    let B : Finset (Fin D → ℤ) := A.image Neg.neg
    have hB : B.Nonempty := hA.image Neg.neg
    let uA := PMF.uniformFinset A hA
    let uB := PMF.uniformFinset B hB
    have huB_eq : uB = uA.map Neg.neg := (uniformFinset_map_injective neg_injective hA).symm
    have hk_eq : entropicRuzsaDist uA uB = Real.log (entropicDoublingFinset A hA) := by
      rw [entropicDoublingFinset_def, entropicDoubling_eq_exp_entropicRuzsaDist_neg,
        Real.log_exp, huB_eq]
    have hk_le_logK : entropicRuzsaDist uA uB ≤ Real.log K := by
      rw [hk_eq]
      have hed_pos : 0 < entropicDoublingFinset A hA := by
        rw [entropicDoublingFinset_def, entropicDoubling_def]
        exact Real.exp_pos _
      exact Real.log_le_log hed_pos ((entropicDoublingFinset_le_addConst hA).trans hσK)
    have hk_nn : 0 ≤ entropicRuzsaDist uA uB :=
      entropicRuzsaDist_nonneg (PMF.finite_support_uniformFinset A hA)
        (PMF.finite_support_uniformFinset B hB)
    obtain ⟨A', hA'sub, B', hB'sub, hA'ne, hB'ne, hlog_bd, hdimA', _⟩ := hbil D A B hA hB
    have hB_le : 0 ≤ Real.log ((#B : ℝ) / (#B' : ℝ)) := by
      have hB'pos : (0 : ℝ) < #B' := Nat.cast_pos.mpr hB'ne.card_pos
      have hB'le : (#B' : ℝ) ≤ #B := Nat.cast_le.mpr (Finset.card_le_card hB'sub)
      exact Real.log_nonneg ((one_le_div hB'pos).2 hB'le)
    have h1_le_scaled : 1 ≤ (1 / Real.log (3 / 2 : ℝ)) ^ (1 - 1 / c) *
        (Real.log K) ^ (1 - 1 / c) := by
      have h1_le_div : 1 ≤ Real.log K / Real.log (3 / 2 : ℝ) :=
        (one_le_div hlog32_pos).2 hlogK_ge
      have hpow1 : (1 : ℝ) ≤ (Real.log K / Real.log (3 / 2 : ℝ)) ^ (1 - 1 / c) :=
        Real.one_le_rpow h1_le_div h1mc_nn
      rwa [div_eq_mul_inv, mul_comm, ← one_div,
        Real.mul_rpow (one_div_nonneg.mpr hlog32_pos.le) hlogK_pos.le] at hpow1
    have hlogA'_le : Real.log ((#A : ℝ) / (#A' : ℝ)) ≤ C * (Real.log K) ^ (2 - 1 / c) := by
      have hk_rpow_le : (entropicRuzsaDist uA uB) ^ (1 - 1 / c) ≤ (Real.log K) ^ (1 - 1 / c) :=
        Real.rpow_le_rpow hk_nn hk_le_logK h1mc_nn
      have hpow_add : Real.log K * (Real.log K) ^ (1 - 1 / c) = (Real.log K) ^ (2 - 1 / c) := by
        calc Real.log K * (Real.log K) ^ (1 - 1 / c)
            = (Real.log K) ^ (1 : ℝ) * (Real.log K) ^ (1 - 1 / c) := by rw [Real.rpow_one]
          _ = (Real.log K) ^ (1 + (1 - 1 / c)) :=
              (Real.rpow_add hlogK_pos 1 (1 - 1 / c)).symm
          _ = (Real.log K) ^ (2 - 1 / c) := by ring_nf
      calc Real.log ((#A : ℝ) / (#A' : ℝ))
          ≤ Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) :=
            le_add_of_nonneg_right hB_le
        _ ≤ C₁ * entropicRuzsaDist uA uB * (1 + (entropicRuzsaDist uA uB) ^ (1 - 1 / c)) :=
            hlog_bd
        _ ≤ C₁ * Real.log K * (1 + (Real.log K) ^ (1 - 1 / c)) := by
            have h1 : C₁ * entropicRuzsaDist uA uB ≤ C₁ * Real.log K :=
              mul_le_mul_of_nonneg_left hk_le_logK hC₁_pos.le
            exact mul_le_mul h1 (by linarith) (by linarith [Real.rpow_nonneg hk_nn (1 - 1 / c)])
              (mul_nonneg hC₁_pos.le hlogK_pos.le)
        _ ≤ C₁ * Real.log K * (B₀ * (Real.log K) ^ (1 - 1 / c)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁_pos.le hlogK_pos.le)
            dsimp only [B₀]
            linarith
        _ = C * (Real.log K * (Real.log K) ^ (1 - 1 / c)) := by dsimp only [C]; ring
        _ = C * (Real.log K) ^ (2 - 1 / c) := by rw [hpow_add]
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hA'_pos : (0 : ℝ) < #A' := Nat.cast_pos.mpr hA'ne.card_pos
    have hdiv_le : (#A : ℝ) / (#A' : ℝ) ≤ Real.exp (C * (Real.log K) ^ (2 - 1 / c)) := by
      calc (#A : ℝ) / (#A' : ℝ)
          = Real.exp (Real.log ((#A : ℝ) / (#A' : ℝ))) :=
            (Real.exp_log (div_pos hA_pos hA'_pos)).symm
        _ ≤ Real.exp (C * (Real.log K) ^ (2 - 1 / c)) := Real.exp_le_exp.mpr hlogA'_le
    have hcard_ge : Real.exp (-C * (Real.log K) ^ (2 - 1 / c)) * (#A : ℝ) ≤ (#A' : ℝ) := by
      have hexp_pos : 0 < Real.exp (C * (Real.log K) ^ (2 - 1 / c)) := Real.exp_pos _
      rw [show -C * (Real.log K) ^ (2 - 1 / c) = -(C * (Real.log K) ^ (2 - 1 / c)) by ring,
        Real.exp_neg, inv_mul_le_iff₀ hexp_pos]
      have hmul : (#A : ℝ) ≤ Real.exp (C * (Real.log K) ^ (2 - 1 / c)) * (#A' : ℝ) :=
        (div_le_iff₀ hA'_pos).1 hdiv_le
      linarith
    have hdim_le : (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * Real.log K := by
      calc (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * entropicRuzsaDist uA uB := hdimA'
        _ ≤ (40 / Real.log 2) * Real.log K :=
            mul_le_mul_of_nonneg_left hk_le_logK (div_nonneg (by norm_num) hlog2_pos.le)
    exact ⟨A', hA'sub, hA'ne, hcard_ge, hdim_le⟩

/-- **Unconditional Sanders–Konyagin dimension bound (exponent `2 - 1 / c`):** for every
`c > 3`, there exists `C > 0` such that any nonempty finite `A ⊆ Fin D → ℤ` with `σ[A] ≤ K`
(`K ≥ 1`) admits a nonempty subset `A' ⊆ A` with
`exp (-C * (log K) ^ (2 - 1 / c)) * #A ≤ #A'` and
`realAffineDim A' ≤ (40 / Real.log 2) * log K`. -/
theorem exists_subset_realAffineDim_le_of_addConst_le_of_three_lt {c : ℝ} (hc : 3 < c) :
    ∃ C > (0 : ℝ), ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → 1 ≤ K → (σ[A] : ℝ) ≤ K →
      ∃ A' ⊆ A, A'.Nonempty ∧
        Real.exp (-C * (Real.log K) ^ (2 - 1 / c)) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * Real.log K :=
  exists_subset_realAffineDim_le_of_addConst_le_of_hasF2PFRCoveringExponent
    (Finset.hasF2PFRCoveringExponent_of_three_lt hc)

/-- **Unconditional Sanders–Konyagin dimension bound (`5 / 3 + o(1)` exponent):** for every
`ε > 0`, there exists `C > 0` such that any nonempty finite `A ⊆ Fin D → ℤ` with `σ[A] ≤ K`
(`K ≥ 1`) admits a nonempty subset `A' ⊆ A` with
`exp (-C * (log K) ^ (5 / 3 + ε)) * #A ≤ #A'` and
`realAffineDim A' ≤ (40 / Real.log 2) * log K`. -/
theorem exists_subset_realAffineDim_le_of_addConst_le_sandersKonyagin {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → 1 ≤ K → (σ[A] : ℝ) ≤ K →
      ∃ A' ⊆ A, A'.Nonempty ∧
        Real.exp (-C * (Real.log K) ^ (5 / 3 + ε)) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (Finset.realAffineDim A' : ℝ) ≤ (40 / Real.log 2) * Real.log K := by
  let c : ℝ := 3 + 9 * ε
  have hc3 : 3 < c := by dsimp [c]; linarith
  have hexp_le : 2 - 1 / c ≤ 5 / 3 + ε := by
    have hdiff : (5 / 3 + ε) - (2 - 1 / c) = 9 * ε ^ 2 / (3 + 9 * ε) := by
      dsimp [c]; field_simp [show (3 : ℝ) + 9 * ε ≠ 0 by linarith]; ring
    have hdiff_nn : 0 ≤ (5 / 3 + ε) - (2 - 1 / c) := by rw [hdiff]; positivity
    linarith
  obtain ⟨C₀, hC₀_pos, hmain⟩ :=
    exists_subset_realAffineDim_le_of_addConst_le_of_three_lt hc3
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let S : ℝ := (Real.log (3 / 2 : ℝ)) ^ (-(5 / 3 + ε))
  have hS_ge1 : 1 ≤ S := by
    have hlog32_le1 : Real.log (3 / 2 : ℝ) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).trans (by norm_num)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlog32_pos hlog32_le1 (by linarith)
  let C : ℝ := C₀ * S
  have hC_pos : 0 < C := mul_pos hC₀_pos (by linarith)
  refine ⟨C, hC_pos, fun D A K hA hK1 hσK ↦ ?_⟩
  rcases lt_or_ge K (3 / 2 : ℝ) with hK_small | hK_ge32
  · have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hσ_def : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
    have hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ) := by
      rw [hσ_def, div_le_iff₀ hA_pos] at hσK
      exact hσK.trans_lt (mul_lt_mul_of_pos_right hK_small hA_pos)
    obtain ⟨a, rfl⟩ := exists_eq_singleton_of_card_add_lt_three_halves hA hlt
    refine ⟨{a}, Finset.Subset.rfl, Finset.singleton_nonempty a, ?_, ?_⟩
    · have hexp_le1 : Real.exp (-C * (Real.log K) ^ (5 / 3 + ε)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpow_nn : 0 ≤ (Real.log K) ^ (5 / 3 + ε) :=
          Real.rpow_nonneg (Real.log_nonneg hK1) _
        nlinarith
      exact (mul_le_mul_of_nonneg_right hexp_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    · rw [Finset.realAffineDim_singleton, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hlog2_pos.le) (Real.log_nonneg hK1)
  · obtain ⟨A', hA'sub, hA'ne, hcard, hdim⟩ := hmain D A K hA hK1 hσK
    refine ⟨A', hA'sub, hA'ne, ?_, hdim⟩
    have hlogK_ge32 : Real.log (3 / 2 : ℝ) ≤ Real.log K := Real.log_le_log (by norm_num) hK_ge32
    have hlogK_pos : 0 < Real.log K := hlog32_pos.trans_le hlogK_ge32
    have hpow_cmp : C₀ * (Real.log K) ^ (2 - 1 / c) ≤ C * (Real.log K) ^ (5 / 3 + ε) := by
      rcases lt_or_ge K (Real.exp 1) with hK_lte | hK_gee
      · have hlogK_lt1 : Real.log K < 1 := by
          simpa [Real.log_exp] using Real.log_lt_log (by linarith) hK_lte
        have hpow_le1 : (Real.log K) ^ (2 - 1 / c) ≤ 1 :=
          Real.rpow_le_one hlogK_pos.le hlogK_lt1.le (by
            have : (1 : ℝ) ≤ 2 - 1 / c := by
              have hc_gt1 : 1 ≤ c := by linarith
              have : 1 / c ≤ 1 := div_le_one_of_le₀ hc_gt1 (by linarith)
              linarith
            linarith)
        have h1_le_S : 1 ≤ S * (Real.log K) ^ (5 / 3 + ε) := by
          have h1 : S * (Real.log (3 / 2 : ℝ)) ^ (5 / 3 + ε) = 1 := by
            dsimp only [S]
            rw [← Real.rpow_add hlog32_pos, neg_add_cancel, Real.rpow_zero]
          have h2 : (Real.log (3 / 2 : ℝ)) ^ (5 / 3 + ε) ≤ (Real.log K) ^ (5 / 3 + ε) :=
            Real.rpow_le_rpow hlog32_pos.le hlogK_ge32 (by linarith)
          nlinarith [show (0 : ℝ) ≤ S by linarith]
        have h3 : (Real.log K) ^ (2 - 1 / c) ≤ S * (Real.log K) ^ (5 / 3 + ε) :=
          hpow_le1.trans h1_le_S
        calc C₀ * (Real.log K) ^ (2 - 1 / c)
            ≤ C₀ * (S * (Real.log K) ^ (5 / 3 + ε)) :=
              mul_le_mul_of_nonneg_left h3 hC₀_pos.le
          _ = C * (Real.log K) ^ (5 / 3 + ε) := by dsimp [C]; ring
      · have hlogK_ge1 : 1 ≤ Real.log K := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hK_gee
        have hpow_le : (Real.log K) ^ (2 - 1 / c) ≤ (Real.log K) ^ (5 / 3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hlogK_ge1 hexp_le
        have hS_mul : (Real.log K) ^ (5 / 3 + ε) ≤ S * (Real.log K) ^ (5 / 3 + ε) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlogK_pos.le _) hS_ge1
        calc C₀ * (Real.log K) ^ (2 - 1 / c)
            ≤ C₀ * (Real.log K) ^ (5 / 3 + ε) :=
              mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le
          _ ≤ C₀ * (S * (Real.log K) ^ (5 / 3 + ε)) :=
              mul_le_mul_of_nonneg_left hS_mul hC₀_pos.le
          _ = C * (Real.log K) ^ (5 / 3 + ε) := by dsimp [C]; ring
    have hexp_mono : Real.exp (-C * (Real.log K) ^ (5 / 3 + ε)) ≤
        Real.exp (-C₀ * (Real.log K) ^ (2 - 1 / c)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hexp_mono (Nat.cast_nonneg _)).trans hcard

/-- The Polynomial Freiman–Ruzsa conjecture over `𝔽₂` (`Finset.F2PFRConjecture`) implies the
Weak Polynomial Freiman–Ruzsa conjecture over `ℤ` (`Finset.WeakPFRIntConjecture`). -/
theorem weakPFRIntConjecture_of_f2PFRConjecture :
    Finset.F2PFRConjecture → Finset.WeakPFRIntConjecture := by
  intro hpfr
  rw [Finset.f2PFRConjecture_def] at hpfr
  rw [Finset.weakPFRIntConjecture_def]
  obtain ⟨C₀, hC₀_pos, hmain⟩ :=
    exists_subset_realAffineDim_le_of_addConst_le_of_hasF2PFRCoveringExponent hpfr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := max C₀ (40 / Real.log 2)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun D A K hA hK1 hAK ↦ ?_⟩
  have hσ_le : (σ[A] : ℝ) ≤ K := by
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hσ_def : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
    rw [hσ_def, div_le_iff₀ hA_pos]
    exact hAK
  obtain ⟨A', hA'sub, hA'ne, hcard, hdim⟩ := hmain D A K hA hK1 hσ_le
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  have h40_le : 40 / Real.log 2 ≤ C := le_max_right _ _
  have hrpow_eq : Real.exp (-C₀ * (Real.log K) ^ (2 - 1 / (1 : ℝ))) = K ^ (-C₀) := by
    rw [show (2 - 1 / (1 : ℝ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_def_of_pos hK_pos,
      mul_comm (Real.log K) (-C₀)]
  rw [hrpow_eq] at hcard
  have hKC_le : K ^ (-C) ≤ K ^ (-C₀) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hcard' : K ^ (-C) * (#A : ℝ) ≤ (#A' : ℝ) :=
    (mul_le_mul_of_nonneg_right hKC_le (Nat.cast_nonneg _)).trans hcard
  have hdim' : (Finset.realAffineDim A' : ℝ) ≤ C * Real.log K :=
    hdim.trans (mul_le_mul_of_nonneg_right h40_le (Real.log_nonneg hK1))
  exact ⟨A', hA'sub, hA'ne, hcard', hdim'⟩

end Section9MainTheorems

end Papers.arxiv_2306_13403

end
