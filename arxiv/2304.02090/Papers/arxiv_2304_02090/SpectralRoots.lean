module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.FourierParseval
public import Papers.arxiv_2304_02090.CanonicalProduct
public import Papers.arxiv_2304_02090.CharacteristicRep
public import Papers.arxiv_2304_02090.OperatorMultiplicity
public import Papers.arxiv_2304_02090.HadamardFactorization
public import Papers.arxiv_2304_02090.RoucheCounting

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Existence and Asymptotics of Spectral Root Sequences

Unconditional existence of the spectral square-root sequence $\{\rho_n\}_{n \in \mathbb{N}_+}$ and
spectrum sequence $\{\Lambda_n\}_{n \in \mathbb{N}_+}$ satisfying `\eqref{main asymp}` (`main.tex`
lines 79–86) in Lean with standard Lean axioms for Maria Kuznetsova,
*Uniform stability of recovering the Sturm-Liouville operators with frozen argument*
(`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Unconditional existence of spectral root and spectrum sequences (`\eqref{main asymp}`)**:
  `Papers.arxiv_2304_02090.exists_isSpectralRootSeq`,
  `Papers.arxiv_2304_02090.exists_isSpectrumSeq`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, `\eqref{main asymp}` (`lines 79–86`): `exists_isSpectralRootSeq`,
    `exists_isSpectrumSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Interval Topology lp

/-! ### 4. Global multiplicity-matched root enumeration -/

private lemma exists_root_enumeration (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    ∃ (M₀ : ℕ+) (ρ : ℕ+ → ℂ), 4 ≤ (M₀ : ℕ) ∧
      (∀ μ : ℂ, {n : ℕ+ | (ρ n) ^ 2 = μ}.Finite ∧
        {n : ℕ+ | (ρ n) ^ 2 = μ}.ncard = algebraicMultiplicity q a α β μ) ∧
      (∀ n : ℕ+, n ∈ zeroTriggerSet a α β → ρ n = (asympNode α β n : ℂ)) ∧
      (∀ n : ℕ+, M₀ < n → ‖ρ n - (asympNode α β n : ℂ)‖ ≤ 1 / 2 ∧
        charFun q a α β ((ρ n) ^ 2) = 0) := by
  classical
  obtain ⟨N₀, hN₀_ge4, hcont, hisol_uniq, hisol_ord⟩ :=
    exists_rouche_isolating_threshold q ha α β
  let M₀ : ℕ+ := contourCount α β N₀
  have hM₀_ge4 : 4 ≤ (M₀ : ℕ) := by
    have hle : (N₀ : ℕ) ≤ (M₀ : ℕ) := by
      dsimp [M₀]; rw [contourCount_def]; split_ifs <;> [simp; exact le_rfl]
    omega
  let f : ℂ → ℂ := charFun q a α β
  have hf_diff : Differentiable ℂ f := differentiable_charFun q ha α β
  have hf_nzero : f ≠ 0 := charFun_ne_zero q ha α β
  have hf_ana : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf_diff
  have hntop : ∀ u : ℂ, analyticOrderAt f u ≠ ⊤ := fun u ht ↦
    hf_nzero (funext fun z ↦
      (hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ u) (analyticOrderAt_eq_top.mp ht)) (mem_univ z))
  have hpos_iff : ∀ u : ℂ, f u = 0 ↔ 1 ≤ analyticOrderNatAt f u := fun u ↦ by
    constructor
    · intro hfu
      by_contra hlt
      have h0 : analyticOrderNatAt f u = 0 := by omega
      have ha0 : analyticOrderAt f u = 0 := by
        rw [← Nat.cast_analyticOrderNatAt (hntop u), h0, Nat.cast_zero]
      exact ((hf_ana u trivial).analyticOrderAt_eq_zero.mp ha0) hfu
    · exact fun h1 ↦ apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)
  obtain ⟨hgeom_in, hgeom_out, hgeom_disj⟩ := isolBall_geometry α β
  obtain ⟨hfin0, hsph0, hsum0⟩ := hcont N₀ le_rfl
  let B₀ : Set ℂ := ball 0 (contourRadius α β N₀ ^ 2)
  let FZ : Finset ℂ := hfin0.toFinset
  have hsum_FZ : ∑ u ∈ FZ, analyticOrderNatAt f u = (M₀ : ℕ) := by
    have hsupp : (B₀.indicator (fun w ↦ analyticOrderNatAt f w)).support ⊆ (FZ : Set ℂ) := by
      intro u hu; rw [Function.mem_support] at hu
      by_cases hb : u ∈ B₀
      · rw [Set.indicator_of_mem hb] at hu
        exact Finset.mem_coe.mpr (hfin0.mem_toFinset.mpr ⟨hb, (hpos_iff u).mpr (by omega)⟩)
      · rw [Set.indicator_of_notMem hb] at hu; exact (hu rfl).elim
    rw [← hsum0, finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.sum_congr rfl fun u hu ↦ (Set.indicator_of_mem (hfin0.mem_toFinset.mp hu).1 _).symm
  let I₀ : Finset ℕ+ := (Finset.range (M₀ : ℕ)).map
    ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun j₁ j₂ h ↦ by injection h; omega⟩
  have hI₀_mem : ∀ n : ℕ+, n ∈ I₀ ↔ n ≤ M₀ := fun n ↦ by
    simp only [I₀, Finset.mem_map, Finset.mem_range]
    refine ⟨?_, fun hle ↦ ⟨(n : ℕ) - 1, ?_, PNat.eq (Nat.sub_add_cancel n.pos)⟩⟩
    · rintro ⟨j, hj, rfl⟩
      change j + 1 ≤ (M₀ : ℕ); omega
    · have hnM : (n : ℕ) ≤ (M₀ : ℕ) := hle; have hp := n.pos; omega
  have hI₀_card : I₀.card = (M₀ : ℕ) := by simp [I₀]
  let gsq : ℕ+ → ℂ := fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2
  have hgsq_inj : Function.Injective gsq := fun m n hmn ↦ by
    have hre : asympNode α β m ^ 2 = asympNode α β n ^ 2 :=
      Complex.ofReal_injective (by simpa [gsq] using hmn)
    exact asympNode_sq_injective.mp hre
  let S₀ : Finset ℕ+ := I₀.filter (fun n ↦ n ∈ zeroTriggerSet a α β)
  let Img₀ : Finset ℂ := S₀.image gsq
  have hImg₀_sub : Img₀ ⊆ FZ := by
    intro u hu
    obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hu
    have hn_le : n ≤ M₀ := (hI₀_mem n).mp (Finset.mem_filter.mp hnS).1
    have hn_zt : n ∈ zeroTriggerSet a α β := (Finset.mem_filter.mp hnS).2
    have hb : gsq n ∈ B₀ := by
      rw [mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (asympNode_nonneg α β n)]
      have h1 := asympNode_le_contourRadius_sub_half.mp hn_le
      have hR := one_le_contourRadius α β N₀
      nlinarith [asympNode_nonneg α β n]
    exact hfin0.mem_toFinset.mpr ⟨hb, charFun_asympNode_sq_eq_zero_of_mem_zeroTriggerSet q ha hn_zt⟩
  let rem : ℂ → ℕ := fun u ↦ analyticOrderNatAt f u - if u ∈ Img₀ then 1 else 0
  have hrem_add : ∀ u ∈ FZ, rem u + (if u ∈ Img₀ then 1 else 0) = analyticOrderNatAt f u := by
    intro u hu
    dsimp [rem]
    split_ifs with hm
    · have h1 := (hpos_iff u).mp (hfin0.mem_toFinset.mp hu).2
      omega
    · omega
  have hsum_rem : ∑ u ∈ FZ, rem u = (I₀ \ S₀).card := by
    have h1 : (∑ u ∈ FZ, rem u) + ∑ u ∈ FZ, (if u ∈ Img₀ then 1 else 0) =
        ∑ u ∈ FZ, analyticOrderNatAt f u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hrem_add
    have h2 : ∑ u ∈ FZ, (if u ∈ Img₀ then 1 else 0) = S₀.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hImg₀_sub]
      exact Finset.card_image_of_injective S₀ hgsq_inj
    have hsub : S₀ ⊆ I₀ := Finset.filter_subset _ _
    have hsdiff : (I₀ \ S₀).card = I₀.card - S₀.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [hsum_FZ, h2] at h1
    rw [hsdiff, hI₀_card]; omega
  let Mrem : Multiset ℂ := ∑ u ∈ FZ, Multiset.replicate (rem u) u
  let L : List ℂ := Mrem.toList
  have hL_len : L.length = (I₀ \ S₀).card := by
    rw [Multiset.length_toList, Multiset.card_sum]
    simpa [Multiset.card_replicate] using hsum_rem
  let e_rem : ↥(I₀ \ S₀) ≃ Fin L.length :=
    (Finset.equivFin (I₀ \ S₀)).trans (finCongr hL_len.symm)
  let μ_tail : (n : ℕ+) → M₀ < n → ℂ := fun n hn ↦
    Classical.choose (hisol_uniq n hn).exists
  have hμ_tail_spec : ∀ (n : ℕ+) (hn : M₀ < n),
      μ_tail n hn ∈ isolBall α β n ∧ f (μ_tail n hn) = 0 :=
    fun n hn ↦ Classical.choose_spec (hisol_uniq n hn).exists
  let ρ : ℕ+ → ℂ := fun n ↦
    if hle : n ≤ M₀ then
      if hzt : n ∈ zeroTriggerSet a α β then (asympNode α β n : ℂ)
      else
        have hmem : n ∈ I₀ \ S₀ := Finset.mem_sdiff.mpr
          ⟨(hI₀_mem n).mpr hle, fun hs ↦ hzt (Finset.mem_filter.mp hs).2⟩
        Classical.choose (exists_sq_re_nonneg (L.get (e_rem ⟨n, hmem⟩)))
    else
      Classical.choose (exists_sq_re_nonneg (μ_tail n (lt_of_not_ge hle)))
  have hρ_zt : ∀ n : ℕ+, n ∈ zeroTriggerSet a α β → ρ n = (asympNode α β n : ℂ) := by
    intro n hzt
    by_cases hle : n ≤ M₀
    · dsimp only [ρ]; rw [dite_eq_left hle, dite_eq_left hzt]
    · have hgt : M₀ < n := lt_of_not_ge hle
      dsimp only [ρ]; rw [dite_eq_right hle]
      have hspec := Classical.choose_spec (exists_sq_re_nonneg (μ_tail n hgt))
      have hzn_pos : 0 < asympNode α β n := by
        rw [asympNode_def]
        have hnR : (4 : ℝ) < ((n : ℕ) : ℝ) := by
          have : (M₀ : ℕ) < (n : ℕ) := hgt; exact_mod_cast (by omega : 4 < (n : ℕ))
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hgsq_mem : gsq n ∈ isolBall α β n ∧ f (gsq n) = 0 :=
        ⟨by simp [isolBall_def, gsq, hzn_pos],
          charFun_asympNode_sq_eq_zero_of_mem_zeroTriggerSet q ha hzt⟩
      have hμ_eq : μ_tail n hgt = gsq n :=
        (hisol_uniq n hgt).unique (hμ_tail_spec n hgt) hgsq_mem
      have hsq_eq : (Classical.choose (exists_sq_re_nonneg (μ_tail n hgt)) -
          (asympNode α β n : ℂ)) *
          (Classical.choose (exists_sq_re_nonneg (μ_tail n hgt)) +
            (asympNode α β n : ℂ)) = 0 := by
        linear_combination hspec.1.trans hμ_eq
      rcases mul_eq_zero.mp hsq_eq with hsub | hadd
      · exact sub_eq_zero.mp hsub
      · exfalso
        have hre := congrArg Complex.re hadd
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
        linarith [hspec.2]
  have hρ_tail : ∀ (n : ℕ+) (hgt : M₀ < n),
      (ρ n) ^ 2 = μ_tail n hgt ∧ ‖ρ n - (asympNode α β n : ℂ)‖ ≤ 1 / 2 ∧
      f ((ρ n) ^ 2) = 0 := by
    intro n hgt
    have hnot : ¬ n ≤ M₀ := not_le.mpr hgt
    have hρ_def : ρ n = Classical.choose (exists_sq_re_nonneg (μ_tail n hgt)) := by
      dsimp only [ρ]; rw [dite_eq_right hnot]
    obtain ⟨hsq, hre⟩ := Classical.choose_spec (exists_sq_re_nonneg (μ_tail n hgt))
    rw [← hρ_def] at hsq hre
    obtain ⟨hmem_isol, hf0⟩ := hμ_tail_spec n hgt
    have hzn_pos : 0 < asympNode α β n := by
      rw [asympNode_def]
      have : (M₀ : ℕ) < (n : ℕ) := hgt
      have hnR : (4 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < (n : ℕ))
      have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
      have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
      linarith
    have hd : ‖(ρ n) ^ 2 - gsq n‖ < asympNode α β n / 2 := by
      rw [hsq]; simpa [isolBall_def, gsq, mem_ball, dist_eq_norm] using hmem_isol
    have hsum_lb : asympNode α β n ≤ ‖ρ n + (asympNode α β n : ℂ)‖ := by
      have hre_add : (ρ n + (asympNode α β n : ℂ)).re = (ρ n).re + asympNode α β n := by simp
      calc asympNode α β n ≤ (ρ n).re + asympNode α β n := by linarith
        _ ≤ |(ρ n).re + asympNode α β n| := le_abs_self _
        _ ≤ ‖ρ n + (asympNode α β n : ℂ)‖ := hre_add ▸ Complex.abs_re_le_norm _
    have hprod : ‖ρ n - (asympNode α β n : ℂ)‖ * asympNode α β n ≤ asympNode α β n / 2 := by
      calc ‖ρ n - (asympNode α β n : ℂ)‖ * asympNode α β n
          ≤ ‖ρ n - (asympNode α β n : ℂ)‖ * ‖ρ n + (asympNode α β n : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hsum_lb (norm_nonneg _)
        _ = ‖(ρ n) ^ 2 - gsq n‖ := by
            rw [← norm_mul]; congr 1; dsimp [gsq]; ring
        _ ≤ asympNode α β n / 2 := hd.le
    exact ⟨hsq, by nlinarith, hsq ▸ hf0⟩
  refine ⟨M₀, ρ, hM₀_ge4, fun μ ↦ ?_, hρ_zt, fun n hn ↦ ⟨(hρ_tail n hn).2.1, (hρ_tail n hn).2.2⟩⟩
  rw [algebraicMultiplicity_eq_analyticOrderNatAt q ha α β μ]
  by_cases hμB₀ : μ ∈ B₀
  · have hno_tail : ∀ n : ℕ+, M₀ < n → (ρ n) ^ 2 ≠ μ := fun n hgt hEq ↦ by
      have hout := hgeom_out hgt _ (hμ_tail_spec n hgt).1
      rw [← (hρ_tail n hgt).1, hEq] at hout
      have hin : ‖μ‖ < contourRadius α β N₀ ^ 2 := by
        simpa [B₀, mem_ball, dist_zero_right] using hμB₀
      linarith
    have hsub_I₀ : {n : ℕ+ | (ρ n) ^ 2 = μ} ⊆ (I₀ : Set ℕ+) := fun n hn ↦ by
      rw [Finset.mem_coe, hI₀_mem]
      by_contra hnot; exact hno_tail n (lt_of_not_ge hnot) hn
    have hfin_μ : {n : ℕ+ | (ρ n) ^ 2 = μ}.Finite := (Finset.finite_toSet I₀).subset hsub_I₀
    refine ⟨hfin_μ, ?_⟩
    have hset_eq : {n : ℕ+ | (ρ n) ^ 2 = μ} =
        (((S₀.filter (fun n ↦ gsq n = μ)) ∪
          ((I₀ \ S₀).filter (fun n ↦ (ρ n) ^ 2 = μ)) : Finset ℕ+) : Set ℕ+) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff]
      constructor
      · intro hEq
        have hnI : n ∈ I₀ := hsub_I₀ hEq
        have hn_le : n ≤ M₀ := (hI₀_mem n).mp hnI
        by_cases hzt : n ∈ zeroTriggerSet a α β
        · left
          refine ⟨Finset.mem_filter.mpr ⟨hnI, hzt⟩, ?_⟩
          rw [← hEq, hρ_zt n hzt]
        · right; exact ⟨⟨hnI, fun hs ↦ hzt (Finset.mem_filter.mp hs).2⟩, hEq⟩
      · rintro (⟨hnS, hEq⟩ | ⟨_, hEq⟩)
        · rw [hρ_zt n (Finset.mem_filter.mp hnS).2]; exact hEq
        · exact hEq
    have hdisj_parts : Disjoint (S₀.filter (fun n ↦ gsq n = μ))
        ((I₀ \ S₀).filter (fun n ↦ (ρ n) ^ 2 = μ)) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn2).1).2 (Finset.mem_filter.mp hn1).1
    rw [hset_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_parts]
    have hcard1 : (S₀.filter (fun n ↦ gsq n = μ)).card = if μ ∈ Img₀ then 1 else 0 := by
      by_cases hm : μ ∈ Img₀
      · obtain ⟨n₀, hn₀S, rfl⟩ := Finset.mem_image.mp hm
        have hflt : S₀.filter (fun n ↦ gsq n = gsq n₀) = {n₀} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_singleton, hgsq_inj.eq_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hn₀S, h⟩⟩
        simp [hm, hflt]
      · rw [ite_eq_right hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hnS hEq; exact hm (Finset.mem_image.mpr ⟨n, hnS, hEq⟩)
    have hcard2 : ((I₀ \ S₀).filter (fun n ↦ (ρ n) ^ 2 = μ)).card =
        if μ ∈ FZ then rem μ else 0 := by
      have hsq_rem : ∀ x : ↥(I₀ \ S₀), (ρ x.1) ^ 2 = L.get (e_rem x) := by
        rintro ⟨n, hn⟩
        obtain ⟨hnI, hnS⟩ := Finset.mem_sdiff.mp hn
        have hle : n ≤ M₀ := (hI₀_mem n).mp hnI
        have hzt : n ∉ zeroTriggerSet a α β := fun hz ↦ hnS (Finset.mem_filter.mpr ⟨hnI, hz⟩)
        have hρn : ρ n = Classical.choose (exists_sq_re_nonneg (L.get (e_rem ⟨n, hn⟩))) := by
          dsimp only [ρ]; rw [dite_eq_left hle, dite_eq_right hzt]
        rw [hρn]
        exact (Classical.choose_spec (exists_sq_re_nonneg (L.get (e_rem ⟨n, hn⟩)))).1
      have hbij : ((I₀ \ S₀).filter (fun n ↦ (ρ n) ^ 2 = μ)).card =
          (Finset.univ.filter (fun i : Fin L.length ↦ L.get i = μ)).card := by
        refine Finset.card_bij (fun n hn ↦ e_rem ⟨n, (Finset.mem_filter.mp hn).1⟩)
          (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ hEq ↦ ?_) (fun i hi ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hsq_rem ⟨n, (Finset.mem_filter.mp hn).1⟩]
          exact (Finset.mem_filter.mp hn).2
        · exact congrArg Subtype.val (e_rem.injective hEq)
        · let x := e_rem.symm i
          refine ⟨x.1, Finset.mem_filter.mpr ⟨x.2, ?_⟩, by simp [x]⟩
          rw [hsq_rem x, e_rem.apply_symm_apply]
          exact (Finset.mem_filter.mp hi).2
      rw [hbij]
      have hlist_fin : ∀ l : List ℂ,
          (Finset.univ.filter (fun i : Fin l.length ↦ l.get i = μ)).card = l.count μ := by
        intro l
        induction l with
        | nil => simp
        | cons b l ih =>
          change (Finset.univ.filter (fun i : Fin (l.length + 1) ↦ (b :: l).get i = μ)).card =
            List.count μ (b :: l)
          rw [Fin.card_filter_univ_succ', List.count_cons]
          have htail : (Finset.univ.filter (fun i : Fin l.length ↦ l.get i = μ)).card =
              l.count μ := ih
          simp only [List.get_eq_getElem]
          by_cases hb : b = μ <;> simp [hb, ← htail, add_comm]
      have hlist_cnt : (Finset.univ.filter (fun i : Fin L.length ↦ L.get i = μ)).card =
          Multiset.count μ Mrem := by
        rw [hlist_fin L, ← Multiset.coe_count, Multiset.coe_toList]
      rw [hlist_cnt, Multiset.count_sum']
      by_cases hμFZ : μ ∈ FZ
      · rw [Finset.sum_eq_single μ
          (fun v _ hv ↦ by simp [Multiset.count_replicate, hv])
          (fun hnot ↦ (hnot hμFZ).elim)]
        simp [hμFZ]
      · simp only [hμFZ, ↓reduceIte]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hne : v ≠ μ := fun h ↦ hμFZ (h ▸ hv)
        simp [Multiset.count_replicate, hne]
    rw [hcard1, hcard2]
    by_cases hμFZ : μ ∈ FZ
    · rw [ite_eq_left hμFZ, add_comm, hrem_add μ hμFZ]
    · have hnot_img : μ ∉ Img₀ := fun hm ↦ hμFZ (hImg₀_sub hm)
      have hfu_ne : f μ ≠ 0 := fun hf0 ↦ hμFZ (hfin0.mem_toFinset.mpr ⟨hμB₀, hf0⟩)
      have ha0 : analyticOrderAt f μ = 0 := (hf_ana μ trivial).analyticOrderAt_eq_zero.mpr hfu_ne
      simp [hμFZ, hnot_img, analyticOrderNatAt, show charFun q a α β = f from rfl, ha0]
  · have hno_head : ∀ n : ℕ+, n ≤ M₀ → (ρ n) ^ 2 ≠ μ := by
      intro n hle hEq
      apply hμB₀
      rw [← hEq]
      by_cases hzt : n ∈ zeroTriggerSet a α β
      · rw [hρ_zt n hzt]
        rw [mem_ball, dist_zero_right, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have h1 := asympNode_le_contourRadius_sub_half.mp hle
        have hR := one_le_contourRadius α β N₀
        nlinarith [asympNode_nonneg α β n]
      · have hmem : n ∈ I₀ \ S₀ := Finset.mem_sdiff.mpr
          ⟨(hI₀_mem n).mpr hle, fun hs ↦ hzt (Finset.mem_filter.mp hs).2⟩
        have hρn : ρ n = Classical.choose (exists_sq_re_nonneg (L.get (e_rem ⟨n, hmem⟩))) := by
          dsimp only [ρ]; rw [dite_eq_left hle, dite_eq_right hzt]
        have hsq := (Classical.choose_spec (exists_sq_re_nonneg (L.get (e_rem ⟨n, hmem⟩)))).1
        rw [hρn, hsq]
        have hL_mem : L.get (e_rem ⟨n, hmem⟩) ∈ Mrem :=
          Multiset.mem_toList.mp (List.get_mem L _)
        obtain ⟨u, huFZ, hu_rep⟩ := Multiset.mem_sum.mp hL_mem
        rw [Multiset.mem_replicate.mp hu_rep |>.2]
        exact (hfin0.mem_toFinset.mp huFZ).1
    by_cases hex : ∃ n : ℕ+, M₀ < n ∧ (ρ n) ^ 2 = μ
    · obtain ⟨n₁, hn₁_gt, rfl⟩ := hex
      have hset_one : {n : ℕ+ | (ρ n) ^ 2 = (ρ n₁) ^ 2} = {n₁} := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_cases hle : n ≤ M₀
        · exact (hno_head n hle hEq).elim
        · have hgt : M₀ < n := lt_of_not_ge hle
          by_contra hne
          have hm1 : (ρ n) ^ 2 ∈ isolBall α β n := (hρ_tail n hgt).1 ▸ (hμ_tail_spec n hgt).1
          have hm2 : (ρ n₁) ^ 2 ∈ isolBall α β n₁ :=
            (hρ_tail n₁ hn₁_gt).1 ▸ (hμ_tail_spec n₁ hn₁_gt).1
          rw [hEq] at hm1
          have hn_ge3 : 3 ≤ (n : ℕ) := by have : (M₀ : ℕ) < (n : ℕ) := hgt; omega
          have hn₁_ge3 : 3 ≤ (n₁ : ℕ) := by have : (M₀ : ℕ) < (n₁ : ℕ) := hn₁_gt; omega
          exact Set.disjoint_left.mp (hgeom_disj hn_ge3 hn₁_ge3 hne) hm1 hm2
      rw [hset_one]
      refine ⟨Set.finite_singleton n₁, ?_⟩
      rw [Set.ncard_singleton, (hρ_tail n₁ hn₁_gt).1,
        hisol_ord n₁ hn₁_gt _ (hμ_tail_spec n₁ hn₁_gt).1 (hμ_tail_spec n₁ hn₁_gt).2]
    · push Not at hex
      have hemp : {n : ℕ+ | (ρ n) ^ 2 = μ} = ∅ := by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        by_cases hle : n ≤ M₀
        · exact hno_head n hle
        · exact hex n (lt_of_not_ge hle)
      rw [hemp]
      refine ⟨Set.finite_empty, ?_⟩
      rw [Set.ncard_empty]
      symm
      by_contra hord_ne
      have hfμ0 : f μ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      let KN : ℕ := max (N₀ : ℕ) (Nat.ceil (Real.sqrt ‖μ‖) + 2)
      let N : ℕ+ := ⟨KN, by dsimp [KN]; omega⟩
      have hN₀_le : N₀ ≤ N := le_max_left (N₀ : ℕ) _
      have hμ_in_BN : μ ∈ ball 0 (contourRadius α β N ^ 2) := by
        rw [mem_ball, dist_zero_right]
        have hsqrt : Real.sqrt ‖μ‖ < contourRadius α β N := by
          have h1 : Real.sqrt ‖μ‖ + 1 < ((N : ℕ) : ℝ) := by
            have h2 : Nat.ceil (Real.sqrt ‖μ‖) + 2 ≤ (N : ℕ) := le_max_right _ _
            have h3 : (Nat.ceil (Real.sqrt ‖μ‖) : ℝ) + 2 ≤ ((N : ℕ) : ℝ) := by exact_mod_cast h2
            linarith [Nat.le_ceil (Real.sqrt ‖μ‖)]
          have h4 : ((N : ℕ) : ℝ) ≤ contourRadius α β N := by
            rw [contourRadius_def]; split_ifs <;> linarith
          linarith
        calc ‖μ‖ = Real.sqrt ‖μ‖ ^ 2 := (Real.sq_sqrt (norm_nonneg μ)).symm
          _ < contourRadius α β N ^ 2 := pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg _) two_ne_zero
      obtain ⟨hfinN, _, hsumN⟩ := hcont N hN₀_le
      let BN : Set ℂ := ball 0 (contourRadius α β N ^ 2)
      let FZN : Finset ℂ := hfinN.toFinset
      have hsum_FZN : ∑ u ∈ FZN, analyticOrderNatAt f u = (contourCount α β N : ℕ) := by
        have hsupp : (BN.indicator (fun w ↦ analyticOrderNatAt f w)).support ⊆ (FZN : Set ℂ) := by
          intro u hu; rw [Function.mem_support] at hu
          by_cases hb : u ∈ BN
          · rw [Set.indicator_of_mem hb] at hu
            exact Finset.mem_coe.mpr (hfinN.mem_toFinset.mpr ⟨hb, (hpos_iff u).mpr (by omega)⟩)
          · rw [Set.indicator_of_notMem hb] at hu; exact (hu rfl).elim
        rw [← hsumN, finsum_eq_sum_of_support_subset _ hsupp]
        exact Finset.sum_congr rfl fun u hu ↦
          (Set.indicator_of_mem (hfinN.mem_toFinset.mp hu).1 _).symm
      let Itail : Finset ℕ+ := ((Finset.range (contourCount α β N : ℕ)).map
        ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun j₁ j₂ h ↦ by injection h; omega⟩).filter
        (fun n ↦ M₀ < n)
      have hItail_card : Itail.card = (contourCount α β N : ℕ) - (M₀ : ℕ) := by
        let IN : Finset ℕ+ := (Finset.range (contourCount α β N : ℕ)).map
          ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun j₁ j₂ h ↦ by injection h; omega⟩
        have hI₀_sub : I₀ ⊆ IN := by
          intro n hn
          have hle : (n : ℕ) ≤ (M₀ : ℕ) := (hI₀_mem n).mp hn
          have hMN : (M₀ : ℕ) ≤ (contourCount α β N : ℕ) := by
            have hle' : (N₀ : ℕ) ≤ (N : ℕ) := hN₀_le
            dsimp [M₀]; rw [contourCount_def, contourCount_def]
            split_ifs <;> [simp [hle']; exact hle']
          simp only [IN, Finset.mem_map, Finset.mem_range]
          exact ⟨(n : ℕ) - 1, by have := n.pos; omega, PNat.eq (Nat.sub_add_cancel n.pos)⟩
        have heq_sd : Itail = IN \ I₀ := by
          ext n; simp only [Itail, IN, Finset.mem_filter, Finset.mem_sdiff, hI₀_mem, not_le]
        rw [heq_sd, Finset.card_sdiff, Finset.inter_eq_left.mpr hI₀_sub, hI₀_card]
        simp [IN]
      let Tset : Finset ℂ := Itail.image (fun n ↦ (ρ n) ^ 2)
      have hT_card : Tset.card = (contourCount α β N : ℕ) - (M₀ : ℕ) := by
        rw [Finset.card_image_of_injOn]
        · exact hItail_card
        · intro n₁ hn₁ n₂ hn₂ hEq
          have hgt₁ : M₀ < n₁ := (Finset.mem_filter.mp hn₁).2
          have hgt₂ : M₀ < n₂ := (Finset.mem_filter.mp hn₂).2
          by_contra hne
          have hm1 : (ρ n₁) ^ 2 ∈ isolBall α β n₁ := (hρ_tail n₁ hgt₁).1 ▸ (hμ_tail_spec n₁ hgt₁).1
          have hm2 : (ρ n₂) ^ 2 ∈ isolBall α β n₂ := (hρ_tail n₂ hgt₂).1 ▸ (hμ_tail_spec n₂ hgt₂).1
          have hEq' : (ρ n₁) ^ 2 = (ρ n₂) ^ 2 := hEq
          rw [hEq'] at hm1
          have hc1 : 3 ≤ (n₁ : ℕ) := by have : (M₀ : ℕ) < (n₁ : ℕ) := hgt₁; omega
          have hc2 : 3 ≤ (n₂ : ℕ) := by have : (M₀ : ℕ) < (n₂ : ℕ) := hgt₂; omega
          exact Set.disjoint_left.mp (hgeom_disj hc1 hc2 hne) hm1 hm2
      have hFZ_sub : FZ ⊆ FZN := fun u hu ↦ by
        obtain ⟨hub, hfu⟩ := hfin0.mem_toFinset.mp hu
        have hRN : contourRadius α β N₀ ≤ contourRadius α β N := by
          rw [contourRadius_def, contourRadius_def]
          have : ((N₀ : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hN₀_le
          split_ifs <;> linarith
        have hRsq : contourRadius α β N₀ ^ 2 ≤ contourRadius α β N ^ 2 :=
          pow_le_pow_left₀ (by linarith [one_le_contourRadius α β N₀]) hRN 2
        exact hfinN.mem_toFinset.mpr ⟨ball_subset_ball hRsq hub, hfu⟩
      have hT_sub : Tset ⊆ FZN := fun u hu ↦ by
        obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hn_map, hgt⟩ := Finset.mem_filter.mp hnI
        have hn_le : n ≤ contourCount α β N := by
          simp only [Finset.mem_map, Finset.mem_range] at hn_map
          obtain ⟨j, hj, rfl⟩ := hn_map
          change j + 1 ≤ (contourCount α β N : ℕ); omega
        have hn_ge3 : 3 ≤ (n : ℕ) := by have : (M₀ : ℕ) < (n : ℕ) := hgt; omega
        have hin : (ρ n) ^ 2 ∈ BN :=
          hgeom_in hn_ge3 hn_le ((hρ_tail n hgt).1 ▸ (hμ_tail_spec n hgt).1)
        exact hfinN.mem_toFinset.mpr ⟨hin, (hρ_tail n hgt).2.2⟩
      have hdisj_FT : Disjoint FZ Tset := Finset.disjoint_left.mpr fun u huFZ huT ↦ by
        obtain ⟨n, hnI, rfl⟩ := Finset.mem_image.mp huT
        have hgt : M₀ < n := (Finset.mem_filter.mp hnI).2
        have hout := hgeom_out hgt _ ((hρ_tail n hgt).1 ▸ (hμ_tail_spec n hgt).1)
        have hin : ‖(ρ n) ^ 2‖ < contourRadius α β N₀ ^ 2 := by
          simpa [B₀, mem_ball, dist_zero_right] using (hfin0.mem_toFinset.mp huFZ).1
        linarith
      have hμ_not_FT : μ ∉ FZ ∪ Tset := by
        intro hm
        rcases Finset.mem_union.mp hm with hmFZ | hmT
        · exact hμB₀ (hfin0.mem_toFinset.mp hmFZ).1
        · obtain ⟨n, hnI, hEq⟩ := Finset.mem_image.mp hmT
          exact hex n (Finset.mem_filter.mp hnI).2 hEq
      have hμ_FZN : μ ∈ FZN := hfinN.mem_toFinset.mpr ⟨hμ_in_BN, hfμ0⟩
      have hins_sub : insert μ (FZ ∪ Tset) ⊆ FZN :=
        Finset.insert_subset_iff.mpr ⟨hμ_FZN, Finset.union_subset hFZ_sub hT_sub⟩
      have hle_sum := Finset.sum_le_sum_of_subset (f := fun u ↦ analyticOrderNatAt f u) hins_sub
      rw [Finset.sum_insert hμ_not_FT, Finset.sum_union hdisj_FT, hsum_FZ, hsum_FZN] at hle_sum
      have hT_sum : Tset.card ≤ ∑ u ∈ Tset, analyticOrderNatAt f u := by
        have hones : ∀ u ∈ Tset, 1 ≤ analyticOrderNatAt f u := fun u hu ↦
          (hpos_iff u).mp (hfinN.mem_toFinset.mp (hT_sub hu)).2
        simpa using Finset.sum_le_sum hones
      have hμ_ge1 : 1 ≤ analyticOrderNatAt f μ := (hpos_iff μ).mp hfμ0
      have hMN : (M₀ : ℕ) ≤ (contourCount α β N : ℕ) := by
        have hle' : (N₀ : ℕ) ≤ (N : ℕ) := hN₀_le
        dsimp [M₀]; rw [contourCount_def, contourCount_def]
        split_ifs <;> [simp [hle']; exact hle']
      rw [hT_card] at hT_sum
      omega

/-! ### 5. Proof of `\eqref{main asymp}` (`exists_isSpectralRootSeq` and `exists_isSpectrumSeq`) -/

private lemma norm_trigMode_mul_sub_le (γ : Fin 2) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) Real.pi)
    {z₀ z₁ : ℂ} (hz₀ : |z₀.im| ≤ 1 / 2) (hz₁ : |z₁.im| ≤ 1 / 2) :
    ‖trigMode γ ((c : ℂ) * z₁) - trigMode γ ((c : ℂ) * z₀)‖ ≤
      (Real.pi * Real.cosh (Real.pi / 2)) * ‖z₁ - z₀‖ := by
  let S : Set ℂ := {z : ℂ | |z.im| ≤ 1 / 2}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy u v hu hv huv
    simp only [S, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    calc |u * x.im + v * y.im|
        ≤ |u * x.im| + |v * y.im| := abs_add_le _ _
      _ = u * |x.im| + v * |y.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * (1 / 2) + v * (1 / 2) := add_le_add
          (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
      _ = 1 / 2 := by linarith
  let g : ℂ → ℂ := fun z ↦ trigMode γ ((c : ℂ) * z)
  have hg_diff : Differentiable ℂ g := (differentiable_trigMode γ).comp (by fun_prop)
  have hderiv_bd : ∀ z ∈ S, ‖deriv g z‖ ≤ Real.pi * Real.cosh (Real.pi / 2) := by
    intro z hz
    have him_cz : |((c : ℂ) * z).im| ≤ Real.pi / 2 := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [abs_mul, abs_of_nonneg hc.1]
      have hz' : |z.im| ≤ 1 / 2 := hz
      calc c * |z.im| ≤ Real.pi * (1 / 2) :=
            mul_le_mul hc.2 hz' (abs_nonneg _) Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    have hcosh_le : Real.cosh ((c : ℂ) * z).im ≤ Real.cosh (Real.pi / 2) :=
      Real.cosh_le_cosh.mpr (him_cz.trans (le_abs_self _))
    have h_in : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (c : ℂ)
    fin_cases γ
    · have hder : deriv g z = Complex.cos ((c : ℂ) * z) * (c : ℂ) := by
        rw [show g = Complex.sin ∘ (fun w : ℂ ↦ (c : ℂ) * w) from
            funext fun w ↦ trigMode_zero _]
        exact ((Complex.hasDerivAt_sin ((c : ℂ) * z)).comp z h_in).deriv
      rw [hder, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1]
      calc ‖Complex.cos ((c : ℂ) * z)‖ * c
          ≤ Real.cosh (Real.pi / 2) * Real.pi :=
            mul_le_mul ((PaperLib.Complex.norm_cos_le_cosh_im _).trans hcosh_le) hc.2 hc.1
              (Real.cosh_pos _).le
        _ = Real.pi * Real.cosh (Real.pi / 2) := mul_comm _ _
    · have hder : deriv g z = -Complex.sin ((c : ℂ) * z) * (c : ℂ) := by
        rw [show g = Complex.cos ∘ (fun w : ℂ ↦ (c : ℂ) * w) from
            funext fun w ↦ trigMode_one _]
        exact ((Complex.hasDerivAt_cos ((c : ℂ) * z)).comp z h_in).deriv
      rw [hder, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.1]
      calc ‖Complex.sin ((c : ℂ) * z)‖ * c
          ≤ Real.cosh (Real.pi / 2) * Real.pi :=
            mul_le_mul ((PaperLib.Complex.norm_sin_le_cosh_im _).trans hcosh_le) hc.2 hc.1
              (Real.cosh_pos _).le
        _ = Real.pi * Real.cosh (Real.pi / 2) := mul_comm _ _
  exact hS_conv.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hg_diff.differentiableAt)
    hderiv_bd hz₀ hz₁

private lemma memℓp_subinterval_potentialCoeff (q : PotentialL2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) (hv : v ∈ Icc (0 : ℝ) Real.pi) (huv : u ≤ v) (α β : Fin 2) :
    Memℓp (fun n : ℕ+ ↦ ∫ t in u..v,
      (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)) 2 := by
  let f : ℝ → ℂ := (Ioc u v).indicator (q : ℝ → ℂ)
  have hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
    MemLp.indicator measurableSet_Ioc.nullMeasurableSet (memLp_potentialL2 q)
  let q_sub : PotentialL2 := potentialL2OfMemLp f hf
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have heq : (fun n : ℕ+ ↦ ∫ t in u..v,
      (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)) =
      potentialCoeff q_sub α β := by
    ext n
    let gn : ℝ → ℂ := fun t ↦ trigMode α ((asympNode α β n * t : ℝ) : ℂ)
    have hgn : ContinuousOn gn (Icc (0 : ℝ) Real.pi) := (by fun_prop : Continuous gn).continuousOn
    rw [potentialCoeff_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2_mul_continuousOn q_sub h0 hv hgn)
      (intervalIntegrable_potentialL2_mul_continuousOn q_sub hv hpi hgn),
      ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2_mul_continuousOn q_sub h0 hu hgn)
      (intervalIntegrable_potentialL2_mul_continuousOn q_sub hu hv hgn)]
    have hi1 : (∫ t in (0 : ℝ)..u, (q_sub : ℝ → ℂ) t * gn t) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_potentialL2OfMemLp_ae f hf) h0 hu] with t ht hm
      rw [uIoc_of_le hu.1] at hm
      have hnot : t ∉ Ioc u v := fun h ↦ not_lt.mpr hm.2 h.1
      rw [ht (uIoc_of_le hu.1 ▸ hm)]
      dsimp only [f]
      rw [Set.indicator_of_notMem hnot, zero_mul]
    have hi2 : (∫ t in u..v, (q_sub : ℝ → ℂ) t * gn t) =
        ∫ t in u..v, (q : ℝ → ℂ) t * gn t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_potentialL2OfMemLp_ae f hf) hu hv] with t ht hm
      have hin : t ∈ Ioc u v := by rwa [uIoc_of_le huv] at hm
      rw [ht hm]
      dsimp only [f]
      rw [Set.indicator_of_mem hin]
    have hi3 : (∫ t in v..Real.pi, (q_sub : ℝ → ℂ) t * gn t) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [ae_uIoc_of_ae_Ioo (coeFn_potentialL2OfMemLp_ae f hf) hv hpi] with t ht hm
      rw [uIoc_of_le hv.2] at hm
      have hnot : t ∉ Ioc u v := fun h ↦ not_lt.mpr h.2 hm.1
      rw [ht (uIoc_of_le hv.2 ▸ hm)]
      dsimp only [f]
      rw [Set.indicator_of_notMem hnot, zero_mul]
    rw [hi1, hi2, hi3, zero_add, add_zero]
  rw [heq]; exact memℓp_potentialCoeff q_sub α β

private lemma norm_subinterval_potential_mul_le (q : PotentialL2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) Real.pi) (hv : v ∈ Icc (0 : ℝ) Real.pi) (huv : u ≤ v)
    {g : ℝ → ℂ} (hg : Continuous g) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc (0 : ℝ) Real.pi, ‖g t‖ ≤ B) :
    ‖∫ t in u..v, (q : ℝ → ℂ) t * g t‖ ≤ B * Real.sqrt Real.pi * ‖q‖ := by
  have hqg := (intervalIntegrable_potentialL2_mul_continuousOn q hu hv hg.continuousOn).norm
  have hqn := (intervalIntegrable_potentialL2 q hu hv).norm
  have hqn_pi := (intervalIntegrable_potentialL2_pi q).norm
  have h0 := left_mem_Icc.mpr Real.pi_pos.le
  have hpi := right_mem_Icc.mpr Real.pi_pos.le
  have hle_pi : (∫ t in u..v, ‖(q : ℝ → ℂ) t‖) ≤ ∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2 q h0 hv).norm
      (intervalIntegrable_potentialL2 q hv hpi).norm,
      ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_potentialL2 q h0 hu).norm hqn]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..u, ‖(q : ℝ → ℂ) t‖ :=
      intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ t in v..Real.pi, ‖(q : ℝ → ℂ) t‖ :=
      intervalIntegral.integral_nonneg hv.2 fun _ _ ↦ norm_nonneg _
    linarith
  have hpi_bd : (∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖) ≤ Real.sqrt Real.pi * ‖q‖ := by
    by_cases hq0 : ‖q‖ = 0
    · rw [norm_eq_zero.mp hq0]
      have hc : (∫ t in (0 : ℝ)..Real.pi, ‖((0 : PotentialL2) : ℝ → ℂ) t‖) =
          ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_zero ℂ 2 _) h0 hpi] with t ht hm
        rw [ht hm, Pi.zero_apply, norm_zero]
      rw [hc, intervalIntegral.integral_zero, norm_zero, mul_zero]
    · have hq_pos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
      have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      let s : ℝ := ‖q‖ / Real.sqrt Real.pi
      have hs_pos : 0 < s := div_pos hq_pos hsq_pos
      have h2 : IntervalIntegrable (fun t : ℝ ↦ ‖(q : ℝ → ℂ) t‖ ^ 2) volume 0 Real.pi :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
          ((memLp_Ioc_potentialL2 q).integrable_norm_pow' (p := 2))
      have hmono : (∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖) ≤
          ∫ t in (0 : ℝ)..Real.pi, (‖(q : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2) := by
        refine intervalIntegral.integral_mono_on Real.pi_pos.le hqn_pi
          ((h2.div_const (2 * s)).add intervalIntegrable_const) fun t _ ↦ ?_
        have hmul : 2 * s * ‖(q : ℝ → ℂ) t‖ ≤ ‖(q : ℝ → ℂ) t‖ ^ 2 + s ^ 2 := by
          nlinarith [sq_nonneg (‖(q : ℝ → ℂ) t‖ - s)]
        calc ‖(q : ℝ → ℂ) t‖ ≤ (‖(q : ℝ → ℂ) t‖ ^ 2 + s ^ 2) / (2 * s) :=
              (le_div_iff₀' (by positivity)).mpr hmul
          _ = ‖(q : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2 := by field_simp [hs_pos.ne']
      rw [intervalIntegral.integral_add (h2.div_const (2 * s)) intervalIntegrable_const,
        intervalIntegral.integral_div, ← norm_sq_potentialL2_eq_intervalIntegral q,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      refine hmono.trans_eq ?_
      have hr2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      dsimp [s]
      calc ‖q‖ ^ 2 / (2 * (‖q‖ / Real.sqrt Real.pi)) +
              Real.pi * (‖q‖ / Real.sqrt Real.pi / 2)
          = ‖q‖ ^ 2 / (2 * (‖q‖ / Real.sqrt Real.pi)) +
              Real.sqrt Real.pi ^ 2 * (‖q‖ / Real.sqrt Real.pi / 2) := by rw [hr2]
        _ = Real.sqrt Real.pi * ‖q‖ := by field_simp [hq_pos.ne', hsq_pos.ne']; ring
  calc ‖∫ t in u..v, (q : ℝ → ℂ) t * g t‖
      ≤ ∫ t in u..v, ‖(q : ℝ → ℂ) t * g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ t in u..v, ‖(q : ℝ → ℂ) t‖ * B := by
        refine intervalIntegral.integral_mono_on huv hqg (hqn.mul_const B) fun t ht ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB t ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩) (norm_nonneg _)
    _ = B * ∫ t in u..v, ‖(q : ℝ → ℂ) t‖ := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ B * (Real.sqrt Real.pi * ‖q‖) := mul_le_mul_of_nonneg_left (hle_pi.trans hpi_bd) hB0
    _ = B * Real.sqrt Real.pi * ‖q‖ := by ring

/-- Unconditional existence of a spectral root sequence $\{\rho_n\}_{n \in \mathbb{N}_+}$ satisfying
`\eqref{main asymp}` (`main.tex:79–86`) for every potential $q \in L_2(0, \pi; \mathbb{C})$, frozen
point $a \in [0, \pi]$, and boundary orders $\alpha, \beta \in \{0, 1\}$. -/
theorem exists_isSpectralRootSeq (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    ∃ ρ : ℕ+ → ℂ, IsSpectralRootSeq q a α β ρ := by
  classical
  obtain ⟨M₀, ρ, hM₀_ge4, hmult, hρ_zt, hρ_tail⟩ := exists_root_enumeration q ha α β
  let ν : ℕ+ → ℂ := fun n ↦
    if n ∈ zeroTriggerSet a α β then 0
    else ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ)) /
      trigMode α ((a * asympNode α β n : ℝ) : ℂ)
  refine ⟨ρ, isSpectralRootSeq_iff.mpr ⟨hmult, ν, ?_, fun n ↦ ?_⟩⟩
  · have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hpi := right_mem_Icc.mpr Real.pi_pos.le
    have h_pi_a : Real.pi - a ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    let L₀ : ℝ := Real.pi * Real.cosh (Real.pi / 2)
    have hL₀_pos : 0 < L₀ := by dsimp [L₀]; positivity
    let Bq : ℝ := 2 * Real.cosh (Real.pi / 2) * Real.sqrt Real.pi * ‖q‖
    have hBq_nn : 0 ≤ Bq := by dsimp [Bq]; positivity
    let M₁ : ℕ := max (M₀ : ℕ) (Nat.ceil (L₀ * Bq + 4))
    let I₁ : ℕ+ → ℝ := fun n ↦
      ‖∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ n)‖
    let I₂ : ℕ+ → ℝ := fun n ↦
      ‖∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n)‖
    have hI_sum_le : ∀ n : ℕ+, M₀ < n → I₁ n + I₂ n ≤ Bq := by
      intro n hgt
      have hw : ‖ρ n - (asympNode α β n : ℂ)‖ ≤ 1 / 2 := (hρ_tail n hgt).1
      have him_ρ : |(ρ n).im| ≤ 1 / 2 := by
        have him_sub : (ρ n - (asympNode α β n : ℂ)).im = (ρ n).im := by simp
        rw [← him_sub]; exact (Complex.abs_im_le_norm _).trans hw
      have hb1 : I₁ n ≤ Real.cosh (Real.pi / 2) * Real.sqrt Real.pi * ‖q‖ :=
        norm_subinterval_potential_mul_le q h0 ha ha.1 (by fun_prop) (Real.cosh_pos _).le
          fun t ht ↦ (norm_trigMode_le_cosh_im _ _).trans <| Real.cosh_le_cosh.mpr <|
            (le_abs_self (Real.pi / 2)).trans' <| by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              rw [abs_mul, abs_of_nonneg ht.1]
              calc t * |(ρ n).im| ≤ Real.pi * (1 / 2) :=
                    mul_le_mul ht.2 him_ρ (abs_nonneg _) Real.pi_pos.le
                _ = Real.pi / 2 := by ring
      have hb2 : I₂ n ≤ Real.cosh (Real.pi / 2) * Real.sqrt Real.pi * ‖q‖ :=
        norm_subinterval_potential_mul_le q ha hpi ha.2 (by fun_prop) (Real.cosh_pos _).le
          fun t ht ↦ (norm_trigMode_le_cosh_im _ _).trans <| Real.cosh_le_cosh.mpr <|
            (le_abs_self (Real.pi / 2)).trans' <| by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
              calc (Real.pi - t) * |(ρ n).im| ≤ Real.pi * (1 / 2) :=
                    mul_le_mul (by linarith [ht.1]) him_ρ (abs_nonneg _) Real.pi_pos.le
                _ = Real.pi / 2 := by ring
      dsimp [Bq]; linarith
    have hkey_tail : ∀ n : ℕ+, M₁ < (n : ℕ) →
        ((n : ℕ) : ℝ) * ‖ρ n - (asympNode α β n : ℂ)‖ ≤
          ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ * (I₁ n + I₂ n) := by
      intro n hnM₁
      have hgt : M₀ < n :=
        show (M₀ : ℕ) < (n : ℕ) from lt_of_le_of_lt (le_max_left (M₀ : ℕ) _) hnM₁
      obtain ⟨hw_ub, hf0⟩ := hρ_tail n hgt
      have hzn_lb : ((n : ℕ) : ℝ) - 1 ≤ asympNode α β n := by
        rw [asympNode_def]
        have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
        have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
        linarith
      have hn_gt4 : (4 : ℝ) < ((n : ℕ) : ℝ) := by
        have : 4 ≤ (M₀ : ℕ) := hM₀_ge4
        have : (M₀ : ℕ) < (n : ℕ) := hgt
        exact_mod_cast (by omega : 4 < (n : ℕ))
      have hρ_lb : ((n : ℕ) : ℝ) - 3 / 2 ≤ ‖ρ n‖ := by
        have hz_norm : ‖(asympNode α β n : ℂ)‖ = asympNode α β n := by
          rw [Complex.norm_real, Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have htri := norm_le_norm_sub_add (asympNode α β n : ℂ) (ρ n)
        rw [norm_sub_rev, hz_norm] at htri
        linarith
      have hρ_ne : ρ n ≠ 0 := norm_ne_zero_iff.mp (by linarith : (0 : ℝ) < ‖ρ n‖).ne'
      have hcf := charFun_sq_of_ne_zero q a α β hρ_ne
      rw [hf0] at hcf
      have hmul_pow : (-1 : ℂ) ^ ((α : ℕ) * (1 - (β : ℕ))) * ρ n *
            trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ n) =
          -((-1 : ℂ) ^ (α : ℕ) *
            (trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ n) *
                (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ n)) +
              trigMode α ((a : ℂ) * ρ n) *
                (∫ t in a..Real.pi,
                  (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n)))) := by
        have hpow_ne : ρ n ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hρ_ne
        have h2 := congrArg (· * ρ n ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))) hcf
        simp only [zero_mul, add_mul, mul_assoc, div_eq_mul_inv] at h2
        have hc1 : (ρ n ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)))⁻¹ *
            ρ n ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) = ρ n := by
          rw [← zpow_neg, ← zpow_add₀ hρ_ne,
            show -((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) +
              ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) = 1 by ring, zpow_one]
        have hc2 : ∀ X : ℂ, (ρ n ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)))⁻¹ *
            (X * ρ n ^ ((2 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))) = X := fun X ↦ by
          rw [mul_comm X, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
        rw [hc1, hc2, hc2] at h2
        linear_combination -h2
      set w : ℂ := ρ n - (asympNode α β n : ℂ)
      have him_ρ : |(ρ n).im| ≤ 1 / 2 := by
        have him_sub : w.im = (ρ n).im := by simp [w]
        rw [← him_sub]; exact (Complex.abs_im_le_norm _).trans hw_ub
      have him_z : |(asympNode α β n : ℂ).im| ≤ 1 / 2 := by simp
      have hlhs : 2 * ‖ρ n‖ * ‖w‖ ≤
          ‖(-1 : ℂ) ^ ((α : ℕ) * (1 - (β : ℕ))) * ρ n *
            trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ n)‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          show ρ n = (asympNode α β n : ℂ) + w by simp [w], norm_trigMode_modeDiff_pi_add,
          ← show ρ n = (asympNode α β n : ℂ) + w by simp [w] ]
        have hπw : ‖(Real.pi : ℂ) * w‖ ≤ Real.pi / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          nlinarith [Real.pi_pos]
        have hsin := norm_sin_ge_two_div_pi_mul_norm hπw
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hsin
        have h2w : 2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
          calc 2 * ‖w‖ = (2 / Real.pi) * (Real.pi * ‖w‖) := by field_simp [Real.pi_pos.ne']
            _ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := hsin
        nlinarith [norm_nonneg (ρ n)]
      obtain ⟨s_sgn, hs_norm, hs_eq⟩ := trigMode_pi_sub_mul_asympNode α β n
      have hφ_eq : ‖trigMode β (((Real.pi - a : ℝ) : ℂ) * (asympNode α β n : ℂ))‖ =
          ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ := by
        rw [show ((Real.pi - a : ℝ) : ℂ) * (asympNode α β n : ℂ) =
          (((Real.pi - a) * asympNode α β n : ℝ) : ℂ) by push_cast; rfl,
          hs_eq a, norm_mul, hs_norm, one_mul]
      have hlip1 : ‖trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ n)‖ ≤
          ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ + L₀ * ‖w‖ := by
        have h := norm_trigMode_mul_sub_le β h_pi_a him_z him_ρ
        have htri := norm_le_norm_sub_add
          (trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ n))
          (trigMode β (((Real.pi - a : ℝ) : ℂ) * (asympNode α β n : ℂ)))
        rw [hφ_eq] at htri
        linarith
      have hlip2 : ‖trigMode α ((a : ℂ) * ρ n)‖ ≤
          ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ + L₀ * ‖w‖ := by
        have h := norm_trigMode_mul_sub_le α ha him_z him_ρ
        have htri := norm_le_norm_sub_add
          (trigMode α ((a : ℂ) * ρ n)) (trigMode α ((a : ℂ) * (asympNode α β n : ℂ)))
        rw [show (a : ℂ) * (asympNode α β n : ℂ) = ((a * asympNode α β n : ℝ) : ℂ) by
          push_cast; rfl] at h htri
        linarith
      have hrhs : ‖-((-1 : ℂ) ^ (α : ℕ) *
          (trigMode β (((Real.pi - a : ℝ) : ℂ) * ρ n) *
              (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ n)) +
            trigMode α ((a : ℂ) * ρ n) *
              (∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n))))‖ ≤
          (‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ + L₀ * ‖w‖) * (I₁ n + I₂ n) := by
        rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hlip1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hlip2 (norm_nonneg _))
      have hcomb : 2 * ‖ρ n‖ * ‖w‖ ≤
          ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ * (I₁ n + I₂ n) +
            L₀ * Bq * ‖w‖ := by
        have h1 : 2 * ‖ρ n‖ * ‖w‖ ≤
            (‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ + L₀ * ‖w‖) * (I₁ n + I₂ n) :=
          hlhs.trans (hmul_pow ▸ hrhs)
        have h2 : L₀ * ‖w‖ * (I₁ n + I₂ n) ≤ L₀ * Bq * ‖w‖ := by
          calc L₀ * ‖w‖ * (I₁ n + I₂ n)
              ≤ L₀ * ‖w‖ * Bq :=
                mul_le_mul_of_nonneg_left (hI_sum_le n hgt) (mul_nonneg hL₀_pos.le (norm_nonneg w))
            _ = L₀ * Bq * ‖w‖ := by ring
        linarith
      have hn_gap : L₀ * Bq + 4 < ((n : ℕ) : ℝ) := by
        have h1 : Nat.ceil (L₀ * Bq + 4) < (n : ℕ) :=
          lt_of_le_of_lt (le_max_right _ _) hnM₁
        have h2 : (Nat.ceil (L₀ * Bq + 4) : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (L₀ * Bq + 4)]
      have h2ρ : ((n : ℕ) : ℝ) + L₀ * Bq ≤ 2 * ‖ρ n‖ := by linarith
      nlinarith [norm_nonneg w]
    have hinv_mem : Memℓp (fun n : ℕ+ ↦ (((n : ℕ) : ℂ))⁻¹) 2 := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp]
      refine ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        PNat.coe_injective).congr fun n ↦ ?_
      simp [one_div]
    let w_tail : ℕ+ → ℂ := fun n ↦
      if M₁ < (n : ℕ) then ρ n - (asympNode α β n : ℂ) else 0
    have hw_tail_mem : Memℓp w_tail 2 := by
      refine memℓp_of_forall_norm_le (hinv_mem.const_mul (Bq : ℂ)) fun n ↦ ?_
      dsimp [w_tail]
      split_ifs with hnM₁
      · have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
        have hk := hkey_tail n hnM₁
        have hle1 := norm_trigMode_ofReal_le_one α (a * asympNode α β n)
        have hIsum :=
          hI_sum_le n (show (M₀ : ℕ) < (n : ℕ) from lt_of_le_of_lt (le_max_left _ _) hnM₁)
        have hprod : ((n : ℕ) : ℝ) * ‖ρ n - (asympNode α β n : ℂ)‖ ≤ Bq := by
          have : 0 ≤ I₁ n + I₂ n := add_nonneg (norm_nonneg _) (norm_nonneg _)
          nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hBq_nn, norm_inv,
          Complex.norm_natCast, ← div_eq_mul_inv, le_div_iff₀ hn_pos]
        linarith
      · rw [norm_zero]; positivity
    let f₁ : ℕ+ → ℂ := fun n ↦
      ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)
    let f₂ : ℕ+ → ℂ := fun n ↦
      ∫ t in a..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)
    have hf₁_mem : Memℓp f₁ 2 := memℓp_subinterval_potentialCoeff q h0 ha ha.1 α β
    have hf₂_mem : Memℓp f₂ 2 := memℓp_subinterval_potentialCoeff q ha hpi ha.2 α β
    let Kq : ℝ := L₀ * Real.sqrt Real.pi * ‖q‖
    have hKq_nn : 0 ≤ Kq := by dsimp [Kq]; positivity
    let ν_tail : ℕ+ → ℂ := fun n ↦ if M₁ < (n : ℕ) then ν n else 0
    have hν_tail_mem : Memℓp ν_tail 2 := by
      let maj_ν : ℕ+ → ℂ := fun n ↦
        ((‖f₁ n‖ : ℝ) : ℂ) + ((‖f₂ n‖ : ℝ) : ℂ) + ((2 * Kq : ℝ) : ℂ) * ((‖w_tail n‖ : ℝ) : ℂ)
      have hmaj_ν : Memℓp maj_ν 2 :=
        ((memℓp_of_forall_norm_le hf₁_mem fun _ ↦ by simp).add
          (memℓp_of_forall_norm_le hf₂_mem fun _ ↦ by simp)).add
          ((memℓp_of_forall_norm_le hw_tail_mem fun _ ↦ by simp).const_mul _)
      refine memℓp_of_forall_norm_le hmaj_ν fun n ↦ ?_
      have hmaj_norm : ‖maj_ν n‖ = ‖f₁ n‖ + ‖f₂ n‖ + 2 * Kq * ‖w_tail n‖ := by
        have hc : maj_ν n = ((‖f₁ n‖ + ‖f₂ n‖ + 2 * Kq * ‖w_tail n‖ : ℝ) : ℂ) := by
          dsimp [maj_ν]; push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hmaj_norm]
      dsimp [ν_tail]
      split_ifs with hnM₁
      · by_cases hzt : n ∈ zeroTriggerSet a α β
        · simp only [ν, hzt, ↓reduceIte, norm_zero]; positivity
        · have hφ_pos : 0 < ‖trigMode α ((a * asympNode α β n : ℝ) : ℂ)‖ :=
            norm_pos_iff.mpr (mem_zeroTriggerSet_iff.not.mp hzt)
          have hν_le : ‖ν n‖ ≤ I₁ n + I₂ n := by
            simp only [ν, hzt, ↓reduceIte, norm_div, norm_mul, Complex.norm_natCast]
            rw [div_le_iff₀ hφ_pos, mul_comm (I₁ n + I₂ n)]
            exact hkey_tail n hnM₁
          have hgt : M₀ < n :=
            show (M₀ : ℕ) < (n : ℕ) from lt_of_le_of_lt (le_max_left _ _) hnM₁
          have him_ρ : |(ρ n).im| ≤ 1 / 2 := by
            have him_sub : (ρ n - (asympNode α β n : ℂ)).im = (ρ n).im := by simp
            rw [← him_sub]; exact (Complex.abs_im_le_norm _).trans (hρ_tail n hgt).1
          have him_z : |(asympNode α β n : ℂ).im| ≤ 1 / 2 := by simp
          have hwt : ‖w_tail n‖ = ‖ρ n - (asympNode α β n : ℂ)‖ := by simp [w_tail, hnM₁]
          have hI₁_le : I₁ n ≤ ‖f₁ n‖ + Kq * ‖w_tail n‖ := by
            have hsub_int : (∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * ρ n)) =
                f₁ n + ∫ t in (0 : ℝ)..a, (q : ℝ → ℂ) t *
                  (trigMode α ((t : ℂ) * ρ n) -
                    trigMode α ((t : ℂ) * (asympNode α β n : ℂ))) := by
              have hc1 : f₁ n = ∫ t in (0 : ℝ)..a,
                  (q : ℝ → ℂ) t * trigMode α ((t : ℂ) * (asympNode α β n : ℂ)) :=
                intervalIntegral.integral_congr fun t _ ↦ by
                  rw [Complex.ofReal_mul, mul_comm (asympNode α β n : ℂ)]
              rw [hc1, ← intervalIntegral.integral_add
                (intervalIntegrable_potentialL2_mul_continuousOn q h0 ha (by fun_prop))
                (intervalIntegrable_potentialL2_mul_continuousOn q h0 ha (by fun_prop))]
              exact intervalIntegral.integral_congr fun t _ ↦ by ring
            have hrem := norm_subinterval_potential_mul_le q h0 ha ha.1 (by fun_prop)
              (mul_nonneg hL₀_pos.le (norm_nonneg _)) fun t ht ↦
                norm_trigMode_mul_sub_le α ht him_z him_ρ
            dsimp [I₁]
            rw [hsub_int, hwt]
            calc ‖f₁ n + _‖ ≤ ‖f₁ n‖ + ‖_‖ := norm_add_le _ _
              _ ≤ ‖f₁ n‖ + (L₀ * ‖ρ n - (asympNode α β n : ℂ)‖) * Real.sqrt Real.pi * ‖q‖ := by
                  gcongr
              _ = ‖f₁ n‖ + Kq * ‖ρ n - (asympNode α β n : ℂ)‖ := by dsimp [Kq]; ring
          obtain ⟨s_sgn, hs_norm, hs_eq⟩ := trigMode_pi_sub_mul_asympNode α β n
          have hI₂_le : I₂ n ≤ ‖f₂ n‖ + Kq * ‖w_tail n‖ := by
            have hf₂_alt : ‖f₂ n‖ =
                ‖∫ t in a..Real.pi, (q : ℝ → ℂ) t *
                  trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ))‖ := by
              have hcongr : (∫ t in a..Real.pi, (q : ℝ → ℂ) t *
                  trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ))) =
                  s_sgn * f₂ n := by
                dsimp [f₂]
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun t _ ↦ ?_
                rw [show ((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ) =
                    (((Real.pi - t) * asympNode α β n : ℝ) : ℂ) by push_cast; rfl,
                  hs_eq t, show ((asympNode α β n * t : ℝ) : ℂ) =
                    ((t * asympNode α β n : ℝ) : ℂ) by congr 1; ring]
                ring
              rw [hcongr, norm_mul, hs_norm, one_mul]
            have hsub_int : (∫ t in a..Real.pi,
                (q : ℝ → ℂ) t * trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n)) =
                (∫ t in a..Real.pi, (q : ℝ → ℂ) t *
                  trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ))) +
                ∫ t in a..Real.pi, (q : ℝ → ℂ) t *
                  (trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n) -
                    trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ))) := by
              rw [← intervalIntegral.integral_add
                (intervalIntegrable_potentialL2_mul_continuousOn q ha hpi (by fun_prop))
                (intervalIntegrable_potentialL2_mul_continuousOn q ha hpi (by fun_prop))]
              exact intervalIntegral.integral_congr fun t _ ↦ by ring
            have hrem := norm_subinterval_potential_mul_le q ha hpi ha.2
              (g := fun t : ℝ ↦ trigMode β (((Real.pi - t : ℝ) : ℂ) * ρ n) -
                trigMode β (((Real.pi - t : ℝ) : ℂ) * (asympNode α β n : ℂ)))
              (by fun_prop) (mul_nonneg hL₀_pos.le (norm_nonneg _)) fun t ht ↦
                norm_trigMode_mul_sub_le β (c := Real.pi - t)
                  ⟨by linarith [ht.2], by linarith [ht.1]⟩ him_z him_ρ
            dsimp [I₂]
            rw [hsub_int, hwt, hf₂_alt]
            calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
              _ ≤ ‖_‖ + (L₀ * ‖ρ n - (asympNode α β n : ℂ)‖) * Real.sqrt Real.pi * ‖q‖ := by
                  gcongr
              _ = ‖_‖ + Kq * ‖ρ n - (asympNode α β n : ℂ)‖ := by dsimp [Kq]; ring
          linarith
      · rw [norm_zero]; positivity
    let ν_head : ℕ+ → ℂ := fun n ↦ if M₁ < (n : ℕ) then 0 else ν n
    have hν_head_mem : Memℓp ν_head 2 := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff hp]
      let S_head : Finset ℕ+ := (Finset.range M₁).map
        ⟨fun j ↦ ⟨j + 1, Nat.succ_pos j⟩, fun j₁ j₂ h ↦ by injection h; omega⟩
      refine summable_of_ne_finset_zero (s := S_head) fun n hn ↦ ?_
      have hgt : M₁ < (n : ℕ) := by
        by_contra hle
        apply hn
        simp only [S_head, Finset.mem_map, Finset.mem_range]
        exact ⟨(n : ℕ) - 1, by have := n.pos; omega, PNat.eq (Nat.sub_add_cancel n.pos)⟩
      simp [ν_head, hgt]
    have hν_split : ν = ν_head + ν_tail := by
      ext n; dsimp [ν_head, ν_tail]; split_ifs <;> simp
    rw [hν_split]
    exact hν_head_mem.add hν_tail_mem
  · by_cases hzt : n ∈ zeroTriggerSet a α β
    · simp [ν, hρ_zt n hzt]
    · have hφ_ne : trigMode α ((a * asympNode α β n : ℝ) : ℂ) ≠ 0 :=
        mem_zeroTriggerSet_iff.not.mp hzt
      have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
      simp only [ν, hzt, ↓reduceIte]
      field_simp [hφ_ne, hn_ne]
      ring

/-- Unconditional existence of a spectrum sequence $\{\Lambda_n\}_{n \in \mathbb{N}_+}$ satisfying
`\eqref{main asymp}` (`main.tex:79–86`) for every potential $q \in L_2(0, \pi; \mathbb{C})$, frozen
point $a \in [0, \pi]$, and boundary orders $\alpha, \beta \in \{0, 1\}$. -/
theorem exists_isSpectrumSeq (q : PotentialL2) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    ∃ Λ : ℕ+ → ℂ, IsSpectrumSeq q a α β Λ := by
  obtain ⟨ρ, hρ⟩ := exists_isSpectralRootSeq q ha α β
  exact ⟨fun n ↦ (ρ n) ^ 2, isSpectrumSeq_iff.mpr ⟨ρ, hρ, fun _ ↦ rfl⟩⟩

end Papers.arxiv_2304_02090
end
