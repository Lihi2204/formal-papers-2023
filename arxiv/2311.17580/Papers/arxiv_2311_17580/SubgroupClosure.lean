module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Ergodic.AmenableDecomposition
public import Papers.arxiv_2311_17580.ScalingEntropy
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Subgroup Inheritance, Direct Product Closure, and Finite-Group Non-Gap Benchmarks

This module proves that the scaling entropy growth gap property is inherited from subgroups (and
injective group homomorphisms) to countable amenable ambient groups, that the absence of a scaling
entropy growth gap is preserved under direct products of countable amenable groups, and that finite
groups (and their direct products) have no scaling entropy growth gap.

## Main declarations

- `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_of_injective`,
  `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_of_subgroup`: inheritance of the scaling
  entropy growth gap along injective group homomorphisms and from subgroups to countable amenable
  ambient groups.
- `Papers.arxiv_2311_17580.not_hasScalingEntropyGapGroup_prod`: closure of the non-gap class
  under direct products of countable amenable groups via product Bernoulli-like actions and
  subadditivity of product $\varepsilon$-entropy.
- `Papers.arxiv_2311_17580.not_hasScalingEntropyGapGroup_of_finite`,
  `Papers.arxiv_2311_17580.not_hasScalingEntropyGapGroup_prod_zmod`: non-gap benchmark for
  finite groups via the Bernoulli shift action and concrete instantiation on
  $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
  \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1 & Section 3 (lines 192–194, 364–388):
  - Proposition 2: `hasScalingEntropyGapGroup_of_injective`,
    `hasScalingEntropyGapGroup_of_subgroup`.
- Section 3 (`lines 437–452`):
  - Proposition 13: `not_hasScalingEntropyGapGroup_prod`.
- Section 1 & Section 1.2 (`lines 179, 266`):
  - Finite/compact-action non-gap benchmark and concrete product non-vacuity:
    `not_hasScalingEntropyGapGroup_of_finite`,
    `not_hasScalingEntropyGapGroup_prod_zmod`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

/-! ### Subgroup and injective-homomorphism inheritance of the scaling entropy growth gap -/

section SubgroupInheritance

/-- Given a homomorphism `φ : H →* G`, a sequence of finite sets `F : ℕ → Finset H`, and a left
Følner sequence `W : ℕ → Finset G`, extracts a strictly increasing threshold sequence `k : ℕ → ℕ`
and the maximal index selector `n_of r = max {n ≤ r | k n < r}` such that `|(φ h • W r) ∆ W r| /
|W r| < (1 / 2) ^ (n_of r + 1)` for all `r > k 0` and all `h ∈ F (n_of r)`. -/
private lemma exists_strictMono_foelner_threshold {H G : Type*} [Group H] [Group G]
    (φ : H →* G) (F : ℕ → Finset H) {W : ℕ → Finset G} (hW : Group.IsFoelnerSeq W) :
    ∃ (k n_of : ℕ → ℕ), StrictMono k ∧ Monotone n_of ∧ Tendsto n_of atTop atTop ∧
      ∀ r : ℕ, k 0 < r → ∀ h ∈ F (n_of r),
        (((φ h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card <
          (1 / 2 : ℝ) ^ (n_of r + 1) := by
  classical
  have hex_k : ∀ n : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ h ∈ F n,
      (((φ h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card <
        (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hev : ∀ᶠ r in atTop, ∀ h ∈ F n,
        (((φ h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card <
          (1 / 2 : ℝ) ^ (n + 1) :=
      (eventually_all_finset (F n)).mpr fun h _ ↦
        (hW.2 (φ h)).eventually (gt_mem_nhds (by positivity))
    exact eventually_atTop.mp hev
  choose k₀ hk₀ using hex_k
  let k : ℕ → ℕ := Nat.rec (k₀ 0) (fun n prev ↦ max (prev + 1) (k₀ (n + 1)))
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n ↦ by
    change k n < max (k n + 1) (k₀ (n + 1))
    exact lt_max_of_lt_left (Nat.lt_succ_self _)
  have hk_ge : ∀ n : ℕ, k₀ n ≤ k n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hk_ge_id : ∀ n : ℕ, n ≤ k n := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have : k n < k (n + 1) := hk_mono (Nat.lt_succ_self n)
      omega
  let cand : ℕ → Finset ℕ := fun r ↦
    (Finset.range (r + 1)).filter (fun n ↦ @decide (k n < r) (Nat.decLt (k n) r))
  let n_of : ℕ → ℕ := fun r ↦ Finset.sup (cand r) id
  have hn_mono : Monotone n_of := by
    intro a b hab
    refine Finset.sup_mono fun n hn ↦ ?_
    simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hn ⊢
    exact ⟨lt_of_lt_of_le hn.1 (Nat.add_le_add_right hab 1), lt_of_lt_of_le hn.2 hab⟩
  have hn_tendsto : Tendsto n_of atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨k N + 1, fun r hr ↦ ?_⟩
    have hNk : N ≤ k N := hk_ge_id N
    have hmem : N ∈ cand r := by
      simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    exact Finset.le_sup (f := id) hmem
  have hn_lt_k : ∀ r : ℕ, k 0 < r → k (n_of r) < r := fun r hr ↦ by
    have h0 : 0 ∈ cand r := by
      simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨Nat.succ_pos r, hr⟩
    obtain ⟨n₀, hn₀, hsup⟩ := Finset.exists_mem_eq_sup (cand r) ⟨0, h0⟩ id
    dsimp only [n_of]
    rw [hsup]
    simp only [cand, Finset.mem_filter, decide_eq_true_eq] at hn₀
    exact hn₀.2
  refine ⟨k, n_of, hk_mono, hn_mono, hn_tendsto, fun r hr h hh ↦ ?_⟩
  have hkr : k₀ (n_of r) ≤ r := (hk_ge (n_of r)).trans (hn_lt_k r hr).le
  exact hk₀ (n_of r) r hkr h hh

/-- Single-step `ε`-entropy comparison between restricted `F n`-averages and ambient `W r`-averages
when `F n` translates `W r` within symmetric-difference error `δ / 2`. -/
private lemma scalingEntropyFun_compHom_le_of_foelner_bound {H G X : Type*}
    [Group H] [Group G] (φ : H →* G) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (F : ℕ → Finset H) (hF : ∀ n, (F n).Nonempty)
    (W : ℕ → Finset G) (hW : ∀ r, (W r).Nonempty) (n r : ℕ) {δ δ' : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h2sqrt : 2 * Real.sqrt δ ≤ δ')
    (hfol : ∀ h ∈ F n,
      (((φ h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card < δ / 2) :
    let _instMulH : MulAction H X := MulAction.compHom X φ
    scalingEntropyFun μ F (stdBorelMetric X) n δ' ≤
      scalingEntropyFun μ W (stdBorelMetric X) r (δ / 4) := by
  let _instMulH : MulAction H X := MulAction.compHom X φ
  have _instMeasH : MeasurableConstSMul H X :=
    { measurable_const_smul := fun h ↦ measurable_const_smul (φ h) }
  have _instInvH : SMulInvariantMeasure H X μ :=
    { measure_preimage_smul := fun h s _ ↦ measure_preimage_smul μ (φ h) s }
  let d : X → X → ℝ := stdBorelMetric X
  have hd_adm := isAdmissibleSemimetric_stdBorelMetric μ
  let avg_F : X → X → ℝ := groupAvgSemimetric (F n) d
  have havg_F_adm : IsAdmissibleSemimetric μ avg_F := hd_adm.groupAvgSemimetric (F n)
  have havg_F_le : ∀ x y, avg_F x y ≤ 1 := groupAvgSemimetric_le_one (F n) (stdBorelMetric_le_one X)
  let eW : Fin (W r).card ≃ {g // g ∈ W r} := (W r).equivFin.symm
  let ρW : Fin (W r).card → X → X → ℝ := fun i x y ↦ avg_F ((eW i).1 • x) ((eW i).1 • y)
  have hadm_W : ∀ i, IsAdmissibleSemimetric μ (ρW i) := fun i ↦ havg_F_adm.comp_smul (eW i).1
  have hle_W : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρW i p.1 p.2 ≤ 1 :=
    fun i ↦ Eventually.of_forall fun _ ↦ havg_F_le _ _
  have havg_WF : groupAvgSemimetric (W r) avg_F =
      fun x y ↦ ((W r).card : ℝ)⁻¹ * ∑ i : Fin (W r).card, ρW i x y := by
    ext x y
    simp only [groupAvgSemimetric_def]
    congr 1
    rw [← Finset.sum_coe_sort (W r) (fun g ↦ avg_F (g • x) (g • y))]
    exact (eW.sum_comp (fun g : {g // g ∈ W r} ↦ avg_F (g.1 • x) (g.1 • y))).symm
  obtain ⟨i₀, hi₀⟩ :=
    exists_epsEntropy_two_mul_sqrt_le_avg μ (hW r).card_pos ρW hadm_W hle_W ⟨hδ0, hδ1⟩
  have hi₀_eq : epsEntropy μ (ρW i₀) (2 * Real.sqrt δ) =
      epsEntropy μ avg_F (2 * Real.sqrt δ) :=
    epsEntropy_comp_smul_eq μ avg_F (eW i₀).1 (2 * Real.sqrt δ)
  have hle_WF : scalingEntropyFun μ F d n δ' ≤
      epsEntropy μ (groupAvgSemimetric (W r) avg_F) δ := by
    have hanti := scalingEntropyFun_anti_eps F hd_adm n (by positivity : 0 < 2 * Real.sqrt δ) h2sqrt
    refine hanti.trans ?_
    rw [scalingEntropyFun_apply, ← hi₀_eq, havg_WF]
    exact hi₀
  have hbound_WF : ∀ x ∈ (Set.univ : Set X), ∀ y ∈ (Set.univ : Set X),
      groupAvgSemimetric (W r) avg_F x y ≤ 1 * groupAvgSemimetric (W r) d x y + δ / 2 := by
    intro x _ y _
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF n).card_pos
    have hswap : groupAvgSemimetric (W r) avg_F x y =
        ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
          ∑ g ∈ W r, d ((φ h * g) • x) ((φ h * g) • y) := by
      have hs1 : ∑ g ∈ W r, ((F n).card : ℝ)⁻¹ *
            ∑ h ∈ F n, d (φ h • (g • x)) (φ h • (g • y)) =
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ W r, ∑ h ∈ F n, d (φ h • (g • x)) (φ h • (g • y)) :=
        (Finset.mul_sum _ _ _).symm
      have hs2 : ∑ g ∈ W r, ∑ h ∈ F n, d (φ h • (g • x)) (φ h • (g • y)) =
          ∑ h ∈ F n, ∑ g ∈ W r, d ((φ h * g) • x) ((φ h * g) • y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
        simp [mul_smul]
      calc groupAvgSemimetric (W r) avg_F x y
        _ = ((W r).card : ℝ)⁻¹ * ∑ g ∈ W r, ((F n).card : ℝ)⁻¹ *
              ∑ h ∈ F n, d (φ h • (g • x)) (φ h • (g • y)) := by
            simp only [groupAvgSemimetric_apply, avg_F]; rfl
        _ = ((F n).card : ℝ)⁻¹ * (((W r).card : ℝ)⁻¹ *
              ∑ g ∈ W r, ∑ h ∈ F n, d (φ h • (g • x)) (φ h • (g • y))) := by
            rw [hs1, mul_left_comm]
        _ = ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
              ∑ g ∈ W r, d ((φ h * g) • x) ((φ h * g) • y) := by
            rw [hs2, Finset.mul_sum]
    rw [hswap]
    have hle_h : ∀ h ∈ F n,
        ((W r).card : ℝ)⁻¹ * ∑ g ∈ W r, d ((φ h * g) • x) ((φ h * g) • y) ≤
          groupAvgSemimetric (W r) d x y + δ / 2 := fun h hh ↦ by
      have hmin_eq : ∀ u v : X, min (d u v) 1 = d u v :=
        fun u v ↦ min_eq_left (stdBorelMetric_le_one X u v)
      have havg_tr := avg_translate_min_one_le_groupAvgSemimetric (W r) (hW r) d
        (stdBorelMetric_nonneg X) (φ h) x y
      simp_rw [hmin_eq] at havg_tr
      exact havg_tr.trans (add_le_add le_rfl (hfol h hh).le)
    calc ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
          ∑ g ∈ W r, d ((φ h * g) • x) ((φ h * g) • y)
      _ ≤ ((F n).card : ℝ)⁻¹ * ∑ _h ∈ F n, (groupAvgSemimetric (W r) d x y + δ / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_h) (inv_nonneg.mpr hFn_pos.le)
      _ = 1 * groupAvgSemimetric (W r) d x y + δ / 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hFn_pos.ne', one_mul]
  have hpert := epsEntropy_le_of_perturbation (ε := δ / 4) (ε' := δ)
    (havg_F_adm.groupAvgSemimetric (W r)) (hd_adm.groupAvgSemimetric (W r))
    MeasurableSet.univ (le_refl 0) zero_lt_one (by positivity) (by positivity) (by simp)
    hbound_WF (by linarith) (by linarith)
  dsimp only
  rw [scalingEntropyFun_apply] at hle_WF
  rw [scalingEntropyFun_apply, scalingEntropyFun_apply]
  dsimp only [d] at hle_WF
  exact hle_WF.trans hpert

/-- Inheritance of the scaling entropy growth gap under injective group homomorphisms: if
`φ : H →* G` is injective, `G` is countable and admits Følner sets, and `H` has a scaling entropy
growth gap, then `G` also has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_of_injective {H G : Type*} [Group H] [Group G]
    {φ : H →* G} (hφ : Function.Injective φ) [Countable G]
    (hG : TauCeti.HasFoelnerSets G) (hH : HasScalingEntropyGapGroup H) :
    HasScalingEntropyGapGroup G := by
  have _instCountH : Countable H := hφ.countable
  obtain ⟨F, hF_gap⟩ := hasScalingEntropyGapGroup_iff.mp hH
  have hF : Group.IsFoelnerSeq F := ((hasScalingEntropyGap_def H F).mp hF_gap).1
  obtain ⟨W, hW⟩ := Group.exists_isFoelnerSeq_iff.mpr ⟨‹Countable G›, hG⟩
  obtain ⟨ψ, hψ_mono, hψ_tendsto, hψ_bound⟩ :=
    hasScalingEntropyGap_of_isFoelnerSeq_tendsto hF_gap hF
  obtain ⟨k, n_of, _, hn_mono, hn_tendsto, hfol⟩ := exists_strictMono_foelner_threshold φ F hW
  let ψ_G : ℕ → ℝ := fun r ↦ ψ (n_of r)
  have hψG_tendsto : Tendsto ψ_G atTop atTop := hψ_tendsto.comp hn_tendsto
  have hψG_unb : ¬ BddAbove (Set.range ψ_G) := by
    rintro ⟨B, hB⟩
    obtain ⟨r, hr⟩ := (hψG_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hr.not_ge (hB ⟨r, rfl⟩)
  rw [hasScalingEntropyGapGroup_iff]
  refine ⟨W, ?_⟩
  rw [hasScalingEntropyGap_def]
  refine ⟨hW, ψ_G, hψG_unb, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  let _instMulH : MulAction H X := MulAction.compHom X φ
  have _instMeasH : MeasurableConstSMul H X :=
    { measurable_const_smul := fun h ↦ measurable_const_smul (φ h) }
  have _instInvH : SMulInvariantMeasure H X μ :=
    { measure_preimage_smul := fun h s _ ↦ measure_preimage_smul μ (φ h) s }
  have _instFreeH : MulAction.IsEssentiallyFree H X μ := by
    rw [MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
    intro h hh1
    have hφh1 : φ h ≠ 1 := fun h1 ↦ hh1 (hφ (h1.trans (map_one φ).symm))
    have hfix : MulAction.fixedBy X h = MulAction.fixedBy X (φ h) := by ext x; rfl
    rw [hfix]
    exact (MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mp ‹_›)
      (φ h) hφh1
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff]
  intro ε hε
  have hdom_F := hψ_bound X μ
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hdom_F
  obtain ⟨δ', hδ', C, hC, hev_F⟩ := by simpa only [seqDominates_iff] using hdom_F 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_F
  let δ₀ : ℝ := min (min (ε / 4) (δ' / 4)) (1 / 2)
  let δ : ℝ := δ₀ ^ 2
  have hδ0 : 0 < δ₀ := by positivity
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : δ₀ ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have h2sqrt_le_δ' : 2 * Real.sqrt δ ≤ δ' := by
    rw [Real.sqrt_sq hδ0.le]
    have h1 : δ₀ ≤ δ' / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 2)) |>.exists
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hn_tendsto.eventually (eventually_ge_atTop (max N₁ N₂)))
  refine ⟨δ / 4, by positivity, seqDominates_iff.mpr
    ⟨C, hC, eventually_atTop.mpr ⟨max (k 0 + 1) R₀, fun r hr ↦ ?_⟩⟩⟩
  have hrk0 : k 0 < r := by have := (le_max_left _ _).trans hr; omega
  have hn_ge : max N₁ N₂ ≤ n_of r := hR₀ r ((le_max_right _ _).trans hr)
  have hφ_le : ψ_G r ≤ C * scalingEntropyFun μ F (stdBorelMetric X) (n_of r) δ' :=
    hN₁ (n_of r) ((le_max_left N₁ N₂).trans hn_ge)
  have hfol_r : ∀ h ∈ F (n_of r),
      (((φ h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card < δ / 2 := fun h hh ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ (n_of r + 1) ≤ (1 / 2 : ℝ) ^ (N₂ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.add_le_add_right ((le_max_right N₁ N₂).trans hn_ge) 1)
    exact (hfol r hrk0 h hh).trans (hpow_le.trans_lt hN₂)
  have hchain := scalingEntropyFun_compHom_le_of_foelner_bound φ μ F hF.1 W hW.1 (n_of r) r
    hδ hδ1 h2sqrt_le_δ' hfol_r
  exact hφ_le.trans (mul_le_mul_of_nonneg_left hchain hC.le)

/-- Subgroup inheritance of the scaling entropy growth gap: if `H` is a subgroup of a countable
group `G` with Følner sets and `H` has a scaling entropy growth gap, then `G` has a scaling
entropy growth gap. -/
theorem hasScalingEntropyGapGroup_of_subgroup {G : Type*} [Group G] [Countable G]
    (H : Subgroup G) (hH : HasScalingEntropyGapGroup H) (hG : TauCeti.HasFoelnerSets G) :
    HasScalingEntropyGapGroup G :=
  hasScalingEntropyGapGroup_of_injective (Subgroup.subtype_injective H) hG hH

end SubgroupInheritance

/-! ### Direct product closure for groups without a scaling entropy growth gap -/

section DirectProductClosure

/-- Componentwise product action `(g, h) • (x, y) = (g • x, h • y)`. -/
@[instance_reducible]
private def prodMulAction (G H X Y : Type*) [Group G] [Group H]
    [MulAction G X] [MulAction H Y] : MulAction (G × H) (X × Y) where
  smul p z := (p.1 • z.1, p.2 • z.2)
  one_smul z := Prod.ext (one_smul _ z.1) (one_smul _ z.2)
  mul_smul p q z := Prod.ext (mul_smul p.1 q.1 z.1) (mul_smul p.2 q.2 z.2)

attribute [local instance] prodMulAction

/-- Product semimetric `max (ρ₁ x₁ x₂) (ρ₂ y₁ y₂)` on `X × Y`. -/
private def prodMaxSemimetric {X Y : Type*} (ρ₁ : X → X → ℝ) (ρ₂ : Y → Y → ℝ)
    (p q : X × Y) : ℝ :=
  max (ρ₁ p.1 q.1) (ρ₂ p.2 q.2)

/-- `prodMaxSemimetric` of two measurable semimetrics is a measurable semimetric. -/
private lemma isMeasurableSemimetric_prodMaxSemimetric {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ρ₁ : X → X → ℝ} {ρ₂ : Y → Y → ℝ}
    (h₁ : IsMeasurableSemimetric ρ₁) (h₂ : IsMeasurableSemimetric ρ₂) :
    IsMeasurableSemimetric (prodMaxSemimetric ρ₁ ρ₂) := by
  rw [isMeasurableSemimetric_iff]
  refine ⟨fun p q ↦ le_max_of_le_left (h₁.nonneg p.1 q.1),
    fun p ↦ by simp [prodMaxSemimetric, h₁.self, h₂.self],
    fun p q ↦ by simp [prodMaxSemimetric, h₁.symm, h₂.symm], fun p q r ↦ ?_, ?_⟩
  · dsimp only [prodMaxSemimetric]
    exact max_le
      ((h₁.triangle p.1 q.1 r.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((h₂.triangle p.2 q.2 r.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · change Measurable fun z : (X × Y) × (X × Y) ↦
      max (Function.uncurry ρ₁ (z.1.1, z.2.1)) (Function.uncurry ρ₂ (z.1.2, z.2.2))
    exact (h₁.measurable_uncurry.comp (measurable_fst.fst.prodMk measurable_snd.fst)).max
      (h₂.measurable_uncurry.comp (measurable_fst.snd.prodMk measurable_snd.snd))

/-- Product `(ε / 2)`-covers of `(X, μ, ρ₁)` and `(Y, ν, ρ₂)` combine into an `ε`-cover of size
`k₁ * k₂` for `(X × Y, μ.prod ν, prodMaxSemimetric ρ₁ ρ₂)`. -/
private lemma isEpsEntropyCover_prodMaxSemimetric {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ₁ : X → X → ℝ} {ρ₂ : Y → Y → ℝ} {ε : ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsEpsEntropyCover μ ρ₁ (ε / 2) k₁)
    (h₂ : IsEpsEntropyCover ν ρ₂ (ε / 2) k₂) :
    IsEpsEntropyCover (μ.prod ν) (prodMaxSemimetric ρ₁ ρ₂) ε (k₁ * k₂) := by
  have hε2 : 0 < ε / 2 := h₁.eps_pos
  have hε : 0 < ε := by linarith
  obtain ⟨hk₁, X₀, P, hX₀, hP, huniv₁, hμX₀, hdiam₁⟩ := isEpsEntropyCover_iff.mp h₁
  obtain ⟨hk₂, Y₀, Q, hY₀, hQ, huniv₂, hνY₀, hdiam₂⟩ := isEpsEntropyCover_iff.mp h₂
  let ev : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  let Z₀ : Set (X × Y) := (X₀ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Y₀)
  let R : Fin (k₁ * k₂) → Set (X × Y) := fun c ↦ P (ev.symm c).1 ×ˢ Q (ev.symm c).2
  refine isEpsEntropyCover_iff.mpr ⟨Nat.mul_pos hk₁ hk₂, Z₀, R,
    (hX₀.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hY₀),
    fun c ↦ (hP _).prod (hQ _), ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_
    by_cases hx₀ : x ∈ X₀
    · exact Or.inl (Or.inl ⟨hx₀, Set.mem_univ y⟩)
    · by_cases hy₀ : y ∈ Y₀
      · exact Or.inl (Or.inr ⟨Set.mem_univ x, hy₀⟩)
      · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp
          ((huniv₁ ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ i, P i).resolve_left hx₀)
        obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp
          ((huniv₂ ▸ Set.mem_univ y : y ∈ Y₀ ∪ ⋃ j, Q j).resolve_left hy₀)
        refine Or.inr (Set.mem_iUnion.mpr ⟨ev (i, j), ?_⟩)
        simpa [R, ev.symm_apply_apply] using Set.mk_mem_prod hxi hyj
  · have h1 : (μ.prod ν) (X₀ ×ˢ Set.univ) = μ X₀ := by simp [Measure.prod_prod]
    have h2 : (μ.prod ν) (Set.univ ×ˢ Y₀) = ν Y₀ := by simp [Measure.prod_prod]
    have hfin : ν Y₀ ≠ ⊤ := (hνY₀.trans_le le_top).ne
    calc (μ.prod ν) Z₀
      _ ≤ (μ.prod ν) (X₀ ×ˢ Set.univ) + (μ.prod ν) (Set.univ ×ˢ Y₀) := measure_union_le _ _
      _ = μ X₀ + ν Y₀ := by rw [h1, h2]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_of_lt_of_le hfin hμX₀ hνY₀.le
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le]; ring_nf
  · intro c
    let i := (ev.symm c).1
    let j := (ev.symm c).2
    have hlt₁ := hdiam₁ i
    have hlt₂ := hdiam₂ j
    have hne₁ : semimetricDiam ρ₁ (P i) ≠ ⊤ := (hlt₁.trans_le le_top).ne
    have hne₂ : semimetricDiam ρ₂ (Q j) ≠ ⊤ := (hlt₂.trans_le le_top).ne
    let d₁ := (semimetricDiam ρ₁ (P i)).toReal
    let d₂ := (semimetricDiam ρ₂ (Q j)).toReal
    have hd₁_lt : d₁ < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff hε2).mp (ENNReal.ofReal_toReal hne₁ ▸ hlt₁)
    have hd₂_lt : d₂ < ε / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff hε2).mp (ENNReal.ofReal_toReal hne₂ ▸ hlt₂)
    refine semimetricDiam_lt_ofReal_of_forall_le (δ := max d₁ d₂) hε
      ((max_lt hd₁_lt hd₂_lt).trans (half_lt_self hε)) fun p hp q hq ↦ max_le ?_ ?_
    · have hle₁ : ρ₁ p.1 q.1 ≤ d₁ := by
        refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
        rw [show ENNReal.ofReal d₁ = semimetricDiam ρ₁ (P i) from ENNReal.ofReal_toReal hne₁]
        exact ofReal_le_semimetricDiam hp.1 hq.1
      exact hle₁.trans (le_max_left d₁ d₂)
    · have hle₂ : ρ₂ p.2 q.2 ≤ d₂ := by
        refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
        rw [show ENNReal.ofReal d₂ = semimetricDiam ρ₂ (Q j) from ENNReal.ofReal_toReal hne₂]
        exact ofReal_le_semimetricDiam hp.2 hq.2
      exact hle₂.trans (le_max_right d₁ d₂)

/-- Admissibility of `prodMaxSemimetric` on `(X × Y, μ.prod ν)`. -/
private lemma isAdmissibleSemimetric_prodMaxSemimetric {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ₁ : X → X → ℝ} {ρ₂ : Y → Y → ℝ}
    (h₁ : IsAdmissibleSemimetric μ ρ₁) (h₂ : IsAdmissibleSemimetric ν ρ₂) :
    IsAdmissibleSemimetric (μ.prod ν) (prodMaxSemimetric ρ₁ ρ₂) := by
  rw [isAdmissibleSemimetric_iff]
  refine ⟨isMeasurableSemimetric_prodMaxSemimetric
    h₁.isMeasurableSemimetric h₂.isMeasurableSemimetric, fun ε hε ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := h₁.exists_isEpsEntropyCover (half_pos hε)
  obtain ⟨k₂, hk₂⟩ := h₂.exists_isEpsEntropyCover (half_pos hε)
  exact ⟨k₁ * k₂, isEpsEntropyCover_prodMaxSemimetric hk₁ hk₂⟩

/-- Subadditivity of `epsEntropy` for `prodMaxSemimetric`: `epsEntropy (μ.prod ν)
(prodMaxSemimetric ρ₁ ρ₂) ε ≤ epsEntropy μ ρ₁ (ε / 2) + epsEntropy ν ρ₂ (ε / 2)`. -/
private lemma epsEntropy_prodMaxSemimetric_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ρ₁ : X → X → ℝ} {ρ₂ : Y → Y → ℝ}
    (h₁ : IsAdmissibleSemimetric μ ρ₁) (h₂ : IsAdmissibleSemimetric ν ρ₂)
    {ε : ℝ} (hε : 0 < ε) :
    epsEntropy (μ.prod ν) (prodMaxSemimetric ρ₁ ρ₂) ε ≤
      epsEntropy μ ρ₁ (ε / 2) + epsEntropy ν ρ₂ (ε / 2) := by
  have hex₁ := h₁.exists_isEpsEntropyCover (half_pos hε)
  have hex₂ := h₂.exists_isEpsEntropyCover (half_pos hε)
  let k₁ := minEpsEntropyCover μ ρ₁ (ε / 2)
  let k₂ := minEpsEntropyCover ν ρ₂ (ε / 2)
  have hk₁ : 0 < k₁ := minEpsEntropyCover_pos hex₁
  have hk₂ : 0 < k₂ := minEpsEntropyCover_pos hex₂
  have hcov := isEpsEntropyCover_prodMaxSemimetric
    (isEpsEntropyCover_minEpsEntropyCover hex₁) (isEpsEntropyCover_minEpsEntropyCover hex₂)
  have hadm := isAdmissibleSemimetric_prodMaxSemimetric h₁ h₂
  have hle := (epsEntropy_le_logb_iff hadm hε (Nat.mul_pos hk₁ hk₂)).mpr hcov
  have hlog : Real.logb 2 ((k₁ * k₂ : ℕ) : ℝ) =
      epsEntropy μ ρ₁ (ε / 2) + epsEntropy ν ρ₂ (ε / 2) := by
    rw [epsEntropy_def, epsEntropy_def]
    push_cast
    exact Real.logb_mul (Nat.cast_ne_zero.mpr hk₁.ne') (Nat.cast_ne_zero.mpr hk₂.ne')
  exact hle.trans_eq hlog

/-- Product scaling entropy upper bound along `(W n ×ˢ F n)` for the canonical product metric
`prodMaxSemimetric (stdBorelMetric X) (stdBorelMetric Y)`. -/
private lemma scalingEntropyFun_prod_le {G H X Y : Type*} [Group G] [Group H]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction H Y] [MeasurableConstSMul H Y] [SMulInvariantMeasure H Y ν]
    (W : ℕ → Finset G) (hW : ∀ n, (W n).Nonempty)
    (F : ℕ → Finset H) (hF : ∀ n, (F n).Nonempty) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    scalingEntropyFun (μ.prod ν) (fun m ↦ W m ×ˢ F m)
        (prodMaxSemimetric (stdBorelMetric X) (stdBorelMetric Y)) n (2 * ε) ≤
      scalingEntropyFun μ W (stdBorelMetric X) n (ε / 2) +
        scalingEntropyFun ν F (stdBorelMetric Y) n (ε / 2) := by
  let _instMeasProd : MeasurableConstSMul (G × H) (X × Y) :=
    { measurable_const_smul := fun p ↦
        ((measurable_const_smul p.1).comp measurable_fst).prodMk
          ((measurable_const_smul p.2).comp measurable_snd) }
  let _instInvProd : SMulInvariantMeasure (G × H) (X × Y) (μ.prod ν) :=
    { measure_preimage_smul := fun p s hs ↦
        ((measurePreserving_smul p.1 μ).prod (measurePreserving_smul p.2 ν)).measure_preimage
          hs.nullMeasurableSet }
  let dX := stdBorelMetric X
  let dY := stdBorelMetric Y
  let ρ_prod := prodMaxSemimetric dX dY
  have hadmX := isAdmissibleSemimetric_stdBorelMetric μ
  have hadmY := isAdmissibleSemimetric_stdBorelMetric ν
  have hadm_prod := isAdmissibleSemimetric_prodMaxSemimetric hadmX hadmY
  let avgMax := prodMaxSemimetric (groupAvgSemimetric (W n) dX) (groupAvgSemimetric (F n) dY)
  have hadm_avgMax : IsAdmissibleSemimetric (μ.prod ν) avgMax :=
    isAdmissibleSemimetric_prodMaxSemimetric
      (hadmX.groupAvgSemimetric (W n)) (hadmY.groupAvgSemimetric (F n))
  have hpt : ∀ p ∈ (Set.univ : Set (X × Y)), ∀ q ∈ (Set.univ : Set (X × Y)),
      groupAvgSemimetric (W n ×ˢ F n) ρ_prod p q ≤ 2 * avgMax p q + 0 := by
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _
    have hWpos : (0 : ℝ) < (W n).card := Nat.cast_pos.mpr (hW n).card_pos
    have hFpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF n).card_pos
    have hsum_le : ∑ p ∈ W n ×ˢ F n, ρ_prod (p • (x₁, y₁)) (p • (x₂, y₂)) ≤
        ∑ g ∈ W n, ∑ h ∈ F n, (dX (g • x₁) (g • x₂) + dY (h • y₁) (h • y₂)) := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
      change max (dX (g • x₁) (g • x₂)) (dY (h • y₁) (h • y₂)) ≤ _
      exact max_le
        (le_add_of_nonneg_right (stdBorelMetric_nonneg Y _ _))
        (le_add_of_nonneg_left (stdBorelMetric_nonneg X _ _))
    have hsum_eq :
        ∑ g ∈ W n, ∑ h ∈ F n, (dX (g • x₁) (g • x₂) + dY (h • y₁) (h • y₂)) =
          ((F n).card : ℝ) * ∑ g ∈ W n, dX (g • x₁) (g • x₂) +
            ((W n).card : ℝ) * ∑ h ∈ F n, dY (h • y₁) (h • y₂) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have havg_sum : groupAvgSemimetric (W n ×ˢ F n) ρ_prod (x₁, y₁) (x₂, y₂) ≤
        groupAvgSemimetric (W n) dX x₁ x₂ + groupAvgSemimetric (F n) dY y₁ y₂ := by
      rw [groupAvgSemimetric_def, Finset.card_product, Nat.cast_mul]
      calc (((W n).card : ℝ) * (F n).card)⁻¹ *
            ∑ p ∈ W n ×ˢ F n, ρ_prod (p • (x₁, y₁)) (p • (x₂, y₂))
        _ ≤ (((W n).card : ℝ) * (F n).card)⁻¹ *
              (((F n).card : ℝ) * ∑ g ∈ W n, dX (g • x₁) (g • x₂) +
                ((W n).card : ℝ) * ∑ h ∈ F n, dY (h • y₁) (h • y₂)) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_eq) (by positivity)
        _ = groupAvgSemimetric (W n) dX x₁ x₂ + groupAvgSemimetric (F n) dY y₁ y₂ := by
            rw [groupAvgSemimetric_def, groupAvgSemimetric_def]
            field_simp [hWpos.ne', hFpos.ne']
    have hmax : groupAvgSemimetric (W n) dX x₁ x₂ + groupAvgSemimetric (F n) dY y₁ y₂ ≤
        2 * avgMax (x₁, y₁) (x₂, y₂) := by
      dsimp only [avgMax, prodMaxSemimetric]
      linarith [le_max_left (groupAvgSemimetric (W n) dX x₁ x₂) (groupAvgSemimetric (F n) dY y₁ y₂),
        le_max_right (groupAvgSemimetric (W n) dX x₁ x₂) (groupAvgSemimetric (F n) dY y₁ y₂)]
    linarith
  have hpert := epsEntropy_le_of_perturbation (ε := ε) (ε' := 2 * ε)
    (hadm_prod.groupAvgSemimetric (W n ×ˢ F n)) hadm_avgMax
    MeasurableSet.univ (le_refl 0) zero_lt_two (le_refl 0) hε (by simp)
    hpt (by linarith) (by linarith)
  rw [scalingEntropyFun_apply, scalingEntropyFun_apply, scalingEntropyFun_apply]
  exact hpert.trans (epsEntropy_prodMaxSemimetric_le
    (hadmX.groupAvgSemimetric (W n)) (hadmY.groupAvgSemimetric (F n)) hε)

/-- Product of two essentially free countable group actions is essentially free with respect to
the product measure. -/
private lemma isEssentiallyFree_prod {G H X Y : Type*} [Group G] [Group H]
    [Countable G] [Countable H] [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction G X] [MulAction H Y] (μ : Measure X) (ν : Measure Y)
    [SFinite ν] [MulAction.IsEssentiallyFree G X μ] [MulAction.IsEssentiallyFree H Y ν] :
    MulAction.IsEssentiallyFree (G × H) (X × Y) (μ.prod ν) := by
  rw [MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  rintro ⟨g, h⟩ hp
  have hfix : MulAction.fixedBy (X × Y) (g, h) =
      MulAction.fixedBy X g ×ˢ MulAction.fixedBy Y h := by
    ext ⟨x, y⟩
    change (g • x, h • y) = (x, y) ↔ g • x = x ∧ h • y = y
    rw [Prod.mk.injEq]
  rw [hfix, Measure.prod_prod]
  have hne : g ≠ 1 ∨ h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hp (Prod.ext hall.1 hall.2)
  rcases hne with hg | hh
  · have h0 : μ (MulAction.fixedBy X g) = 0 :=
      (MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mp ‹_›) g hg
    simp [h0]
  · have h0 : ν (MulAction.fixedBy Y h) = 0 :=
      (MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mp ‹_›) h hh
    simp [h0]

/-- If `scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ W` fails, extracts a strictly
increasing subsequence `n_k : ℕ → ℕ` along which `scalingEntropyFun μ W (stdBorelMetric X) (n_k k)
(1 / (k + 1)) < (1 / (k + 1)) * φ (n_k k)`. -/
private lemma exists_strictMono_subseq_scalingEntropyFun_lt {G X : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [MulAction G X]
    (W : ℕ → Finset G) (φ : ℕ → ℝ)
    (hnot : ¬ (scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ W)) :
    ∃ n_k : ℕ → ℕ, StrictMono n_k ∧ ∀ k : ℕ,
      scalingEntropyFun μ W (stdBorelMetric X) (n_k k) (1 / ((k : ℝ) + 1)) <
        (1 / ((k : ℝ) + 1)) * φ (n_k k) := by
  classical
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hnot
  simp only [seqDominates_iff] at hnot
  push Not at hnot
  obtain ⟨_, _, hfreq⟩ := hnot
  have hex : ∀ (k B : ℕ), ∃ n ≥ B,
      scalingEntropyFun μ W (stdBorelMetric X) n (1 / ((k : ℝ) + 1)) <
        (1 / ((k : ℝ) + 1)) * φ n := fun k B ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, hnB, hlt⟩ :=
      frequently_atTop.mp (hfreq (1 / ((k : ℝ) + 1)) hinv_pos ((k : ℝ) + 1) hk_pos) B
    refine ⟨n, hnB, ?_⟩
    have hmul := mul_lt_mul_of_pos_left hlt hinv_pos
    have hcancel : (1 / ((k : ℝ) + 1)) * (((k : ℝ) + 1) *
        scalingEntropyFun μ W (stdBorelMetric X) n (1 / ((k : ℝ) + 1))) =
        scalingEntropyFun μ W (stdBorelMetric X) n (1 / ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne']
    linarith
  let n_k : ℕ → ℕ := Nat.rec (hex 0 0).choose (fun k prev ↦ (hex (k + 1) (prev + 1)).choose)
  have hn_mono : StrictMono n_k := strictMono_nat_of_lt_succ fun k ↦ by
    have hge := (hex (k + 1) (n_k k + 1)).choose_spec.1
    change n_k k < (hex (k + 1) (n_k k + 1)).choose
    omega
  refine ⟨n_k, hn_mono, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hex 0 0).choose_spec.2
  | succ k => exact (hex (k + 1) (n_k k + 1)).choose_spec.2

/-- Closure of the non-gap class under direct products: if `G` and `H` are countable groups with
Følner sets and neither has a scaling entropy growth gap, then `G × H` has no scaling entropy
growth gap. -/
theorem not_hasScalingEntropyGapGroup_prod {G H : Type*} [Group G] [Group H]
    [Countable G] [Countable H]
    (hG : TauCeti.HasFoelnerSets G) (hH : TauCeti.HasFoelnerSets H)
    (hG_nogap : ¬ HasScalingEntropyGapGroup G) (hH_nogap : ¬ HasScalingEntropyGapGroup H) :
    ¬ HasScalingEntropyGapGroup (G × H) := by
  classical
  intro hGH_gap
  obtain ⟨W, hW⟩ := Group.exists_isFoelnerSeq_iff.mpr ⟨‹Countable G›, hG⟩
  obtain ⟨F, hF⟩ := Group.exists_isFoelnerSeq_iff.mpr ⟨‹Countable H›, hH⟩
  have hWF : Group.IsFoelnerSeq (fun n ↦ W n ×ˢ F n) := hW.prod hF
  have hWF_gap : HasScalingEntropyGap (G × H) (fun n ↦ W n ×ˢ F n) :=
    (hasScalingEntropyGapGroup_iff_of_isFoelnerSeq hWF).mp hGH_gap
  obtain ⟨φ, _, hφ_tendsto, hφ_bound⟩ :=
    hasScalingEntropyGap_of_isFoelnerSeq_tendsto hWF_gap hWF
  have hφ_unb : ¬ BddAbove (Set.range φ) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := (hφ_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hn.not_ge (hB ⟨n, rfl⟩)
  have hW_nogap : ¬ HasScalingEntropyGap G W :=
    fun h ↦ hG_nogap (hasScalingEntropyGapGroup_iff.mpr ⟨W, h⟩)
  rw [hasScalingEntropyGap_def] at hW_nogap
  push Not at hW_nogap
  obtain ⟨X, _, _, μ, _, _, _, _, _, hX_not⟩ := hW_nogap hW φ hφ_unb
  obtain ⟨n_k, hn_mono, hn_lt⟩ := exists_strictMono_subseq_scalingEntropyFun_lt μ W φ hX_not
  have hF_sub : Group.IsFoelnerSeq (F ∘ n_k) := hF.comp_strictMono hn_mono
  have hφ_sub_tendsto : Tendsto (φ ∘ n_k) atTop atTop := hφ_tendsto.comp hn_mono.tendsto_atTop
  have hφ_sub_unb : ¬ BddAbove (Set.range (φ ∘ n_k)) := by
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := (hφ_sub_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hk.not_ge (hB ⟨k, rfl⟩)
  have hF_nogap : ¬ HasScalingEntropyGap H (F ∘ n_k) :=
    fun h ↦ hH_nogap (hasScalingEntropyGapGroup_iff.mpr ⟨F ∘ n_k, h⟩)
  rw [hasScalingEntropyGap_def] at hF_nogap
  push Not at hF_nogap
  obtain ⟨Y, _, _, ν, _, _, _, _, _, hY_not⟩ := hF_nogap hF_sub (φ ∘ n_k) hφ_sub_unb
  let _instMeasProd : MeasurableConstSMul (G × H) (X × Y) :=
    { measurable_const_smul := fun p ↦
        ((measurable_const_smul p.1).comp measurable_fst).prodMk
          ((measurable_const_smul p.2).comp measurable_snd) }
  let _instInvProd : SMulInvariantMeasure (G × H) (X × Y) (μ.prod ν) :=
    { measure_preimage_smul := fun p s hs ↦
        ((measurePreserving_smul p.1 μ).prod (measurePreserving_smul p.2 ν)).measure_preimage
          hs.nullMeasurableSet }
  have _instFreeProd : MulAction.IsEssentiallyFree (G × H) (X × Y) (μ.prod ν) :=
    isEssentiallyFree_prod μ ν
  let ρ_prod := prodMaxSemimetric (stdBorelMetric X) (stdBorelMetric Y)
  have hadm_prod := isAdmissibleSemimetric_prodMaxSemimetric
    (isAdmissibleSemimetric_stdBorelMetric μ) (isAdmissibleSemimetric_stdBorelMetric ν)
  have hsum_prod : IsSummableSemimetric (μ.prod ν) ρ_prod :=
    hadm_prod.isMeasurableSemimetric.isSummableSemimetric_of_le fun p q ↦
      max_le (stdBorelMetric_le_one X p.1 q.1) (stdBorelMetric_le_one Y p.2 q.2)
  have hgen_prod : IsGeneratingSemimetric (G × H) (μ.prod ν) ρ_prod := by
    rw [isGeneratingSemimetric_iff]
    refine ⟨hadm_prod.isMeasurableSemimetric, Set.univ, MeasurableSet.univ, by simp, ?_⟩
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hpq
    refine ⟨(1, 1), ?_⟩
    change 0 < max (stdBorelMetric X ((1 : G) • x₁) ((1 : G) • x₂))
      (stdBorelMetric Y ((1 : H) • y₁) ((1 : H) • y₂))
    simp only [one_smul]
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ y₂ := fun hy ↦ hpq (Prod.ext hx hy)
      exact lt_max_of_lt_right (stdBorelMetric_pos_iff.mpr hy)
    · exact lt_max_of_lt_left (stdBorelMetric_pos_iff.mpr hx)
  have hdom_prod := hφ_bound (X × Y) (μ.prod ν)
  rw [scalingEntropy_eq_scalingClassOf (μ.prod ν) hWF hsum_prod hadm_prod hgen_prod,
    scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hdom_prod
  obtain ⟨δ_prod, hδ_prod, C_prod, hC_prod, hev_prod⟩ := by
    simpa only [seqDominates_iff] using hdom_prod 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_prod
  let ε_half : ℝ := δ_prod / 4
  have hε_half : 0 < ε_half := by positivity
  have hev_N₀ : ∀ᶠ k in atTop, N₀ ≤ n_k k :=
    hn_mono.tendsto_atTop.eventually (eventually_ge_atTop N₀)
  have hev_X : ∀ᶠ k in atTop,
      C_prod * scalingEntropyFun μ W (stdBorelMetric X) (n_k k) ε_half <
        (1 / 2 : ℝ) * φ (n_k k) := by
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / ε_half)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 * C_prod)
    refine eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1_le_ε : 1 / ((k : ℝ) + 1) ≤ ε_half := by
      have hk1 : (1 / ε_half) < (k : ℝ) + 1 :=
        hK₁.trans_le (by exact_mod_cast ((le_max_left K₁ K₂).trans hk).trans (Nat.le_succ k))
      rw [div_le_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε_half).mp hk1
      linarith
    have h1_le_C : 1 / ((k : ℝ) + 1) ≤ 1 / (2 * C_prod) := by
      have hk2 : 2 * C_prod < (k : ℝ) + 1 :=
        hK₂.trans_le (by exact_mod_cast ((le_max_right K₁ K₂).trans hk).trans (Nat.le_succ k))
      exact one_div_le_one_div_of_le (by positivity) hk2.le
    have hanti := scalingEntropyFun_anti_eps W (isAdmissibleSemimetric_stdBorelMetric μ)
      (n_k k) (by positivity) h1_le_ε
    have hlt_k := hn_lt k
    have hφ_pos : 0 < φ (n_k k) := by
      have hnn := scalingEntropyFun_nonneg μ W (stdBorelMetric X) (n_k k) (1 / ((k : ℝ) + 1))
      have hmul_pos : 0 < (1 / ((k : ℝ) + 1)) * φ (n_k k) := hnn.trans_lt hlt_k
      exact pos_of_mul_pos_right hmul_pos (by positivity)
    have hstep : scalingEntropyFun μ W (stdBorelMetric X) (n_k k) ε_half <
        (1 / (2 * C_prod)) * φ (n_k k) :=
      (hanti.trans_lt hlt_k).trans_le (mul_le_mul_of_nonneg_right h1_le_C hφ_pos.le)
    calc C_prod * scalingEntropyFun μ W (stdBorelMetric X) (n_k k) ε_half
      _ < C_prod * ((1 / (2 * C_prod)) * φ (n_k k)) := mul_lt_mul_of_pos_left hstep hC_prod
      _ = (1 / 2 : ℝ) * φ (n_k k) := by field_simp [hC_prod.ne']
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hY_not
  simp only [seqDominates_iff] at hY_not
  push Not at hY_not
  obtain ⟨_, _, hfreq_Y⟩ := hY_not
  have hfreq_Y' : ∃ᶠ k in atTop,
      C_prod * scalingEntropyFun ν F (stdBorelMetric Y) (n_k k) ε_half <
        (1 / 2 : ℝ) * φ (n_k k) := by
    refine (hfreq_Y ε_half hε_half (2 * C_prod) (by positivity)).mono fun k hk ↦ ?_
    simp only [Function.comp_apply, scalingEntropyFun_apply] at hk
    rw [scalingEntropyFun_apply]
    linarith
  obtain ⟨k, hk_Y, hk_N₀, hk_X⟩ := (hfreq_Y'.and_eventually (hev_N₀.and hev_X)).exists
  have hprod_le : φ (n_k k) ≤
      C_prod * (scalingEntropyFun μ W (stdBorelMetric X) (n_k k) ε_half +
        scalingEntropyFun ν F (stdBorelMetric Y) (n_k k) ε_half) := by
    have h1 := hN₀ (n_k k) hk_N₀
    have h2 := scalingEntropyFun_prod_le μ ν W hW.1 F hF.1 (n_k k)
      (by positivity : 0 < δ_prod / 2)
    have h2eq : 2 * (δ_prod / 2) = δ_prod := by ring
    have heps_eq : (δ_prod / 2) / 2 = ε_half := by dsimp only [ε_half]; ring
    rw [h2eq, heps_eq] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_prod.le)
  linarith

end DirectProductClosure

/-! ### Finite-group non-gap benchmark and joint non-vacuity -/

section FiniteBenchmarks

/-- Every finite group lacks a scaling entropy growth gap: its left Bernoulli shift action on
`G → unitInterval` is essentially free and probability-preserving, while the scaling entropy along
any Følner sequence is bounded above by `|F n| ≤ |G|`. -/
theorem not_hasScalingEntropyGapGroup_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ HasScalingEntropyGapGroup G := by
  intro hgap
  obtain ⟨F, hF_gap⟩ := hasScalingEntropyGapGroup_iff.mp hgap
  have _instFintype : Fintype G := Fintype.ofFinite G
  let _instShift : MulAction G (G → unitInterval) := MulAction.leftShiftMulAction G unitInterval
  obtain ⟨φ, hφ_unb, hφ_bound⟩ := hF_gap.lower_bound
  have hF_fol : Group.IsFoelnerSeq F := ((hasScalingEntropyGap_def G F).mp hF_gap).1
  have hle_card := scalingEntropy_le_card (G := G) (MulAction.bernoulliUnitMeasure G) F hF_fol.1
  have hdom : scalingDominates (fun n _ ↦ φ n) (fun n _ ↦ ((F n).card : ℝ)) :=
    (scalingClassOf_le_scalingClassOf_iff).mp
      ((hφ_bound (MulAction.bernoulliUnitMeasure G)).trans hle_card)
  rw [scalingDominates_iff] at hdom
  obtain ⟨_, _, C, hC, hev⟩ := by simpa only [seqDominates_iff] using hdom 1 zero_lt_one
  have hseq₁ : seqDominates φ (fun n ↦ ((F n).card : ℝ)) := seqDominates_iff.mpr ⟨C, hC, hev⟩
  have hseq₂ : seqDominates (fun n ↦ ((F n).card : ℝ)) (fun _ ↦ (Fintype.card G : ℝ)) :=
    seqDominates_of_eventually_le (Eventually.of_forall fun n ↦
      Nat.cast_le.mpr (Finset.card_le_univ (F n)))
  have hnot_unb := not_bddAbove_of_seqDominates hφ_unb (hseq₁.trans hseq₂)
  exact hnot_unb ⟨(Fintype.card G : ℝ), by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- Concrete non-vacuous instantiation of direct product closure for groups without a scaling
entropy growth gap on `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`. -/
theorem not_hasScalingEntropyGapGroup_prod_zmod :
    ¬ HasScalingEntropyGapGroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) := by
  have hFoelner : ∀ (G : Type) [Group G] [Fintype G] [Nonempty G], TauCeti.HasFoelnerSets G := by
    classical
    intro G _ _ _
    have hseq : Group.IsFoelnerSeq (fun _ : ℕ ↦ (Finset.univ : Finset G)) :=
      Group.isFoelnerSeq_iff_finset.mpr ⟨fun _ ↦ Finset.univ_nonempty, fun g ↦ by simp⟩
    exact hseq.hasFoelnerSets
  exact not_hasScalingEntropyGapGroup_prod
    (hFoelner (Multiplicative (ZMod 2))) (hFoelner (Multiplicative (ZMod 3)))
    (not_hasScalingEntropyGapGroup_of_finite (Multiplicative (ZMod 2)))
    (not_hasScalingEntropyGapGroup_of_finite (Multiplicative (ZMod 3)))

end FiniteBenchmarks

end Papers.arxiv_2311_17580
