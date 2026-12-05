module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_02555.Defs
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02555.Entropy

/-!
# Shattered Sets and Random-Subset Shattering Lemma

Formalizes Section 4.2 (`lem:sauer-shelah`, `lem:increasing-density`, `lem:shattered`, and the
internal good-subset claim at `depth-4.tex:526-528`) of *Top-Down Lower Bounds for Depth-Four
Circuits* (`arXiv:2304.02555`, `depth-4.tex`).

## Main results

* `Papers.arxiv_2304_02555.pajor_shattered_card_ge`: Lemma `lem:sauer-shelah`
  (`depth-4.tex:487-490`, Pajor 1985), recalling `Finset.card_le_card_shatterer`.
* `Papers.arxiv_2304_02555.downward_closed_slice_density_anti`: Lemma `lem:increasing-density`
  (`depth-4.tex:494-500`), monotone slice densities of downward-closed set families.
* `Papers.arxiv_2304_02555.good_subset_shatter_prob`: internal Claim (`depth-4.tex:526-528`)
  bounding `τ = Pr_{R ~ (U choose r)}[R ∈ 𝒜]` on a good `10r`-subset `U`.
* `Papers.arxiv_2304_02555.random_subset_not_shattered_le`: Lemma `lem:shattered`
  (`depth-4.tex:505-512`) for `k = 0 ∨ 1 ≤ k` (and `random_subset_not_shattered_le_nat` for all
  `k : ℕ`).
* `Papers.arxiv_2304_02555.random_subset_not_shattered_counterexample_small_k`: witness showing
  that allowing real `k ∈ (0, 1)` refutes the literal `O(k r / n)^(1/4)` bound.
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString Cslib.Probability.PMF

section PajorAndMonotonicity

variable {n : ℕ}

/-- **Lemma (`lem:sauer-shelah`, `depth-4.tex:487-490`, Pajor 1985)**: a set `X ⊆ {0, 1}^n`
shatters at least `|X|` subsets of `[n]`. -/
theorem pajor_shattered_card_ge (X : Finset (BitString n)) :
    #X ≤ #{B ∈ (univ : Finset (Fin n)).powerset | BitStringShatters X B} := by
  classical
  let 𝒜 : Finset (Finset (Fin n)) := X.image supportEquiv
  have hcard : #X = #𝒜 := (Finset.card_image_of_injective X supportEquiv.injective).symm
  have hpajor : #𝒜 ≤ #𝒜.shatterer := Finset.card_le_card_shatterer 𝒜
  have hsub : 𝒜.shatterer ⊆ (univ : Finset (Fin n)).powerset.filter (BitStringShatters X) := by
    intro B hB
    rw [Finset.mem_shatterer] at hB
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B),
      (bitStringShatters_iff_finsetShatters X B).mpr hB⟩
  exact hcard ▸ hpajor.trans (card_le_card hsub)

/-- One-step bipartite double counting for **Lemma (`lem:increasing-density`,
`depth-4.tex:494-500`)**: for a downward-closed family `𝒜 ⊆ 2^U` and `1 ≤ k ≤ |U|`,
`|𝒜_k| * k ≤ (|U| - k + 1) * |𝒜_{k-1}|`. -/
theorem downward_closed_slice_step {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkU : k ≤ #U) :
    #(U.powersetCard k |>.filter (· ∈ 𝒜)) * k ≤
      (#U - k + 1) * #(U.powersetCard (k - 1) |>.filter (· ∈ 𝒜)) := by
  classical
  set A_k := (U.powersetCard k).filter (· ∈ 𝒜)
  set A_prev := (U.powersetCard (k - 1)).filter (· ∈ 𝒜)
  let E : Finset (Finset α × Finset α) := (A_k ×ˢ A_prev).filter fun p => p.2 ⊆ p.1
  have hlhs : #E = #A_k * k := by
    have hE_eq : #E = ∑ u ∈ A_k, #(A_prev.filter (· ⊆ u)) := by
      simp only [E, Finset.card_filter, Finset.sum_product]
    rw [hE_eq]
    have hdeg : ∀ u ∈ A_k, #(A_prev.filter (· ⊆ u)) = k := by
      intro u hu
      have huP := mem_powersetCard.mp (mem_filter.mp hu).1
      have huA : u ∈ 𝒜 := (mem_filter.mp hu).2
      have hbij : #(A_prev.filter (· ⊆ u)) = #u := by
        symm
        refine Finset.card_bij (fun a _ => u.erase a) ?_ ?_ ?_
        · intro a ha
          rw [mem_filter]
          refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset a u).trans huP.1, ?_⟩,
            hdown (erase_subset a u) huA⟩, erase_subset a u⟩
          rw [card_erase_of_mem ha, huP.2]
        · intro a₁ ha₁ a₂ ha₂ heq
          by_contra hne
          have hmem : a₁ ∈ u.erase a₂ := mem_erase.mpr ⟨hne, ha₁⟩
          rw [← heq] at hmem
          exact (mem_erase.mp hmem).1 rfl
        · intro v hv
          have hvP := mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hv).1).1
          have hvu : v ⊆ u := (mem_filter.mp hv).2
          have hs : #(u \ v) = 1 := by rw [card_sdiff_of_subset hvu, huP.2, hvP.2]; omega
          obtain ⟨a, ha⟩ := card_eq_one.mp hs
          have hau : a ∈ u := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
          refine ⟨a, hau, ?_⟩
          ext x
          by_cases hxa : x = a
          · subst hxa
            have hnotv : x ∉ v := (mem_sdiff.mp (ha ▸ mem_singleton_self x)).2
            simp [hnotv]
          · simp only [mem_erase, hxa, ne_eq, not_false_eq_true, true_and]
            constructor
            · intro hxu
              by_contra hxv
              have : x ∈ u \ v := mem_sdiff.mpr ⟨hxu, hxv⟩
              rw [ha, mem_singleton] at this
              exact hxa this
            · exact fun hxv => hvu hxv
      rw [hbij, huP.2]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hrhs : #E ≤ (#U - k + 1) * #A_prev := by
    have hE_eq : #E = ∑ v ∈ A_prev, #(A_k.filter (v ⊆ ·)) := by
      simp only [E, Finset.card_filter, Finset.sum_product_right]
    rw [hE_eq]
    have hdeg : ∀ v ∈ A_prev, #(A_k.filter (v ⊆ ·)) ≤ #U - k + 1 := by
      intro v hv
      have hvP := mem_powersetCard.mp (mem_filter.mp hv).1
      have hcard_sdiff : #(U \ v) = #U - k + 1 := by
        rw [card_sdiff_of_subset hvP.1, hvP.2]; omega
      have hcard_sing : #((U \ v).image (fun a => ({a} : Finset α))) = #U - k + 1 := by
        rw [card_image_of_injective _ singleton_injective, hcard_sdiff]
      rw [← hcard_sing]
      refine Finset.card_le_card_of_injOn (fun u => u \ v) ?_ ?_
      · intro u hu
        simp only [mem_coe, mem_filter] at hu
        have huP := mem_powersetCard.mp (mem_filter.mp hu.1).1
        have h1 : #(u \ v) = 1 := by rw [card_sdiff_of_subset hu.2, huP.2, hvP.2]; omega
        obtain ⟨a, ha⟩ := card_eq_one.mp h1
        have haU : a ∈ U \ v := by
          have ham := mem_sdiff.mp (ha ▸ mem_singleton_self a)
          exact mem_sdiff.mpr ⟨huP.1 ham.1, ham.2⟩
        exact mem_coe.mpr (mem_image.mpr ⟨a, haU, ha.symm⟩)
      · intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        simp only [mem_coe, mem_filter] at hu₁ hu₂
        rw [← sdiff_union_of_subset hu₁.2, ← sdiff_union_of_subset hu₂.2, heq]
    calc ∑ v ∈ A_prev, #(A_k.filter (v ⊆ ·))
        ≤ ∑ _v ∈ A_prev, (#U - k + 1) := Finset.sum_le_sum hdeg
      _ = (#U - k + 1) * #A_prev := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Lemma (`lem:increasing-density`, `depth-4.tex:494-500`)**: for any downward-closed set family
`𝒜 ⊆ 2^U` and `k₁ ≤ k₂ ≤ |U|`, `|𝒜_{k₂}| / (|U| choose k₂) ≤ |𝒜_{k₁}| / (|U| choose k₁)`. -/
theorem downward_closed_slice_density_anti {α : Type*} [DecidableEq α] {U : Finset α}
    {𝒜 : Finset (Finset α)} (hdown : IsLowerSet (𝒜 : Set (Finset α)))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hkU : k₂ ≤ #U) :
    (#((U.powersetCard k₂).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₂ : ℝ) ≤
      (#((U.powersetCard k₁).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k₁ : ℝ) := by
  induction k₂, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk_le ih =>
    have hstep := downward_closed_slice_step hdown (k := k + 1) (by omega) hkU
    have hstep_r : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) := by
      simpa using (show ((#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) * (k + 1) : ℕ) : ℝ) ≤
        (((#U - (k + 1) + 1) * #((U.powersetCard k).filter (· ∈ 𝒜)) : ℕ) : ℝ) from
          by exact_mod_cast hstep)
    have hchoose_id : ((#U).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((#U - (k + 1) + 1 : ℕ) : ℝ) * ((#U).choose k : ℝ) := by
      have hnat := Nat.choose_succ_right_eq #U k
      have hsub : #U - (k + 1) + 1 = #U - k := by omega
      rw [hsub]
      exact_mod_cast (by linarith : (#U).choose (k + 1) * (k + 1) = (#U - k) * (#U).choose k)
    have hc1 : (0 : ℝ) < ((#U).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hkU
    have hc0 : (0 : ℝ) < ((#U).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsub_pos : (0 : ℝ) < ((#U - (k + 1) + 1 : ℕ) : ℝ) := by
      have : 0 < #U - (k + 1) + 1 := by omega
      exact_mod_cast this
    have hdiv_step : (#((U.powersetCard (k + 1)).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose (k + 1) : ℝ) ≤
        (#((U.powersetCard k).filter (· ∈ 𝒜)) : ℝ) / ((#U).choose k : ℝ) := by
      rw [div_le_div_iff₀ hc1 hc0]
      have hmul := mul_le_mul_of_nonneg_right hstep_r hc0.le
      nlinarith
    exact hdiv_step.trans (ih (by omega))

end PajorAndMonotonicity

section RandomShattering

variable {n : ℕ}

private theorem sum_choose_ten_mul_le (r : ℕ) :
    ∑ i ∈ range r, (10 * r).choose i ≤ 2 ^ (5 * r) := by
  have h1 := Finset.card_filter_card_le_mul_pow_le (univ : Finset (Fin (10 * r))) r 9 (by omega)
  simp only [card_univ, Fintype.card_fin] at h1
  rw [Finset.card_filter_powerset_card_le_eq_sum_choose, card_univ, Fintype.card_fin] at h1
  have h2 : ∑ i ∈ range r, (10 * r).choose i ≤ ∑ i ∈ range (r + 1), (10 * r).choose i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ r))
  have hpow : (10 ^ 10 : ℕ) ^ r ≤ (32 * 9 ^ 9) ^ r := Nat.pow_le_pow_left (by norm_num) r
  have h9pos : 0 < (9 ^ 9) ^ r := by positivity
  have hlhs : (∑ i ∈ range r, (10 * r).choose i) * (9 ^ 9) ^ r ≤
      (2 ^ (5 * r)) * (9 ^ 9) ^ r := by
    calc (∑ i ∈ range r, (10 * r).choose i) * (9 ^ 9) ^ r
        ≤ (∑ i ∈ range (r + 1), (10 * r).choose i) * 9 ^ (10 * r - r) := by
          have hsub : 10 * r - r = 9 * r := by omega
          rw [hsub, pow_mul]
          exact Nat.mul_le_mul_right _ h2
      _ ≤ (9 + 1) ^ (10 * r) := h1
      _ = (10 ^ 10) ^ r := by rw [show 9 + 1 = 10 by rfl, pow_mul]
      _ ≤ (32 * 9 ^ 9) ^ r := hpow
      _ = (2 ^ (5 * r)) * (9 ^ 9) ^ r := by
          rw [mul_pow, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
  exact Nat.le_of_mul_le_mul_right hlhs h9pos

private theorem two_rpow_neg_ge_one_sub {u : ℝ} (hu : 0 ≤ u) :
    1 - u ≤ (2 : ℝ) ^ (-u) := by
  have h1 : 1 - u * Real.log 2 ≤ Real.exp (-(u * Real.log 2)) := by
    have := Real.add_one_le_exp (-(u * Real.log 2))
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have := Real.log_le_log (by norm_num) h2e
    simpa [Real.log_exp] using this
  have hexp : Real.exp (-(u * Real.log 2)) = (2 : ℝ) ^ (-u) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [← hexp]
  nlinarith

/-- **Internal Claim inside `lem:shattered` (`depth-4.tex:526-528`)**: if `𝒜` is downward-closed
and `U ∈ ([n] choose 10r)` satisfies `|𝒜_U| ≥ 2^(10r - 10kr/(δn))`, then
`τ = Pr_{R ~ (U choose r)}[R ∈ 𝒜] ≥ 1 - 10kr/(δn) - 2^(-5r)`. -/
theorem good_subset_shatter_prob {r : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset (Fin n))}
    (hdown : IsLowerSet (𝒜 : Set (Finset (Fin n))))
    {U : Finset (Fin n)} (hU : #U = 10 * r) {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ)
    (hgood : (2 : ℝ) ^ ((10 * r : ℝ) - 10 * k * (r : ℝ) / (δ * (n : ℝ))) ≤
      (#(U.powerset.filter (· ∈ 𝒜)) : ℝ)) :
    1 - 10 * k * (r : ℝ) / (δ * (n : ℝ)) - (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤
      (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) := by
  classical
  set τ : ℝ := (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ)
  have hpart : #(U.powerset.filter (· ∈ 𝒜)) =
      ∑ i ∈ range (10 * r + 1), #((U.powersetCard i).filter (· ∈ 𝒜)) := by
    have hdisj : (range (10 * r + 1) : Set ℕ).PairwiseDisjoint
        (fun i => (U.powersetCard i).filter (· ∈ 𝒜)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hSi hSj
      have hi := (mem_powersetCard.mp (mem_filter.mp hSi).1).2
      have hj := (mem_powersetCard.mp (mem_filter.mp hSj).1).2
      exact hij (hi.symm.trans hj)
    rw [← card_biUnion hdisj]
    congr 1
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hSU, hSA⟩
      refine ⟨#S, ?_, ⟨hSU, rfl⟩, hSA⟩
      have := card_le_card hSU
      omega
    · rintro ⟨i, _, ⟨hSU, _⟩, hSA⟩
      exact ⟨hSU, hSA⟩
  have hsplit : ∑ i ∈ range (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) =
      (∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) +
      (∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)) := by
    have := Finset.sum_range_add_sum_Ico (f := fun i => (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ))
      (show r ≤ 10 * r + 1 by omega)
    exact this.symm
  have hlow : ∑ i ∈ range r, (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤ (2 : ℝ) ^ (5 * r) := by
    have h1 : ∑ i ∈ range r, #((U.powersetCard i).filter (· ∈ 𝒜)) ≤
        ∑ i ∈ range r, (10 * r).choose i := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc #((U.powersetCard i).filter (· ∈ 𝒜))
          ≤ #(U.powersetCard i) := card_filter_le _ _
        _ = (10 * r).choose i := by rw [card_powersetCard, hU]
    exact_mod_cast h1.trans (sum_choose_ten_mul_le r)
  have hhigh : ∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤
      τ * (2 : ℝ) ^ (10 * r) := by
    have hterm : ∀ i ∈ Ico r (10 * r + 1),
        (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) ≤ τ * ((10 * r).choose i : ℝ) := by
      intro i hi
      have hri : r ≤ i := (mem_Ico.mp hi).1
      have hiU : i ≤ #U := by rw [hU]; have := (mem_Ico.mp hi).2; omega
      have hanti := downward_closed_slice_density_anti hdown hri hiU
      rw [hU] at hanti
      have hpos : (0 : ℝ) < ((10 * r).choose i : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : i ≤ 10 * r)
      exact (div_le_iff₀ hpos).mp hanti
    calc ∑ i ∈ Ico r (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ)
        ≤ ∑ i ∈ Ico r (10 * r + 1), τ * ((10 * r).choose i : ℝ) := Finset.sum_le_sum hterm
      _ = τ * ∑ i ∈ Ico r (10 * r + 1), ((10 * r).choose i : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ τ * ∑ i ∈ range (10 * r + 1), ((10 * r).choose i : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro i hi
          exact mem_range.mpr (mem_Ico.mp hi).2
      _ = τ * (2 : ℝ) ^ (10 * r) := by
          congr 1
          exact_mod_cast Nat.sum_range_choose (10 * r)
  have hAU_le : (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) ≤
      (2 : ℝ) ^ (5 * r) + τ * (2 : ℝ) ^ (10 * r) := by
    have hpart_r : (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) =
        ∑ i ∈ range (10 * r + 1), (#((U.powersetCard i).filter (· ∈ 𝒜)) : ℝ) := by
      exact_mod_cast hpart
    rw [hpart_r, hsplit]
    linarith
  have h2_10r_pos : (0 : ℝ) < (2 : ℝ) ^ (10 * r) := by positivity
  have hdiv : (2 : ℝ) ^ (-(10 * k * (r : ℝ) / (δ * (n : ℝ)))) - (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤ τ := by
    have hcomb := hgood.trans hAU_le
    have hpow1 : (2 : ℝ) ^ ((10 * r : ℝ) - 10 * k * (r : ℝ) / (δ * (n : ℝ))) =
        (2 : ℝ) ^ (10 * r) * (2 : ℝ) ^ (-(10 * k * (r : ℝ) / (δ * (n : ℝ)))) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      norm_cast
    have hpow2 : (2 : ℝ) ^ (5 * r) = (2 : ℝ) ^ (10 * r) * (2 : ℝ) ^ (-(5 * (r : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (10 * r), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast (2 : ℝ) (5 * r)]
      congr 1
      push_cast
      ring
    rw [hpow1, hpow2] at hcomb
    nlinarith
  have hu_nonneg : 0 ≤ 10 * k * (r : ℝ) / (δ * (n : ℝ)) := by positivity
  linarith [two_rpow_neg_ge_one_sub hu_nonneg]

/-- Double-counting average over two-stage uniform sampling `U ~ ([n] choose 10r)`,
`R ~ (U choose r)`. -/
private theorem two_stage_subset_prob {r : ℕ} (h10r : 10 * r ≤ n)
    (𝒜 : Finset (Finset (Fin n))) :
    (#((univ.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / (n.choose r : ℝ) =
      (∑ U ∈ univ.powersetCard (10 * r),
        (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ)) /
        (n.choose (10 * r) : ℝ) := by
  classical
  have hrn : r ≤ n := by omega
  have hc1 : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hc2 : (0 : ℝ) < (n.choose (10 * r) : ℝ) := by exact_mod_cast Nat.choose_pos h10r
  have hc3 : (0 : ℝ) < ((10 * r).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- Double count pairs (U, R) with U ∈ powersetCard (10*r), R ∈ powersetCard r, R ⊆ U, R ∉ 𝒜.
  have hcount : ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
      #((U.powersetCard r).filter (· ∉ 𝒜)) =
      #((univ.powersetCard r).filter (· ∉ 𝒜)) * (n - r).choose (10 * r - r) := by
    have hlhs : ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
        #((U.powersetCard r).filter (· ∉ 𝒜)) =
        ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
          ∑ R ∈ (univ.powersetCard r).filter (· ∉ 𝒜), if R ⊆ U then 1 else 0 := by
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext R
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨hRU, hRc⟩, hRA⟩ => ⟨⟨⟨subset_univ _, hRc⟩, hRA⟩, hRU⟩,
        fun ⟨⟨⟨_, hRc⟩, hRA⟩, hRU⟩ => ⟨⟨hRU, hRc⟩, hRA⟩⟩
    rw [hlhs, Finset.sum_comm]
    have hinner : ∀ R ∈ (univ.powersetCard r).filter (· ∉ 𝒜),
        (∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r), if R ⊆ U then 1 else 0) =
          (n - r).choose (10 * r - r) := by
      intro R hR
      rw [← Finset.card_filter]
      have hRc : #R = r := (mem_powersetCard.mp (mem_filter.mp hR).1).2
      have hbij : #((univ.powersetCard (10 * r)).filter (R ⊆ ·)) =
          #(Rᶜ.powersetCard (10 * r - r)) := by
        refine Finset.card_bij (fun U _ => U \ R) ?_ ?_ ?_
        · intro U hU
          simp only [mem_filter, mem_powersetCard] at hU ⊢
          refine ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
          rw [card_sdiff_of_subset hU.2, hU.1.2, hRc]
        · intro U₁ hU₁ U₂ hU₂ heq
          have h1 : R ⊆ U₁ := (mem_filter.mp hU₁).2
          have h2 : R ⊆ U₂ := (mem_filter.mp hU₂).2
          rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
        · intro V hV
          rw [mem_powersetCard] at hV
          have hdisj : Disjoint R V := Finset.disjoint_left.mpr fun x hxR hxV =>
            (mem_compl.mp (hV.1 hxV)) hxR
          refine ⟨R ∪ V, ?_, union_sdiff_cancel_left hdisj⟩
          rw [mem_filter, mem_powersetCard]
          refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
          rw [card_union_of_disjoint hdisj, hRc, hV.2]; omega
      rw [hbij, card_powersetCard, card_compl, Fintype.card_fin, hRc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hchoose_mul : n.choose r * (n - r).choose (10 * r - r) =
      n.choose (10 * r) * (10 * r).choose r :=
    (Nat.choose_mul (n := n) (k := 10 * r) (s := r) (by omega)).symm
  have hcount_r : ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
      (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) =
      (#((univ.powersetCard r).filter (· ∉ 𝒜)) : ℝ) * ((n - r).choose (10 * r - r) : ℝ) := by
    exact_mod_cast hcount
  have hchoose_mul_r : (n.choose r : ℝ) * ((n - r).choose (10 * r - r) : ℝ) =
      (n.choose (10 * r) : ℝ) * ((10 * r).choose r : ℝ) := by exact_mod_cast hchoose_mul
  rw [← Finset.sum_div, hcount_r, div_div, div_eq_div_iff hc1.ne' (mul_ne_zero hc3.ne' hc2.ne')]
  calc (#((univ.powersetCard r).filter (· ∉ 𝒜)) : ℝ) *
        (((10 * r).choose r : ℝ) * (n.choose (10 * r) : ℝ))
      = (#((univ.powersetCard r).filter (· ∉ 𝒜)) : ℝ) *
          ((n.choose r : ℝ) * ((n - r).choose (10 * r - r) : ℝ)) := by
        rw [mul_comm ((10 * r).choose r : ℝ), ← hchoose_mul_r]
    _ = (#((univ.powersetCard r).filter (· ∉ 𝒜)) : ℝ) * ((n - r).choose (10 * r - r) : ℝ) *
          (n.choose r : ℝ) := by ring

/-- Core `10r ≤ n` case of `lem:shattered` giving `p ≤ 2 * √(10 k r / n) + 2^(-5r)`. -/
private theorem random_subset_not_shattered_core {r : ℕ} (hr : 1 ≤ r) (h10r : 10 * r ≤ n)
    (X : Finset (BitString n)) {k : ℝ} (hk : 0 < k)
    (hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) / (n.choose r : ℝ) ≤
      2 * Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let 𝒜 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset.filter (BitStringShatters X)
  have hdown : IsLowerSet (𝒜 : Set (Finset (Fin n))) := by
    intro S T hTS hS
    simp only [mem_coe, 𝒜, mem_filter, mem_powerset, subset_univ, true_and] at hS ⊢
    exact hS.subset hTS
  have hXne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hX0
    rw [hX0, card_empty, Nat.cast_zero, zero_div] at hden
    have : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
    linarith
  have hAcard : (#X : ℝ) ≤ (#𝒜 : ℝ) := by exact_mod_cast pajor_shattered_card_ge X
  have hAne : 𝒜.Nonempty := card_pos.mp (by
    have := hXne.card_pos
    exact_mod_cast (show (0 : ℝ) < (#𝒜 : ℝ) by
      have : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast this
      linarith))
  -- Map 𝒜 to BitString n via supportEquiv.symm.
  let 𝒜_bits : Finset (BitString n) := 𝒜.image supportEquiv.symm
  have hAbits_card : #𝒜_bits = #𝒜 := Finset.card_image_of_injective 𝒜 supportEquiv.symm.injective
  have hAbits_ne : 𝒜_bits.Nonempty := hAne.image _
  set P := uniformOfFinset 𝒜_bits hAbits_ne
  have hH_ge : (n : ℝ) - k ≤ entropy P := by
    rw [entropy_uniformOfFinset 𝒜_bits hAbits_ne, hAbits_card]
    have hmul : (2 : ℝ) ^ ((n : ℝ) - k) ≤ (#𝒜 : ℝ) := by
      have h1 : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n ≤ (#X : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hden
      have h2 : (2 : ℝ) ^ ((n : ℝ) - k) = (2 : ℝ) ^ (-k) * (2 : ℝ) ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_comm]
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmul
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  set δ : ℝ := Real.sqrt (10 * k * (r : ℝ) / (n : ℝ))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hdef := entropy_deficiency_reduction h10r P hH_ge hδ
  -- Every U with H(P_U) ≥ 10r - 10kr/(δn) is good for 𝒜.
  let isGood (U : Finset (Fin n)) : Prop :=
    (2 : ℝ) ^ ((10 * r : ℝ) - 10 * k * (r : ℝ) / (δ * (n : ℝ))) ≤
      (#(U.powerset.filter (· ∈ 𝒜)) : ℝ)
  have hgood_of_ent : ∀ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
      ((10 * r : ℕ) : ℝ) - k * ((10 * r : ℕ) : ℝ) / (δ * (n : ℝ)) ≤ entropy (P.map U.restrict) →
      isGood U := by
    intro U _ hUent
    -- Support of P.map U.restrict injects into U.powerset.filter (· ∈ 𝒜).
    have hsupp_card : #(𝒜_bits.image U.restrict) ≤ #(U.powerset.filter (· ∈ 𝒜)) := by
      refine Finset.card_le_card_of_injOn (fun f => U.filter fun i =>
          if hi : i ∈ U then f ⟨i, hi⟩ = true else False) ?_ ?_
      · intro f hf
        simp only [mem_coe, mem_image, 𝒜_bits] at hf
        obtain ⟨x, ⟨A, hA, rfl⟩, rfl⟩ := hf
        simp only [mem_coe, mem_filter, mem_powerset]
        have heq : (U.filter fun i => if hi : i ∈ U then
            U.restrict (supportEquiv.symm A) ⟨i, hi⟩ = true else False) = A ∩ U := by
          ext i
          by_cases hi : i ∈ U
          · simp [hi, Finset.restrict]
          · simp [hi]
        rw [heq]
        exact ⟨inter_subset_right, hdown inter_subset_left hA⟩
      · intro f₁ _ f₂ _ heq
        dsimp only at heq
        funext ⟨i, hi⟩
        have hmem : i ∈ (U.filter fun j => if hj : j ∈ U then f₁ ⟨j, hj⟩ = true else False) ↔
            i ∈ (U.filter fun j => if hj : j ∈ U then f₂ ⟨j, hj⟩ = true else False) := by
          rw [heq]
        simp only [mem_filter, hi, true_and] at hmem
        have hmem' : f₁ ⟨i, hi⟩ = true ↔ f₂ ⟨i, hi⟩ = true := by
          simpa [dite_eq_left, hi] using hmem
        cases h1 : f₁ ⟨i, hi⟩ <;> cases h2 : f₂ ⟨i, hi⟩ <;> simp_all
    have hsupp_sub :
        (P.map U.restrict).support ⊆ ((𝒜_bits.image U.restrict) : Set (↥U → Bool)) := by
      intro f hf
      rw [PMF.mem_support_map_iff] at hf
      obtain ⟨x, hxP, rfl⟩ := hf
      exact mem_coe.mpr (mem_image_of_mem _ ((mem_support_uniformOfFinset_iff hAbits_ne x).mp hxP))
    have hlog_le : entropy (P.map U.restrict) ≤ Real.logb 2 #(U.powerset.filter (· ∈ 𝒜)) := by
      have h1 := entropy_le_logb_card_of_support_subset (P.map U.restrict) hsupp_sub
      have hpos : (0 : ℝ) < (#(𝒜_bits.image U.restrict) : ℝ) := by
        exact_mod_cast (hAbits_ne.image U.restrict).card_pos
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos
        (show (#(𝒜_bits.image U.restrict) : ℝ) ≤ (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) by
          exact_mod_cast hsupp_card)
      exact h1.trans h2
    have hle_log : (10 * r : ℝ) - 10 * k * (r : ℝ) / (δ * (n : ℝ)) ≤
        Real.logb 2 #(U.powerset.filter (· ∈ 𝒜)) := by
      have hrew : ((10 * r : ℕ) : ℝ) - k * ((10 * r : ℕ) : ℝ) / (δ * (n : ℝ)) =
          (10 * r : ℝ) - 10 * k * (r : ℝ) / (δ * (n : ℝ)) := by
        push_cast; ring
      linarith
    have hpos_filt : (0 : ℝ) < (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) := by
      have h1 : (0 : ℝ) < (#(𝒜_bits.image U.restrict) : ℝ) := by
        exact_mod_cast (hAbits_ne.image U.restrict).card_pos
      have h2 : (#(𝒜_bits.image U.restrict) : ℝ) ≤ (#(U.powerset.filter (· ∈ 𝒜)) : ℝ) := by
        exact_mod_cast hsupp_card
      linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_log
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos_filt] at hrpow
  have hgood_prob : 1 - δ ≤ (#((univ.powersetCard (10 * r)).filter isGood) : ℝ) /
      (n.choose (10 * r) : ℝ) := by
    refine hdef.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact_mod_cast card_le_card fun U hU => by
      simp only [mem_filter] at hU ⊢
      exact ⟨hU.1, hgood_of_ent U hU.1 hU.2⟩
  -- Rewrite the target failure probability using two-stage sampling.
  have hfilt_eq : (univ.powersetCard r).filter (fun R => ¬BitStringShatters X R) =
      (univ.powersetCard r).filter (· ∉ 𝒜) := by
    ext R
    simp [𝒜]
  rw [hfilt_eq, two_stage_subset_prob h10r 𝒜]
  have hsum_bound : ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
      (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) ≤
      (#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) +
      (n.choose (10 * r) : ℝ) *
        (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ)))) := by
    have hpt : ∀ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
        (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) ≤
          (if ¬isGood U then (1 : ℝ) else 0) +
          (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ)))) := by
      intro U hU
      have hUc : #U = 10 * r := (mem_powersetCard.mp hU).2
      have hc_pos : (0 : ℝ) < ((10 * r).choose r : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : r ≤ 10 * r)
      by_cases hg : isGood U
      · simp only [hg, not_true_eq_false, ↓reduceIte, zero_add]
        have hτ := good_subset_shatter_prob hr hdown hUc hk.le hδ hg
        have hcomp : (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) +
            (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) = ((10 * r).choose r : ℝ) := by
          have h1 := Finset.card_filter_add_card_filter_not
            (s := U.powersetCard r) (p := (· ∈ 𝒜))
          rw [card_powersetCard, hUc] at h1
          exact_mod_cast h1
        have hcompl_div : (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) =
            1 - (#((U.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) := by
          field_simp [hc_pos.ne']
          linarith
        linarith
      · simp only [hg, not_false_eq_true, ↓reduceIte]
        have hle1 : (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ) ≤ 1 := by
          rw [div_le_one hc_pos]
          have : #((U.powersetCard r).filter (· ∉ 𝒜)) ≤ #(U.powersetCard r) := card_filter_le _ _
          rw [card_powersetCard, hUc] at this
          exact_mod_cast this
        have hnonneg : 0 ≤ 10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))) := by
          positivity
        linarith
    calc ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
          (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ)
        ≤ ∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
            ((if ¬isGood U then (1 : ℝ) else 0) +
              (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))))) :=
          Finset.sum_le_sum hpt
      _ = (#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) +
            (n.choose (10 * r) : ℝ) *
              (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ)))) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, card_powersetCard,
            card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc10_pos : (0 : ℝ) < (n.choose (10 * r) : ℝ) := by exact_mod_cast Nat.choose_pos h10r
  have hbad_prob : (#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) /
      (n.choose (10 * r) : ℝ) ≤ δ := by
    have hadd : (#((univ.powersetCard (10 * r)).filter isGood) : ℝ) +
        (#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) =
        (n.choose (10 * r) : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (Fin n)).powersetCard (10 * r)) (p := isGood)
      rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    rw [div_le_iff₀ hc10_pos]
    have hgood' := (le_div_iff₀ hc10_pos).mp hgood_prob
    linarith
  have hδ_eq : 10 * k * (r : ℝ) / (δ * (n : ℝ)) = δ := by
    have hsq : δ * δ = 10 * k * (r : ℝ) / (n : ℝ) := Real.mul_self_sqrt (by positivity)
    field_simp [hδ.ne', hn_pos.ne']
    have := (eq_div_iff hn_pos.ne').mp hsq
    linarith
  calc (∑ U ∈ (univ : Finset (Fin n)).powersetCard (10 * r),
        (#((U.powersetCard r).filter (· ∉ 𝒜)) : ℝ) / ((10 * r).choose r : ℝ)) /
        (n.choose (10 * r) : ℝ)
      ≤ ((#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) +
          (n.choose (10 * r) : ℝ) *
            (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))))) /
          (n.choose (10 * r) : ℝ) := div_le_div_of_nonneg_right hsum_bound hc10_pos.le
    _ = (#((univ.powersetCard (10 * r)).filter (fun U => ¬isGood U)) : ℝ) /
          (n.choose (10 * r) : ℝ) +
          (10 * k * (r : ℝ) / (δ * (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ)))) := by
        field_simp [hc10_pos.ne']
    _ ≤ δ + (δ + (2 : ℝ) ^ (-(5 * (r : ℝ)))) := by linarith
    _ = 2 * Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))) := by
        simp only [δ]; ring

private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

private theorem logb_two_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hln_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hxpos.le]; ring
    linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

/-- **Lemma (`lem:shattered`, `depth-4.tex:505-512`)**: if `X ⊆ {0, 1}^n` has density
`|X| / 2^n ≥ 2^(-k)` with `k = 0 ∨ 1 ≤ k`, then for any `1 ≤ r ≤ n`,
`Pr_{R ~ ([n] choose r)}[X does not shatter R] ≤ 10 * (k * r / n)^(1/4)`. -/
theorem random_subset_not_shattered_le {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (X : Finset (BitString n)) {k : ℝ} (hk : k = 0 ∨ 1 ≤ k)
    (hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) / (n.choose r : ℝ) ≤
      10 * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le hr hrn
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hc_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  -- Handle k = 0: X = univ, so every R is shattered.
  rcases hk with rfl | hk1
  · have hXuniv : X = univ := by
      have hcard : #X = 2 ^ n := by
        have h1 : (2 : ℝ) ^ n ≤ (#X : ℝ) := by
          simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hden
        have h2 : #X ≤ 2 ^ n := by
          have := card_le_univ X
          simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
        exact le_antisymm h2 (by exact_mod_cast h1)
      exact Finset.eq_univ_of_card X
        (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard)
    have hempty : (univ.powersetCard r).filter (fun R => ¬BitStringShatters X R) = ∅ := by
      refine filter_eq_empty_iff.mpr fun R _ => ?_
      rw [not_not, bitStringShatters_iff_surj]
      intro b
      refine ⟨fun i => if hi : i ∈ R then b ⟨i, hi⟩ else false, hXuniv ▸ mem_univ _, ?_⟩
      funext ⟨i, hi⟩
      simp [Finset.restrict, hi]
    simp [hempty]
  -- Now 1 ≤ k. If k * r / n ≥ 1 / 16, the RHS is ≥ 10 / 2 = 5 ≥ 1 ≥ LHS.
  have hprob_le_one :
      (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
        (n.choose r : ℝ) ≤ 1 := by
    rw [div_le_one hc_pos]
    have := card_filter_le ((univ : Finset (Fin n)).powersetCard r)
      (fun R => ¬BitStringShatters X R)
    rw [card_powersetCard, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  by_cases hbig : (1 : ℝ) / 16 ≤ k * (r : ℝ) / (n : ℝ)
  · have hq : (1 : ℝ) / 2 ≤ (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 : ((1 : ℝ) / 16) ^ ((1 : ℝ) / 4) ≤ (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
      have h2 : ((1 : ℝ) / 16 : ℝ) ^ ((1 : ℝ) / 4) = 1 / 2 := by
        rw [show (1 : ℝ) / 16 = ((1 : ℝ) / 2) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    linarith
  push Not at hbig
  -- Since k ≥ 1 and k * r / n < 1 / 16, we have 16 * r < n (so 10 * r ≤ n and n ≥ 16).
  have h16r_lt : 16 * (r : ℝ) < (n : ℝ) := by
    have h1 := (div_lt_iff₀ hn_real).mp hbig
    nlinarith
  have h10r : 10 * r ≤ n := by
    have : 10 * (r : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnk_gt : (16 : ℝ) < (n : ℝ) / k := by
    have hk_pos : 0 < k := by linarith
    rw [lt_div_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hn_real).mp hbig
    nlinarith
  -- Case split on r ≥ 0.1 * log₂(n / k) vs r < 0.1 * log₂(n / k).
  by_cases hcase : (1 : ℝ) / 10 * Real.logb 2 ((n : ℝ) / k) ≤ (r : ℝ)
  · -- Case 1: 2^(-5r) ≤ √(k / n) ≤ √(10 k r / n).
    have hcore := random_subset_not_shattered_core hr h10r X (by linarith) hden
    have h5r : (1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k) ≤ 5 * (r : ℝ) := by linarith
    have h2_5r : (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤ Real.sqrt (k / (n : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-(5 * (r : ℝ))) ≤
          (2 : ℝ) ^ (-((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2' : (2 : ℝ) ^ (-((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k))) =
          Real.sqrt (k / (n : ℝ)) := by
        have hnk_pos : 0 < (n : ℝ) / k := by positivity
        rw [show -((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k)) =
            Real.logb 2 ((n : ℝ) / k) * (-((1 : ℝ) / 2)) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hnk_pos,
          Real.rpow_neg hnk_pos.le, ← Real.inv_rpow hnk_pos.le,
          inv_div, ← Real.sqrt_eq_rpow]
      linarith
    have hsqrt_le : Real.sqrt (k / (n : ℝ)) ≤ Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff_of_pos_right hn_real]
      nlinarith
    have hsqrt_to_q : Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) ≤
        Real.sqrt 10 * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have hkrn_le1 : k * (r : ℝ) / (n : ℝ) ≤ 1 := by linarith
      have hkrn_nn : 0 ≤ k * (r : ℝ) / (n : ℝ) := by positivity
      rw [show 10 * k * (r : ℝ) / (n : ℝ) = 10 * (k * (r : ℝ) / (n : ℝ)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 10)
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hkrn_nn hkrn_le1 (by norm_num) (by norm_num)
    have h3sqrt10 : 3 * Real.sqrt 10 ≤ 10 := by
      have hsq : (3 * Real.sqrt 10) ^ 2 ≤ (10 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 10]
    have hq_nn : 0 ≤ (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
    calc (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r : ℝ)
        ≤ 2 * Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r : ℝ))) := hcore
      _ ≤ 3 * Real.sqrt (10 * k * (r : ℝ) / (n : ℝ)) := by linarith
      _ ≤ 3 * (Real.sqrt 10 * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4)) := by linarith
      _ = (3 * Real.sqrt 10) * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ 10 * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right h3sqrt10 hq_nn
  · -- Case 2: r < 0.1 * log₂(n / k). Lift to r' = ⌈0.1 * log₂(n / k)⌉₊.
    push Not at hcase
    set r' : ℕ := ⌈(1 : ℝ) / 10 * Real.logb 2 ((n : ℝ) / k)⌉₊
    have hr_le_r' : r ≤ r' := by
      exact_mod_cast (show (r : ℝ) ≤ (r' : ℝ) from hcase.le.trans (Nat.le_ceil _))
    have hr'_ge_log : (1 : ℝ) / 10 * Real.logb 2 ((n : ℝ) / k) ≤ (r' : ℝ) := Nat.le_ceil _
    have hr'_pos : 1 ≤ r' := hr.trans hr_le_r'
    have hr'_lt : (r' : ℝ) < (1 : ℝ) / 10 * Real.logb 2 ((n : ℝ) / k) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hr'_le_2 : (r' : ℝ) ≤ (1 : ℝ) / 5 * Real.logb 2 ((n : ℝ) / k) := by linarith
    -- Verify 10 * r' ≤ n (using 2 * log₂(n / k) ≤ 2 * log₂ n ≤ n for n ≥ 16).
    have h10r' : 10 * r' ≤ n := by
      have hlog_le : Real.logb 2 ((n : ℝ) / k) ≤ Real.logb 2 (n : ℝ) := by
        refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        exact div_le_self hn_real.le hk1
      have h2log_le : 2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
        have hn16 : (16 : ℝ) ≤ (n : ℝ) := by nlinarith
        have hln : Real.log (n : ℝ) ≤ (n : ℝ) / 8 + 3 * Real.log 2 - 1 := by
          have h1 : Real.log ((n : ℝ) / 8) ≤ (n : ℝ) / 8 - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div hn_real.ne' (by norm_num)] at h1
          have hlog8 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
            norm_num
          linarith
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
        rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith
      have h10_r : (10 * r' : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h10_r
    -- By downward-closed slice monotonicity, failure prob at r ≤ failure prob at r'.
    let 𝒜 : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset.filter (BitStringShatters X)
    have hdown : IsLowerSet (𝒜 : Set (Finset (Fin n))) := fun S T hTS hS => by
      simp only [mem_coe, 𝒜, mem_filter, mem_powerset, subset_univ, true_and] at hS ⊢
      exact hS.subset hTS
    have hmono := downward_closed_slice_density_anti hdown hr_le_r'
      (show r' ≤ #(univ : Finset (Fin n)) by rw [card_univ, Fintype.card_fin]; omega)
    simp only [card_univ, Fintype.card_fin] at hmono
    have hfail_le :
        (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r : ℝ) ≤
        (#((univ.powersetCard r').filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r' : ℝ) := by
      have hc' : (0 : ℝ) < (n.choose r' : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hcomp_r : (#((univ.powersetCard r).filter (· ∈ 𝒜)) : ℝ) +
          (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) =
          (n.choose r : ℝ) := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n)).powersetCard r) (p := BitStringShatters X)
        have h2 : (univ.powersetCard r).filter (· ∈ 𝒜) =
            (univ.powersetCard r).filter (BitStringShatters X) := by
          ext R; simp [𝒜]
        rw [← h2, card_powersetCard, card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hcomp_r' : (#((univ.powersetCard r').filter (· ∈ 𝒜)) : ℝ) +
          (#((univ.powersetCard r').filter (fun R => ¬BitStringShatters X R)) : ℝ) =
          (n.choose r' : ℝ) := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (Fin n)).powersetCard r') (p := BitStringShatters X)
        have h2 : (univ.powersetCard r').filter (· ∈ 𝒜) =
            (univ.powersetCard r').filter (BitStringShatters X) := by
          ext R; simp [𝒜]
        rw [← h2, card_powersetCard, card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hrew1 : (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r : ℝ) =
          1 - (#((univ.powersetCard r).filter (· ∈ 𝒜)) : ℝ) / (n.choose r : ℝ) := by
        field_simp [hc_pos.ne']; linarith
      have hrew2 : (#((univ.powersetCard r').filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r' : ℝ) =
          1 - (#((univ.powersetCard r').filter (· ∈ 𝒜)) : ℝ) / (n.choose r' : ℝ) := by
        field_simp [hc'.ne']; linarith
      linarith
    -- Apply core bound at r' (which is in Case 1!).
    have hcore' := random_subset_not_shattered_core hr'_pos h10r' X (by linarith) hden
    have h2_5r' : (2 : ℝ) ^ (-(5 * (r' : ℝ))) ≤ Real.sqrt (k / (n : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-(5 * (r' : ℝ))) ≤
          (2 : ℝ) ^ (-((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hnk_pos : 0 < (n : ℝ) / k := by positivity
      have h2 : (2 : ℝ) ^ (-((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k))) =
          Real.sqrt (k / (n : ℝ)) := by
        rw [show -((1 : ℝ) / 2 * Real.logb 2 ((n : ℝ) / k)) =
            Real.logb 2 ((n : ℝ) / k) * (-((1 : ℝ) / 2)) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hnk_pos,
          Real.rpow_neg hnk_pos.le, ← Real.inv_rpow hnk_pos.le,
          inv_div, ← Real.sqrt_eq_rpow]
      linarith
    have hsqrt_r' : Real.sqrt (k / (n : ℝ)) ≤ Real.sqrt (10 * k * (r' : ℝ) / (n : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff_of_pos_right hn_real]
      have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pos
      nlinarith
    -- Bound 10 * k * r' / n ≤ 2 * (k / n) * log₂(n / k) ≤ 8 * √(k / n).
    have hlog_bound : 10 * k * (r' : ℝ) / (n : ℝ) ≤ 8 * Real.sqrt (k / (n : ℝ)) := by
      have h1 : 10 * k * (r' : ℝ) / (n : ℝ) ≤
          2 * (k / (n : ℝ)) * Real.logb 2 ((n : ℝ) / k) := by
        have hmul := mul_le_mul_of_nonneg_left hr'_le_2 (by positivity : 0 ≤ 10 * k / (n : ℝ))
        have heq1 : 10 * k / (n : ℝ) * (r' : ℝ) = 10 * k * (r' : ℝ) / (n : ℝ) := by ring
        have heq2 : 10 * k / (n : ℝ) * ((1 : ℝ) / 5 * Real.logb 2 ((n : ℝ) / k)) =
            2 * (k / (n : ℝ)) * Real.logb 2 ((n : ℝ) / k) := by ring
        linarith
      have h2 := logb_two_le_four_sqrt (show (1 : ℝ) ≤ (n : ℝ) / k by linarith)
      have h3 : (k / (n : ℝ)) * Real.sqrt ((n : ℝ) / k) = Real.sqrt (k / (n : ℝ)) := by
        have hsq :
            ((k / (n : ℝ)) * Real.sqrt ((n : ℝ) / k)) ^ 2 = (Real.sqrt (k / (n : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hn_real.ne', (by linarith : k ≠ 0)]
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      have h4 : 2 * (k / (n : ℝ)) * Real.logb 2 ((n : ℝ) / k) ≤
          2 * (k / (n : ℝ)) * (4 * Real.sqrt ((n : ℝ) / k)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hsqrt_final : Real.sqrt (10 * k * (r' : ℝ) / (n : ℝ)) ≤
        Real.sqrt 8 * (k / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.sqrt (10 * k * (r' : ℝ) / (n : ℝ)) ≤
          Real.sqrt (8 * Real.sqrt (k / (n : ℝ))) := Real.sqrt_le_sqrt hlog_bound
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)] at h1
      have h2 : Real.sqrt (Real.sqrt (k / (n : ℝ))) = (k / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have h3sqrt8 : 3 * Real.sqrt 8 ≤ 10 := by
      have hsq : (3 * Real.sqrt 8) ^ 2 ≤ (10 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 8]
    have hkn_le_krn : (k / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_div_iff_of_pos_right hn_real]
      nlinarith
    calc (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r : ℝ)
        ≤ (#((univ.powersetCard r').filter (fun R => ¬BitStringShatters X R)) : ℝ) /
            (n.choose r' : ℝ) := hfail_le
      _ ≤ 2 * Real.sqrt (10 * k * (r' : ℝ) / (n : ℝ)) + (2 : ℝ) ^ (-(5 * (r' : ℝ))) := hcore'
      _ ≤ 3 * Real.sqrt (10 * k * (r' : ℝ) / (n : ℝ)) := by linarith
      _ ≤ 3 * (Real.sqrt 8 * (k / (n : ℝ)) ^ ((1 : ℝ) / 4)) := by linarith
      _ = (3 * Real.sqrt 8) * (k / (n : ℝ)) ^ ((1 : ℝ) / 4) := by ring
      _ ≤ 10 * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
          have h1 := mul_le_mul_of_nonneg_right h3sqrt8
            (by positivity : 0 ≤ (k / (n : ℝ)) ^ ((1 : ℝ) / 4))
          have h2 := mul_le_mul_of_nonneg_left hkn_le_krn (by norm_num : (0 : ℝ) ≤ 10)
          linarith

/-- Integer-`k` specialization of **Lemma (`lem:shattered`, `depth-4.tex:505-512`)**: holds for
all `k : ℕ` without any side condition on `k`. -/
theorem random_subset_not_shattered_le_nat {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (X : Finset (BitString n)) (k : ℕ)
    (hden : (2 : ℝ) ^ (-(k : ℝ)) ≤ (#X : ℝ) / (2 : ℝ) ^ n) :
    (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) / (n.choose r : ℝ) ≤
      10 * ((k : ℝ) * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  refine random_subset_not_shattered_le hr hrn X ?_ hden
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left; simp
  · right; exact_mod_cast hk

/-- Counterexample witness (`## Formalization Notes`): if `k` in `lem:shattered`
(`depth-4.tex:505-512`) is allowed to take arbitrary positive real values `k ∈ (0, 1)`, then
taking `X = {0, 1}^n \ {0^n}`, `r = n`, and `k = -log₂(1 - 2^(-n))` yields failure probability `1`
while `(k * r / n)^(1/4) → 0` as `n → ∞`, violating `O(k r / n)^(1/4)` for every constant `C`. -/
theorem random_subset_not_shattered_counterexample_small_k (C : ℝ) :
    ∃ (n r : ℕ) (X : Finset (BitString n)) (k : ℝ),
      1 ≤ r ∧ r ≤ n ∧ 0 < k ∧ k < 1 ∧
      (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n ∧
      C * (k * (r : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) <
        (#((univ.powersetCard r).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
          (n.choose r : ℝ) := by
  classical
  -- Choose n ≥ 2 large enough that C * (2 * 2^(-n))^(1/4) < 1.
  let M : ℕ := max 2 (Nat.ceil (max C 1 ^ 4 * 4))
  let n : ℕ := M + 2
  let zeroStr : BitString n := fun _ => false
  let X : Finset (BitString n) := univ.erase zeroStr
  have h2n_ge : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hfrac_pos : 0 < (1 : ℝ) - (2 : ℝ) ^ (-(n : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  let k : ℝ := -Real.logb 2 (1 - (2 : ℝ) ^ (-(n : ℝ)))
  have hXcard : (#X : ℝ) / (2 : ℝ) ^ n = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
    have h1 : #X = 2 ^ n - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div,
      div_self (by positivity), one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  have hden : (2 : ℝ) ^ (-k) ≤ (#X : ℝ) / (2 : ℝ) ^ n := by
    rw [hXcard]
    simp only [k, neg_neg]
    rw [Real.rpow_logb (by norm_num) (by norm_num) hfrac_pos]
  have hk_pos : 0 < k := by
    have hlt1 : 1 - (2 : ℝ) ^ (-(n : ℝ)) < 1 := by
      have : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
      linarith
    have hlog_neg : Real.logb 2 (1 - (2 : ℝ) ^ (-(n : ℝ))) < 0 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hfrac_pos, Real.rpow_zero]
      exact hlt1
    linarith
  -- Upper bound k ≤ 2 * 2^(-n) using -ln(1 - u) ≤ 2 u for 0 ≤ u ≤ 1/2.
  have hk_le : k ≤ 4 * (2 : ℝ) ^ (-(n : ℝ)) := by
    have hu0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    have hu : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by linarith
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hln : -Real.log (1 - (2 : ℝ) ^ (-(n : ℝ))) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
      have h1 : Real.log ((1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹) ≤
          (1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hfrac_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - (2 : ℝ) ^ (-(n : ℝ)))⁻¹ - 1 ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hfrac_pos]
        nlinarith
      linarith
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
    simp only [k, Real.logb, ← neg_div]
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hk_lt1 : k < 1 := by
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hu : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  -- For r = n, univ is NOT shattered by X since zeroStr ∉ X.
  have hnot_shat : ¬BitStringShatters X (univ : Finset (Fin n)) := by
    rw [bitStringShatters_iff_surj]
    push Not
    refine ⟨fun _ => false, fun x hx heq => ?_⟩
    have hxz : x = zeroStr := funext fun i => congrFun heq ⟨i, mem_univ i⟩
    subst hxz
    exact (mem_erase.mp hx).1 rfl
  have hprob_eq_one :
      (#((univ.powersetCard n).filter (fun R => ¬BitStringShatters X R)) : ℝ) /
        (n.choose n : ℝ) = 1 := by
    have hf : (univ.powersetCard n).filter (fun R => ¬BitStringShatters X R) = {univ} := by
      ext R
      simp only [mem_filter, mem_powersetCard, mem_singleton]
      constructor
      · rintro ⟨⟨_, hRc⟩, _⟩
        exact Finset.eq_univ_of_card R (by simpa using hRc)
      · rintro rfl
        exact ⟨⟨subset_univ _, by simp⟩, hnot_shat⟩
    rw [hf, card_singleton, Nat.choose_self, Nat.cast_one, div_one]
  refine ⟨n, n, X, k, by omega, le_rfl, hk_pos, hk_lt1, hden, ?_⟩
  rw [hprob_eq_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [mul_div_cancel_right₀ _ hn_pos.ne']
  -- Show C * k^(1/4) < 1.
  have h2n_gt : (max C 1) ^ 4 * 4 < (2 : ℝ) ^ n := by
    have hM_ge : (max C 1) ^ 4 * 4 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hpow : (M + 2 : ℝ) < (2 : ℝ) ^ (M + 2) := by
      have hnat : M + 2 < 2 ^ (M + 2) := Nat.lt_two_pow_self
      exact_mod_cast hnat
    linarith
  have hk_small : k < ((max C 1) ^ 4)⁻¹ := by
    have h1 : 4 * (2 : ℝ) ^ (-(n : ℝ)) < ((max C 1) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_lt_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < (max C 1) ^ 4 := by positivity
      rw [inv_mul_eq_div, lt_div_iff₀ hpos] at *
      linarith
    linarith
  have hkrpow : k ^ ((1 : ℝ) / 4) < (max C 1)⁻¹ := by
    have h1 : k ^ ((1 : ℝ) / 4) < (((max C 1) ^ 4)⁻¹) ^ ((1 : ℝ) / 4) :=
      Real.rpow_lt_rpow hk_pos.le hk_small (by norm_num)
    have h2 : (((max C 1) ^ 4)⁻¹) ^ ((1 : ℝ) / 4) = (max C 1)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (max C 1) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  calc C * k ^ ((1 : ℝ) / 4)
      ≤ max C 1 * k ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ < max C 1 * (max C 1)⁻¹ := mul_lt_mul_of_pos_left hkrpow hmax_pos
    _ = 1 := mul_inv_cancel₀ hmax_pos.ne'

end RandomShattering

end Papers.arxiv_2304_02555
