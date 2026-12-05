module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v1), https://arxiv.org/abs/2307.12028v1, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12028.AppendixCongestion
public import Papers.arxiv_2307_12028.AppendixRegularityReduction

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sparse Regularity Inheritance in Binomial Random Graphs

This module proves Lemma A.3 (`\label{lem:regularity-inheritance}`,
`main.tex`, lines 670–714 and 809–820), establishing the
exponential-rate `N ^ (-Θ(N p ^ (Δ - 2)))` sparse regularity inheritance bound for binomial random
graphs `G(N, p)` under standard Lean axioms together with the Gerke–Kohayakawa–Rödl–Steger (2007)
sparse lower-regularity inheritance megatheorem:

1. **Bipartite Chernoff / Bernoulli conditioning helpers and regime `1 < α`**:
   `exists_eta_regularity_inheritance_of_one_lt_alpha`.
2. **Fixed-size union bound (Prop. 17) and general-size step (Prop. 15) for `0 < α ≤ 1`**:
   conditioning on `G[Yh, Zh]` edge counts and applying GKRS inheritance across `X₀ ⊆ X'`.
3. **Iterated parameter chain and master Lemma A.3**:
   `exists_eta_regularity_inheritance`, `exists_regularity_inheritance_prob_ge`,
   `exists_eta_regularity_inheritance_induce`, and `exists_regularity_inheritance_prob_ge_induce`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Bernoulli Conditioning, Bipartite Chernoff Bounds, and Regime `1 < α` -/

private lemma sum_bernoulliWeight_inter_eq {α : Type*} [DecidableEq α] (p : ℝ)
    {E F B : Finset α} (hFE : F ⊆ E) (hBF : B ⊆ F) :
    ∑ A ∈ E.powerset with A ∩ F = B, Finset.bernoulliWeight p E A =
      Finset.bernoulliWeight p F B := by
  have hpart : ∀ A : Finset α, (A ∩ F) ∪ (A \ F) = A := fun A ↦ by
    ext x; by_cases hx : x ∈ F <;> simp
  have hbij : ∑ A ∈ E.powerset with A ∩ F = B, Finset.bernoulliWeight p E A =
      ∑ C ∈ (E \ F).powerset, Finset.bernoulliWeight p E (B ∪ C) := by
    refine sum_bij (fun A _ ↦ A \ F)
      (fun A hA ↦ mem_powerset.mpr
        (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hA).1) Subset.rfl))
      (fun A₁ hA₁ A₂ hA₂ hEq ↦ by
        rw [← hpart A₁, (mem_filter.mp hA₁).2, hEq, ← (mem_filter.mp hA₂).2, hpart])
      (fun C hC ↦ ?_) (fun A hA ↦ by rw [← (mem_filter.mp hA).2, hpart])
    have hCF : Disjoint C F := Disjoint.mono_left (mem_powerset.mp hC) disjoint_sdiff_self_left
    exact ⟨B ∪ C, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hBF.trans hFE)
      ((mem_powerset.mp hC).trans sdiff_subset)), by rw [union_inter_distrib_right,
        inter_eq_left.mpr hBF, disjoint_iff_inter_eq_empty.mp hCF, union_empty]⟩,
      by rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hBF, empty_union,
        sdiff_eq_self_of_disjoint hCF]⟩
  have hfactor : ∀ C ∈ (E \ F).powerset, Finset.bernoulliWeight p E (B ∪ C) =
      Finset.bernoulliWeight p F B * Finset.bernoulliWeight p (E \ F) C := fun C hC ↦ by
    have hCE : C ⊆ E \ F := mem_powerset.mp hC
    have hsdiff : E \ (B ∪ C) = (F \ B) ∪ ((E \ F) \ C) := by
      ext e; by_cases heF : e ∈ F
      · simp [heF, hFE heF, show e ∉ C from fun h ↦ (mem_sdiff.mp (hCE h)).2 heF]
      · simp [heF, show e ∉ B from fun h ↦ heF (hBF h)]
    rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
      card_union_of_disjoint (Disjoint.mono hBF hCE disjoint_sdiff_self_right), hsdiff,
      card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset disjoint_sdiff_self_right),
      pow_add, pow_add]; ring
  rw [hbij, sum_congr rfl hfactor, ← mul_sum, Finset.sum_bernoulliWeight_powerset, mul_one]

private lemma sum_bernoulliWeight_inter_and_subset_eq {α : Type*} [DecidableEq α] (p : ℝ)
    {E₀ F₁ B₁ B₂ : Finset α} (hF₁ : F₁ ⊆ E₀) (hB₂ : B₂ ⊆ E₀)
    (hd : Disjoint F₁ B₂) (hB₁ : B₁ ⊆ F₁) :
    ∑ A ∈ E₀.powerset with A ∩ F₁ = B₁ ∧ B₂ ⊆ A, Finset.bernoulliWeight p E₀ A =
      Finset.bernoulliWeight p F₁ B₁ * p ^ #B₂ := by
  have hfilt : {A ∈ E₀.powerset | A ∩ F₁ = B₁ ∧ B₂ ⊆ A} =
      {A ∈ E₀.powerset | A ∩ (F₁ ∪ B₂) = B₁ ∪ B₂} := by
    ext A; simp only [mem_filter]
    refine ⟨fun ⟨hAE, hAF, hBA⟩ ↦ ⟨hAE, by
      rw [inter_union_distrib_left, hAF, inter_eq_right.mpr hBA]⟩, fun ⟨hAE, hAU⟩ ↦ ⟨hAE, ?_,
      subset_union_right.trans (hAU.symm.trans_subset inter_subset_left)⟩⟩
    calc A ∩ F₁ = (A ∩ (F₁ ∪ B₂)) ∩ F₁ := by
            rw [inter_assoc, inter_eq_right.mpr subset_union_left]
      _ = (B₁ ∩ F₁) ∪ (B₂ ∩ F₁) := by rw [hAU, union_inter_distrib_right]
      _ = B₁ := by rw [inter_eq_left.mpr hB₁, disjoint_iff_inter_eq_empty.mp hd.symm, union_empty]
  rw [hfilt, sum_bernoulliWeight_inter_eq p (union_subset hF₁ hB₂)
    (union_subset_union hB₁ Subset.rfl)]
  have hsdiff : (F₁ ∪ B₂) \ (B₁ ∪ B₂) = F₁ \ B₁ := by
    ext e; by_cases heB₂ : e ∈ B₂
    · simp [heB₂, show e ∉ F₁ from Finset.disjoint_right.mp hd heB₂]
    · simp [heB₂]
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
    card_union_of_disjoint (Disjoint.mono_left hB₁ hd), hsdiff, pow_add]; ring

private lemma binomialRandom_bipartiteEdges_ge_le_exp {N : ℕ} (p : unitInterval)
    {X₀ Y₀ : Finset (Fin N)} (hd : Disjoint X₀ Y₀) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | (1 + δ) * ((p : ℝ) * ((#X₀ * #Y₀ : ℕ) : ℝ)) ≤
        (edgeCountOn (bipartiteEdges X₀ Y₀) G : ℝ)} ≤
        Real.exp (-((p : ℝ) * ((#X₀ * #Y₀ : ℕ) : ℝ)) * δ ^ 2 / 3) := by
  classical
  let E₀ : Finset (Sym2 (Fin N)) := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let F : Finset (Sym2 (Fin N)) := bipartiteEdges X₀ Y₀
  have hFE : F ⊆ E₀ := bipartiteEdges_subset_top hd
  have hFc : #F = #X₀ * #Y₀ := card_bipartiteEdges hd
  let c : ℝ := (1 + δ) * ((p : ℝ) * (#F : ℝ))
  let ev : Set (SimpleGraph (Fin N)) :=
    {G | (1 + δ) * ((p : ℝ) * ((#X₀ * #Y₀ : ℕ) : ℝ)) ≤ (edgeCountOn F G : ℝ)}
  have hlhs : (SimpleGraph.binomialRandom (Fin N) p).real ev =
      ∑ B ∈ F.powerset with c ≤ (#B : ℝ), Finset.bernoulliWeight (p : ℝ) F B := by
    rw [binomialRandom_real_eq_sum_indicator]
    have h1 : ∑ A ∈ E₀.powerset,
          Set.indicator {A | SimpleGraph.edgeSampleGraph A ∈ ev}
            (Finset.bernoulliWeight (p : ℝ) E₀) A =
        ∑ A ∈ E₀.powerset with c ≤ (#(A ∩ F) : ℝ), Finset.bernoulliWeight (p : ℝ) E₀ A := by
      rw [sum_filter]; refine sum_congr rfl fun A _ ↦ ?_
      have hfeq : edgeCountOn F (SimpleGraph.edgeSampleGraph A) = #(A ∩ F) := by
        rw [edgeCountOn_eq_card_filter]; congr 1; ext e; simp only [mem_filter, mem_inter]
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.edgeSampleGraph_adj]
        exact ⟨fun ⟨heF, heA, _⟩ ↦ ⟨heA, heF⟩, fun ⟨heA, heF⟩ ↦
          ⟨heF, heA, (⊤ : SimpleGraph (Fin N)).ne_of_adj
            (SimpleGraph.mem_edgeFinset.mp (hFE heF))⟩⟩
      have hiff : SimpleGraph.edgeSampleGraph A ∈ ev ↔ c ≤ (#(A ∩ F) : ℝ) := by
        simp only [ev, Set.mem_ofPred, c, hFc]; rw [hfeq]
      split_ifs with hc
      · exact Set.indicator_of_mem (s := {A | SimpleGraph.edgeSampleGraph A ∈ ev}) (hiff.mpr hc) _
      · exact Set.indicator_of_notMem (s := {A | SimpleGraph.edgeSampleGraph A ∈ ev})
          (fun h ↦ hc (hiff.mp h)) _
    dsimp only [E₀] at h1; rw [h1]
    have hmaps : ∀ A ∈ ({A ∈ E₀.powerset | c ≤ (#(A ∩ F) : ℝ)} : Finset _),
        A ∩ F ∈ ({B ∈ F.powerset | c ≤ (#B : ℝ)} : Finset _) := fun A hA ↦
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, (mem_filter.mp hA).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]; refine sum_congr rfl fun B hB ↦ ?_
    have hBF : B ⊆ F := mem_powerset.mp (mem_filter.mp hB).1
    have hfilt : {A ∈ {A ∈ E₀.powerset | c ≤ (#(A ∩ F) : ℝ)} | A ∩ F = B} =
        {A ∈ E₀.powerset | A ∩ F = B} := by
      ext A; simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hAE, hAB⟩ ↦ ⟨⟨hAE, hAB ▸ (mem_filter.mp hB).2⟩, hAB⟩⟩
    rw [hfilt, sum_bernoulliWeight_inter_eq (p : ℝ) hFE hBF]
  have hbin : ∑ B ∈ F.powerset with c ≤ (#B : ℝ), Finset.bernoulliWeight (p : ℝ) F B ≤
      Bin(#F, p).real {k : ℕ | c ≤ (k : ℝ)} := by
    let ks : Finset ℕ := {k ∈ Finset.range (#F + 1) | c ≤ (k : ℝ)}
    have hmaps_k : ∀ B ∈ ({B ∈ F.powerset | c ≤ (#B : ℝ)} : Finset _), #B ∈ ks := fun B hB ↦
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card
        (mem_powerset.mp (mem_filter.mp hB).1))), (mem_filter.mp hB).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps_k]
    have hfib : ∀ k ∈ ks, ∑ B ∈ {B ∈ {B ∈ F.powerset | c ≤ (#B : ℝ)} | #B = k},
          Finset.bernoulliWeight (p : ℝ) F B = Bin(#F, p).real {k} := fun k hk ↦ by
      have hfeq : {B ∈ {B ∈ F.powerset | c ≤ (#B : ℝ)} | #B = k} = F.powersetCard k := by
        ext B; simp only [mem_filter, mem_powerset, mem_powersetCard]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hBF, hBk⟩ ↦ ⟨⟨hBF, hBk ▸ (mem_filter.mp hk).2⟩, hBk⟩⟩
      have hconst : ∀ B ∈ F.powersetCard k,
          Finset.bernoulliWeight (p : ℝ) F B = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#F - k) := by
        intro B hB; rcases mem_powersetCard.mp hB with ⟨hBF, hBk⟩
        have hsdiff : #(F \ B) = #F - k := by have := card_sdiff_add_card_eq_card hBF; omega
        rw [Finset.bernoulliWeight_def, hBk, hsdiff]
      rw [hfeq, sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul,
        ProbabilityTheory.binomial_real_singleton]; ring
    rw [sum_congr rfl hfib, ← MeasureTheory.measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ MeasurableSet.singleton _)]
    refine measureReal_mono (fun k hk ↦ ?_) (measure_ne_top _ _)
    rcases Set.mem_iUnion₂.mp hk with ⟨k₀, hk₀, hkeq⟩
    rw [Set.mem_singleton_iff.mp hkeq]; exact (mem_filter.mp hk₀).2
  change (SimpleGraph.binomialRandom (Fin N) p).real ev ≤ _
  rw [hlhs]
  exact hbin.trans (by
    simpa [c, hFc] using
      ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp_div_three (#F) p hδ0 hδ1)

private theorem exists_eta_regularity_inheritance_of_one_lt_alpha
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 1 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {ε_star : ℝ}, 0 < ε_star →
        ∃ ε : Fin (Δ' + 1) → ℝ, 0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {γ : ℝ}, 0 < γ → ∃ C c_exp : ℝ, 1 < C ∧ 0 < c_exp ∧
            ∀ (N : ℕ), 1 ≤ N → ∀ (p : unitInterval),
              C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
              (SimpleGraph.binomialRandom (Fin N) p).real
                {G | ¬ ∀ k : Fin Δ',
                  HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
                (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  let δ : ℝ := min ((α - 1) / 2) 1
  have hδ0 : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let η : ℝ := min ((α - 1) / 2) (min (μ / 4) (1 / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have hη_le_one : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have h1δ_le : 1 + δ ≤ α - η := by
    linarith [min_le_left ((α - 1) / 2) 1, min_le_left ((α - 1) / 2) (min (μ / 4) (1 / 2))]
  refine ⟨η, hη_pos, fun {Δ'} _ {ε_star} hε_star ↦ ?_⟩
  let ε : Fin (Δ' + 1) → ℝ := fun _ ↦ ε_star / 2
  refine ⟨ε, by dsimp [ε]; positivity, monotone_const, by dsimp [ε]; linarith, fun {γ} hγ ↦ ?_⟩
  let C : ℝ := max 2 (max (1 / γ + 1) (15 / (γ * δ ^ 2) + 2))
  have hC2 : 2 ≤ C := le_max_left _ _
  refine ⟨C, γ, lt_of_lt_of_le one_lt_two hC2, hγ, fun N hN1 p hp ↦ ?_⟩
  have hp_pos : 0 < (p : ℝ) :=
    (mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg
      (Real.log_nonneg (by exact_mod_cast hN1)) (by positivity)) _)).trans_lt hp
  rcases le_or_gt N 2 with hN2 | hN3
  · have hemp : {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
        HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} = ∅ := by
      ext G; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_not]
      exact fun _ ↦ hasDensenessProperty_of_card_le_two (by simpa using hN1) (by simpa using hN2)
        G Δ hγ hp_pos
    rw [hemp, MeasureTheory.measureReal_empty]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · classical
    have hlog_gt1 : 1 < Real.log (N : ℝ) := log_gt_one_of_three_le hN3
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := (zero_lt_one.trans hlog_gt1).le
    have hCp : C ^ Δ * Real.log (N : ℝ) < (N : ℝ) * (p : ℝ) ^ Δ :=
      c_pow_log_lt_mul_pow (by omega) hN3 (by linarith) hp
    have hp_le1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hCΔ_ge_C : C ≤ C ^ Δ := le_self_pow₀ (by linarith) (by omega)
    let x₁ : ℝ := γ * (p : ℝ) ^ (Δ - 1) * (N : ℝ)
    let x₂ : ℝ := γ * (p : ℝ) ^ (Δ - 2) * (N : ℝ)
    have hx₁_ge_1 : 1 ≤ x₁ := by
      have hC_inv : 1 / γ < C := lt_of_lt_of_le (by linarith)
        ((le_max_left _ _).trans (le_max_right _ _))
      have hγC : 1 ≤ γ * C := by
        have := mul_lt_mul_of_pos_left hC_inv hγ; rw [mul_one_div_cancel hγ.ne'] at this; linarith
      calc (1 : ℝ) ≤ γ * (C ^ Δ * Real.log (N : ℝ)) :=
            hγC.trans (mul_le_mul_of_nonneg_left (by nlinarith) hγ.le)
        _ ≤ γ * ((N : ℝ) * (p : ℝ) ^ (Δ - 1)) := mul_le_mul_of_nonneg_left (hCp.le.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_pos.le hp_le1 (by omega))
              (by positivity))) hγ.le
        _ = x₁ := by dsimp [x₁]; ring
    have hx₁_le_x₂ : x₁ ≤ x₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp_pos.le hp_le1 (by omega)) hγ.le)
      (Nat.cast_nonneg N)
    let m₁ : ℕ := ⌈x₁⌉₊; let m₂ : ℕ := ⌈x₂⌉₊
    have hm₁_pos : 1 ≤ m₁ := Nat.ceil_pos.mpr (zero_lt_one.trans_le hx₁_ge_1)
    have hm₂_pos : 1 ≤ m₂ := Nat.ceil_pos.mpr (zero_lt_one.trans_le (hx₁_ge_1.trans hx₁_le_x₂))
    have hm₁_le_m₂ : m₁ ≤ m₂ := Nat.ceil_mono hx₁_le_x₂
    let pairs : Finset (Finset (Fin N) × Finset (Fin N)) :=
      {P ∈ (Finset.univ : Finset (Fin N)).powersetCard m₁ ×ˢ
        (Finset.univ : Finset (Fin N)).powersetCard m₂ | Disjoint P.1 P.2}
    let badPairSet (P : Finset (Fin N) × Finset (Fin N)) : Set (SimpleGraph (Fin N)) :=
      {G | (1 + δ) * ((p : ℝ) * ((#P.1 * #P.2 : ℕ) : ℝ)) ≤
        (edgeCountOn (bipartiteEdges P.1 P.2) G : ℝ)}
    have hfail_sub : {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
          HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ⊆
        ⋃ P ∈ pairs, badPairSet P := by
      intro G hG; simp only [Set.mem_ofPred, not_forall] at hG; rcases hG with ⟨k, hk⟩
      rw [hasDensenessProperty_iff] at hk; push Not at hk
      rcases hk with ⟨T, _, hTG, X, Y, Z, M₁, M₂, M₃, hcases⟩
      have hexXY : Disjoint X Y ∧ m₁ ≤ #X ∧ m₂ ≤ #Y ∧ T.IsLowerDensePair η α (p : ℝ) X Y := by
        by_cases hI : γ * (p : ℝ) ^ (Δ - 1) * (Fintype.card (Fin N) : ℝ) ≤ (M₁ : ℝ) →
            γ * (p : ℝ) ^ (Δ - 2) * (Fintype.card (Fin N) : ℝ) ≤ (M₂ : ℝ) →
            γ * (p : ℝ) ^ (Δ - 1) * (Fintype.card (Fin N) : ℝ) ≤ (M₃ : ℝ) →
            ¬ IsBadTripartiteI T X Y Z M₁ M₂ M₃ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)
        · obtain ⟨hM₁, hM₂, _, hbadII⟩ := hcases hI
          rcases isBadTripartiteII_iff.mp hbadII with ⟨hXY, _, _, hcX, hcY, _, _, ⟨hdXY, _⟩, _⟩
          exact ⟨hXY, hm₁_le_m₂.trans
            (hcX ▸ Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₁)),
            hcY ▸ Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₂), hdXY⟩
        · push Not at hI; rcases hI with ⟨hM₁, hM₂, _, hbadI⟩
          rcases isBadTripartiteI_iff.mp hbadI with ⟨hXY, _, _, hcX, hcY, _, _, hdXY, _⟩
          exact ⟨hXY, hcX ▸ Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₁] using hM₁),
            hcY ▸ Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₂), hdXY⟩
      rcases hexXY with ⟨hXY, hm₁X, hm₂Y, hdXY⟩
      obtain ⟨X₀, hX₀X, Y₀, hY₀Y, hcX₀, hcY₀, hd₀⟩ :=
        exists_powersetCard_edgeDensity_ge G hm₁_pos hm₁X hm₂_pos hm₂Y
          ((mul_le_mul_of_nonneg_right h1δ_le hp_pos.le).trans
            (SimpleGraph.isLowerDensePair_iff.mp (hdXY.mono_graph hTG) X Subset.rfl Y Subset.rfl
              (by simpa using mul_le_mul_of_nonneg_right hη_le_one (Nat.cast_nonneg #X))
              (by simpa using mul_le_mul_of_nonneg_right hη_le_one (Nat.cast_nonneg #Y))))
      have hdX₀Y₀ : Disjoint X₀ Y₀ := Disjoint.mono hX₀X hY₀Y hXY
      refine Set.mem_iUnion₂.mpr ⟨(X₀, Y₀), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powersetCard_univ.mpr hcX₀, mem_powersetCard_univ.mpr hcY₀⟩, hdX₀Y₀⟩, ?_⟩
      rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos (hcX₀ ▸ Nat.cast_pos.mpr hm₁_pos)
          (hcY₀ ▸ Nat.cast_pos.mpr hm₂_pos)), card_interedges_eq_edgeCountOn G hdX₀Y₀] at hd₀
      simp only [badPairSet, Set.mem_ofPred]; push_cast; linarith
    have hpair_card : (#pairs : ℝ) ≤ Real.exp (4 * x₂ * Real.log (N : ℝ)) := by
      have hc_nat : #pairs ≤ N ^ (m₁ + m₂) := (card_le_card (filter_subset _ _)).trans (by
        rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin,
          Nat.pow_add]
        exact Nat.mul_le_mul (Nat.choose_le_pow N m₁) (Nat.choose_le_pow N m₂))
      have hm_sum : (m₁ : ℝ) + (m₂ : ℝ) ≤ 4 * x₂ := by
        have := Nat.ceil_lt_add_one (by linarith [hx₁_ge_1.trans hx₁_le_x₂] : 0 ≤ x₂)
        linarith [show (m₁ : ℝ) ≤ (m₂ : ℝ) from Nat.cast_le.mpr hm₁_le_m₂]
      exact (Nat.cast_le.mpr hc_nat).trans ((nat_pow_le_exp_mul_log hN1).trans
        (Real.exp_le_exp.mpr (by push_cast; exact mul_le_mul_of_nonneg_right hm_sum hlog_nn)))
    have hterm : ∀ P ∈ pairs,
        (SimpleGraph.binomialRandom (Fin N) p).real (badPairSet P) ≤
          Real.exp (-5 * x₂ * Real.log (N : ℝ)) := fun ⟨X₀, Y₀⟩ hP ↦ by
      rcases mem_filter.mp hP with ⟨hprod, hdX₀Y₀⟩
      have hcX₀ : #X₀ = m₁ := (mem_powersetCard.mp (mem_product.mp hprod).1).2
      have hcY₀ : #Y₀ = m₂ := (mem_powersetCard.mp (mem_product.mp hprod).2).2
      refine (binomialRandom_bipartiteEdges_ge_le_exp p hdX₀Y₀ hδ0.le hδ1).trans
        (Real.exp_le_exp.mpr ?_)
      have hpm₁ : γ * C ^ Δ * Real.log (N : ℝ) ≤ (p : ℝ) * (m₁ : ℝ) := by
        calc γ * C ^ Δ * Real.log (N : ℝ) ≤ γ * ((N : ℝ) * (p : ℝ) ^ Δ) :=
              (by ring : γ * C ^ Δ * Real.log (N : ℝ) = γ * (C ^ Δ * Real.log (N : ℝ))).trans_le
                (mul_le_mul_of_nonneg_left hCp.le hγ.le)
          _ = (p : ℝ) * x₁ := by
              dsimp [x₁]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
              rw [show d + 2 - 1 = d + 1 by omega, pow_succ]; ring
          _ ≤ (p : ℝ) * (m₁ : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil x₁) hp_pos.le
      have hrate : 15 ≤ γ * C ^ Δ * δ ^ 2 := by
        have h1 : 15 < C * (γ * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp
          (lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _)))
        linarith [mul_le_mul_of_nonneg_right hCΔ_ge_C (by positivity : 0 ≤ γ * δ ^ 2)]
      have hprod_ge : 15 * x₂ * Real.log (N : ℝ) ≤
          ((p : ℝ) * ((#X₀ * #Y₀ : ℕ) : ℝ)) * δ ^ 2 := by
        rw [hcX₀, hcY₀]; push_cast
        calc 15 * x₂ * Real.log (N : ℝ) ≤ ((γ * C ^ Δ * Real.log (N : ℝ)) * x₂) * δ ^ 2 :=
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate (by positivity))
                hlog_nn).trans_eq (by ring)
          _ ≤ ((p : ℝ) * ((m₁ : ℝ) * (m₂ : ℝ))) * δ ^ 2 :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hpm₁ (Nat.le_ceil x₂) (by positivity) (by positivity))
                (by positivity)).trans_eq (by ring)
      linarith
    calc (SimpleGraph.binomialRandom (Fin N) p).real
          {G | ¬ ∀ k : Fin Δ',
            HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)}
        ≤ (#pairs : ℝ) * Real.exp (-5 * x₂ * Real.log (N : ℝ)) := by
          refine ((measureReal_mono hfail_sub (measure_ne_top _ _)).trans
            (MeasureTheory.measureReal_biUnion_finset_le _ _)).trans ?_
          simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
      _ ≤ Real.exp (4 * x₂ * Real.log (N : ℝ)) * Real.exp (-5 * x₂ * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hpair_card (Real.exp_pos _).le
      _ = Real.exp (-(x₂ * Real.log (N : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ = (N : ℝ) ^ (-(γ * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
          rw [exp_neg_mul_log_eq_rpow hN1]; congr 1; dsimp [x₂]; ring

/-! ### 2. Fixed-Size Union Bound and General-Size Step (`0 < α ≤ 1`) -/

private lemma choose_mul_pow_le_exp (m q : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : q ≤ m) :
    (m.choose q : ℝ) * p ^ q ≤ Real.exp (p * (m : ℝ)) := by
  have hterm : p ^ q * (1 : ℝ) ^ (m - q) * (m.choose q : ℝ) ≤ (p + 1) ^ m := by
    rw [add_pow]
    exact Finset.single_le_sum (f := fun i ↦ p ^ i * (1 : ℝ) ^ (m - i) * (m.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  calc (m.choose q : ℝ) * p ^ q = p ^ q * (1 : ℝ) ^ (m - q) * (m.choose q : ℝ) := by
        rw [one_pow, mul_one, mul_comm]
    _ ≤ (Real.exp p) ^ m := hterm.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) m)
    _ = Real.exp (p * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) :=
  (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    n).trans_eq (by rw [← Real.exp_nat_mul, mul_one])

private noncomputable def bipEdgeFilter {V : Type*} (F : Finset (Sym2 V))
    (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact {e ∈ F | (e : Sym2 V) ∈ G.edgeSet}

private lemma card_bipEdgeFilter_eq {V : Type*} (F : Finset (Sym2 V)) (G : SimpleGraph V) :
    #(bipEdgeFilter F G) = edgeCountOn F G := by
  classical simp [bipEdgeFilter, edgeCountOn_eq_card_filter]

private lemma bipEdgeFilter_mono {V : Type*} (F : Finset (Sym2 V)) {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) : bipEdgeFilter F G₁ ⊆ bipEdgeFilter F G₂ := by
  classical
  intro e he; rcases mem_filter.mp he with ⟨heF, heG⟩; refine mem_filter.mpr ⟨heF, ?_⟩
  induction e using Sym2.ind with | _ u v => rw [SimpleGraph.mem_edgeSet] at heG ⊢; exact hle heG

private lemma bipEdgeFilter_edgeSampleGraph {N : ℕ} {F A : Finset (Sym2 (Fin N))}
    (hF : F ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset) :
    bipEdgeFilter F (SimpleGraph.edgeSampleGraph A) = A ∩ F := by
  classical
  ext e; simp only [bipEdgeFilter, mem_filter, mem_inter]
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.edgeSampleGraph_adj]
  exact ⟨fun ⟨heF, heA, _⟩ ↦ ⟨heA, heF⟩, fun ⟨heA, heF⟩ ↦
    ⟨heF, heA, (⊤ : SimpleGraph (Fin N)).ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hF heF))⟩⟩

private lemma isLowerDensePair_edgeSampleGraph_bipEdgeFilter {N : ℕ}
    {Yh Zh : Finset (Fin N)} (hdYZ : Disjoint Yh Zh)
    (Th : SimpleGraph (Fin N)) [DecidableRel Th.Adj]
    [DecidableRel (SimpleGraph.edgeSampleGraph (bipEdgeFilter (bipartiteEdges Yh Zh) Th)).Adj]
    {U W : Finset (Fin N)} (hUY : U ⊆ Yh) (hWZ : W ⊆ Zh) {ε α q : ℝ} :
    (SimpleGraph.edgeSampleGraph (bipEdgeFilter (bipartiteEdges Yh Zh) Th)).IsLowerDensePair
        ε α q U W ↔ Th.IsLowerDensePair ε α q U W := by
  simp only [SimpleGraph.isLowerDensePair_iff]
  refine forall₂_congr fun U' hU' ↦ forall₂_congr fun W' hW' ↦ ?_
  have hd : (SimpleGraph.edgeSampleGraph (bipEdgeFilter (bipartiteEdges Yh Zh) Th)).edgeDensity
      U' W' = Th.edgeDensity U' W' := by
    rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
    congr 3; ext ⟨u, w⟩
    rw [SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
    refine and_congr_right fun hu ↦ and_congr_right fun hw ↦ ?_
    have huY := hUY (hU' hu); have hwZ := hWZ (hW' hw)
    have hne : u ≠ w := fun hEq ↦ Finset.disjoint_left.mp hdYZ huY (hEq ▸ hwZ)
    have hb : s(u, w) ∈ bipartiteEdges Yh Zh := mem_bipartiteEdges_iff.mpr ⟨u, huY, w, hwZ, rfl⟩
    rw [SimpleGraph.edgeSampleGraph_adj]
    classical
    simp only [bipEdgeFilter, mem_filter, SimpleGraph.mem_edgeSet, hb, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hne⟩⟩
  rw [hd]

private lemma binomialRandom_cond_subgraphs_le {N : ℕ} (p : unitInterval)
    {F₁ : Finset (Sym2 (Fin N))} (hF₁ : F₁ ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset)
    (K_max r_edge : ℕ) {M_bad : ℝ} (hM_nn : 0 ≤ M_bad)
    (Choices : Finset (Sym2 (Fin N)) → Finset (Finset (Sym2 (Fin N))))
    (hcard_ch : ∀ B₀ ⊆ F₁, (#(Choices B₀) : ℝ) ≤ M_bad)
    (hmem_ch : ∀ B₀ ⊆ F₁, ∀ B₂ ∈ Choices B₀,
      B₂ ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset ∧ Disjoint F₁ B₂ ∧ #B₂ = r_edge) :
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | #(bipEdgeFilter F₁ G) ≤ K_max ∧
        ∃ B₀ ∈ (bipEdgeFilter F₁ G).powerset, ∃ B₂ ∈ Choices B₀,
          (B₂ : Set (Sym2 (Fin N))) ⊆ G.edgeSet} ≤
      Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge := by
  classical
  let E₀ : Finset (Sym2 (Fin N)) := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let GoodB₁ : Finset (Finset (Sym2 (Fin N))) := {B₁ ∈ F₁.powerset | #B₁ ≤ K_max}
  let ev : Set (SimpleGraph (Fin N)) :=
    {G | #(bipEdgeFilter F₁ G) ≤ K_max ∧
      ∃ B₀ ∈ (bipEdgeFilter F₁ G).powerset, ∃ B₂ ∈ Choices B₀,
        (B₂ : Set (Sym2 (Fin N))) ⊆ G.edgeSet}
  have hp₀ : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have hw_nn : ∀ (E B : Finset (Sym2 (Fin N))), 0 ≤ Finset.bernoulliWeight (p : ℝ) E B :=
    fun _ _ ↦ by
      rw [Finset.bernoulliWeight_def]; exact mul_nonneg (pow_nonneg hp₀ _) (by positivity)
  rw [binomialRandom_real_eq_sum_indicator]
  have hind_le : ∀ A ∈ E₀.powerset,
      Set.indicator {A | SimpleGraph.edgeSampleGraph A ∈ ev}
        (Finset.bernoulliWeight (p : ℝ) E₀) A ≤
      ∑ B₁ ∈ GoodB₁, ∑ B₀ ∈ B₁.powerset, ∑ B₂ ∈ Choices B₀,
        if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0 := fun A _ ↦ by
    have hterm_nn : ∀ B₁ ∈ GoodB₁, ∀ B₀ ∈ B₁.powerset, ∀ B₂ ∈ Choices B₀,
        0 ≤ (if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0) :=
      fun _ _ _ _ _ _ ↦ by split_ifs <;> [exact hw_nn _ _; exact le_rfl]
    by_cases hmem : SimpleGraph.edgeSampleGraph A ∈ ev
    · rw [Set.indicator_of_mem (s := {A | SimpleGraph.edgeSampleGraph A ∈ ev}) hmem]
      rcases hmem with ⟨hK, B₀, hB₀, B₂, hB₂, hB₂_edge⟩
      rw [bipEdgeFilter_edgeSampleGraph hF₁] at hK hB₀
      have hB₁_mem : A ∩ F₁ ∈ GoodB₁ := mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hK⟩
      have hB₂_sub : B₂ ⊆ A := fun e he ↦ by
        have hed := hB₂_edge he; induction e using Sym2.ind with | _ u v =>
        exact (SimpleGraph.edgeSampleGraph_adj.mp hed).1
      calc Finset.bernoulliWeight (p : ℝ) E₀ A
          = (if A ∩ F₁ = A ∩ F₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0) := by
              simp [hB₂_sub]
        _ ≤ ∑ B₂' ∈ Choices B₀,
              if A ∩ F₁ = A ∩ F₁ ∧ B₂' ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0 :=
            single_le_sum (fun B₂' hB₂' ↦ hterm_nn _ hB₁_mem B₀ hB₀ B₂' hB₂') hB₂
        _ ≤ ∑ B₀' ∈ (A ∩ F₁).powerset, ∑ B₂' ∈ Choices B₀',
              if A ∩ F₁ = A ∩ F₁ ∧ B₂' ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0 :=
            single_le_sum (fun B₀' hB₀' ↦ sum_nonneg fun B₂' hB₂' ↦
              hterm_nn _ hB₁_mem B₀' hB₀' B₂' hB₂') hB₀
        _ ≤ ∑ B₁ ∈ GoodB₁, ∑ B₀' ∈ B₁.powerset, ∑ B₂' ∈ Choices B₀',
              if A ∩ F₁ = B₁ ∧ B₂' ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0 :=
            single_le_sum (fun B₁ hB₁ ↦ sum_nonneg fun B₀' hB₀' ↦ sum_nonneg fun B₂' hB₂' ↦
              hterm_nn B₁ hB₁ B₀' hB₀' B₂' hB₂') hB₁_mem
    · rw [Set.indicator_of_notMem (s := {A | SimpleGraph.edgeSampleGraph A ∈ ev}) hmem]
      exact sum_nonneg fun B₁ hB₁ ↦ sum_nonneg fun B₀ hB₀ ↦ sum_nonneg fun B₂ hB₂ ↦
        hterm_nn B₁ hB₁ B₀ hB₀ B₂ hB₂
  refine (sum_le_sum hind_le).trans ?_; rw [sum_comm]
  have hB₁_bound : ∀ B₁ ∈ GoodB₁,
      (∑ A ∈ E₀.powerset, ∑ B₀ ∈ B₁.powerset, ∑ B₂ ∈ Choices B₀,
        if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0) ≤
      Finset.bernoulliWeight (p : ℝ) F₁ B₁ *
        (Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge) := fun B₁ hB₁ ↦ by
    rcases mem_filter.mp hB₁ with ⟨hB₁F, hB₁K⟩
    have hB₁_sub : B₁ ⊆ F₁ := mem_powerset.mp hB₁F
    rw [sum_comm]
    have hB₀_bound : ∀ B₀ ∈ B₁.powerset,
        (∑ A ∈ E₀.powerset, ∑ B₂ ∈ Choices B₀,
          if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0) ≤
        Finset.bernoulliWeight (p : ℝ) F₁ B₁ * (M_bad * (p : ℝ) ^ r_edge) := fun B₀ hB₀ ↦ by
      have hB₀_sub : B₀ ⊆ F₁ := (mem_powerset.mp hB₀).trans hB₁_sub
      rw [sum_comm]
      have hB₂_eq : ∀ B₂ ∈ Choices B₀,
          (∑ A ∈ E₀.powerset,
            if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0) =
          Finset.bernoulliWeight (p : ℝ) F₁ B₁ * (p : ℝ) ^ r_edge := fun B₂ hB₂ ↦ by
        rcases hmem_ch B₀ hB₀_sub B₂ hB₂ with ⟨hB₂E, hdF, hcB₂⟩
        rw [← sum_filter, sum_bernoulliWeight_inter_and_subset_eq (p : ℝ) hF₁ hB₂E hdF hB₁_sub,
          hcB₂]
      rw [sum_congr rfl hB₂_eq, sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hcard_ch B₀ hB₀_sub)
        (mul_nonneg (hw_nn _ _) (pow_nonneg hp₀ _))).trans_eq (by ring)
    have hpow_card : (#(B₁.powerset) : ℝ) ≤ Real.exp (K_max : ℝ) := by
      rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact (pow_le_pow_right₀ (by norm_num) hB₁K).trans (two_pow_le_exp K_max)
    calc (∑ B₀ ∈ B₁.powerset, ∑ A ∈ E₀.powerset, ∑ B₂ ∈ Choices B₀,
            if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0)
        ≤ (#(B₁.powerset) : ℝ) *
            (Finset.bernoulliWeight (p : ℝ) F₁ B₁ * (M_bad * (p : ℝ) ^ r_edge)) := by
          simpa [sum_const, nsmul_eq_mul] using sum_le_sum hB₀_bound
      _ ≤ Finset.bernoulliWeight (p : ℝ) F₁ B₁ *
            (Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge) :=
          (mul_le_mul_of_nonneg_right hpow_card
            (mul_nonneg (hw_nn _ _) (mul_nonneg hM_nn (pow_nonneg hp₀ _)))).trans_eq (by ring)
  calc (∑ B₁ ∈ GoodB₁, ∑ A ∈ E₀.powerset, ∑ B₀ ∈ B₁.powerset, ∑ B₂ ∈ Choices B₀,
          if A ∩ F₁ = B₁ ∧ B₂ ⊆ A then Finset.bernoulliWeight (p : ℝ) E₀ A else 0)
      ≤ (∑ B₁ ∈ GoodB₁, Finset.bernoulliWeight (p : ℝ) F₁ B₁) *
          (Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge) := by
        rw [sum_mul]; exact sum_le_sum hB₁_bound
    _ ≤ (∑ B₁ ∈ F₁.powerset, Finset.bernoulliWeight (p : ℝ) F₁ B₁) *
          (Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge) :=
        mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ hw_nn _ _)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hM_nn) (pow_nonneg hp₀ _))
    _ = Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge := by
        rw [Finset.sum_bernoulliWeight_powerset, one_mul]

private lemma exists_badLowerDenseSubsets_of_not_isLowerDensePair {V : Type*}
    (Th : SimpleGraph V) [DecidableRel Th.Adj] {A_x Yh Zh : Finset V}
    (hAY : A_x ⊆ Yh) {qY : ℕ} (hqY₁ : 1 ≤ qY) (hqYA : qY ≤ #A_x) (hZh : 1 ≤ #Zh)
    {ε₁ α p : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hnot : ¬ Th.IsLowerDensePair ε₁ α p A_x Zh) :
    ∃ Y_x ∈ Th.badLowerDenseSubsets ε₁ α p Yh Zh qY, Y_x ⊆ A_x := by
  classical
  rw [SimpleGraph.isLowerDensePair_iff] at hnot; push Not at hnot
  rcases hnot with ⟨A', hA'A, Z', hZ'Z, hcA', hcZ', hd⟩
  let sY : ℕ := ⌈ε₁ * (qY : ℝ)⌉₊
  have hsY₁ : 1 ≤ sY := Nat.ceil_pos.mpr (mul_pos hε₁₀ (Nat.cast_pos.mpr hqY₁))
  have hsY_qY : sY ≤ qY := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right hε₁₁ (Nat.cast_nonneg qY))
  have hsY_A' : sY ≤ #A' := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqYA) hε₁₀.le).trans hcA')
  have hZ'₁ : 1 ≤ #Z' :=
    Nat.cast_pos.mp ((mul_pos hε₁₀ (Nat.cast_pos.mpr hZh)).trans_le hcZ')
  obtain ⟨A'', hA''A', Z'', hZ''Z', hcA'', hcZ'', hd''⟩ :=
    exists_powersetCard_edgeDensity_lt Th hsY₁ hsY_A' hZ'₁ le_rfl hd
  have hA''A : A'' ⊆ A_x := hA''A'.trans hA'A
  have hsdiff : qY - sY ≤ #(A_x \ A'') := by
    have := card_sdiff_add_card_eq_card hA''A; rw [hcA''] at this; omega
  obtain ⟨E_x, hE_sub, hcE⟩ := exists_subset_card_eq hsdiff
  let Y_x : Finset V := A'' ∪ E_x
  have hcYx : #Y_x = qY := by
    rw [card_union_of_disjoint (Disjoint.mono_right hE_sub disjoint_sdiff_self_right), hcA'', hcE]
    omega
  have hYxA : Y_x ⊆ A_x := union_subset hA''A (hE_sub.trans sdiff_subset)
  refine ⟨Y_x, Th.mem_badLowerDenseSubsets_iff.mpr ⟨hYxA.trans hAY, hcYx, fun hld ↦ ?_⟩, hYxA⟩
  linarith [SimpleGraph.isLowerDensePair_iff.mp hld A'' subset_union_left Z''
    (hZ''Z'.trans hZ'Z) (by rw [hcYx, hcA'']; exact Nat.le_ceil _) (hcZ'' ▸ hcZ')]

private lemma exists_badLowerDensePairs_of_not_isLowerDensePair {V : Type*}
    (Th : SimpleGraph V) [DecidableRel Th.Adj] {A_x B_x Yh Zh : Finset V}
    (hAY : A_x ⊆ Yh) (hBZ : B_x ⊆ Zh) {qY : ℕ} (hqY₁ : 1 ≤ qY)
    (hqYA : qY ≤ #A_x) (hqYB : qY ≤ #B_x) {ε₁ α p : ℝ} (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hnot : ¬ Th.IsLowerDensePair ε₁ α p A_x B_x) :
    ∃ P ∈ Th.badLowerDensePairs ε₁ α p Yh Zh qY qY, P.1 ⊆ A_x ∧ P.2 ⊆ B_x := by
  classical
  rw [SimpleGraph.isLowerDensePair_iff] at hnot; push Not at hnot
  rcases hnot with ⟨A', hA'A, B', hB'B, hcA', hcB', hd⟩
  let sY : ℕ := ⌈ε₁ * (qY : ℝ)⌉₊
  have hsY₁ : 1 ≤ sY := Nat.ceil_pos.mpr (mul_pos hε₁₀ (Nat.cast_pos.mpr hqY₁))
  have hsY_qY : sY ≤ qY := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right hε₁₁ (Nat.cast_nonneg qY))
  have hsY_A' : sY ≤ #A' := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqYA) hε₁₀.le).trans hcA')
  have hsY_B' : sY ≤ #B' := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqYB) hε₁₀.le).trans hcB')
  obtain ⟨A'', hA''A', B'', hB''B', hcA'', hcB'', hd''⟩ :=
    exists_powersetCard_edgeDensity_lt Th hsY₁ hsY_A' hsY₁ hsY_B' hd
  have hA''A : A'' ⊆ A_x := hA''A'.trans hA'A
  have hB''B : B'' ⊆ B_x := hB''B'.trans hB'B
  obtain ⟨EA, hEA_sub, hcEA⟩ := exists_subset_card_eq (show qY - sY ≤ #(A_x \ A'') by
    have := card_sdiff_add_card_eq_card hA''A; rw [hcA''] at this; omega)
  obtain ⟨EB, hEB_sub, hcEB⟩ := exists_subset_card_eq (show qY - sY ≤ #(B_x \ B'') by
    have := card_sdiff_add_card_eq_card hB''B; rw [hcB''] at this; omega)
  let Y_x : Finset V := A'' ∪ EA; let Z_x : Finset V := B'' ∪ EB
  have hcYx : #Y_x = qY := by
    rw [card_union_of_disjoint (Disjoint.mono_right hEA_sub disjoint_sdiff_self_right), hcA'', hcEA]
    omega
  have hcZx : #Z_x = qY := by
    rw [card_union_of_disjoint (Disjoint.mono_right hEB_sub disjoint_sdiff_self_right), hcB'', hcEB]
    omega
  have hYxA : Y_x ⊆ A_x := union_subset hA''A (hEA_sub.trans sdiff_subset)
  have hZxB : Z_x ⊆ B_x := union_subset hB''B (hEB_sub.trans sdiff_subset)
  refine ⟨(Y_x, Z_x), Th.mem_badLowerDensePairs_iff.mpr
    ⟨hYxA.trans hAY, hcYx, hZxB.trans hBZ, hcZx, fun hld ↦ ?_⟩, hYxA, hZxB⟩
  linarith [SimpleGraph.isLowerDensePair_iff.mp hld A'' subset_union_left B'' subset_union_left
    (by rw [hcYx, hcA'']; exact Nat.le_ceil _) (by rw [hcZx, hcB'']; exact Nat.le_ceil _)]

private lemma biUnion_bipartiteEdges_singleton_props {N : ℕ}
    {X₀ Yh Zh : Finset (Fin N)} (hdXY : Disjoint X₀ Yh) (hdXZ : Disjoint X₀ Zh)
    (_hdYZ : Disjoint Yh Zh) (r₀ : ℕ) (W : {x // x ∈ X₀} → Finset (Fin N))
    (hW_sub : ∀ x : {x // x ∈ X₀}, W x ⊆ Yh ∪ Zh)
    (hW_card : ∀ x : {x // x ∈ X₀}, #(W x) = r₀) :
    let B₂ := X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} (W x)
    B₂ ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset ∧
      Disjoint (bipartiteEdges Yh Zh) B₂ ∧ #B₂ = #X₀ * r₀ := by
  intro B₂
  have hdXW : ∀ x : {x // x ∈ X₀}, Disjoint ({x.1} : Finset (Fin N)) (W x) := fun x ↦
    Disjoint.mono (singleton_subset_iff.mpr x.2) (hW_sub x) (disjoint_union_right.mpr ⟨hdXY, hdXZ⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro e he; rcases mem_biUnion.mp he with ⟨x, _, hx⟩
    exact bipartiteEdges_subset_top (hdXW x) hx
  · rw [Finset.disjoint_left]; intro e he₁ he₂
    rcases mem_bipartiteEdges_iff.mp he₁ with ⟨y, hy, z, hz, rfl⟩
    rcases mem_biUnion.mp he₂ with ⟨x, _, hx⟩
    rcases mem_bipartiteEdges_iff.mp hx with ⟨x', hx', w, _, hEq⟩
    rw [mem_singleton.mp hx'] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hdXY x.2 hy
    · exact Finset.disjoint_left.mp hdXZ x.2 hz
  · have hpd : (X₀.attach : Set {x // x ∈ X₀}).PairwiseDisjoint
        (fun x ↦ bipartiteEdges {x.1} (W x)) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
      rcases mem_bipartiteEdges_iff.mp he₁ with ⟨u₁, hu₁, w₁, hw₁, rfl⟩
      rcases mem_bipartiteEdges_iff.mp he₂ with ⟨u₂, hu₂, w₂, hw₂, hEq⟩
      rw [mem_singleton.mp hu₁, mem_singleton.mp hu₂] at hEq
      rcases Sym2.eq_iff.mp hEq.symm with ⟨h12, _⟩ | ⟨h1w, _⟩
      · exact hne (Subtype.ext h12)
      · exact Finset.disjoint_left.mp (disjoint_union_right.mpr ⟨hdXY, hdXZ⟩) x₁.2
          (h1w.symm ▸ hW_sub x₂ hw₂)
    rw [card_biUnion hpd]
    have heach : ∀ x ∈ X₀.attach, #(bipartiteEdges {x.1} (W x)) = r₀ := fun x _ ↦ by
      rw [card_bipartiteEdges (hdXW x), card_singleton, one_mul, hW_card x]
    rw [sum_congr rfl heach, sum_const, card_attach, smul_eq_mul]

private lemma fixed_size_badGen_prob_le {N : ℕ} (hN3 : 3 ≤ N) (p : unitInterval)
    (hp₀ : 0 < (p : ℝ)) (twoSided : Bool) {α μ₁ η_hat ε₁ ε_gk C₀_I C₀_II : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ ≤ 1)
    (hηh₀ : 0 < η_hat) (hηhα : η_hat ≤ α / 8) (hηhμ : 2 * η_hat ≤ μ₁ / 4)
    (hε₁₀ : 0 < ε₁) (hε₁₁ : ε₁ ≤ 1)
    (hgkI : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Y Z : Finset (Fin N)) (q : ℕ),
      Disjoint Y Z → C₀_I / (p : ℝ) ≤ (q : ℝ) → q ≤ #Y → C₀_I / (p : ℝ) ≤ (#Z : ℝ) →
      G.IsLowerDensePair ε_gk α (p : ℝ) Y Z →
      (#(G.badLowerDenseSubsets ε₁ α (p : ℝ) Y Z q) : ℝ) ≤
        Real.exp (-(24 / (μ₁ * α))) ^ q * ((#Y).choose q : ℝ))
    (hgkII : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Y Z : Finset (Fin N)) (q : ℕ),
      Disjoint Y Z → C₀_II / (p : ℝ) ≤ (q : ℝ) → q ≤ #Y → q ≤ #Z →
      G.IsLowerDensePair ε_gk α (p : ℝ) Y Z →
      (#(G.badLowerDensePairs ε₁ α (p : ℝ) Y Z q q) : ℝ) ≤
        Real.exp (-(28 / (μ₁ * α))) ^ q * ((#Y).choose q : ℝ) * ((#Z).choose q : ℝ))
    {m_s m_l : ℕ} (hms_ml : m_s ≤ m_l)
    (hp_ms : 36 * Real.log (N : ℝ) ≤ (p : ℝ) * (m_s : ℝ))
    (hC₀_ms : max C₀_I C₀_II / (p : ℝ) ≤ (m_s : ℝ))
    (hC₀_qY : max C₀_I C₀_II / (p : ℝ) ≤ (α / 2) * (p : ℝ) * (m_l : ℝ))
    (h4_pml : 4 ≤ (α / 2) * (p : ℝ) * (m_l : ℝ)) :
    let m₁ := if twoSided then m_l else m_s
    let m₂ := m_l
    let m₃ := if twoSided then m_l else m_s
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | ∃ (Th : SimpleGraph (Fin N)) (_ : DecidableRel Th.Adj), Th ≤ G ∧
        ∃ Xh Yh Zh : Finset (Fin N),
          isBadGen twoSided Th Xh Yh Zh m₁ m₂ m₃ α ε₁ ε_gk μ₁ η_hat (p : ℝ)} ≤
      2 * Real.exp (-7 * (m_l : ℝ) * Real.log (N : ℝ)) := by
  classical
  intro m₁ m₂ m₃
  have hN1 : 1 ≤ N := by omega
  have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans (log_gt_one_of_three_le hN3)
  have hms_pos : 1 ≤ m_s := Nat.cast_pos.mp (pos_of_mul_pos_right
    ((by positivity : 0 < 36 * Real.log (N : ℝ)).trans_le hp_ms) hp₀.le)
  have hm₁_ge : m_s ≤ m₁ := by dsimp [m₁]; split_ifs <;> [exact hms_ml; exact le_rfl]
  have hm₁_le : m₁ ≤ m_l := by dsimp [m₁]; split_ifs <;> [exact le_rfl; exact hms_ml]
  have hm₃_ge : m_s ≤ m₃ := by dsimp [m₃]; split_ifs <;> [exact hms_ml; exact le_rfl]
  let k_x : ℕ := ⌈(μ₁ / 2) * (m₁ : ℝ)⌉₊
  have hkx_m₁ : k_x ≤ m₁ := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right (by linarith : μ₁ / 2 ≤ 1) (Nat.cast_nonneg m₁))
  let qY : ℕ := ⌈(α / 2) * (p : ℝ) * (m_l : ℝ)⌉₊
  have hqY_pos : 1 ≤ qY := Nat.ceil_pos.mpr (by linarith)
  have hqY_ge : (α / 2) * (p : ℝ) * (m_l : ℝ) ≤ (qY : ℝ) := Nat.le_ceil _
  have hqY_ub : (qY : ℝ) ≤ (α - η_hat) * (p : ℝ) * (m_l : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (α / 2) * (p : ℝ) * (m_l : ℝ))
    have h2 : (3 * α / 4) * (p : ℝ) * (m_l : ℝ) ≤ (α - η_hat) * (p : ℝ) * (m_l : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp₀.le)
        (Nat.cast_nonneg m_l)
    linarith
  have hqY_ml : qY ≤ m_l := Nat.cast_le.mp (hqY_ub.trans (by
    simpa using mul_le_mul_of_nonneg_right
      ((mul_le_mul (by linarith) hp₁ hp₀.le zero_le_one).trans_eq (one_mul 1))
      (Nat.cast_nonneg m_l)))
  let triples : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) :=
    {T₃ ∈ (Finset.univ : Finset (Fin N)).powersetCard k_x ×ˢ
      ((Finset.univ : Finset (Fin N)).powersetCard m₂ ×ˢ
        (Finset.univ : Finset (Fin N)).powersetCard m₃) |
      Disjoint T₃.1 T₃.2.1 ∧ Disjoint T₃.1 T₃.2.2 ∧ Disjoint T₃.2.1 T₃.2.2}
  let K_max : ℕ := ⌊2 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))⌋₊
  let r₀ : ℕ := if twoSided then 2 * qY else qY
  let r_edge : ℕ := k_x * r₀
  let ChoicesFor (X₀ Yh Zh : Finset (Fin N)) (B₀ : Finset (Sym2 (Fin N))) :
      Finset (Finset (Sym2 (Fin N))) :=
    if (SimpleGraph.edgeSampleGraph B₀).IsLowerDensePair ε_gk α (p : ℝ) Yh Zh then
      if twoSided then
        let Bad := (SimpleGraph.edgeSampleGraph B₀).badLowerDensePairs ε₁ α (p : ℝ) Yh Zh qY qY
        (Fintype.piFinset fun _ : {x // x ∈ X₀} ↦ Bad).image fun f ↦
          X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} ((f x).1 ∪ (f x).2)
      else
        let Bad := (SimpleGraph.edgeSampleGraph B₀).badLowerDenseSubsets ε₁ α (p : ℝ) Yh Zh qY
        (Fintype.piFinset fun _ : {x // x ∈ X₀} ↦ Bad).image fun f ↦
          X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} (f x)
    else ∅
  let evA (Yh Zh : Finset (Fin N)) : Set (SimpleGraph (Fin N)) :=
    {G | (1 + (1 : ℝ)) * ((p : ℝ) * ((#Yh * #Zh : ℕ) : ℝ)) ≤
      (edgeCountOn (bipartiteEdges Yh Zh) G : ℝ)}
  let evB (X₀ Yh Zh : Finset (Fin N)) : Set (SimpleGraph (Fin N)) :=
    {G | #(bipEdgeFilter (bipartiteEdges Yh Zh) G) ≤ K_max ∧
      ∃ B₀ ∈ (bipEdgeFilter (bipartiteEdges Yh Zh) G).powerset,
        ∃ B₂ ∈ ChoicesFor X₀ Yh Zh B₀, (B₂ : Set (Sym2 (Fin N))) ⊆ G.edgeSet}
  have hcov : {G : SimpleGraph (Fin N) |
        ∃ (Th : SimpleGraph (Fin N)) (_ : DecidableRel Th.Adj), Th ≤ G ∧
          ∃ Xh Yh Zh : Finset (Fin N),
            isBadGen twoSided Th Xh Yh Zh m₁ m₂ m₃ α ε₁ ε_gk μ₁ η_hat (p : ℝ)} ⊆
      ⋃ T₃ ∈ triples, (evA T₃.2.1 T₃.2.2 ∪ evB T₃.1 T₃.2.1 T₃.2.2) := by
    rintro G ⟨Th, instTh, hThG, Xh, Yh, Zh, hbad⟩
    have hcore : Disjoint Xh Yh ∧ Disjoint Xh Zh ∧ Disjoint Yh Zh ∧
        #Xh = m₁ ∧ #Yh = m₂ ∧ #Zh = m₃ ∧
        Th.IsLowerDensePair η_hat α (p : ℝ) Xh Yh ∧
        (twoSided = true → Th.IsLowerDensePair η_hat α (p : ℝ) Xh Zh) ∧
        Th.IsLowerDensePair ε_gk α (p : ℝ) Yh Zh ∧
        ∃ X' ⊆ Xh, μ₁ * (#Xh : ℝ) ≤ (#X' : ℝ) ∧ ∀ x ∈ X',
          ¬ Th.IsLowerDensePair ε₁ α (p : ℝ)
            (Th.neighborFinset x ∩ Yh) (rightNbr twoSided Th x Zh) := by
      cases twoSided
      · rw [isBadGen_false, isBadTripartiteI_iff] at hbad
        rcases hbad with ⟨h1, h2, h3, h4, h5, h6, _, h7, h8, X', h9, h10, h11⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, fun h ↦ by contradiction, h8,
          X', h9, h10, fun x hx ↦ by simpa only [rightNbr_false] using h11 x hx⟩
      · rw [isBadGen_true, isBadTripartiteII_iff] at hbad
        rcases hbad with ⟨h1, h2, h3, h4, h5, h6, _, ⟨h7, h7'⟩, h8, X', h9, h10, h11⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, fun _ ↦ h7', h8,
          X', h9, h10, fun x hx ↦ by simpa only [rightNbr_true] using h11 x hx⟩
    rcases hcore with ⟨hdXY, hdXZ, hdYZ, hcX, hcY, hcZ, hdXY_ld, hdXZ_ld, hdYZ_ld,
      X', hX'X, hX'c, hX'b⟩
    have hXh_ne : Xh.Nonempty := card_pos.mp (hcX ▸ hms_pos.trans hm₁_ge)
    let lowY := {x ∈ Xh | (#(Th.neighborFinset x ∩ Yh) : ℝ) < (α - η_hat) * (p : ℝ) * (#Yh : ℝ)}
    let lowZ := {x ∈ Xh | (#(Th.neighborFinset x ∩ Zh) : ℝ) < (α - η_hat) * (p : ℝ) * (#Zh : ℝ)}
    have hlowY : (#lowY : ℝ) < η_hat * (#Xh : ℝ) := hdXY_ld.card_filter_degree_lt hηh₀ hXh_ne
    let X'' := {x ∈ X' | qY ≤ #(Th.neighborFinset x ∩ Yh) ∧
      (twoSided = true → qY ≤ #(Th.neighborFinset x ∩ Zh))}
    have hkx_X'' : k_x ≤ #X'' := by
      have hsdiff_sub : X' \ X'' ⊆ if twoSided = true then lowY ∪ lowZ else lowY := by
        intro x hx; rcases mem_sdiff.mp hx with ⟨hxX', hnx⟩
        have hnot_deg : ¬ (qY ≤ #(Th.neighborFinset x ∩ Yh) ∧
            (twoSided = true → qY ≤ #(Th.neighborFinset x ∩ Zh))) :=
          fun h ↦ hnx (mem_filter.mpr ⟨hxX', h⟩)
        have hY_ub : (qY : ℝ) ≤ (α - η_hat) * (p : ℝ) * (#Yh : ℝ) := by simpa [hcY, m₂] using hqY_ub
        cases hts : twoSided
        · simp only [Bool.false_eq_true, ↓reduceIte, lowY, mem_filter]
          refine ⟨hX'X hxX', ?_⟩; by_contra hge; push Not at hge
          exact hnot_deg ⟨Nat.cast_le.mp (hY_ub.trans hge), fun h ↦ by simp [hts] at h⟩
        · simp only [↓reduceIte, mem_union, lowY, lowZ, mem_filter]
          have hZ_ub : (qY : ℝ) ≤ (α - η_hat) * (p : ℝ) * (#Zh : ℝ) := by
            simpa [hcZ, m₃, hts] using hqY_ub
          by_cases hYd : qY ≤ #(Th.neighborFinset x ∩ Yh)
          · right; refine ⟨hX'X hxX', ?_⟩; by_contra hge; push Not at hge
            exact hnot_deg ⟨hYd, fun _ ↦ Nat.cast_le.mp (hZ_ub.trans hge)⟩
          · left; refine ⟨hX'X hxX', ?_⟩; push Not at hYd
            exact (Nat.cast_lt.mpr hYd).trans_le hY_ub
      have hsdiff_le : (#(X' \ X'') : ℝ) ≤ 2 * η_hat * (#Xh : ℝ) := by
        refine (Nat.cast_le.mpr (card_le_card hsdiff_sub)).trans ?_
        cases hts : twoSided
        · simp only [Bool.false_eq_true, ↓reduceIte]
          linarith [mul_nonneg hηh₀.le (Nat.cast_nonneg (α := ℝ) #Xh)]
        · simp only [↓reduceIte]
          have hlowZ := (hdXZ_ld hts).card_filter_degree_lt hηh₀ hXh_ne
          have hu : (#(lowY ∪ lowZ) : ℝ) ≤ (#lowY : ℝ) + (#lowZ : ℝ) := by
            exact_mod_cast card_union_le lowY lowZ
          linarith
      have hcard_add : (#X'' : ℝ) + (#(X' \ X'') : ℝ) = (#X' : ℝ) := by
        exact_mod_cast (add_comm #X'' _).trans (card_sdiff_add_card_eq_card (filter_subset _ _))
      have hXh_m₁ : (#Xh : ℝ) = (m₁ : ℝ) := by exact_mod_cast hcX
      exact Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) #Xh])
    obtain ⟨X₀, hX₀_sub, hcX₀⟩ := exists_subset_card_eq hkx_X''
    have hX₀_X' : X₀ ⊆ X' := hX₀_sub.trans (filter_subset _ _)
    have hX₀_Xh : X₀ ⊆ Xh := hX₀_X'.trans hX'X
    refine Set.mem_iUnion₂.mpr ⟨(X₀, Yh, Zh), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powersetCard_univ.mpr hcX₀,
        mem_product.mpr ⟨mem_powersetCard_univ.mpr hcY, mem_powersetCard_univ.mpr hcZ⟩⟩,
       hdXY.mono_left hX₀_Xh, hdXZ.mono_left hX₀_Xh, hdYZ⟩, ?_⟩
    by_cases hK : #(bipEdgeFilter (bipartiteEdges Yh Zh) G) ≤ K_max
    · right
      let B₀ := bipEdgeFilter (bipartiteEdges Yh Zh) Th
      have hB₀_ld : (SimpleGraph.edgeSampleGraph B₀).IsLowerDensePair ε_gk α (p : ℝ) Yh Zh :=
        (isLowerDensePair_edgeSampleGraph_bipEdgeFilter hdYZ Th Subset.rfl Subset.rfl).mpr hdYZ_ld
      refine ⟨hK, B₀, mem_powerset.mpr (bipEdgeFilter_mono _ hThG), ?_⟩
      cases hts : twoSided
      · have hex_Yx : ∀ x : {x // x ∈ X₀},
            ∃ Y_x ∈ (SimpleGraph.edgeSampleGraph B₀).badLowerDenseSubsets ε₁ α (p : ℝ) Yh Zh qY,
              Y_x ⊆ Th.neighborFinset x.1 ∩ Yh := fun x ↦ by
          have hbad_x := hX'b x.1 (hX₀_X' x.2); rw [hts, rightNbr_false] at hbad_x
          obtain ⟨Y_x, hYx_bad, hYx_sub⟩ := exists_badLowerDenseSubsets_of_not_isLowerDensePair Th
            inter_subset_right hqY_pos (mem_filter.mp (hX₀_sub x.2)).2.1
            (hcZ ▸ hms_pos.trans hm₃_ge) hε₁₀ hε₁₁ hbad_x
          rcases Th.mem_badLowerDenseSubsets_iff.mp hYx_bad with ⟨h1, h2, h3⟩
          exact ⟨Y_x, (SimpleGraph.edgeSampleGraph B₀).mem_badLowerDenseSubsets_iff.mpr
            ⟨h1, h2, fun hld ↦ h3 ((isLowerDensePair_edgeSampleGraph_bipEdgeFilter hdYZ Th h1
              Subset.rfl).mp hld)⟩, hYx_sub⟩
        choose f hf_mem hf_sub using hex_Yx
        refine ⟨X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} (f x), ?_, ?_⟩
        · simp only [ChoicesFor, hB₀_ld, hts, Bool.false_eq_true, ↓reduceIte]
          exact mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun x ↦ hf_mem x, rfl⟩
        · intro e he; rcases mem_biUnion.mp (Finset.mem_coe.mp he) with ⟨x, _, hx⟩
          rcases mem_bipartiteEdges_iff.mp hx with ⟨u, hu, y, hy, rfl⟩
          rw [mem_singleton.mp hu, SimpleGraph.mem_edgeSet]
          have hmem := (mem_inter.mp (hf_sub x hy)).1
          rw [SimpleGraph.mem_neighborFinset] at hmem; exact hThG hmem
      · have hex_P : ∀ x : {x // x ∈ X₀},
            ∃ P ∈ (SimpleGraph.edgeSampleGraph B₀).badLowerDensePairs ε₁ α (p : ℝ) Yh Zh qY qY,
              P.1 ⊆ Th.neighborFinset x.1 ∩ Yh ∧ P.2 ⊆ Th.neighborFinset x.1 ∩ Zh := fun x ↦ by
          have hxX'' := hX₀_sub x.2; have hbad_x := hX'b x.1 (hX₀_X' x.2)
          rw [hts, rightNbr_true] at hbad_x
          obtain ⟨P, hP_bad, hP₁, hP₂⟩ := exists_badLowerDensePairs_of_not_isLowerDensePair Th
            inter_subset_right inter_subset_right hqY_pos
            (mem_filter.mp hxX'').2.1 ((mem_filter.mp hxX'').2.2 hts) hε₁₀ hε₁₁ hbad_x
          rcases Th.mem_badLowerDensePairs_iff.mp hP_bad with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨P, (SimpleGraph.edgeSampleGraph B₀).mem_badLowerDensePairs_iff.mpr
            ⟨h1, h2, h3, h4, fun hld ↦ h5 ((isLowerDensePair_edgeSampleGraph_bipEdgeFilter hdYZ Th
              h1 h3).mp hld)⟩, hP₁, hP₂⟩
        choose f hf_mem hf_sub using hex_P
        refine ⟨X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} ((f x).1 ∪ (f x).2), ?_, ?_⟩
        · simp only [ChoicesFor, hB₀_ld, hts, ↓reduceIte]
          exact mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun x ↦ hf_mem x, rfl⟩
        · intro e he; rcases mem_biUnion.mp (Finset.mem_coe.mp he) with ⟨x, _, hx⟩
          rcases mem_bipartiteEdges_iff.mp hx with ⟨u, hu, w, hw, rfl⟩
          rw [mem_singleton.mp hu, SimpleGraph.mem_edgeSet]
          rcases mem_union.mp hw with hw₁ | hw₂
          · have hmem := (mem_inter.mp ((hf_sub x).1 hw₁)).1
            rw [SimpleGraph.mem_neighborFinset] at hmem; exact hThG hmem
          · have hmem := (mem_inter.mp ((hf_sub x).2 hw₂)).1
            rw [SimpleGraph.mem_neighborFinset] at hmem; exact hThG hmem
    · left; push Not at hK; rw [card_bipEdgeFilter_eq] at hK
      have hgt : 2 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ)) < (K_max : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (K_max : ℝ) + 1 ≤ (edgeCountOn (bipartiteEdges Yh Zh) G : ℝ) := by
        exact_mod_cast hK
      simp only [evA, Set.mem_ofPred, hcY, hcZ]; linarith
  have htriple_card : (#triples : ℝ) ≤ Real.exp (3 * (m_l : ℝ) * Real.log (N : ℝ)) := by
    have hc_nat : #triples ≤ N ^ (k_x + (m₂ + m₃)) := (card_le_card (filter_subset _ _)).trans (by
      rw [card_product, card_product, card_powersetCard, card_powersetCard, card_powersetCard,
        card_univ, Fintype.card_fin, Nat.pow_add N k_x (m₂ + m₃), Nat.pow_add N m₂ m₃]
      exact Nat.mul_le_mul (Nat.choose_le_pow N k_x)
        (Nat.mul_le_mul (Nat.choose_le_pow N m₂) (Nat.choose_le_pow N m₃)))
    have hsum_le : k_x + (m₂ + m₃) ≤ 3 * m_l := by have := hkx_m₁.trans hm₁_le; omega
    have hpow_le : N ^ (k_x + (m₂ + m₃)) ≤ N ^ (3 * m_l) := Nat.pow_le_pow_right hN1 hsum_le
    exact (Nat.cast_le.mpr (hc_nat.trans hpow_le)).trans ((nat_pow_le_exp_mul_log hN1).trans
      (Real.exp_le_exp.mpr (by push_cast; linarith)))
  have hpm₂₃_ge : 36 * (m_l : ℝ) * Real.log (N : ℝ) ≤ (p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ) := by
    push_cast; dsimp [m₂]
    calc 36 * (m_l : ℝ) * Real.log (N : ℝ) = (36 * Real.log (N : ℝ)) * (m_l : ℝ) := by ring
      _ ≤ ((p : ℝ) * (m_s : ℝ)) * (m_l : ℝ) := mul_le_mul_of_nonneg_right hp_ms (Nat.cast_nonneg _)
      _ ≤ ((p : ℝ) * (m₃ : ℝ)) * (m_l : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm₃_ge) hp₀.le) (Nat.cast_nonneg _)
      _ = (p : ℝ) * ((m_l : ℝ) * (m₃ : ℝ)) := by ring
  have hterm : ∀ T₃ ∈ triples,
      (SimpleGraph.binomialRandom (Fin N) p).real (evA T₃.2.1 T₃.2.2 ∪ evB T₃.1 T₃.2.1 T₃.2.2) ≤
        2 * Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ)) := by
    rintro ⟨X₀, Yh, Zh⟩ hT₃
    rcases mem_filter.mp hT₃ with ⟨hprod, hdXY, hdXZ, hdYZ⟩
    have hcX₀ : #X₀ = k_x := (mem_powersetCard.mp (mem_product.mp hprod).1).2
    have hcYh : #Yh = m₂ := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hprod).2).1).2
    have hcZh : #Zh = m₃ := (mem_powersetCard.mp (mem_product.mp (mem_product.mp hprod).2).2).2
    have hA_le : (SimpleGraph.binomialRandom (Fin N) p).real (evA Yh Zh) ≤
        Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ)) := by
      refine (binomialRandom_bipartiteEdges_ge_le_exp p hdYZ zero_le_one le_rfl).trans
        (Real.exp_le_exp.mpr ?_)
      have hml_nn : 0 ≤ (m_l : ℝ) * Real.log (N : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlog_pos.le
      rw [hcYh, hcZh]; push_cast at hpm₂₃_ge ⊢; ring_nf at hml_nn hpm₂₃_ge ⊢; linarith
    have hB_le : (SimpleGraph.binomialRandom (Fin N) p).real (evB X₀ Yh Zh) ≤
        Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ)) := by
      let M₀ : ℝ := if twoSided then
          Real.exp (-(28 / (μ₁ * α))) ^ qY * ((m_l.choose qY : ℝ) ^ 2)
        else Real.exp (-(24 / (μ₁ * α))) ^ qY * (m_l.choose qY : ℝ)
      let M_bad : ℝ := M₀ ^ k_x
      have hM₀_nn : 0 ≤ M₀ := by dsimp [M₀]; split_ifs <;> positivity
      have hM_nn : 0 ≤ M_bad := pow_nonneg hM₀_nn k_x
      have hF₁_top : bipartiteEdges Yh Zh ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset :=
        bipartiteEdges_subset_top hdYZ
      have hch_card : ∀ B₀ ⊆ bipartiteEdges Yh Zh, (#(ChoicesFor X₀ Yh Zh B₀) : ℝ) ≤ M_bad := by
        intro B₀ _; dsimp only [ChoicesFor]; split_ifs with hld hts
        · have hc_img : (#((Fintype.piFinset fun _ : {x // x ∈ X₀} ↦
              (SimpleGraph.edgeSampleGraph B₀).badLowerDensePairs ε₁ α (p : ℝ) Yh Zh qY qY).image
              fun f ↦ X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} ((f x).1 ∪ (f x).2)) : ℝ) ≤
              (#((SimpleGraph.edgeSampleGraph B₀).badLowerDensePairs
                ε₁ α (p : ℝ) Yh Zh qY qY) : ℝ) ^ k_x := by
            exact_mod_cast card_image_le.trans_eq (by
              rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, hcX₀])
          have hC₀_II_qY : C₀_II / (p : ℝ) ≤ (qY : ℝ) :=
            ((div_le_div_of_nonneg_right (le_max_right C₀_I C₀_II) hp₀.le).trans hC₀_qY).trans
              hqY_ge
          have hgk := hgkII (SimpleGraph.edgeSampleGraph B₀) Yh Zh qY hdYZ hC₀_II_qY
            (hcYh ▸ hqY_ml) (by simpa [hcZh, m₃, hts] using hqY_ml) hld
          refine hc_img.trans ?_; simp only [M_bad, M₀, hts, ↓reduceIte]
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k_x
          have hZh_eq : #Zh = m_l := by simpa [m₃, hts] using hcZh
          rw [hcYh, hZh_eq] at hgk; dsimp [m₂] at hgk; nlinarith [hgk]
        · have hc_img : (#((Fintype.piFinset fun _ : {x // x ∈ X₀} ↦
              (SimpleGraph.edgeSampleGraph B₀).badLowerDenseSubsets ε₁ α (p : ℝ) Yh Zh qY).image
              fun f ↦ X₀.attach.biUnion fun x ↦ bipartiteEdges {x.1} (f x)) : ℝ) ≤
              (#((SimpleGraph.edgeSampleGraph B₀).badLowerDenseSubsets
                ε₁ α (p : ℝ) Yh Zh qY) : ℝ) ^ k_x := by
            exact_mod_cast card_image_le.trans_eq (by
              rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, hcX₀])
          have hC₀_I_qY : C₀_I / (p : ℝ) ≤ (qY : ℝ) :=
            ((div_le_div_of_nonneg_right (le_max_left C₀_I C₀_II) hp₀.le).trans hC₀_qY).trans hqY_ge
          have hC₀_I_Zh : C₀_I / (p : ℝ) ≤ (#Zh : ℝ) :=
            ((div_le_div_of_nonneg_right (le_max_left C₀_I C₀_II) hp₀.le).trans hC₀_ms).trans
              (Nat.cast_le.mpr (hcZh ▸ hm₃_ge))
          have hgk := hgkI (SimpleGraph.edgeSampleGraph B₀) Yh Zh qY hdYZ hC₀_I_qY
            (hcYh ▸ hqY_ml) hC₀_I_Zh hld
          refine hc_img.trans ?_; simp only [M_bad, M₀, hts]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa [hcYh, m₂] using hgk) k_x
        · simp [hM_nn]
      have hch_mem : ∀ B₀ ⊆ bipartiteEdges Yh Zh, ∀ B₂ ∈ ChoicesFor X₀ Yh Zh B₀,
          B₂ ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset ∧
            Disjoint (bipartiteEdges Yh Zh) B₂ ∧ #B₂ = r_edge := by
        intro B₀ _ B₂ hB₂; dsimp only [ChoicesFor] at hB₂; split_ifs at hB₂ with hld hts
        · rcases mem_image.mp hB₂ with ⟨f, hf, rfl⟩
          have hf_all := Fintype.mem_piFinset.mp hf
          have hprops := biUnion_bipartiteEdges_singleton_props hdXY hdXZ hdYZ (2 * qY)
            (fun x ↦ (f x).1 ∪ (f x).2)
            (fun x ↦ by
              rcases (SimpleGraph.edgeSampleGraph B₀).mem_badLowerDensePairs_iff.mp (hf_all x) with
                ⟨h1, _, h3, _, _⟩
              exact union_subset_union h1 h3)
            (fun x ↦ by
              rcases (SimpleGraph.edgeSampleGraph B₀).mem_badLowerDensePairs_iff.mp (hf_all x) with
                ⟨h1, h2, h3, h4, _⟩
              rw [card_union_of_disjoint (Disjoint.mono h1 h3 hdYZ), h2, h4]; omega)
          simpa [r_edge, r₀, hts, hcX₀] using hprops
        · rcases mem_image.mp hB₂ with ⟨f, hf, rfl⟩
          have hf_all := Fintype.mem_piFinset.mp hf
          have hprops := biUnion_bipartiteEdges_singleton_props hdXY hdXZ hdYZ qY (fun x ↦ f x)
            (fun x ↦ ((SimpleGraph.edgeSampleGraph B₀).mem_badLowerDenseSubsets_iff.mp
              (hf_all x)).1.trans subset_union_left)
            (fun x ↦ ((SimpleGraph.edgeSampleGraph B₀).mem_badLowerDenseSubsets_iff.mp
              (hf_all x)).2.1)
          simpa [r_edge, r₀, hts, hcX₀] using hprops
        · exact False.elim (notMem_empty _ hB₂)
      refine (binomialRandom_cond_subgraphs_le p hF₁_top K_max r_edge hM_nn
        (ChoicesFor X₀ Yh Zh) hch_card hch_mem).trans ?_
      have hK_le : (K_max : ℝ) ≤ 2 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ)) :=
        Nat.floor_le (by positivity)
      have hprod_pow : M_bad * (p : ℝ) ^ r_edge = (M₀ * (p : ℝ) ^ r₀) ^ k_x := by
        dsimp [M_bad, r_edge]; rw [mul_comm k_x r₀, pow_mul, ← mul_pow]
      have hsingle_le : M₀ * (p : ℝ) ^ r₀ ≤ Real.exp (-(10 / μ₁) * (p : ℝ) * (m_l : ℝ)) := by
        have hch_exp := choose_mul_pow_le_exp m_l qY hp₀.le hqY_ml
        have h1_le_μ₁ : 1 ≤ 2 / μ₁ := by rw [le_div_iff₀ hμ₁₀]; linarith
        cases hts : twoSided
        · simp only [M₀, r₀, hts, Bool.false_eq_true, ↓reduceIte]
          have hexp_q : Real.exp (-(24 / (μ₁ * α))) ^ qY =
              Real.exp (-(24 / (μ₁ * α)) * (qY : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          calc Real.exp (-(24 / (μ₁ * α))) ^ qY * (m_l.choose qY : ℝ) * (p : ℝ) ^ qY
              = Real.exp (-(24 / (μ₁ * α)) * (qY : ℝ)) *
                  ((m_l.choose qY : ℝ) * (p : ℝ) ^ qY) := by rw [hexp_q, mul_assoc]
            _ ≤ Real.exp (-(24 / (μ₁ * α)) * (qY : ℝ)) * Real.exp ((p : ℝ) * (m_l : ℝ)) :=
                  mul_le_mul_of_nonneg_left hch_exp (Real.exp_pos _).le
            _ = Real.exp (-(24 / (μ₁ * α)) * (qY : ℝ) + (p : ℝ) * (m_l : ℝ)) :=
                  (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(10 / μ₁) * (p : ℝ) * (m_l : ℝ)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have h1 : (12 / μ₁) * (p : ℝ) * (m_l : ℝ) ≤ (24 / (μ₁ * α)) * (qY : ℝ) := by
                    have hm := mul_le_mul_of_nonneg_left hqY_ge (by positivity : 0 ≤ 24 / (μ₁ * α))
                    have heq : (24 / (μ₁ * α)) * ((α / 2) * (p : ℝ) * (m_l : ℝ)) =
                        (12 / μ₁) * (p : ℝ) * (m_l : ℝ) := by field_simp; ring
                    linarith
                  have h2 : (p : ℝ) * (m_l : ℝ) ≤ (2 / μ₁) * (p : ℝ) * (m_l : ℝ) := by
                    have := mul_le_mul_of_nonneg_right h1_le_μ₁
                      (by positivity : 0 ≤ (p : ℝ) * (m_l : ℝ))
                    linarith
                  have h3 : (12 / μ₁) * (p : ℝ) * (m_l : ℝ) - (2 / μ₁) * (p : ℝ) * (m_l : ℝ) =
                      (10 / μ₁) * (p : ℝ) * (m_l : ℝ) := by ring
                  linarith
        · simp only [M₀, r₀, hts, ↓reduceIte]
          have hexp_q : Real.exp (-(28 / (μ₁ * α))) ^ qY =
              Real.exp (-(28 / (μ₁ * α)) * (qY : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          calc Real.exp (-(28 / (μ₁ * α))) ^ qY * ((m_l.choose qY : ℝ) ^ 2) * (p : ℝ) ^ (2 * qY)
              = Real.exp (-(28 / (μ₁ * α)) * (qY : ℝ)) *
                  ((m_l.choose qY : ℝ) * (p : ℝ) ^ qY) ^ 2 := by
                  rw [hexp_q, mul_comm 2 qY, pow_mul]; ring
            _ ≤ Real.exp (-(28 / (μ₁ * α)) * (qY : ℝ)) *
                  (Real.exp ((p : ℝ) * (m_l : ℝ))) ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) hch_exp 2) (Real.exp_pos _).le
            _ = Real.exp (-(28 / (μ₁ * α)) * (qY : ℝ) + 2 * ((p : ℝ) * (m_l : ℝ))) := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
            _ ≤ Real.exp (-(10 / μ₁) * (p : ℝ) * (m_l : ℝ)) := by
                  refine Real.exp_le_exp.mpr ?_
                  have h1 : (14 / μ₁) * (p : ℝ) * (m_l : ℝ) ≤ (28 / (μ₁ * α)) * (qY : ℝ) := by
                    have hm := mul_le_mul_of_nonneg_left hqY_ge (by positivity : 0 ≤ 28 / (μ₁ * α))
                    have heq : (28 / (μ₁ * α)) * ((α / 2) * (p : ℝ) * (m_l : ℝ)) =
                        (14 / μ₁) * (p : ℝ) * (m_l : ℝ) := by field_simp; ring
                    linarith
                  have h2 : 2 * ((p : ℝ) * (m_l : ℝ)) ≤ (4 / μ₁) * (p : ℝ) * (m_l : ℝ) := by
                    have hm := mul_le_mul_of_nonneg_right h1_le_μ₁
                      (by positivity : 0 ≤ 2 * ((p : ℝ) * (m_l : ℝ)))
                    have heq : (2 / μ₁) * (2 * ((p : ℝ) * (m_l : ℝ))) =
                        (4 / μ₁) * (p : ℝ) * (m_l : ℝ) := by ring
                    linarith
                  have h3 : (14 / μ₁) * (p : ℝ) * (m_l : ℝ) - (4 / μ₁) * (p : ℝ) * (m_l : ℝ) =
                      (10 / μ₁) * (p : ℝ) * (m_l : ℝ) := by ring
                  linarith
      have hkx_pow : (M₀ * (p : ℝ) ^ r₀) ^ k_x ≤
          Real.exp (-5 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))) := by
        calc (M₀ * (p : ℝ) ^ r₀) ^ k_x
            ≤ (Real.exp (-(10 / μ₁) * (p : ℝ) * (m_l : ℝ))) ^ k_x :=
              pow_le_pow_left₀ (by positivity) hsingle_le k_x
          _ = Real.exp (-((k_x : ℝ) * ((10 / μ₁) * (p : ℝ) * (m_l : ℝ)))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-5 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hkx_ge : (μ₁ / 2) * (m₃ : ℝ) ≤ (k_x : ℝ) := by
                have hm_eq : m₁ = m₃ := rfl
                rw [← hm_eq]; exact Nat.le_ceil _
              have hmul := mul_le_mul_of_nonneg_right hkx_ge
                (by positivity : 0 ≤ (10 / μ₁) * (p : ℝ) * (m_l : ℝ))
              have heq : ((μ₁ / 2) * (m₃ : ℝ)) * ((10 / μ₁) * (p : ℝ) * (m_l : ℝ)) =
                  5 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ)) := by
                dsimp [m₂]; push_cast; field_simp; ring
              linarith
      calc Real.exp (K_max : ℝ) * M_bad * (p : ℝ) ^ r_edge
          = Real.exp (K_max : ℝ) * (M₀ * (p : ℝ) ^ r₀) ^ k_x := by rw [mul_assoc, hprod_pow]
        _ ≤ Real.exp (2 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))) *
              Real.exp (-5 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hK_le) hkx_pow (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-3 * ((p : ℝ) * ((m₂ * m₃ : ℕ) : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact (measureReal_union_le _ _).trans (by linarith)
  calc (SimpleGraph.binomialRandom (Fin N) p).real
        {G | ∃ (Th : SimpleGraph (Fin N)) (_ : DecidableRel Th.Adj), Th ≤ G ∧
          ∃ Xh Yh Zh : Finset (Fin N),
            isBadGen twoSided Th Xh Yh Zh m₁ m₂ m₃ α ε₁ ε_gk μ₁ η_hat (p : ℝ)}
      ≤ ∑ T₃ ∈ triples, (SimpleGraph.binomialRandom (Fin N) p).real
          (evA T₃.2.1 T₃.2.2 ∪ evB T₃.1 T₃.2.1 T₃.2.2) :=
        (measureReal_mono hcov (measure_ne_top _ _)).trans
          (MeasureTheory.measureReal_biUnion_finset_le _ _)
    _ ≤ (#triples : ℝ) * (2 * Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ))) := by
        simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
    _ ≤ Real.exp (3 * (m_l : ℝ) * Real.log (N : ℝ)) *
          (2 * Real.exp (-10 * (m_l : ℝ) * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_right htriple_card (by positivity)
    _ = 2 * Real.exp (-7 * (m_l : ℝ) * Real.log (N : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem exists_eta_regularity_inheritance_of_le_one
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {ε_star : ℝ}, 0 < ε_star →
        ∃ ε : Fin (Δ' + 1) → ℝ, 0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {γ : ℝ}, 0 < γ → ∃ C c_exp : ℝ, 1 < C ∧ 0 < c_exp ∧
            ∀ (N : ℕ), 1 ≤ N → ∀ (p : unitInterval),
              C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
              (SimpleGraph.binomialRandom (Fin N) p).real
                {G | ¬ ∀ k : Fin Δ',
                  HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
                (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  let μ₁ : ℝ := μ / 4
  have hμ₁₀ : 0 < μ₁ := by positivity
  have hμ₁₁ : μ₁ ≤ 1 := by dsimp [μ₁]; linarith
  let η_hat : ℝ := min (α / 8) (μ₁ / 8)
  have hηh₀ : 0 < η_hat := lt_min (by positivity) (by positivity)
  have hηhα : η_hat ≤ α / 8 := min_le_left _ _
  have hηhμ : 2 * η_hat ≤ μ₁ / 4 := by linarith [min_le_right (α / 8) (μ₁ / 8)]
  obtain ⟨η, hη₀, _, _, _, hred⟩ := exists_badGen_size_reduction.{0} hα₀ hα₁ hμ₀ hμ₁ hηh₀
  refine ⟨η, hη₀, fun {Δ'} _ {ε_star} hε_star ↦ ?_⟩
  have hstep : ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ α / 8 →
      ∃ (ε_prev B_step : ℝ), 0 < ε_prev ∧ ε_prev ≤ ε' ∧ 36 ≤ B_step ∧
        ∀ {γ : ℝ}, 0 < γ → ∀ (N : ℕ) (_hN3 : 3 ≤ N) (p : unitInterval), 0 < (p : ℝ) →
          B_step * Real.log (N : ℝ) ≤ γ * (N : ℝ) * (p : ℝ) ^ Δ →
          (SimpleGraph.binomialRandom (Fin N) p).real
            {G | ¬ HasDensenessProperty G Δ γ α ε' ε_prev μ η (p : ℝ)} ≤
            4 * Real.exp (-7 * (γ * (p : ℝ) ^ (Δ - 2) * (N : ℝ)) * Real.log (N : ℝ)) := by
    intro ε' hε'₀ hε'α
    let ε₁ : ℝ := ε' / 4
    have hε₁₀ : 0 < ε₁ := by positivity
    have hε₁₁ : ε₁ ≤ 1 := by dsimp [ε₁]; linarith
    obtain ⟨ε_gkI, C₀_I, hε_gkI, hC₀_I, hgkI⟩ :=
      SimpleGraph.gerke_kohayakawa_rodl_steger_oneSided.{0} hα₀ hα₁ hε₁₀
        (Real.exp_pos (-(24 / (μ₁ * α))))
    obtain ⟨ε_gkII, C₀_II, hε_gkII, hC₀_II, hgkII⟩ :=
      SimpleGraph.gerke_kohayakawa_rodl_steger_equal_card.{0} hα₀ hα₁ hε₁₀
        (Real.exp_pos (-(28 / (μ₁ * α))))
    let ε_gk : ℝ := min ε_gkI ε_gkII
    obtain ⟨ε_red, C_red, hε_red₀, _, _, hstep_red⟩ := hred hε'₀ hε'α (lt_min hε_gkI hε_gkII)
    let ε_prev : ℝ := min ε_red ε'
    let B_step : ℝ :=
      max 36 (max (C_red + 1) (max ((2 / α) * max C₀_I C₀_II + 10) (8 / α + 10)))
    have hB_pos : 0 ≤ B_step := (by norm_num : (0 : ℝ) ≤ 36).trans (le_max_left _ _)
    refine ⟨ε_prev, B_step, lt_min hε_red₀ hε'₀, min_le_right _ _, le_max_left _ _,
      fun {γ} hγ N hN3 p hp₀ hB_p ↦ ?_⟩
    classical
    have hp₁ : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hlog_gt1 : 1 < Real.log (N : ℝ) := log_gt_one_of_three_le hN3
    have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog_gt1
    let x₁ : ℝ := γ * (p : ℝ) ^ (Δ - 1) * (N : ℝ)
    let x₂ : ℝ := γ * (p : ℝ) ^ (Δ - 2) * (N : ℝ)
    let m_s : ℕ := ⌈x₁⌉₊; let m_l : ℕ := ⌈x₂⌉₊
    have hpx₁ : B_step * Real.log (N : ℝ) ≤ (p : ℝ) * x₁ := by
      refine hB_p.trans_eq ?_; dsimp [x₁]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
      rw [show d + 2 - 1 = d + 1 by omega, pow_succ]; ring
    have hpx₂ : (p : ℝ) * x₂ = x₁ := by
      dsimp [x₁, x₂]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
      rw [show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega, pow_succ]; ring
    have hx₁_le_x₂ : x₁ ≤ x₂ := by
      rw [← hpx₂]; exact (mul_le_mul_of_nonneg_right hp₁ (by positivity)).trans_eq (one_mul x₂)
    have hms_ml : m_s ≤ m_l := Nat.ceil_mono hx₁_le_x₂
    have hB_lt_px₁ : B_step ≤ (p : ℝ) * x₁ :=
      (le_mul_of_one_le_right hB_pos hlog_gt1.le).trans hpx₁
    have hp_ms : 36 * Real.log (N : ℝ) ≤ (p : ℝ) * (m_s : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left 36 _) hlog_pos.le).trans
        (hpx₁.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil x₁) hp₀.le))
    have hCred_B : C_red ≤ B_step :=
      (by linarith : C_red ≤ C_red + 1).trans ((le_max_left _ _).trans (le_max_right 36 _))
    have hCred_ms : C_red / (p : ℝ) ≤ (m_s : ℝ) :=
      (div_le_iff₀ hp₀).mpr (hCred_B.trans (hB_lt_px₁.trans
        (mul_le_mul_of_nonneg_left (Nat.le_ceil x₁) hp₀.le) |>.trans_eq (mul_comm _ _)))
    have hCred_ml_p2 : C_red / (p : ℝ) ^ 2 ≤ (m_l : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hp₀)]
      have h1 : (p : ℝ) * x₁ ≤ (m_l : ℝ) * (p : ℝ) ^ 2 := by
        calc (p : ℝ) * x₁ = x₂ * (p : ℝ) ^ 2 := by rw [← hpx₂]; ring
          _ ≤ (m_l : ℝ) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (Nat.le_ceil x₂) (sq_nonneg _)
      exact hCred_B.trans (hB_lt_px₁.trans h1)
    have hC₀_B : (2 / α) * max C₀_I C₀_II ≤ B_step :=
      (by linarith : (2 / α) * max C₀_I C₀_II ≤ (2 / α) * max C₀_I C₀_II + 10).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 36 _)))
    have hmaxC₀_B : max C₀_I C₀_II ≤ B_step := by
      have h2α : 1 ≤ 2 / α := by rw [le_div_iff₀ hα₀]; linarith
      exact (le_mul_of_one_le_left (le_max_of_le_left hC₀_I.le) h2α).trans hC₀_B
    have hC₀_ms : max C₀_I C₀_II / (p : ℝ) ≤ (m_s : ℝ) :=
      (div_le_iff₀ hp₀).mpr (hmaxC₀_B.trans (hB_lt_px₁.trans
        (mul_le_mul_of_nonneg_left (Nat.le_ceil x₁) hp₀.le) |>.trans_eq (mul_comm _ _)))
    have hC₀_qY : max C₀_I C₀_II / (p : ℝ) ≤ (α / 2) * (p : ℝ) * (m_l : ℝ) := by
      rw [div_le_iff₀ hp₀]
      have h1 : max C₀_I C₀_II ≤ (α / 2) * B_step := by
        have hm := mul_le_mul_of_nonneg_left hC₀_B (by positivity : 0 ≤ α / 2)
        have heq : (α / 2) * ((2 / α) * max C₀_I C₀_II) = max C₀_I C₀_II := by field_simp
        linarith
      calc max C₀_I C₀_II ≤ (α / 2) * ((p : ℝ) * x₁) :=
            h1.trans (mul_le_mul_of_nonneg_left hB_lt_px₁ (by positivity))
        _ = ((α / 2) * (p : ℝ) * x₂) * (p : ℝ) := by rw [← hpx₂]; ring
        _ ≤ ((α / 2) * (p : ℝ) * (m_l : ℝ)) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.le_ceil x₂) (by positivity)) hp₀.le
    have h4_pml : 4 ≤ (α / 2) * (p : ℝ) * (m_l : ℝ) := by
      have h8 : 8 / α ≤ B_step :=
        (by linarith : 8 / α ≤ 8 / α + 10).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 36 _)))
      have h4B : 4 ≤ (α / 2) * B_step := by
        have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ α / 2)
        have heq : (α / 2) * (8 / α) = 4 := by field_simp; ring
        linarith
      calc (4 : ℝ) ≤ (α / 2) * ((p : ℝ) * x₁) :=
            h4B.trans (mul_le_mul_of_nonneg_left hB_lt_px₁ (by positivity))
        _ ≤ (α / 2) * x₁ :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hp₁ (by positivity)).trans_eq (one_mul x₁))
              (by positivity)
        _ = (α / 2) * (p : ℝ) * x₂ := by rw [← hpx₂]; ring
        _ ≤ (α / 2) * (p : ℝ) * (m_l : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.le_ceil x₂) (by positivity)
    let evF : Set (SimpleGraph (Fin N)) :=
      {G | ∃ (Th : SimpleGraph (Fin N)) (_ : DecidableRel Th.Adj), Th ≤ G ∧
        ∃ Xh Yh Zh : Finset (Fin N),
          isBadGen false Th Xh Yh Zh m_s m_l m_s α ε₁ ε_gk μ₁ η_hat (p : ℝ)}
    let evT : Set (SimpleGraph (Fin N)) :=
      {G | ∃ (Th : SimpleGraph (Fin N)) (_ : DecidableRel Th.Adj), Th ≤ G ∧
        ∃ Xh Yh Zh : Finset (Fin N),
          isBadGen true Th Xh Yh Zh m_l m_l m_l α ε₁ ε_gk μ₁ η_hat (p : ℝ)}
    have hsub_union : {G : SimpleGraph (Fin N) |
        ¬ HasDensenessProperty G Δ γ α ε' ε_prev μ η (p : ℝ)} ⊆ evF ∪ evT := by
      intro G hG; rw [Set.mem_ofPred, hasDensenessProperty_iff] at hG; push Not at hG
      rcases hG with ⟨T, _, hTG, X, Y, Z, M₁, M₂, M₃, hcases⟩
      by_cases hI : γ * (p : ℝ) ^ (Δ - 1) * (Fintype.card (Fin N) : ℝ) ≤ (M₁ : ℝ) →
          γ * (p : ℝ) ^ (Δ - 2) * (Fintype.card (Fin N) : ℝ) ≤ (M₂ : ℝ) →
          γ * (p : ℝ) ^ (Δ - 1) * (Fintype.card (Fin N) : ℝ) ≤ (M₃ : ℝ) →
          ¬ IsBadTripartiteI T X Y Z M₁ M₂ M₃ α ε' ε_prev μ η (p : ℝ)
      · obtain ⟨hM₁, hM₂, hM₃, hbadII⟩ := hcases hI
        have hbad_red : isBadGen true T X Y Z M₁ M₂ M₃ α ε' ε_red μ η (p : ℝ) := by
          rw [isBadGen_true, isBadTripartiteII_iff]
          rcases isBadTripartiteII_iff.mp hbadII with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdYZ, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdYZ.mono_eps (min_le_left _ _) hp₀.le, h10⟩
        obtain ⟨Th, iTh, hThT, Xh, _, Yh, _, Zh, _, hTh_bad⟩ :=
          hstep_red true T X Y Z M₁ M₂ M₃ m_l m_l m_l hp₀ hp₁
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₁))
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₂))
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₃))
            (hCred_ms.trans (Nat.cast_le.mpr hms_ml)) hCred_ml_p2
            (hCred_ms.trans (Nat.cast_le.mpr hms_ml)) hbad_red
        exact Or.inr ⟨Th, iTh, hThT.trans hTG, Xh, Yh, Zh, hTh_bad⟩
      · push Not at hI; rcases hI with ⟨hM₁, hM₂, hM₃, hbadI⟩
        have hbad_red : isBadGen false T X Y Z M₁ M₂ M₃ α ε' ε_red μ η (p : ℝ) := by
          rw [isBadGen_false, isBadTripartiteI_iff]
          rcases isBadTripartiteI_iff.mp hbadI with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdYZ, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hdYZ.mono_eps (min_le_left _ _) hp₀.le, h10⟩
        obtain ⟨Th, iTh, hThT, Xh, _, Yh, _, Zh, _, hTh_bad⟩ :=
          hstep_red false T X Y Z M₁ M₂ M₃ m_s m_l m_s hp₀ hp₁
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₁] using hM₁))
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₂] using hM₂))
            (Nat.ceil_le.mpr (by simpa [Fintype.card_fin, x₁] using hM₃))
            hCred_ms hCred_ml_p2 hCred_ms hbad_red
        exact Or.inl ⟨Th, iTh, hThT.trans hTG, Xh, Yh, Zh, hTh_bad⟩
    have hgkI' : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (Y Z : Finset (Fin N)) (q : ℕ),
        Disjoint Y Z → C₀_I / (p : ℝ) ≤ (q : ℝ) → q ≤ #Y → C₀_I / (p : ℝ) ≤ (#Z : ℝ) →
        G.IsLowerDensePair ε_gk α (p : ℝ) Y Z →
        (#(G.badLowerDenseSubsets ε₁ α (p : ℝ) Y Z q) : ℝ) ≤
          Real.exp (-(24 / (μ₁ * α))) ^ q * ((#Y).choose q : ℝ) := fun G _ Y Z q hd hq hqY hZ hld ↦
      hgkI G Y Z q hd hp₀ hp₁ hq hqY hZ (hld.mono_eps (min_le_left _ _) hp₀.le)
    have hgkII' : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (Y Z : Finset (Fin N)) (q : ℕ),
        Disjoint Y Z → C₀_II / (p : ℝ) ≤ (q : ℝ) → q ≤ #Y → q ≤ #Z →
        G.IsLowerDensePair ε_gk α (p : ℝ) Y Z →
        (#(G.badLowerDensePairs ε₁ α (p : ℝ) Y Z q q) : ℝ) ≤
          Real.exp (-(28 / (μ₁ * α))) ^ q * ((#Y).choose q : ℝ) * ((#Z).choose q : ℝ) :=
      fun G _ Y Z q hd hq hqY hqZ hld ↦
        hgkII G Y Z q hd hp₀ hp₁ hq hqY hqZ (hld.mono_eps (min_le_right _ _) hp₀.le)
    have hprobF := fixed_size_badGen_prob_le hN3 p hp₀ false hα₀ hα₁ hμ₁₀ hμ₁₁ hηh₀ hηhα hηhμ
      hε₁₀ hε₁₁ hgkI' hgkII' hms_ml hp_ms hC₀_ms hC₀_qY h4_pml
    have hprobT := fixed_size_badGen_prob_le hN3 p hp₀ true hα₀ hα₁ hμ₁₀ hμ₁₁ hηh₀ hηhα hηhμ
      hε₁₀ hε₁₁ hgkI' hgkII' hms_ml hp_ms hC₀_ms hC₀_qY h4_pml
    have hexp_x₂ : Real.exp (-7 * (m_l : ℝ) * Real.log (N : ℝ)) ≤
        Real.exp (-7 * x₂ * Real.log (N : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil x₂, hlog_pos.le])
    exact ((measureReal_mono hsub_union (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)).trans ((add_le_add hprobF hprobT).trans (by linarith))
  have hchain : ∀ m : ℕ, ∃ (ε_seq : Fin (m + 1) → ℝ) (B_max : ℝ),
      0 < ε_seq 0 ∧ Monotone ε_seq ∧ ε_seq (Fin.last m) ≤ min ε_star (α / 8) ∧ 36 ≤ B_max ∧
      ∀ {γ : ℝ}, 0 < γ → ∀ (k : Fin m) (N : ℕ) (_hN3 : 3 ≤ N) (p : unitInterval), 0 < (p : ℝ) →
        B_max * Real.log (N : ℝ) ≤ γ * (N : ℝ) * (p : ℝ) ^ Δ →
        (SimpleGraph.binomialRandom (Fin N) p).real
          {G | ¬ HasDensenessProperty G Δ γ α (ε_seq k.succ) (ε_seq k.castSucc) μ η (p : ℝ)} ≤
          4 * Real.exp (-7 * (γ * (p : ℝ) ^ (Δ - 2) * (N : ℝ)) * Real.log (N : ℝ)) := by
    intro m; induction m with
    | zero =>
      exact ⟨fun _ ↦ min ε_star (α / 8), 36, lt_min hε_star (by positivity), monotone_const,
        le_rfl, le_rfl, fun _ k ↦ Fin.elim0 k⟩
    | succ m ih =>
      obtain ⟨ε_ih, B_ih, hε_ih0, hmono_ih, htop_ih, hB_ih, hprob_ih⟩ := ih
      have hε0_le_α : ε_ih 0 ≤ α / 8 :=
        (hmono_ih (Fin.zero_le (Fin.last m))).trans (htop_ih.trans (min_le_right _ _))
      obtain ⟨ε_new, B_new, hε_new0, hε_new_le, hB_new, hprob_new⟩ := hstep hε_ih0 hε0_le_α
      let ε_seq : Fin (m + 2) → ℝ := Fin.cons ε_new ε_ih
      have hmono_seq : Monotone ε_seq := fun i j ↦ Fin.cases
        (Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ hε_new_le.trans (hmono_ih (Fin.zero_le j'))) j)
        (fun i' ↦ Fin.cases (fun h ↦ False.elim (by simp at h))
          (fun j' h ↦ hmono_ih (Fin.succ_le_succ_iff.mp h)) j) i
      have htop_seq : ε_seq (Fin.last (m + 1)) ≤ min ε_star (α / 8) := by
        rw [show Fin.last (m + 1) = (Fin.last m).succ from Fin.ext rfl]
        dsimp only [ε_seq]; rw [Fin.cons_succ]; exact htop_ih
      refine ⟨ε_seq, max B_ih B_new, by dsimp only [ε_seq]; rw [Fin.cons_zero]; exact hε_new0,
        hmono_seq, htop_seq, hB_ih.trans (le_max_left _ _), fun {γ} hγ k N hN3 p hp₀ hB_p ↦ ?_⟩
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · dsimp only [ε_seq]; rw [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
        exact hprob_new hγ N hN3 p hp₀ ((mul_le_mul_of_nonneg_right (le_max_right _ _)
          (zero_lt_one.trans (log_gt_one_of_three_le hN3)).le).trans hB_p)
      · dsimp only [ε_seq]; rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ]
        exact hprob_ih hγ k' N hN3 p hp₀ ((mul_le_mul_of_nonneg_right (le_max_left _ _)
          (zero_lt_one.trans (log_gt_one_of_three_le hN3)).le).trans hB_p)
  obtain ⟨ε_seq, B_max, hε0, hmono, htop, hB_max, hprob_each⟩ := hchain Δ'
  refine ⟨ε_seq, hε0, hmono, htop.trans (min_le_left _ _), fun {γ} hγ ↦ ?_⟩
  let B_all : ℝ := max B_max (4 * (Δ' : ℝ) + 10)
  let C : ℝ := max 2 (B_all / γ + 2)
  have hC2 : 2 ≤ C := le_max_left _ _
  refine ⟨C, γ, lt_of_lt_of_le one_lt_two hC2, hγ, fun N hN1 p hp ↦ ?_⟩
  have hp_pos : 0 < (p : ℝ) :=
    (mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg
      (Real.log_nonneg (by exact_mod_cast hN1)) (by positivity)) _)).trans_lt hp
  rcases le_or_gt N 2 with hN2 | hN3
  · have hemp : {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
        HasDensenessProperty G Δ γ α (ε_seq k.succ) (ε_seq k.castSucc) μ η (p : ℝ)} = ∅ := by
      ext G; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_not]
      exact fun _ ↦ hasDensenessProperty_of_card_le_two (by simpa using hN1) (by simpa using hN2)
        G Δ hγ hp_pos
    rw [hemp, MeasureTheory.measureReal_empty]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · have hlog_gt1 : 1 < Real.log (N : ℝ) := log_gt_one_of_three_le hN3
    have hlog_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlog_gt1
    have hCp : C ^ Δ * Real.log (N : ℝ) < (N : ℝ) * (p : ℝ) ^ Δ :=
      c_pow_log_lt_mul_pow (by omega) hN3 (by linarith) hp
    have hCΔ_ge_C : C ≤ C ^ Δ := le_self_pow₀ (by linarith) (by omega)
    have hBall_C : B_all ≤ γ * C ^ Δ := by
      have h1 : B_all < C * γ := (div_lt_iff₀ hγ).mp
        (lt_of_lt_of_le (by linarith) (le_max_right 2 _))
      linarith [mul_le_mul_of_nonneg_right hCΔ_ge_C hγ.le]
    have hBall_p : B_all * Real.log (N : ℝ) ≤ γ * (N : ℝ) * (p : ℝ) ^ Δ := by
      have h1 := mul_le_mul_of_nonneg_right hBall_C hlog_pos.le
      have h2 := mul_le_mul_of_nonneg_left hCp.le hγ.le; ring_nf at h1 h2 ⊢; linarith
    have hBmax_p : B_max * Real.log (N : ℝ) ≤ γ * (N : ℝ) * (p : ℝ) ^ Δ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le).trans hBall_p
    let x₂ : ℝ := γ * (p : ℝ) ^ (Δ - 2) * (N : ℝ)
    have hB_le_x₂ : B_all ≤ x₂ := by
      have hp_le : (p : ℝ) ^ Δ ≤ (p : ℝ) ^ (Δ - 2) :=
        pow_le_pow_of_le_one hp_pos.le (unitInterval.le_one p) (by omega)
      have h1 : γ * (N : ℝ) * (p : ℝ) ^ Δ ≤ x₂ := by
        dsimp [x₂]; exact (mul_le_mul_of_nonneg_left hp_le (by positivity)).trans_eq (by ring)
      exact (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 36).trans
        (hB_max.trans (le_max_left _ _))) hlog_gt1.le).trans (hBall_p.trans h1)
    have hcov_k : {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
          HasDensenessProperty G Δ γ α (ε_seq k.succ) (ε_seq k.castSucc) μ η (p : ℝ)} ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin Δ')),
          {G | ¬ HasDensenessProperty G Δ γ α (ε_seq k.succ) (ε_seq k.castSucc) μ η (p : ℝ)} := by
      intro G hG; simp only [Set.mem_ofPred, not_forall] at hG; rcases hG with ⟨k, hk⟩
      exact Set.mem_iUnion₂.mpr ⟨k, mem_univ k, hk⟩
    have h4Δ'_exp : 4 * (Δ' : ℝ) ≤ Real.exp (6 * x₂ * Real.log (N : ℝ)) := by
      have h1 : 4 * (Δ' : ℝ) ≤ B_all :=
        (by linarith : 4 * (Δ' : ℝ) ≤ 4 * (Δ' : ℝ) + 10).trans (le_max_right _ _)
      have hx₂_nn : 0 ≤ x₂ := ((by norm_num : (0 : ℝ) ≤ 36).trans
        (hB_max.trans (le_max_left _ _))).trans hB_le_x₂
      exact ((by nlinarith [hlog_gt1] : 4 * (Δ' : ℝ) ≤ 6 * x₂ * Real.log (N : ℝ)).trans
        (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
    calc (SimpleGraph.binomialRandom (Fin N) p).real
          {G | ¬ ∀ k : Fin Δ',
            HasDensenessProperty G Δ γ α (ε_seq k.succ) (ε_seq k.castSucc) μ η (p : ℝ)}
        ≤ ∑ _k ∈ (Finset.univ : Finset (Fin Δ')), 4 * Real.exp (-7 * x₂ * Real.log (N : ℝ)) :=
          ((measureReal_mono hcov_k (measure_ne_top _ _)).trans
            (MeasureTheory.measureReal_biUnion_finset_le _ _)).trans
            (sum_le_sum fun k _ ↦ hprob_each hγ k N hN3 p hp_pos hBmax_p)
      _ = (4 * (Δ' : ℝ)) * Real.exp (-7 * x₂ * Real.log (N : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ Real.exp (6 * x₂ * Real.log (N : ℝ)) * Real.exp (-7 * x₂ * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right h4Δ'_exp (Real.exp_pos _).le
      _ = Real.exp (-(x₂ * Real.log (N : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ = (N : ℝ) ^ (-(γ * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
          rw [exp_neg_mul_log_eq_rpow hN1]; congr 1; dsimp [x₂]; ring

/-! ### 3. Master Lemma A.3 -/

private theorem exists_eta_eps_regularity_inheritance
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {ε_star : ℝ}, 0 < ε_star →
        ∃ ε : Fin (Δ' + 1) → ℝ, 0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {γ : ℝ}, 0 < γ → ∃ C c_exp : ℝ, 1 < C ∧ 0 < c_exp ∧
            ∀ (N : ℕ), 1 ≤ N → ∀ (p : unitInterval),
              C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
              (SimpleGraph.binomialRandom (Fin N) p).real
                {G | ¬ ∀ k : Fin Δ',
                  HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
                (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  rcases le_or_gt α 1 with hα₁ | hα_gt
  · let μ₀ := min μ 1
    obtain ⟨η, hη, hbody⟩ := exists_eta_regularity_inheritance_of_le_one hΔ hα hα₁
      (lt_min hμ zero_lt_one) (min_le_right _ _)
    refine ⟨η, hη, fun {Δ'} hΔ' {ε_star} hε_star ↦ ?_⟩
    obtain ⟨ε, hε0, hmono, htop, hγ_body⟩ := hbody hΔ' hε_star
    refine ⟨ε, hε0, hmono, htop, fun {γ} hγ ↦ ?_⟩
    obtain ⟨C, c_exp, hC, hc_exp, hprob⟩ := hγ_body hγ
    refine ⟨C, c_exp, hC, hc_exp, fun N hN1 p hp ↦ ?_⟩
    have hsub : {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
          HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ⊆
        {G : SimpleGraph (Fin N) | ¬ ∀ k : Fin Δ',
          HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ₀ η (p : ℝ)} :=
      fun G hG hall ↦ hG fun k ↦ (hall k).mono_mu (min_le_left μ 1)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hprob N hN1 p hp)
  · exact exists_eta_regularity_inheritance_of_one_lt_alpha hΔ hα_gt hμ

/-- Strengthened quantifier form of **Lemma A.3 (`\label{lem:regularity-inheritance}`,
`main.tex:673–680`)** on induced subgraphs `G.induce (S : Set V)`, returning `η` and `ε`
independently of `γ` before quantifying over `γ > 0`. -/
theorem exists_eta_eps_regularity_inheritance_induce.{u}
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {ε_star : ℝ}, 0 < ε_star →
        ∃ ε : Fin (Δ' + 1) → ℝ, 0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {γ : ℝ}, 0 < γ → ∃ C c_exp : ℝ, 1 < C ∧ 0 < c_exp ∧
            ∀ {V : Type u} [Finite V] [DecidableEq V] (S : Finset V), 1 ≤ #S →
              ∀ (p : unitInterval),
                C * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
                (SimpleGraph.binomialRandom V p).real
                  {G | ¬ ∀ k : Fin Δ',
                    HasDensenessProperty (G.induce (S : Set V)) Δ γ α
                      (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
                  (#S : ℝ) ^ (-(c_exp * (#S : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  obtain ⟨η, hη, hbody⟩ := exists_eta_eps_regularity_inheritance hΔ hα hμ
  refine ⟨η, hη, fun {Δ'} hΔ' {ε_star} hε_star ↦ ?_⟩
  obtain ⟨ε, hε0, hmono, htop, hγ_body⟩ := hbody hΔ' hε_star
  refine ⟨ε, hε0, hmono, htop, fun {γ} hγ ↦ ?_⟩
  obtain ⟨C, c_exp, hC, hc_exp, hfail⟩ := hγ_body hγ
  refine ⟨C, c_exp, hC, hc_exp, fun {V} _ _ S hS1 p hp ↦ ?_⟩
  let e : Fin #S ≃ (S : Set V) := Fintype.equivOfCardEq (by simp [Fintype.card_coe])
  let E : Set (SimpleGraph (Fin #S)) :=
    {H | ¬ ∀ k : Fin Δ', HasDensenessProperty H Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)}
  have heq : {G : SimpleGraph V | ¬ ∀ k : Fin Δ',
        HasDensenessProperty (G.induce (S : Set V)) Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} =
      {G : SimpleGraph V | (G.induce (S : Set V)).comap e ∈ E} := by
    ext G; simp only [E, Set.mem_ofPred]
    exact not_congr (forall_congr' fun k ↦
      (hasDensenessProperty_congr_iso (SimpleGraph.Iso.comap e (G.induce (S : Set V)))).symm)
  rw [heq, binomialRandom_real_induce_comap S e p E]; exact hfail #S hS1 p hp

/-- **Lemma A.3 (`\label{lem:regularity-inheritance}`, `main.tex:673–675`)** in failure-probability
form on `G(Fin N, p)`. -/
theorem exists_eta_regularity_inheritance
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {γ ε_star : ℝ}, 0 < γ → 0 < ε_star →
        ∃ (C c_exp : ℝ) (ε : Fin (Δ' + 1) → ℝ),
          1 < C ∧ 0 < c_exp ∧
          0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (p : unitInterval),
            C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
            (SimpleGraph.binomialRandom (Fin N) p).real
              {G | ¬ ∀ k : Fin Δ',
                HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
              (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  obtain ⟨η, hη, hbody⟩ := exists_eta_eps_regularity_inheritance hΔ hα hμ
  refine ⟨η, hη, fun {Δ'} hΔ' {γ ε_star} hγ hε_star ↦ ?_⟩
  obtain ⟨ε, hε0, hmono, htop, hγ_body⟩ := hbody hΔ' hε_star
  obtain ⟨C, c_exp, hC, hc_exp, hfail⟩ := hγ_body hγ
  exact ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, hfail⟩

/-- Induced-subgraph failure-probability version of Lemma A.3 on `G.induce (S : Set V)`. -/
theorem exists_eta_regularity_inheritance_induce.{u}
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {γ ε_star : ℝ}, 0 < γ → 0 < ε_star →
        ∃ (C c_exp : ℝ) (ε : Fin (Δ' + 1) → ℝ),
          1 < C ∧ 0 < c_exp ∧
          0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {V : Type u} [Finite V] [DecidableEq V] (S : Finset V), 1 ≤ #S →
            ∀ (p : unitInterval),
              C * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
              (SimpleGraph.binomialRandom V p).real
                {G | ¬ ∀ k : Fin Δ',
                  HasDensenessProperty (G.induce (S : Set V)) Δ γ α
                    (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} ≤
                (#S : ℝ) ^ (-(c_exp * (#S : ℝ) * (p : ℝ) ^ (Δ - 2))) := by
  obtain ⟨η, hη, hbody⟩ := exists_eta_eps_regularity_inheritance_induce.{u} hΔ hα hμ
  refine ⟨η, hη, fun {Δ'} hΔ' {γ ε_star} hγ hε_star ↦ ?_⟩
  obtain ⟨ε, hε0, hmono, htop, hγ_body⟩ := hbody hΔ' hε_star
  obtain ⟨C, c_exp, hC, hc_exp, hfail⟩ := hγ_body hγ
  exact ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, hfail⟩

/-- **Lemma A.3 (`\label{lem:regularity-inheritance}`, `main.tex:673–675`)** in lower-bound
success-probability form `≥ 1 - N ^ (-(c_exp * N * p ^ (Δ - 2)))`. -/
theorem exists_regularity_inheritance_prob_ge
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {γ ε_star : ℝ}, 0 < γ → 0 < ε_star →
        ∃ (C c_exp : ℝ) (ε : Fin (Δ' + 1) → ℝ),
          1 < C ∧ 0 < c_exp ∧
          0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ (N : ℕ), 1 ≤ N → ∀ (p : unitInterval),
            C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
            1 - (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) ≤
              (SimpleGraph.binomialRandom (Fin N) p).real
                {G | ∀ k : Fin Δ',
                  HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} := by
  obtain ⟨η, hη, hbody⟩ := exists_eta_regularity_inheritance hΔ hα hμ
  refine ⟨η, hη, fun {Δ'} hΔ' {γ ε_star} hγ hε_star ↦ ?_⟩
  obtain ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, hfail⟩ := hbody hΔ' hγ hε_star
  refine ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, fun N hN1 p hp ↦ ?_⟩
  let E : Set (SimpleGraph (Fin N)) :=
    {G | ∀ k : Fin Δ', HasDensenessProperty G Δ γ α (ε k.succ) (ε k.castSucc) μ η (p : ℝ)}
  have hsum : (SimpleGraph.binomialRandom (Fin N) p).real E +
      (SimpleGraph.binomialRandom (Fin N) p).real Eᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl E.toFinite.measurableSet, probReal_univ]
  have hcompl : (SimpleGraph.binomialRandom (Fin N) p).real Eᶜ ≤
      (N : ℝ) ^ (-(c_exp * (N : ℝ) * (p : ℝ) ^ (Δ - 2))) := hfail N hN1 p hp
  linarith

/-- Induced-subgraph success-probability version of Lemma A.3 on `G.induce (S : Set V)`. -/
theorem exists_regularity_inheritance_prob_ge_induce.{u}
    {Δ : ℕ} (hΔ : 2 ≤ Δ) {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {Δ' : ℕ}, 2 ≤ Δ' → ∀ {γ ε_star : ℝ}, 0 < γ → 0 < ε_star →
        ∃ (C c_exp : ℝ) (ε : Fin (Δ' + 1) → ℝ),
          1 < C ∧ 0 < c_exp ∧
          0 < ε 0 ∧ Monotone ε ∧ ε (Fin.last Δ') ≤ ε_star ∧
          ∀ {V : Type u} [Finite V] [DecidableEq V] (S : Finset V), 1 ≤ #S →
            ∀ (p : unitInterval),
              C * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
              1 - (#S : ℝ) ^ (-(c_exp * (#S : ℝ) * (p : ℝ) ^ (Δ - 2))) ≤
                (SimpleGraph.binomialRandom V p).real
                  {G | ∀ k : Fin Δ',
                    HasDensenessProperty (G.induce (S : Set V)) Δ γ α
                      (ε k.succ) (ε k.castSucc) μ η (p : ℝ)} := by
  obtain ⟨η, hη, hbody⟩ := exists_eta_regularity_inheritance_induce.{u} hΔ hα hμ
  refine ⟨η, hη, fun {Δ'} hΔ' {γ ε_star} hγ hε_star ↦ ?_⟩
  obtain ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, hfail⟩ := hbody hΔ' hγ hε_star
  refine ⟨C, c_exp, ε, hC, hc_exp, hε0, hmono, htop, fun {V} _ _ S hS1 p hp ↦ ?_⟩
  let _ := Fintype.ofFinite V
  let E : Set (SimpleGraph V) :=
    {G | ∀ k : Fin Δ', HasDensenessProperty (G.induce (S : Set V)) Δ γ α
      (ε k.succ) (ε k.castSucc) μ η (p : ℝ)}
  have hsum : (SimpleGraph.binomialRandom V p).real E +
      (SimpleGraph.binomialRandom V p).real Eᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl E.toFinite.measurableSet, probReal_univ]
  have hcompl : (SimpleGraph.binomialRandom V p).real Eᶜ ≤
      (#S : ℝ) ^ (-(c_exp * (#S : ℝ) * (p : ℝ) ^ (Δ - 2))) := hfail S hS1 p hp
  linarith

end Papers.arxiv_2307_12028
