module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.Appendix
public import Papers.arxiv_2301_05386.Foundations

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# General Lower and Upper Deviation Bounds for Robust Domination

This module formalizes Lemma 1 (, Section 2) of Ghurumuruhan Ganesan,
*Robust Domination in Random Graphs* (`arXiv:2301.05386`), establishing general lower and upper
deviation bounds and asymptotic equivalence for the robust domination number
`Γ_n = (G \ H).dominationNumber` on `G(Fin n, p)`:

1. **Lower deviation bound (`lemma1a_lower_deviation`)**: for every `θ > 2`, there exists
   `lam₀ > 0` such that whenever `lam₀ / n ≤ p ≤ 1 - 1 / n ^ 3`, with `lamA = n * p` and
   `lamB = n * |Real.log (1 - p)|`,
   `1 - Real.exp (-(3 * n / 8) * ((Real.log lamB) ^ θ / lamA)) ≤
     (G(Fin n, p)).real {G | uFun n p p * (1 - θ * Real.log (Real.log lamB) / Real.log lamA) ≤
       (G \ H).dominationNumber}`.
2. **Upper deviation bound (`lemma1b_upper_deviation`)**: for every `0 < p₀ < 1` and `ε > 0`,
   there exists `M₀ > 0` such that whenever `1 ≤ n`, `p ≤ p₀`, and `M₀ ≤ n * p`,
   `1 - 1 / Real.log (n * p) ≤
     (G(Fin n, p)).real {G | (G \ H).dominationNumber ≤ uFun n p p * (1 + ε) + H.maxDegree}`.
3. **Asymptotic equivalence (`lemma1_asymptotic_equivalence`)**: whenever `n * p(n) → ∞`,
   `p(n) ≤ p₀ < 1` eventually, and `H(n).maxDegree / uFun n (p n) (p n) → 0`, the ratio
   `((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n)` converges to `1` in probability.

## Main declarations

- `Papers.arxiv_2301_05386.lemma1a_lower_deviation`: lower deviation bound for
  `(G \ H).dominationNumber`.
- `Papers.arxiv_2301_05386.lemma1b_upper_deviation`: upper deviation bound for
  `(G \ H).dominationNumber`.
- `Papers.arxiv_2301_05386.lemma1_asymptotic_equivalence`: convergence in probability of
  `((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n)` to `1`.

## Source correspondence

- `rob_dom_rev2.tex` (`arXiv:2301.05386`):
  - Section 2, Lemma 1(a), Eq.: `lemma1a_lower_deviation`.
  - Section 2, Lemma 1(b), Eq.: `lemma1b_upper_deviation`.
  - Section 2, Lemma 1, convergence in probability consequence: `lemma1_asymptotic_equivalence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Elementary logarithm and dominating-set probability estimates -/

section Helpers

private lemma measureReal_compl_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  have hsum := measureReal_add_measureReal_compl (μ := μ) hs
  rw [probReal_univ] at hsum
  linarith

private lemma one_lt_log_sixteen : (1 : ℝ) < Real.log 16 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private lemma exp_one_lt_sixteen : Real.exp 1 < 16 := by
  have h := Real.exp_lt_exp.mpr one_lt_log_sixteen
  rwa [Real.exp_log (by norm_num)] at h

private lemma log_le_inv_mul_rpow {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    Real.log y ≤ (1 / α) * y ^ α := by
  have h1 : α * Real.log y = Real.log (y ^ α) := (Real.log_rpow hy α).symm
  have h2 : Real.log (y ^ α) ≤ y ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy α)
  have h3 : Real.log y ≤ y ^ α / α := (le_div_iff₀' hα).mpr (by linarith)
  rw [one_div, inv_mul_eq_div]
  exact h3

private lemma log_rpow_le_mul_sqrt {y c : ℝ} (hy : 1 ≤ y) (hc : 0 < c) :
    (Real.log y) ^ c ≤ (2 * c) ^ c * y ^ (1 / 2 : ℝ) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy
  have hα : 0 < 1 / (2 * c) := by positivity
  have hlog_le : Real.log y ≤ (2 * c) * y ^ (1 / (2 * c)) := by
    have h := log_le_inv_mul_rpow hy_pos hα
    rwa [one_div_one_div] at h
  calc (Real.log y) ^ c
      ≤ ((2 * c) * y ^ (1 / (2 * c))) ^ c :=
        Real.rpow_le_rpow hlog_nonneg hlog_le hc.le
    _ = (2 * c) ^ c * (y ^ (1 / (2 * c))) ^ c :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hy_pos.le _)
    _ = (2 * c) ^ c * y ^ ((1 / (2 * c)) * c) := by
        rw [← Real.rpow_mul hy_pos.le]
    _ = (2 * c) ^ c * y ^ (1 / 2 : ℝ) := by
        congr 2; field_simp [hc.ne']

private noncomputable def pairEdge {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩

private lemma pairEdge_injective_right {n : ℕ} {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) :
    Set.InjOn (fun u : S ↦ pairEdge (ne_of_mem_of_not_mem u.2 hv)) Set.univ := by
  intro u₁ _ u₂ _ heq
  have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
  rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact absurd (h1 ▸ u₁.2) hv

private lemma disjoint_range_pairEdge {n : ℕ} {S : Finset (Fin n)} {v₁ v₂ : Fin n}
    (hv₁ : v₁ ∉ S) (hv₂ : v₂ ∉ S) (hne : v₁ ≠ v₂) :
    Disjoint
      (Set.range fun u : S ↦ pairEdge (ne_of_mem_of_not_mem u.2 hv₁))
      (Set.range fun u : S ↦ pairEdge (ne_of_mem_of_not_mem u.2 hv₂)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩
  have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
  rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hne h2.symm
  · rw [h2] at hv₂
    exact hv₂ u₁.2

private lemma binomialRandom_real_isDominatingSet {n : ℕ} (p : unitInterval) (S : Finset (Fin n)) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))} =
      (1 - (1 - (p : ℝ)) ^ S.card) ^ (n - S.card) := by
  classical
  let E := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let μ : Measure (E → Bool) :=
    Measure.pi fun _ : E ↦ ProbabilityTheory.bernoulliMeasure true false p
  let Z : E → (E → Bool) → Bool := fun e x ↦ x e
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hZ_meas : ∀ e : E, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  let ev : ∀ v : {v : Fin n // v ∉ S}, (E → Bool) → Bool :=
    fun v x ↦ decide (∃ u : S, x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true)
  let B : {v : Fin n // v ∉ S} → Set E :=
    fun v ↦ Set.range fun u : S ↦ pairEdge (ne_of_mem_of_not_mem u.2 v.2)
  have hev_meas : ∀ v : {v : Fin n // v ∉ S},
      Measurable[TauCeti.Probability.blockSigma Z (B v)] (ev v) := by
    intro v
    have hcoord : ∀ u : S,
        Measurable[TauCeti.Probability.blockSigma Z (B v)]
          (fun x : E → Bool ↦ x (pairEdge (ne_of_mem_of_not_mem u.2 v.2))) := fun u ↦ by
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := B v) (hi := ⟨u, rfl⟩)
    let _ : MeasurableSpace Bool := ⊤
    have hset : MeasurableSet[TauCeti.Probability.blockSigma Z (B v)]
        {x : E → Bool | ∃ u : S, x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true} := by
      have heq :
          {x : E → Bool | ∃ u : S, x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true} =
            ⋃ u ∈ (Finset.univ : Finset S),
              {x : E → Bool | x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true} := by
        ext x; simp
      rw [heq]
      exact Finset.measurableSet_biUnion Finset.univ fun u _ ↦
        (hcoord u) (measurableSet_singleton true)
    intro t _
    have hcases : t = ∅ ∨ t = {true} ∨ t = {false} ∨ t = Set.univ := by
      by_cases ht1 : true ∈ t <;> by_cases hf1 : false ∈ t
      · right; right; right; ext b; cases b <;> simp [ht1, hf1]
      · right; left; ext b; cases b <;> simp [ht1, hf1]
      · right; right; left; ext b; cases b <;> simp [ht1, hf1]
      · left; ext b; cases b <;> simp [ht1, hf1]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · have hpre_eq : ev v ⁻¹' {true} =
          {x : E → Bool | ∃ u : S, x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true} := by
        ext x; simp [ev]
      rw [hpre_eq]
      exact hset
    · have hcompl_eq : ev v ⁻¹' {false} =
          {x : E → Bool | ∃ u : S, x (pairEdge (ne_of_mem_of_not_mem u.2 v.2)) = true}ᶜ := by
        ext x; simp [ev]
      rw [hcompl_eq]
      exact hset.compl
    · rw [Set.preimage_univ]
      exact MeasurableSet.univ
  have hsingle : ∀ v : {v : Fin n // v ∉ S},
      μ.real {x : E → Bool | ev v x = true} = 1 - (1 - (p : ℝ)) ^ S.card := by
    intro v
    have hcompl : {x : E → Bool | ev v x = true}ᶜ =
        Set.univ.pi fun e : E ↦ if e ∈ B v then ({false} : Set Bool) else Set.univ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, decide_eq_true_eq, not_exists,
        Bool.not_eq_true, Set.mem_univ_pi, B, Set.mem_range, ev]
      refine ⟨fun hx e ↦ ?_, fun hx u ↦ ?_⟩
      · split_ifs with he
        · obtain ⟨u, rfl⟩ := he
          exact Set.mem_singleton_iff.mpr (hx u)
        · exact Set.mem_univ _
      · have hmem := hx (pairEdge (ne_of_mem_of_not_mem u.2 v.2))
        rw [ite_eq_left ⟨u, rfl⟩, Set.mem_singleton_iff] at hmem
        exact hmem
    have hmeas_ev : MeasurableSet {x : E → Bool | ev v x = true} :=
      (Set.toFinite _).measurableSet
    have hpi : μ {x : E → Bool | ev v x = true}ᶜ =
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ S.card := by
      rw [hcompl, Measure.pi_pi]
      have hcardB : #(Finset.univ.filter fun e : E ↦ e ∈ B v) = S.card := by
        have himg : Finset.univ.image (fun u : S ↦ pairEdge (ne_of_mem_of_not_mem u.2 v.2)) =
            Finset.univ.filter fun e : E ↦ e ∈ B v := by
          ext e; simp [B]
        rw [← himg, Finset.card_image_of_injOn
          (fun u₁ _ u₂ _ h ↦ pairEdge_injective_right v.2 (Set.mem_univ u₁) (Set.mem_univ u₂) h),
          Finset.card_univ, Fintype.card_coe]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E ↦ e ∈ B v)]
      have h1 :
          ∏ e ∈ Finset.univ.filter (fun e : E ↦ e ∈ B v),
              ProbabilityTheory.bernoulliMeasure true false p
                (if e ∈ B v then ({false} : Set Bool) else Set.univ) =
            ∏ _ ∈ Finset.univ.filter (fun e : E ↦ e ∈ B v),
              (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
        Finset.prod_congr rfl fun e he ↦ by
          rw [ite_eq_left (Finset.mem_filter.mp he).2]
          exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
            (measurableSet_singleton false) (by simp) rfl
      have h2 :
          ∏ e ∈ Finset.univ.filter (fun e : E ↦ e ∉ B v),
              ProbabilityTheory.bernoulliMeasure true false p
                (if e ∈ B v then ({false} : Set Bool) else Set.univ) = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          rw [ite_eq_right (Finset.mem_filter.mp he).2, measure_univ]
      rw [h1, h2, mul_one, Finset.prod_const, hcardB]
    have hcompl_real := measureReal_compl_of_prob μ hmeas_ev
    have hcompl_val : μ.real {x : E → Bool | ev v x = true}ᶜ = (1 - (p : ℝ)) ^ S.card := by
      rw [measureReal_def, hpi, ENNReal.toReal_pow, ENNReal.coe_toReal,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    linarith
  have hprod : ∀ T : Finset {v : Fin n // v ∉ S},
      μ.real {x : E → Bool | ∀ v ∈ T, ev v x = true} =
        (1 - (1 - (p : ℝ)) ^ S.card) ^ T.card := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert w T hw ih =>
      have hw_not : (w.1 : Fin n) ∉ S := w.2
      have hdisj : Disjoint (B w) (⋃ v ∈ T, B v) := by
        rw [Set.disjoint_iUnion_right]
        intro v
        rw [Set.disjoint_iUnion_right]
        intro hv
        have hwv : w.1 ≠ v.1 := fun h ↦ hw (Subtype.ext h ▸ hv)
        exact disjoint_range_pairEdge hw_not v.2 hwv
      let fT : (E → Bool) → Bool := fun x ↦ decide (∀ v ∈ T, ev v x = true)
      have hfT_meas : Measurable[TauCeti.Probability.blockSigma Z (⋃ v ∈ T, B v)] fT := by
        let _ : MeasurableSpace Bool := ⊤
        have hset : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ v ∈ T, B v)]
            {x : E → Bool | ∀ v ∈ T, ev v x = true} := by
          have heq : {x : E → Bool | ∀ v ∈ T, ev v x = true} =
              ⋂ v ∈ T, {x : E → Bool | ev v x = true} := by ext x; simp
          rw [heq]
          refine T.measurableSet_biInter fun v hv ↦ ?_
          exact TauCeti.Probability.blockSigma_mono
            (Set.subset_biUnion_of_mem (u := B) hv) _ ((hev_meas v) (measurableSet_singleton true))
        intro t _
        have hcases : t = ∅ ∨ t = {true} ∨ t = {false} ∨ t = Set.univ := by
          by_cases ht1 : true ∈ t <;> by_cases hf1 : false ∈ t
          · right; right; right; ext b; cases b <;> simp [ht1, hf1]
          · right; left; ext b; cases b <;> simp [ht1, hf1]
          · right; right; left; ext b; cases b <;> simp [ht1, hf1]
          · left; ext b; cases b <;> simp [ht1, hf1]
        rcases hcases with rfl | rfl | rfl | rfl
        · simp
        · have hpre_eq : fT ⁻¹' {true} = {x : E → Bool | ∀ v ∈ T, ev v x = true} := by
            ext x; simp [fT]
          rw [hpre_eq]
          exact hset
        · have hcompl_eq : fT ⁻¹' {false} = {x : E → Bool | ∀ v ∈ T, ev v x = true}ᶜ := by
            ext x; simp [fT]
          rw [hcompl_eq]
          exact hset.compl
        · rw [Set.preimage_univ]
          exact MeasurableSet.univ
      have hind : ProbabilityTheory.IndepFun (ev w) fT μ :=
        TauCeti.Probability.indepFun_of_measurable_blockSigma
          (hZ_indep.precomp Subtype.val_injective) (fun e _ ↦ hZ_meas e) hdisj
          (hev_meas w) hfT_meas
      have hset_eq : {x : E → Bool | ∀ v ∈ insert w T, ev v x = true} =
          (ev w ⁻¹' {true}) ∩ (fT ⁻¹' {true}) := by
        ext x; simp [fT]
      have hpre_w : ev w ⁻¹' {true} = {x : E → Bool | ev w x = true} := rfl
      have hpre_T : fT ⁻¹' {true} = {x : E → Bool | ∀ v ∈ T, ev v x = true} := by
        ext x; simp [fT]
      rw [hset_eq, Finset.card_insert_of_notMem hw, pow_succ', measureReal_def,
        hind.measure_inter_preimage_eq_mul {true} {true} (measurableSet_singleton true)
          (measurableSet_singleton true), ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hpre_w, hpre_T, hsingle w, ih]
  rw [binomialRandom_eq_map_pi_bernoulli, measureReal_def,
    Measure.map_apply measurable_ofEdgeIndicators (Set.toFinite _).measurableSet,
    ← measureReal_def]
  have hpre : ofEdgeIndicators ⁻¹' {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))} =
      {x : E → Bool | ∀ v : {v : Fin n // v ∉ S}, ev v x = true} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, SimpleGraph.isDominatingSet_iff,
      ← SimpleGraph.mem_edgeSet, mem_edgeSet_ofEdgeIndicators_iff,
      Finset.mem_coe, Subtype.forall, Subtype.exists, decide_eq_true_eq, ev, pairEdge]
    refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · obtain ⟨u, huS, hnd, hx⟩ := h v hv
      have hswap : (⟨s(v, u), hnd⟩ : E) = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr
          (ne_of_mem_of_not_mem huS hv)⟩ := Subtype.ext Sym2.eq_swap
      exact ⟨u, huS, hswap ▸ hx⟩
    · obtain ⟨u, huS, hx⟩ := h v hv
      have hnd : ¬ (s(v, u) : Sym2 (Fin n)).IsDiag :=
        Sym2.mk_isDiag_iff.not.mpr (ne_of_mem_of_not_mem huS hv).symm
      have hswap : (⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr (ne_of_mem_of_not_mem huS hv)⟩ : E) =
          ⟨s(v, u), hnd⟩ := Subtype.ext Sym2.eq_swap
      exact ⟨u, huS, hnd, hswap ▸ hx⟩
  rw [hpre]
  have huniv : {x : E → Bool | ∀ v : {v : Fin n // v ∉ S}, ev v x = true} =
      {x : E → Bool | ∀ v ∈ (Finset.univ : Finset {v : Fin n // v ∉ S}), ev v x = true} := by
    ext x; simp
  rw [huniv, hprod Finset.univ, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

end Helpers

/-! ### 2. Lemma 1(a): Lower deviation bound -/

section Lemma1a

private lemma log_rpow_two_mul_lt_lamA {θ : ℝ} (hθ : 2 < θ) {n : ℕ} {p : unitInterval}
    (hn : 1 ≤ n) (hp_lo : (max (max 65 (2 * (8 * θ) ^ (8 * θ) + 1))
      (4 * (12 * θ) ^ (4 * θ) + 1)) / (n : ℝ) ≤ (p : ℝ))
    (hp_hi : (p : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3) :
    (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (2 * θ) < (n : ℝ) * (p : ℝ) := by
  have hθ0 : 0 < θ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set C₁ : ℝ := 2 * (8 * θ) ^ (8 * θ) + 1
  set C₂ : ℝ := 4 * (12 * θ) ^ (4 * θ) + 1
  set lam₀ : ℝ := max (max 65 C₁) C₂
  have hlam₀_ge65 : 65 ≤ lam₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hlam₀_pos : 0 < lam₀ := by linarith
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos hlam₀_pos hn_pos) hp_lo
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_lt hp_hi (by
    have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    linarith)
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
  have habs_log : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith))
  have hlamA_ge : lam₀ ≤ (n : ℝ) * (p : ℝ) := (div_le_iff₀' hn_pos).mp hp_lo
  have hn_gt_lam₀ : lam₀ < (n : ℝ) := by nlinarith
  have hp_le_abs : (p : ℝ) ≤ |Real.log (1 - (p : ℝ))| := by
    rw [habs_log]; exact le_neg_log_one_sub hp_lt1
  have hlamA_le_lamB : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) * |Real.log (1 - (p : ℝ))| :=
    mul_le_mul_of_nonneg_left hp_le_abs hn_pos.le
  have hlog_lamB_pos : 0 < Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) :=
    Real.log_pos (by linarith)
  by_cases hp_half : (p : ℝ) ≤ 1 / 2
  · have habs_le2p : |Real.log (1 - (p : ℝ))| ≤ 2 * (p : ℝ) := by
      rw [habs_log]; exact neg_log_one_sub_le_two_mul hp_pos.le hp_half
    have hlamB_le2 :
        (n : ℝ) * |Real.log (1 - (p : ℝ))| ≤ 2 * ((n : ℝ) * (p : ℝ)) := by nlinarith
    have hstep1 :
        (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (2 * θ) ≤
          (Real.log (2 * ((n : ℝ) * (p : ℝ)))) ^ (2 * θ) :=
      Real.rpow_le_rpow hlog_lamB_pos.le
        (Real.log_le_log (mul_pos hn_pos (by linarith)) hlamB_le2) (by positivity)
    have hstep2 :
        (Real.log (2 * ((n : ℝ) * (p : ℝ)))) ^ (2 * θ) ≤
          (4 * θ) ^ (2 * θ) * (2 * ((n : ℝ) * (p : ℝ))) ^ (1 / 2 : ℝ) := by
      have h2c : 2 * (2 * θ) = 4 * θ := by ring
      have h := log_rpow_le_mul_sqrt (y := 2 * ((n : ℝ) * (p : ℝ))) (c := 2 * θ)
        (by linarith) (by positivity)
      rwa [h2c] at h
    have hC₁ : C₁ ≤ (n : ℝ) * (p : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hlamA_ge
    set A : ℝ := (4 * θ) ^ (2 * θ)
    set r : ℝ := (2 * ((n : ℝ) * (p : ℝ))) ^ (1 / 2 : ℝ)
    set lamA : ℝ := (n : ℝ) * (p : ℝ)
    have hA_nonneg : 0 ≤ A := Real.rpow_nonneg (by positivity) _
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by positivity) _
    have hA_sq : A ^ 2 ≤ (8 * θ) ^ (8 * θ) := by
      have hpow_eq : A ^ 2 = (4 * θ) ^ (4 * θ) := by
        dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [hpow_eq]
      calc (4 * θ) ^ (4 * θ) ≤ (8 * θ) ^ (4 * θ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (8 * θ) ^ (8 * θ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hr_sq : r ^ 2 = 2 * lamA := by
      dsimp only [r, lamA]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hAr_sq : (A * r) ^ 2 < lamA ^ 2 := by
      rw [mul_pow, hr_sq]
      dsimp only [C₁] at hC₁
      nlinarith
    have hAr_lt : A * r < lamA := by nlinarith
    exact (hstep1.trans hstep2).trans_lt hAr_lt
  · push Not at hp_half
    have habs_le_three_log_n : |Real.log (1 - (p : ℝ))| ≤ 3 * Real.log (n : ℝ) := by
      have h1n3 : 1 / (n : ℝ) ^ 3 ≤ 1 - (p : ℝ) := by linarith
      have hlog_ge : Real.log (1 / (n : ℝ) ^ 3) ≤ Real.log (1 - (p : ℝ)) :=
        Real.log_le_log (by positivity) h1n3
      rw [one_div, Real.log_inv, Real.log_pow] at hlog_ge
      push_cast at hlog_ge
      rw [habs_log]; linarith
    have hlamB_le_n3 : (n : ℝ) * |Real.log (1 - (p : ℝ))| ≤ (n : ℝ) ^ 3 := by
      have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h1 : (n : ℝ) * |Real.log (1 - (p : ℝ))| ≤ (n : ℝ) * (3 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (habs_le_three_log_n.trans (by linarith)) hn_pos.le
      have h2 : (n : ℝ) * (3 * (n : ℝ)) ≤ (n : ℝ) ^ 3 := by
        nlinarith [hn_gt_lam₀, hlam₀_ge65]
      exact h1.trans h2
    have hlamB_log : Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) ≤ 3 * Real.log (n : ℝ) := by
      have h := Real.log_le_log (mul_pos hn_pos (by linarith)) hlamB_le_n3
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hstep1 :
        (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (2 * θ) ≤
          (3 * Real.log (n : ℝ)) ^ (2 * θ) :=
      Real.rpow_le_rpow hlog_lamB_pos.le hlamB_log (by positivity)
    have hstep2 :
        (3 * Real.log (n : ℝ)) ^ (2 * θ) ≤
          (12 * θ) ^ (2 * θ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h3 : (3 * Real.log (n : ℝ)) ^ (2 * θ) =
          3 ^ (2 * θ) * (Real.log (n : ℝ)) ^ (2 * θ) :=
        Real.mul_rpow (by positivity) (Real.log_nonneg (by linarith))
      have hsqrt : (Real.log (n : ℝ)) ^ (2 * θ) ≤ (4 * θ) ^ (2 * θ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h2c : 2 * (2 * θ) = 4 * θ := by ring
        have h := log_rpow_le_mul_sqrt (y := (n : ℝ)) (c := 2 * θ) (by linarith) (by positivity)
        rwa [h2c] at h
      have h34 : 3 ^ (2 * θ) * (4 * θ) ^ (2 * θ) = (12 * θ) ^ (2 * θ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; ring_nf
      rw [h3]
      calc 3 ^ (2 * θ) * (Real.log (n : ℝ)) ^ (2 * θ)
          ≤ 3 ^ (2 * θ) * ((4 * θ) ^ (2 * θ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = (12 * θ) ^ (2 * θ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← mul_assoc, h34]
    have hC₂ : C₂ < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt_lam₀
    set A : ℝ := (12 * θ) ^ (2 * θ)
    set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
    have hA_nonneg : 0 ≤ A := Real.rpow_nonneg (by positivity) _
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hn_pos.le _
    have hA_sq : A ^ 2 = (12 * θ) ^ (4 * θ) := by
      dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have hr_sq : r ^ 2 = (n : ℝ) := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hAr_sq : (A * r) ^ 2 < ((n : ℝ) / 2) ^ 2 := by
      rw [mul_pow, hA_sq, hr_sq]
      dsimp only [C₂] at hC₂
      nlinarith
    have hAr_lt : A * r < (n : ℝ) / 2 := by nlinarith
    exact (hstep1.trans hstep2).trans_lt (hAr_lt.trans (by nlinarith))

private lemma lemma1a_threshold_bounds {θ : ℝ} (hθ : 2 < θ) :
    ∃ lam₀ : ℝ, 16 ≤ lam₀ ∧ ∀ (n : ℕ) (p : unitInterval),
      1 ≤ n → lam₀ / (n : ℝ) ≤ (p : ℝ) → (p : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3 →
      let lamA : ℝ := (n : ℝ) * (p : ℝ)
      let lamB : ℝ := (n : ℝ) * |Real.log (1 - (p : ℝ))|
      let t : ℝ := (Real.log lamA - θ * Real.log (Real.log lamB)) / |Real.log (1 - (p : ℝ))|
      1 < lamA ∧ lamA ≤ lamB ∧ 0 < |Real.log (1 - (p : ℝ))| ∧
      (Real.log lamA) / (2 * |Real.log (1 - (p : ℝ))|) < t ∧
      t < (n : ℝ) * Real.log lamA / lamA ∧
      (n : ℝ) * Real.log lamA / lamA < (n : ℝ) / 4 ∧
      (Real.log (4 * Real.exp 1 * lamB)) ^ 2 ≤ (3 / 8 : ℝ) * (Real.log lamB) ^ θ := by
  have hθ0 : 0 < θ := by linarith
  have hδ : 0 < θ - 2 := by linarith
  let B₀ : ℝ := max (max 65 (2 * (8 * θ) ^ (8 * θ) + 1)) (4 * (12 * θ) ^ (4 * θ) + 1)
  let C₃ : ℝ := Real.exp ((32 / 3 : ℝ) ^ (1 / (θ - 2))) + 1
  let lam₀ : ℝ := max B₀ C₃
  have hlam₀_ge65 : 65 ≤ lam₀ :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨lam₀, by linarith, fun n p hn hp_lo hp_hi ↦ ?_⟩
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlam₀_pos : 0 < lam₀ := by linarith
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos hlam₀_pos hn_pos) hp_lo
  have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_lt hp_hi (by
    have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    linarith)
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
  have habs_log : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith))
  have habs_pos : 0 < |Real.log (1 - (p : ℝ))| :=
    abs_pos.mpr (Real.log_neg h1p_pos (by linarith)).ne
  have hlamA_ge : lam₀ ≤ (n : ℝ) * (p : ℝ) := (div_le_iff₀' hn_pos).mp hp_lo
  have h1_lt_lamA : 1 < (n : ℝ) * (p : ℝ) := by linarith
  have hlamA_pos : 0 < (n : ℝ) * (p : ℝ) := by linarith
  have hp_le_abs : (p : ℝ) ≤ |Real.log (1 - (p : ℝ))| := by
    rw [habs_log]; exact le_neg_log_one_sub hp_lt1
  have hlamA_le_lamB : (n : ℝ) * (p : ℝ) ≤ (n : ℝ) * |Real.log (1 - (p : ℝ))| :=
    mul_le_mul_of_nonneg_left hp_le_abs hn_pos.le
  have hlamB_ge : lam₀ ≤ (n : ℝ) * |Real.log (1 - (p : ℝ))| := hlamA_ge.trans hlamA_le_lamB
  have hlog_lamA_gt1 : 1 < Real.log ((n : ℝ) * (p : ℝ)) :=
    one_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog_lamB_gt1 : 1 < Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) :=
    hlog_lamA_gt1.trans_le (Real.log_le_log hlamA_pos hlamA_le_lamB)
  have hlog_lamB_pos : 0 < Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) := by linarith
  have hB₀_lo : B₀ / (n : ℝ) ≤ (p : ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left B₀ C₃) hn_pos.le).trans hp_lo
  have hlog_rpow_lt :
      (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (2 * θ) < (n : ℝ) * (p : ℝ) :=
    log_rpow_two_mul_lt_lamA hθ hn hB₀_lo hp_hi
  have ht_lo :
      Real.log ((n : ℝ) * (p : ℝ)) / (2 * |Real.log (1 - (p : ℝ))|) <
        (Real.log ((n : ℝ) * (p : ℝ)) -
            θ * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|))) /
          |Real.log (1 - (p : ℝ))| := by
    have hlog_lt :
        2 * θ * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) <
          Real.log ((n : ℝ) * (p : ℝ)) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hlog_lamB_pos (2 * θ)) hlog_rpow_lt
      rwa [Real.log_rpow hlog_lamB_pos] at h1
    rw [div_lt_div_iff₀ (by positivity) habs_pos]
    nlinarith
  have ht_hi :
      (Real.log ((n : ℝ) * (p : ℝ)) -
          θ * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|))) /
        |Real.log (1 - (p : ℝ))| <
      (n : ℝ) * Real.log ((n : ℝ) * (p : ℝ)) / ((n : ℝ) * (p : ℝ)) := by
    have hll_pos : 0 < θ * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) :=
      mul_pos hθ0 (Real.log_pos hlog_lamB_gt1)
    have h1 :
        (Real.log ((n : ℝ) * (p : ℝ)) -
            θ * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|))) /
          |Real.log (1 - (p : ℝ))| <
        Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - (p : ℝ))| :=
      div_lt_div_of_pos_right (by linarith) habs_pos
    have h2 :
        Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - (p : ℝ))| ≤
          Real.log ((n : ℝ) * (p : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hp_pos hp_le_abs
    have h3 :
        Real.log ((n : ℝ) * (p : ℝ)) / (p : ℝ) =
          (n : ℝ) * Real.log ((n : ℝ) * (p : ℝ)) / ((n : ℝ) * (p : ℝ)) := by
      field_simp [hn_pos.ne', hp_pos.ne']
    exact h1.trans_le (h2.trans_eq h3)
  have hlog_div_quarter :
      (n : ℝ) * Real.log ((n : ℝ) * (p : ℝ)) / ((n : ℝ) * (p : ℝ)) < (n : ℝ) / 4 := by
    have hsqrt := log_le_inv_mul_rpow hlamA_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : ((n : ℝ) * (p : ℝ)) ^ (1 / 2 : ℝ) * 8 < (n : ℝ) * (p : ℝ) := by
      have hsq2 : (((n : ℝ) * (p : ℝ)) ^ (1 / 2 : ℝ) * 8) ^ 2 < ((n : ℝ) * (p : ℝ)) ^ 2 := by
        have hsqrt_eq : (((n : ℝ) * (p : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) * (p : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlamA_pos.le]; norm_num
        rw [mul_pow, hsqrt_eq]
        nlinarith
      nlinarith [Real.rpow_nonneg hlamA_pos.le (1 / 2 : ℝ)]
    have hlog_lt_quarter : Real.log ((n : ℝ) * (p : ℝ)) < ((n : ℝ) * (p : ℝ)) / 4 := by
      norm_num at hsqrt; linarith
    rw [div_lt_div_iff₀ hlamA_pos (by norm_num)]
    nlinarith
  have hlog4e :
      (Real.log (4 * Real.exp 1 * ((n : ℝ) * |Real.log (1 - (p : ℝ))|))) ^ 2 ≤
        (3 / 8 : ℝ) * (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ θ := by
    have h4e_le : 4 * Real.exp 1 ≤ (n : ℝ) * |Real.log (1 - (p : ℝ))| := by
      have := exp_one_lt_sixteen; linarith
    have hprod_le :
        4 * Real.exp 1 * ((n : ℝ) * |Real.log (1 - (p : ℝ))|) ≤
          ((n : ℝ) * |Real.log (1 - (p : ℝ))|) ^ 2 := by nlinarith
    have hlog_le2 :
        Real.log (4 * Real.exp 1 * ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ≤
          2 * Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) := by
      have h := Real.log_le_log (by positivity) hprod_le
      rwa [Real.log_pow] at h
    have hsq_le :
        (Real.log (4 * Real.exp 1 * ((n : ℝ) * |Real.log (1 - (p : ℝ))|))) ^ 2 ≤
          4 * (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ 2 := by
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hnonneg : 0 ≤ Real.log (4 * Real.exp 1 * ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) :=
        Real.log_nonneg (by nlinarith)
      nlinarith
    have hC₃ : C₃ ≤ (n : ℝ) * |Real.log (1 - (p : ℝ))| := (le_max_right B₀ C₃).trans hlamB_ge
    have hlog_ge_c3 :
        (32 / 3 : ℝ) ^ (1 / (θ - 2)) ≤ Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) := by
      have h := Real.log_le_log (Real.exp_pos _) (show Real.exp ((32 / 3 : ℝ) ^ (1 / (θ - 2))) ≤
        (n : ℝ) * |Real.log (1 - (p : ℝ))| by dsimp only [C₃] at hC₃; linarith)
      rwa [Real.log_exp] at h
    have hrpow_ge :
        (32 / 3 : ℝ) ≤ (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (θ - 2) := by
      calc (32 / 3 : ℝ)
          = ((32 / 3 : ℝ) ^ (1 / (θ - 2))) ^ (θ - 2) := by
              rw [← Real.rpow_mul (by positivity)]; simp [hδ.ne']
        _ ≤ (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (θ - 2) :=
              Real.rpow_le_rpow (by positivity) hlog_ge_c3 hδ.le
    have htheta_eq :
        (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ θ =
          (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ 2 *
            (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (θ - 2) := by
      have h2 : (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ 2 =
          (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ (2 : ℝ) := by norm_cast
      rw [h2, ← Real.rpow_add hlog_lamB_pos, add_sub_cancel]
    have hsq_pos : 0 < (Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|)) ^ 2 := by positivity
    nlinarith
  exact ⟨h1_lt_lamA, hlamA_le_lamB, habs_pos, ht_lo, ht_hi, hlog_div_quarter, hlog4e⟩

/-- **Lemma 1(a) (, Eq. `dom_bound_low`)**: for every `θ > 2`, there exists
`lam₀ > 0` such that whenever `1 ≤ n` and `lam₀ / n ≤ p ≤ 1 - 1 / n ^ 3`, the robust domination
number `(G \ H).dominationNumber` satisfies
`uFun n p p * (1 - θ * Real.log (Real.log lamB) / Real.log lamA) ≤ (G \ H).dominationNumber`
with probability at least `1 - Real.exp (-(3 * n / 8) * ((Real.log lamB) ^ θ / lamA))`. -/
theorem lemma1a_lower_deviation {θ : ℝ} (hθ : 2 < θ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)),
      1 ≤ n → lam₀ / (n : ℝ) ≤ (p : ℝ) → (p : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3 →
      let lamA : ℝ := (n : ℝ) * (p : ℝ)
      let lamB : ℝ := (n : ℝ) * |Real.log (1 - (p : ℝ))|
      1 - Real.exp (-(3 * (n : ℝ) / 8) * ((Real.log lamB) ^ θ / lamA)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          uFun n p p * (1 - θ * Real.log (Real.log lamB) / Real.log lamA) ≤
            ((G \ H).dominationNumber : ℝ)} := by
  obtain ⟨lam₀, hlam₀_ge16, hbounds⟩ := lemma1a_threshold_bounds hθ
  refine ⟨lam₀, by linarith, fun n p H hn hp_lo hp_hi ↦ ?_⟩
  dsimp only
  obtain ⟨h1_lt_lamA, hlamA_le_lamB, habs_pos, ht_lo, ht_hi, hlog_div_quarter, hlog4e⟩ :=
    hbounds n p hn hp_lo hp_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlamA_pos : 0 < (n : ℝ) * (p : ℝ) := by linarith
  have hlog_lamA_pos : 0 < Real.log ((n : ℝ) * (p : ℝ)) := Real.log_pos h1_lt_lamA
  have hlog_lamB_pos : 0 < Real.log ((n : ℝ) * |Real.log (1 - (p : ℝ))|) :=
    hlog_lamA_pos.trans_le (Real.log_le_log hlamA_pos hlamA_le_lamB)
  set lamA : ℝ := (n : ℝ) * (p : ℝ)
  set lamB : ℝ := (n : ℝ) * |Real.log (1 - (p : ℝ))|
  set t : ℝ := (Real.log lamA - θ * Real.log (Real.log lamB)) / |Real.log (1 - (p : ℝ))|
  have hu_eq_t : uFun n p p * (1 - θ * Real.log (Real.log lamB) / Real.log lamA) = t := by
    rw [uFun_def]
    dsimp only [t, lamA, lamB]
    rw [div_mul_eq_mul_div]
    congr 1
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hlog_lamA_pos.ne']
  rw [hu_eq_t]
  by_cases ht1 : t ≤ 1
  · have huniv : {G : SimpleGraph (Fin n) | t ≤ ((G \ H).dominationNumber : ℝ)} = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have h1 : (1 : ℝ) ≤ ((G \ H).dominationNumber : ℝ) := by
        exact_mod_cast (G \ H).one_le_dominationNumber_of_nonempty
      linarith
    rw [huniv, probReal_univ]
    have : 0 < Real.exp (-(3 * (n : ℝ) / 8) * ((Real.log lamB) ^ θ / lamA)) := Real.exp_pos _
    linarith
  · push Not at ht1
    let k : ℕ := ⌊t⌋₊
    have hk_ge1 : 1 ≤ k := Nat.floor_pos.mpr ht1.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    have hk_le_t : (k : ℝ) ≤ t := Nat.floor_le (by linarith)
    have ht_lt_2k : t < 2 * (k : ℝ) := by
      have h1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      have h1_le : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hk_ge1
      have h3 : t < 2 * (⌊t⌋₊ : ℝ) := by linarith
      exact h3
    have hk_lt_quarter : (k : ℝ) < (n : ℝ) / 4 := hk_le_t.trans_lt (ht_hi.trans hlog_div_quarter)
    have hk_le_n : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hnk_ge : (3 * (n : ℝ) / 4) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le_n]; linarith
    have hcover : {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t} ⊆
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG
      have hdom_le : G.dominationNumber ≤ k := by
        have hanti : (G.dominationNumber : ℝ) ≤ ((G \ H).dominationNumber : ℝ) := by
          exact_mod_cast dominationNumber_anti (sdiff_le : G \ H ≤ G)
        have hlt_k1 : G.dominationNumber < k + 1 := by
          have h1 : (G.dominationNumber : ℝ) < (⌊t⌋₊ : ℝ) + 1 :=
            (hanti.trans_lt hG).trans (Nat.lt_floor_add_one t)
          exact_mod_cast h1
        omega
      obtain ⟨S₀, hS₀, hS₀_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
      have hdiff_le : k - S₀.card ≤ (Finset.univ \ S₀).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff_le
      have hdisj_S₀T : Disjoint S₀ T :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (Finset.mem_sdiff.mp (hT_sub hx₂)).2 hx₁
      have hS_card : (S₀ ∪ T).card = k := by
        rw [Finset.card_union_of_disjoint hdisj_S₀T, hT_card]
        omega
      rw [Set.mem_iUnion₂]
      exact ⟨S₀ ∪ T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩,
        hS₀.mono (Finset.coe_subset.mpr Finset.subset_union_left)⟩
    set qDom : ℝ := (Real.log lamB) ^ θ / lamA
    have hqDom_pos : 0 < qDom := div_pos (Real.rpow_pos_of_pos hlog_lamB_pos θ) hlamA_pos
    have hp_lt1 : (p : ℝ) < 1 := by
      have hpos : 0 < 1 / (n : ℝ) ^ 3 := by positivity
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (div_pos (by linarith) hn_pos) hp_lo
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    have h1p_le1 : 1 - (p : ℝ) ≤ 1 := sub_le_self _ p.2.1
    have hlog1p_neg : Real.log (1 - (p : ℝ)) < 0 := Real.log_neg h1p_pos (by linarith)
    have habs_log : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) := abs_of_neg hlog1p_neg
    have h1p_pow_t : (1 - (p : ℝ)) ^ t = qDom := by
      rw [Real.rpow_def_of_pos h1p_pos]
      have hexp_arg : Real.log (1 - (p : ℝ)) * t =
          θ * Real.log (Real.log lamB) - Real.log lamA := by
        dsimp only [t]
        rw [habs_log]
        field_simp [hlog1p_neg.ne]
        ring
      rw [hexp_arg, Real.exp_sub, mul_comm θ, ← Real.rpow_def_of_pos hlog_lamB_pos,
        Real.exp_log hlamA_pos]
    have hqDom_le_pow : qDom ≤ (1 - (p : ℝ)) ^ k := by
      rw [← h1p_pow_t, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h1p_pos h1p_le1 hk_le_t
    have hsingle_dom : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))} ≤
          Real.exp (-(3 * (n : ℝ) / 4) * qDom) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [binomialRandom_real_isDominatingSet p S, hScard]
      have hbase_nonneg : 0 ≤ 1 - (1 - (p : ℝ)) ^ k :=
        sub_nonneg.mpr (pow_le_one₀ h1p_pos.le h1p_le1)
      have hbase_le : 1 - (1 - (p : ℝ)) ^ k ≤ Real.exp (-qDom) := by
        have h1 : 1 - qDom ≤ Real.exp (-qDom) := by
          linarith [Real.add_one_le_exp (-qDom)]
        linarith
      calc (1 - (1 - (p : ℝ)) ^ k) ^ (n - k)
          ≤ (Real.exp (-qDom)) ^ (n - k) := pow_le_pow_left₀ hbase_nonneg hbase_le _
        _ = Real.exp (-((n - k : ℕ) : ℝ) * qDom) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(3 * (n : ℝ) / 4) * qDom) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hqDom_pos.le)
    have hunion :
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t} ≤
          (n.choose k : ℝ) * Real.exp (-(3 * (n : ℝ) / 4) * qDom) := by
      calc (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t}
          ≤ (G(Fin n, p)).real
              (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))}) :=
            measureReal_mono hcover (measure_ne_top _ _)
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (G(Fin n, p)).real {G : SimpleGraph (Fin n) | G.IsDominatingSet (S : Set (Fin n))} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              Real.exp (-(3 * (n : ℝ) / 4) * qDom) :=
            Finset.sum_le_sum hsingle_dom
        _ = (n.choose k : ℝ) * Real.exp (-(3 * (n : ℝ) / 4) * qDom) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hchoose_bound :
        (n.choose k : ℝ) ≤ Real.exp ((3 * (n : ℝ) / 8) * qDom) := by
      have hk_gt_lo : Real.log lamA / (4 * |Real.log (1 - (p : ℝ))|) < (k : ℝ) := by
        have h1 : Real.log lamA / (2 * |Real.log (1 - (p : ℝ))|) < 2 * (k : ℝ) :=
          ht_lo.trans ht_lt_2k
        rw [div_lt_iff₀ (by positivity)] at h1 ⊢
        linarith
      have h1_le_log_lamA : (1 : ℝ) ≤ Real.log lamA := by
        have h16 : (16 : ℝ) ≤ lamA := by
          have hmul : lam₀ ≤ (p : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hp_lo
          dsimp only [lamA]
          linarith
        exact one_lt_log_sixteen.le.trans (Real.log_le_log (by norm_num) h16)
      have harg_le : (n : ℝ) * Real.exp 1 / (k : ℝ) ≤ 4 * Real.exp 1 * lamB := by
        have h1 : (n : ℝ) * Real.exp 1 / (k : ℝ) ≤
            (n : ℝ) * Real.exp 1 / (Real.log lamA / (4 * |Real.log (1 - (p : ℝ))|)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk_gt_lo.le
        have h2 : (n : ℝ) * Real.exp 1 / (Real.log lamA / (4 * |Real.log (1 - (p : ℝ))|)) =
            4 * Real.exp 1 * lamB / Real.log lamA := by
          dsimp only [lamB]; field_simp [habs_pos.ne', hlog_lamA_pos.ne']
        have h3 : 4 * Real.exp 1 * lamB / Real.log lamA ≤ 4 * Real.exp 1 * lamB :=
          div_le_self (by positivity) h1_le_log_lamA
        exact h1.trans (h2.trans_le h3)
      have harg_pos : 0 < (n : ℝ) * Real.exp 1 / (k : ℝ) := by positivity
      have hlog_arg_le :
          Real.log ((n : ℝ) * Real.exp 1 / (k : ℝ)) ≤ Real.log (4 * Real.exp 1 * lamB) :=
        Real.log_le_log harg_pos harg_le
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have h4e_gt1 : (1 : ℝ) < 4 * Real.exp 1 * lamB := by
        calc (1 : ℝ) < 4 * 1 * 1 := by norm_num
          _ ≤ (4 * Real.exp 1) * lamB :=
              mul_le_mul (by linarith) (by linarith) zero_le_one (by linarith)
          _ = 4 * Real.exp 1 * lamB := by ring
      have hlog4e_pos : 0 < Real.log (4 * Real.exp 1 * lamB) := Real.log_pos h4e_gt1
      have harg_ge1 : (1 : ℝ) ≤ (n : ℝ) * Real.exp 1 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        calc (1 : ℝ) * (k : ℝ) = (k : ℝ) * 1 := mul_comm _ _
          _ ≤ (n : ℝ) * Real.exp 1 :=
              mul_le_mul (Nat.cast_le.mpr hk_le_n) hexp1 zero_le_one hn_pos.le
      have hlamA_le_4e : lamA ≤ 4 * Real.exp 1 * lamB := by
        calc lamA ≤ 1 * lamB := by linarith
          _ ≤ (4 * Real.exp 1) * lamB := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = 4 * Real.exp 1 * lamB := by ring
      have hk_log_le :
          (k : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (k : ℝ)) ≤
            (3 * (n : ℝ) / 8) * qDom := by
        calc (k : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (k : ℝ))
            ≤ ((n : ℝ) * Real.log lamA / lamA) * Real.log (4 * Real.exp 1 * lamB) :=
              mul_le_mul (hk_le_t.trans ht_hi.le) hlog_arg_le
                (Real.log_nonneg harg_ge1) (by positivity)
          _ ≤ ((n : ℝ) * Real.log (4 * Real.exp 1 * lamB) / lamA) *
                Real.log (4 * Real.exp 1 * lamB) := by
              refine mul_le_mul_of_nonneg_right ?_ hlog4e_pos.le
              refine div_le_div_of_nonneg_right ?_ hlamA_pos.le
              exact mul_le_mul_of_nonneg_left (Real.log_le_log hlamA_pos hlamA_le_4e) hn_pos.le
          _ = (n : ℝ) * (Real.log (4 * Real.exp 1 * lamB)) ^ 2 / lamA := by ring
          _ ≤ (n : ℝ) * ((3 / 8 : ℝ) * (Real.log lamB) ^ θ) / lamA :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog4e hn_pos.le) hlamA_pos.le
          _ = (3 * (n : ℝ) / 8) * qDom := by dsimp only [qDom]; ring
      calc (n.choose k : ℝ)
          ≤ ((n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := choose_le_mul_exp_div_pow n k hk_ge1
        _ = Real.exp ((k : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (k : ℝ))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos harg_pos, mul_comm]
        _ ≤ Real.exp ((3 * (n : ℝ) / 8) * qDom) := Real.exp_le_exp.mpr hk_log_le
    have hbad_le :
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t} ≤
          Real.exp (-(3 * (n : ℝ) / 8) * qDom) := by
      calc (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t}
          ≤ (n.choose k : ℝ) * Real.exp (-(3 * (n : ℝ) / 4) * qDom) := hunion
        _ ≤ Real.exp ((3 * (n : ℝ) / 8) * qDom) * Real.exp (-(3 * (n : ℝ) / 4) * qDom) :=
            mul_le_mul_of_nonneg_right hchoose_bound (Real.exp_pos _).le
        _ = Real.exp (-(3 * (n : ℝ) / 8) * qDom) := by
            rw [← Real.exp_add]; congr 1; ring
    have hcompl_eq :
        {G : SimpleGraph (Fin n) | t ≤ ((G \ H).dominationNumber : ℝ)} =
          {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) < t}ᶜ := by
      ext G; simp
    rw [hcompl_eq, measureReal_compl_of_prob _ (Set.toFinite _).measurableSet]
    linarith

end Lemma1a

/-! ### 3. Lemma 1(b): Upper deviation bound -/

section Lemma1b

private lemma not_adj_sdiff_count_ge {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (D : Finset (Fin n)) (v : Fin n) :
    D.card - H.maxDegree ≤ (D.filter fun u ↦ ¬ H.Adj u v).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := D) (p := fun u ↦ H.Adj u v)
  have hsub : D.filter (fun u ↦ H.Adj u v) ⊆ H.neighborFinset v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    exact hu.2
  have hdeg : (D.filter fun u ↦ H.Adj u v).card ≤ H.maxDegree :=
    (Finset.card_le_card hsub).trans ((H.card_neighborFinset_eq_degree v).le.trans
      (H.degree_le_maxDegree v))
  omega

/-- **Lemma 1(b) (, Eq. `dom_bound_up_ax`)**: for every `0 < p₀ < 1` and `ε > 0`,
there exists `M₀ > 0` such that whenever `1 ≤ n`, `p ≤ p₀`, and `M₀ ≤ n * p`, the robust domination
number `(G \ H).dominationNumber` satisfies
`((G \ H).dominationNumber : ℝ) ≤ uFun n p p * (1 + ε) + H.maxDegree`
with probability at least `1 - 1 / Real.log (n * p)`. -/
theorem lemma1b_upper_deviation {p₀ ε : ℝ} (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n))
      [DecidableRel H.Adj],
      1 ≤ n → (p : ℝ) ≤ p₀ → M₀ ≤ (n : ℝ) * (p : ℝ) →
      1 - 1 / Real.log ((n : ℝ) * (p : ℝ)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          ((G \ H).dominationNumber : ℝ) ≤
            uFun n p p * (1 + ε) + (H.maxDegree : ℝ)} := by
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  have h1p₀ : 0 < 1 - p₀ := sub_pos.mpr hp₀1
  let M₁ : ℝ := (1 / ((1 - p₀) * ε')) ^ (1 / ε') + 1
  let M₂ : ℝ := Real.exp (p₀ / ((1 - p₀) * ε')) + 1
  let M₀ : ℝ := max 16 (max M₁ M₂)
  refine ⟨M₀, by linarith [le_max_left (16 : ℝ) (max M₁ M₂)], fun n p H _ hn hp_ub hnp_lo ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h16_le : 16 ≤ (n : ℝ) * (p : ℝ) := (le_max_left _ _).trans hnp_lo
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hp_lt1 : (p : ℝ) < 1 := hp_ub.trans_lt hp₀1
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
  have hlog1p_neg : Real.log (1 - (p : ℝ)) < 0 := Real.log_neg h1p_pos (by linarith)
  have habs_log : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) := abs_of_neg hlog1p_neg
  have habs_pos : 0 < |Real.log (1 - (p : ℝ))| := abs_pos.mpr hlog1p_neg.ne
  have hlog_np_gt1 : 1 < Real.log ((n : ℝ) * (p : ℝ)) :=
    one_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) h16_le)
  have hlog_np_pos : 0 < Real.log ((n : ℝ) * (p : ℝ)) := by linarith
  have habs_le_div : |Real.log (1 - (p : ℝ))| ≤ (p : ℝ) / (1 - p₀) := by
    rw [habs_log]
    refine (neg_log_one_sub_le_div hp_pos.le hp_lt1).trans ?_
    exact div_le_div_of_nonneg_left hp_pos.le h1p₀ (by linarith)
  have hu_nonneg : 0 ≤ uFun n p p := uFun_nonneg (by linarith)
  have hone_le_eps_u : 1 ≤ ε' * uFun n p p := by
    have hM₂ : M₂ ≤ (n : ℝ) * (p : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hnp_lo
    have hlog_ge : p₀ / ((1 - p₀) * ε') ≤ Real.log ((n : ℝ) * (p : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos _)
        (show Real.exp (p₀ / ((1 - p₀) * ε')) ≤ (n : ℝ) * (p : ℝ) by
          dsimp only [M₂] at hM₂; linarith)
      rwa [Real.log_exp] at h
    have habs_le_p₀ : |Real.log (1 - (p : ℝ))| ≤ p₀ / (1 - p₀) :=
      habs_le_div.trans (div_le_div_of_nonneg_right hp_ub h1p₀.le)
    rw [uFun_def]
    have hdiv_ge : (p₀ / ((1 - p₀) * ε')) / (p₀ / (1 - p₀)) ≤
        Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - (p : ℝ))| :=
      div_le_div₀ (by positivity) hlog_ge habs_pos habs_le_p₀
    have hcancel : (p₀ / ((1 - p₀) * ε')) / (p₀ / (1 - p₀)) = 1 / ε' := by
      field_simp [hp₀0.ne', h1p₀.ne', hε'.ne']
    rw [hcancel] at hdiv_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv_ge hε'.le
    rwa [mul_one_div_cancel hε'.ne'] at hmul
  let k : ℕ := ⌈(1 + ε') * uFun n p p⌉₊ + H.maxDegree
  have hk_ge_u : (1 + ε') * uFun n p p + (H.maxDegree : ℝ) ≤ (k : ℝ) := by
    have hceil : (1 + ε') * uFun n p p ≤ (⌈(1 + ε') * uFun n p p⌉₊ : ℝ) :=
      Nat.le_ceil _
    dsimp only [k]
    push_cast
    linarith
  have hk_le_u : (k : ℝ) ≤ (1 + 2 * ε') * uFun n p p + (H.maxDegree : ℝ) := by
    have hceil : (⌈(1 + ε') * uFun n p p⌉₊ : ℝ) < (1 + ε') * uFun n p p + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [k]
    push_cast
    linarith
  by_cases hnk : n ≤ k
  · have huniv :
        {G : SimpleGraph (Fin n) |
          ((G \ H).dominationNumber : ℝ) ≤ uFun n p p * (1 + ε) + (H.maxDegree : ℝ)} =
        Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hdom : ((G \ H).dominationNumber : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast ((G \ H).dominationNumber_le_card.trans_eq (Fintype.card_fin n)).trans hnk
      have heps : (1 + 2 * ε') * uFun n p p + (H.maxDegree : ℝ) ≤
          uFun n p p * (1 + ε) + (H.maxDegree : ℝ) := by
        change (1 + 2 * (ε / 3)) * uFun n p p + (H.maxDegree : ℝ) ≤
          uFun n p p * (1 + ε) + (H.maxDegree : ℝ)
        nlinarith [hu_nonneg]
      linarith
    rw [huniv, probReal_univ]
    have : 0 < 1 / Real.log ((n : ℝ) * (p : ℝ)) := by positivity
    linarith
  · push Not at hnk
    obtain ⟨D, _, hD_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hnk.le)
    let badSet : SimpleGraph (Fin n) → Finset (Fin n) := fun G ↦
      (Finset.univ \ D).filter fun v ↦ ∀ u ∈ D, ¬ (G \ H).Adj u v
    have hdom_le_bad : ∀ G : SimpleGraph (Fin n),
        ((G \ H).dominationNumber : ℝ) ≤ (k : ℝ) + ((badSet G).card : ℝ) := by
      intro G
      have hdom : (G \ H).IsDominatingSet ((D ∪ badSet G : Finset (Fin n)) : Set (Fin n)) := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_union, not_or] at hv
        have hv_mem : v ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.1⟩
        have hnot_bad : ¬ (∀ u ∈ D, ¬ (G \ H).Adj u v) := fun hall ↦
          hv.2 (Finset.mem_filter.mpr ⟨hv_mem, hall⟩)
        push Not at hnot_bad
        obtain ⟨u, huD, hadj⟩ := hnot_bad
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ huD),
          ((G \ H).adj_comm u v).mp hadj⟩
      have hcard : (G \ H).dominationNumber ≤ k + (badSet G).card :=
        ((G \ H).dominationNumber_le_of_isDominatingSet hdom).trans
          ((Finset.card_union_le D (badSet G)).trans (by rw [hD_card]))
      exact_mod_cast hcard
    have hv_prob : ∀ v ∈ Finset.univ \ D,
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | v ∈ badSet G} ≤
          ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := by
      intro v hv
      have hv_notD : v ∉ D := (Finset.mem_sdiff.mp hv).2
      let Av : Finset (Fin n) := D.filter fun u ↦ ¬ H.Adj u v
      let Hv : SimpleGraph (Fin n) :=
        SimpleGraph.fromEdgeSet (Av.image (fun u ↦ s(u, v)) : Set (Sym2 (Fin n)))
      have hsub : {G : SimpleGraph (Fin n) | v ∈ badSet G} ⊆
          {G : SimpleGraph (Fin n) | Disjoint Hv G} := by
        intro G hG
        rw [Set.mem_ofPred_eq, Finset.mem_filter] at hG
        rw [Set.mem_ofPred_eq, disjoint_iff, ← SimpleGraph.edgeSet_inj,
          SimpleGraph.edgeSet_inf, SimpleGraph.edgeSet_bot]
        ext e
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and,
          SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Finset.mem_image,
          Av, Finset.mem_filter, Hv]
        rintro ⟨⟨u, ⟨huD, hnotH⟩, rfl⟩, _⟩ hadjG
        rw [SimpleGraph.mem_edgeSet] at hadjG
        exact hG.2 u huD ((SimpleGraph.sdiff_adj G H u v).mpr ⟨hadjG, hnotH⟩)
      have hHv_card : Hv.edgeSet.ncard = Av.card := by
        have hdisjDiag :
            Disjoint (Av.image (fun u ↦ s(u, v)) : Set (Sym2 (Fin n))) Sym2.diagSet := by
          rw [Set.disjoint_left]
          intro e he
          rw [Finset.mem_coe, Finset.mem_image] at he
          rcases he with ⟨u, hu, rfl⟩
          have huD : u ∈ D := (Finset.mem_filter.mp hu).1
          simp [ne_of_mem_of_not_mem huD hv_notD]
        have hinj : Set.InjOn (fun u : Fin n ↦ s(u, v)) (Av : Set (Fin n)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁D : u₁ ∈ D := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · rfl
          · exact absurd hu₁D hv_notD
        rw [SimpleGraph.edgeSet_fromEdgeSet, hdisjDiag.sdiff_eq_left,
          Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
      have hAv_ge : (1 + ε') * uFun n p p ≤ (Av.card : ℝ) := by
        have hnat : k - H.maxDegree ≤ Av.card := by
          simpa [Av, hD_card] using not_adj_sdiff_count_ge H D v
        have hcast : (k : ℝ) - (H.maxDegree : ℝ) ≤ (Av.card : ℝ) := by
          have : (k - H.maxDegree : ℕ) + H.maxDegree ≤ Av.card + H.maxDegree :=
            Nat.add_le_add_right hnat _
          have hk_ge_deg : H.maxDegree ≤ k := Nat.le_add_left _ _
          rw [Nat.sub_add_cancel hk_ge_deg] at this
          have hcast2 : (k : ℝ) ≤ (Av.card : ℝ) + (H.maxDegree : ℝ) := by exact_mod_cast this
          linarith
        linarith
      calc (G(Fin n, p)).real {G : SimpleGraph (Fin n) | v ∈ badSet G}
          ≤ (G(Fin n, p)).real {G : SimpleGraph (Fin n) | Disjoint Hv G} :=
            measureReal_mono hsub
        _ = (1 - (p : ℝ)) ^ Hv.edgeSet.ncard :=
            SimpleGraph.binomialRandom_real_disjoint p (Set.toFinite _)
        _ = (1 - (p : ℝ)) ^ (Av.card : ℝ) := by rw [hHv_card, Real.rpow_natCast]
        _ ≤ (1 - (p : ℝ)) ^ ((1 + ε') * uFun n p p) :=
            Real.rpow_le_rpow_of_exponent_ge h1p_pos (sub_le_self _ p.2.1) hAv_ge
        _ = ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) :=
            one_sub_rpow_mul_uFun (by positivity) (by linarith) hp_pos hp_lt1
    have hexp_bad :
        ∫ G, ((badSet G).card : ℝ) ∂G(Fin n, p) ≤ (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := by
      have hsum_fn : (fun G : SimpleGraph (Fin n) ↦ ((badSet G).card : ℝ)) =
          fun G ↦ ∑ v ∈ Finset.univ \ D,
            Set.indicator {G' : SimpleGraph (Fin n) | v ∈ badSet G'} 1 G := by
        ext G
        simp only [badSet, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Pi.one_apply,
          Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvD : v ∉ D := (Finset.mem_sdiff.mp hv).2
        by_cases h : ∀ u ∈ D, ¬ (G \ H).Adj u v <;> simp [hvD]
      rw [hsum_fn, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ v ∈ Finset.univ \ D,
          (∫ G, Set.indicator {G' : SimpleGraph (Fin n) | v ∈ badSet G'} 1 G ∂G(Fin n, p)) ≤
            ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := fun v hv ↦ by
        rw [integral_indicator_one (Set.toFinite _).measurableSet]
        exact hv_prob v hv
      calc ∑ v ∈ Finset.univ \ D,
            ∫ G, Set.indicator {G' : SimpleGraph (Fin n) | v ∈ badSet G'} 1 G ∂G(Fin n, p)
          ≤ ∑ _v ∈ Finset.univ \ D, ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ \ D).card : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hnp_pos.le _)
            have hcard_le : (Finset.univ \ D).card ≤ n :=
              (Finset.card_le_card Finset.sdiff_subset).trans_eq (by simp)
            exact_mod_cast hcard_le
    let thresh : ℝ := (n : ℝ) * Real.log ((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε'))
    have hthresh_pos : 0 < thresh := by positivity
    have hmarkov :
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) | thresh ≤ ((badSet G).card : ℝ)} ≤
          1 / Real.log ((n : ℝ) * (p : ℝ)) := by
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := G(Fin n, p))
        (f := fun G ↦ ((badSet G).card : ℝ)) (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        Integrable.of_finite thresh
      have h1 :
          thresh * (G(Fin n, p)).real {G : SimpleGraph (Fin n) | thresh ≤ ((badSet G).card : ℝ)} ≤
            (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := hm.trans hexp_bad
      refine (mul_le_mul_iff_of_pos_left hthresh_pos).mp ?_
      have heq : thresh * (1 / Real.log ((n : ℝ) * (p : ℝ))) =
          (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) := by
        dsimp only [thresh]; field_simp [hlog_np_pos.ne']
      linarith
    have hthresh_le : thresh ≤ ε' * uFun n p p := by
      have hM₁ : M₁ ≤ (n : ℝ) * (p : ℝ) :=
        (le_trans (le_max_left _ _) (le_max_right _ _)).trans hnp_lo
      have hrpow_ge : 1 / ((1 - p₀) * ε') ≤ ((n : ℝ) * (p : ℝ)) ^ ε' := by
        calc 1 / ((1 - p₀) * ε')
            = ((1 / ((1 - p₀) * ε')) ^ (1 / ε')) ^ ε' := by
                rw [← Real.rpow_mul (by positivity)]; simp [hε'.ne']
          _ ≤ ((n : ℝ) * (p : ℝ)) ^ ε' :=
                Real.rpow_le_rpow (by positivity) (by dsimp only [M₁] at hM₁; linarith) hε'.le
      have hinv_le : ((n : ℝ) * (p : ℝ)) ^ (-ε') ≤ (1 - p₀) * ε' := by
        rw [Real.rpow_neg hnp_pos.le, ← one_div]
        have h1 : 1 / (((n : ℝ) * (p : ℝ)) ^ ε') ≤ 1 / (1 / ((1 - p₀) * ε')) :=
          one_div_le_one_div_of_le (by positivity) hrpow_ge
        rwa [one_div_one_div] at h1
      have hsplit : ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε')) =
          ((n : ℝ) * (p : ℝ)) ^ (-1 : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-ε') := by
        rw [← Real.rpow_add hnp_pos]; ring_nf
      have hthresh_eq : thresh =
          (Real.log ((n : ℝ) * (p : ℝ)) / (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (-ε') := by
        dsimp only [thresh]
        rw [hsplit, Real.rpow_neg_one]
        field_simp [hn_pos.ne', hp_pos.ne']
      have hdiv_le : Real.log ((n : ℝ) * (p : ℝ)) / (p : ℝ) ≤ uFun n p p / (1 - p₀) := by
        rw [uFun_def, div_div, div_le_div_iff₀ hp_pos (mul_pos habs_pos h1p₀)]
        have hmul := mul_le_mul_of_nonneg_left habs_le_div hlog_np_pos.le
        have hcancel : Real.log ((n : ℝ) * (p : ℝ)) * ((p : ℝ) / (1 - p₀)) * (1 - p₀) =
            Real.log ((n : ℝ) * (p : ℝ)) * (p : ℝ) := by
          field_simp [h1p₀.ne']
        have hmul_assoc : Real.log ((n : ℝ) * (p : ℝ)) * (|Real.log (1 - (p : ℝ))| * (1 - p₀)) ≤
            Real.log ((n : ℝ) * (p : ℝ)) * ((p : ℝ) / (1 - p₀)) * (1 - p₀) := by
          have := mul_le_mul_of_nonneg_right hmul h1p₀.le
          linarith
        linarith
      rw [hthresh_eq]
      calc (Real.log ((n : ℝ) * (p : ℝ)) / (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (-ε')
          ≤ (uFun n p p / (1 - p₀)) * ((1 - p₀) * ε') :=
            mul_le_mul hdiv_le hinv_le (Real.rpow_nonneg hnp_pos.le _) (by positivity)
        _ = ε' * uFun n p p := by field_simp [h1p₀.ne']
    have hgood_sub :
        {G : SimpleGraph (Fin n) | ((badSet G).card : ℝ) < thresh} ⊆
          {G : SimpleGraph (Fin n) |
            ((G \ H).dominationNumber : ℝ) ≤ uFun n p p * (1 + ε) + (H.maxDegree : ℝ)} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have h1 := hdom_le_bad G
      have heps : (1 + 2 * ε') * uFun n p p + (H.maxDegree : ℝ) + ε' * uFun n p p =
          uFun n p p * (1 + ε) + (H.maxDegree : ℝ) := by
        dsimp only [ε']; ring
      linarith
    have hcompl_eq :
        {G : SimpleGraph (Fin n) | ((badSet G).card : ℝ) < thresh} =
          {G : SimpleGraph (Fin n) | thresh ≤ ((badSet G).card : ℝ)}ᶜ := by
      ext G; simp
    have hgood_ge :
        1 - 1 / Real.log ((n : ℝ) * (p : ℝ)) ≤
          (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((badSet G).card : ℝ) < thresh} := by
      rw [hcompl_eq, measureReal_compl_of_prob _ (Set.toFinite _).measurableSet]
      linarith
    exact hgood_ge.trans (measureReal_mono hgood_sub)

end Lemma1b

/-! ### 4. Convergence in probability of `γ(G \ H) / uFun n p p` to `1` -/

section AsymptoticEquivalence

/-- **Lemma 1 (, convergence in probability)**: if `n * p(n) → ∞`,
`p(n) ≤ p₀ < 1` eventually, and `H(n).maxDegree / uFun n (p n) (p n) → 0`, then
`((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n)` converges to `1` in probability. -/
theorem lemma1_asymptotic_equivalence {p : ℕ → unitInterval}
    {H : ∀ n : ℕ, SimpleGraph (Fin n)} [∀ n, DecidableRel (H n).Adj]
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∃ p₀ : ℝ, p₀ < 1 ∧ ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ p₀)
    (hΔ : Filter.Tendsto (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / uFun n (p n) (p n))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|})
      Filter.atTop (nhds 0) := by
  classical
  obtain ⟨p₀, hp₀1, hp₀_ev⟩ := hp_ub
  let p₀' : ℝ := max p₀ (1 / 2)
  have hp₀'0 : 0 < p₀' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hp₀'1 : p₀' < 1 := max_lt hp₀1 (by norm_num)
  have hp₀'_ev : ∀ᶠ n in Filter.atTop, (p n : ℝ) ≤ p₀' :=
    hp₀_ev.mono fun _ h ↦ h.trans (le_max_left _ _)
  obtain ⟨lam₀, hlam₀_pos, h1a⟩ := lemma1a_lower_deviation (θ := 3) (by norm_num)
  obtain ⟨M₀, hM₀_pos, h1b⟩ := lemma1b_upper_deviation hp₀'0 hp₀'1 (by positivity : 0 < ε / 2)
  have h1p₀' : 0 < 1 - p₀' := sub_pos.mpr hp₀'1
  let C : ℝ := 1 / (1 - p₀')
  have hC_pos : 0 < C := by positivity
  have hn_ge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hnp_large : ∀ᶠ n : ℕ in Filter.atTop,
      max (max 16 (lam₀ + M₀)) (C + 1) ≤ (n : ℝ) * (p n : ℝ) :=
    hnp.eventually_ge_atTop _
  have hp_cube_ev : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3 := by
    have h_inv_cube : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hp₀'_ev, h_inv_cube.eventually (gt_mem_nhds h1p₀')] with n hp hcube
    linarith
  have hΔ_ev : ∀ᶠ n : ℕ in Filter.atTop,
      ((H n).maxDegree : ℝ) / uFun n (p n) (p n) < ε / 2 :=
    hΔ.eventually (gt_mem_nhds (by positivity))
  have hloglog_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (3 : ℝ) * Real.log (Real.log (C * ((n : ℝ) * (p n : ℝ)))) /
        Real.log ((n : ℝ) * (p n : ℝ)) < ε := by
    have hlog_atTop : Filter.Tendsto (fun x : ℝ ↦ Real.log x) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        (3 : ℝ) * Real.log (Real.log (C * x)) / Real.log x ≤
          6 * Real.sqrt 2 / Real.sqrt (Real.log x) := by
      filter_upwards [hlog_atTop.eventually_ge_atTop (max 2 C),
        Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
      have hC_le : C ≤ Real.log x := (le_max_right _ _).trans hx
      have h2_le : 2 ≤ Real.log x := (le_max_left _ _).trans hx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx1
      have hCx_le : C * x ≤ x ^ 2 := by
        have hx_gt : C ≤ x := hC_le.trans ((Real.log_le_sub_one_of_pos hx_pos).trans (by linarith))
        nlinarith
      have hlogCx_le : Real.log (C * x) ≤ 2 * Real.log x := by
        have h := Real.log_le_log (mul_pos hC_pos hx_pos) hCx_le
        rwa [Real.log_pow] at h
      have hC_ge1 : 1 ≤ C := (one_le_div h1p₀').mpr (by linarith)
      have hlogCx_ge2 : 2 ≤ Real.log (C * x) :=
        h2_le.trans (Real.log_le_log hx_pos (by nlinarith))
      have hll_le : Real.log (Real.log (C * x)) ≤ Real.log (2 * Real.log x) :=
        Real.log_le_log (by linarith) hlogCx_le
      have hsqrt_le : Real.log (2 * Real.log x) ≤ 2 * (2 * Real.log x) ^ (1 / 2 : ℝ) := by
        have h := log_le_inv_mul_rpow (y := 2 * Real.log x) (by linarith)
          (by norm_num : (0 : ℝ) < 1 / 2)
        rwa [one_div_one_div] at h
      have hsqrt_eq : 2 * (2 * Real.log x) ^ (1 / 2 : ℝ) =
          2 * Real.sqrt 2 * Real.sqrt (Real.log x) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) (by linarith)]
        ring
      calc (3 : ℝ) * Real.log (Real.log (C * x)) / Real.log x
          ≤ 3 * (2 * Real.sqrt 2 * Real.sqrt (Real.log x)) / Real.log x := by
              refine div_le_div_of_nonneg_right ?_ (by linarith)
              linarith
        _ = 6 * Real.sqrt 2 / Real.sqrt (Real.log x) := by
              have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
                Real.mul_self_sqrt (by linarith)
              have hrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
              calc 3 * (2 * Real.sqrt 2 * Real.sqrt (Real.log x)) / Real.log x
                  = (6 * Real.sqrt 2 * Real.sqrt (Real.log x)) /
                      (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by rw [hsq]; ring
                _ = 6 * Real.sqrt 2 / Real.sqrt (Real.log x) :=
                      mul_div_mul_right _ _ hrt_pos.ne'
    have hlim_zero : Filter.Tendsto (fun x : ℝ ↦ 6 * Real.sqrt 2 / Real.sqrt (Real.log x))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_atTop)
    have hcomp := (hlim_zero.comp hnp).eventually (gt_mem_nhds hε)
    filter_upwards [hnp.eventually hbound, hcomp] with n hb hlt
    exact hb.trans_lt hlt
  have hub_tendsto : Filter.Tendsto (fun n : ℕ ↦
      Real.exp (-(3 * (n : ℝ) / 8) *
        ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
          ((n : ℝ) * (p n : ℝ)))) +
      1 / Real.log ((n : ℝ) * (p n : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦
        Real.exp (-(3 * (n : ℝ) / 8) *
          ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
            ((n : ℝ) * (p n : ℝ))))) Filter.atTop (nhds 0) := by
      have harg_atBot : Filter.Tendsto (fun n : ℕ ↦
          -(3 * (n : ℝ) / 8) *
            ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ)))) Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atBot]
        intro B
        have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop,
            max 2 ((8 * |B| / 3 + 1) ^ (1 / 3 : ℝ)) ≤ Real.log ((n : ℝ) * (p n : ℝ)) :=
          (Real.tendsto_log_atTop.comp hnp).eventually_ge_atTop _
        filter_upwards [hn_ge1, hp₀'_ev, hnp_large, hlog_ev] with n hn hp_ub' hnp_l hlog_l
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h16_le : 16 ≤ (n : ℝ) * (p n : ℝ) :=
          (le_trans (le_max_left _ _) (le_max_left _ _)).trans hnp_l
        have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right (by linarith) hn_pos.le
        have hp_lt1 : (p n : ℝ) < 1 := hp_ub'.trans_lt hp₀'1
        have habs_ge : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
          rw [abs_of_neg (Real.log_neg (sub_pos.mpr hp_lt1) (by linarith))]
          exact le_neg_log_one_sub hp_lt1
        have hlamB_ge : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) * |Real.log (1 - (p n : ℝ))| :=
          mul_le_mul_of_nonneg_left habs_ge hn_pos.le
        have hlogB_ge : Real.log ((n : ℝ) * (p n : ℝ)) ≤
            Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|) :=
          Real.log_le_log (by linarith) hlamB_ge
        have hpow_ge : 8 * |B| / 3 + 1 ≤
            (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) := by
          calc 8 * |B| / 3 + 1
              = ((8 * |B| / 3 + 1) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
                  rw [← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) :=
                  Real.rpow_le_rpow (by positivity)
                    ((le_max_right _ _).trans (hlog_l.trans hlogB_ge)) (by norm_num)
        have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) * (p n : ℝ)) := by
          rw [one_le_div (by linarith)]
          nlinarith [unitInterval.le_one (p n)]
        have hprod_ge :
            8 * |B| / 3 + 1 ≤
              ((n : ℝ) / ((n : ℝ) * (p n : ℝ))) *
                (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) := by
          calc 8 * |B| / 3 + 1
              = 1 * (8 * |B| / 3 + 1) := (one_mul _).symm
            _ ≤ ((n : ℝ) / ((n : ℝ) * (p n : ℝ))) *
                  (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) :=
                mul_le_mul hratio_ge1 hpow_ge (by positivity) (by positivity)
        have heq :
            -(3 * (n : ℝ) / 8) *
              ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
                ((n : ℝ) * (p n : ℝ))) =
            -(3 / 8 : ℝ) * (((n : ℝ) / ((n : ℝ) * (p n : ℝ))) *
              (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ)) := by ring
        rw [heq]
        nlinarith [neg_abs_le B]
      exact Real.tendsto_exp_atBot.comp harg_atBot
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.log ((n : ℝ) * (p n : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hnp)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn_ge1, hp₀'_ev, hnp_large, hp_cube_ev, hΔ_ev, hloglog_ev] with
    n hn hp_ub' hnp_l hcube hΔ_n hll_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h16_le : 16 ≤ (n : ℝ) * (p n : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hnp_l
  have hlam₀_le : lam₀ ≤ (n : ℝ) * (p n : ℝ) := by
    have : lam₀ + M₀ ≤ (n : ℝ) * (p n : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hnp_l
    linarith
  have hM₀_le : M₀ ≤ (n : ℝ) * (p n : ℝ) := by
    have : lam₀ + M₀ ≤ (n : ℝ) * (p n : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hnp_l
    linarith
  have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right (by linarith) hn_pos.le
  have hp_lt1 : (p n : ℝ) < 1 := hp_ub'.trans_lt hp₀'1
  have hu_pos : 0 < uFun n (p n) (p n) := uFun_pos (by linarith) hp_pos hp_lt1
  have hlow := h1a n (p n) (H n) hn ((div_le_iff₀' hn_pos).mpr hlam₀_le) hcube
  have hupp := h1b n (p n) (H n) hn hp_ub' hM₀_le
  set lamA : ℝ := (n : ℝ) * (p n : ℝ)
  set lamB : ℝ := (n : ℝ) * |Real.log (1 - (p n : ℝ))|
  have hlamA_ge16 : 16 ≤ lamA := h16_le
  have hlamB_le : lamB ≤ C * lamA := by
    have habs : |Real.log (1 - (p n : ℝ))| ≤ (p n : ℝ) / (1 - p₀') := by
      rw [abs_of_neg (Real.log_neg (sub_pos.mpr hp_lt1) (by linarith))]
      exact (neg_log_one_sub_le_div hp_pos.le hp_lt1).trans
        (div_le_div_of_nonneg_left hp_pos.le h1p₀' (by linarith))
    dsimp only [lamB, lamA, C]
    calc (n : ℝ) * |Real.log (1 - (p n : ℝ))|
        ≤ (n : ℝ) * ((p n : ℝ) / (1 - p₀')) := mul_le_mul_of_nonneg_left habs hn_pos.le
      _ = (1 / (1 - p₀')) * ((n : ℝ) * (p n : ℝ)) := by ring
  have hlamB_ge : lamA ≤ lamB := by
    have habs : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
      rw [abs_of_neg (Real.log_neg (sub_pos.mpr hp_lt1) (by linarith))]
      exact le_neg_log_one_sub hp_lt1
    exact mul_le_mul_of_nonneg_left habs hn_pos.le
  have hlogA_gt1 : 1 < Real.log lamA :=
    one_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hlamA_ge16)
  have hlogB_gt1 : 1 < Real.log lamB :=
    hlogA_gt1.trans_le (Real.log_le_log (by linarith) hlamB_ge)
  have hll_bound : (3 : ℝ) * Real.log (Real.log lamB) / Real.log lamA < ε := by
    have hlog_le : Real.log (Real.log lamB) ≤ Real.log (Real.log (C * lamA)) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) hlamB_le)
    calc (3 : ℝ) * Real.log (Real.log lamB) / Real.log lamA
        ≤ (3 : ℝ) * Real.log (Real.log (C * lamA)) / Real.log lamA :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
            (by linarith)
      _ < ε := hll_n
  let Elo : Set (SimpleGraph (Fin n)) :=
    {G | uFun n (p n) (p n) * (1 - (3 : ℝ) * Real.log (Real.log lamB) / Real.log lamA) ≤
      ((G \ H n).dominationNumber : ℝ)}
  let Eup : Set (SimpleGraph (Fin n)) :=
    {G | ((G \ H n).dominationNumber : ℝ) ≤
      uFun n (p n) (p n) * (1 + ε / 2) + ((H n).maxDegree : ℝ)}
  have hsub : {G : SimpleGraph (Fin n) |
      ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|} ⊆ Eloᶜ ∪ Eupᶜ := by
    intro G hG
    by_contra hnot
    rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff, not_or, not_not, not_not] at hnot
    rcases hnot with ⟨hGlo, hGup⟩
    rw [Set.mem_ofPred_eq] at hG hGlo hGup
    have hlo_div : 1 - ε < ((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) := by
      have h1 : 1 - (3 : ℝ) * Real.log (Real.log lamB) / Real.log lamA ≤
          ((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) :=
        (le_div_iff₀' hu_pos).mpr hGlo
      linarith
    have hup_div : ((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) < 1 + ε := by
      have h1 : ((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) ≤
          1 + ε / 2 + ((H n).maxDegree : ℝ) / uFun n (p n) (p n) := by
        rw [div_le_iff₀ hu_pos]
        linarith [div_mul_cancel₀ ((H n).maxDegree : ℝ) hu_pos.ne']
      linarith
    have habs_lt : |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| < ε :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hElo_c : (G(Fin n, p n)).real Eloᶜ ≤
      Real.exp (-(3 * (n : ℝ) / 8) * ((Real.log lamB) ^ (3 : ℝ) / lamA)) := by
    rw [measureReal_compl_of_prob _ (Set.toFinite _).measurableSet]
    linarith
  have hEup_c : (G(Fin n, p n)).real Eupᶜ ≤ 1 / Real.log lamA := by
    rw [measureReal_compl_of_prob _ (Set.toFinite _).measurableSet]
    linarith
  calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|}
      ≤ (G(Fin n, p n)).real (Eloᶜ ∪ Eupᶜ) := measureReal_mono hsub
    _ ≤ (G(Fin n, p n)).real Eloᶜ + (G(Fin n, p n)).real Eupᶜ := measureReal_union_le _ _
    _ ≤ Real.exp (-(3 * (n : ℝ) / 8) * ((Real.log lamB) ^ (3 : ℝ) / lamA)) +
          1 / Real.log lamA := add_le_add hElo_c hEup_c

end AsymptoticEquivalence

end Papers.arxiv_2301_05386
