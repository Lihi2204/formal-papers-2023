module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Ludovic Perret, Siamak F. Shahandashti, "SPDH-Sign: towards Efficient, Post-quantum
   Group-based Signatures", arXiv:2304.12900, https://arxiv.org/abs/2304.12900. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12900.QuantumSieve
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact-Uniformity Kuperberg Quantum Sieve — Multi-Stage Analysis (Section 4.1)

This module proves exact sub-uniformity and Hoeffding tail bounds for the single-stage and
multi-stage exact-uniformity quantum sieve constructed in `QuantumSieve`, culminating in the
target-frequency generator `sieveTarget` and its main correctness and complexity theorem
`sieveTarget_spec`.

## Main definitions

* `Papers.arxiv_2304_12900.sieveWidth`, `Papers.arxiv_2304_12900.sieveDepth`,
  `Papers.arxiv_2304_12900.sieveBatchSize`, `Papers.arxiv_2304_12900.sieveBottomSize`:
  explicit stage widths, stage count, and query schedules.
* `Papers.arxiv_2304_12900.runSieveStages`, `Papers.arxiv_2304_12900.runSieve`,
  `Papers.arxiv_2304_12900.extractTarget`, `Papers.arxiv_2304_12900.sieveTarget`: multi-stage
  quantum sieve and target-frequency extractor.

## Main results

* `Papers.arxiv_2304_12900.sieveDepth_le`, `Papers.arxiv_2304_12900.sieveWidth_lt_four_mul`,
  `Papers.arxiv_2304_12900.sieveBatchSize_le`: deterministic schedule bounds.
* `Papers.arxiv_2304_12900.sieveTarget_spec`: exact phase-qubit validity on 100% of the support
  and Hoeffding failure bound `(2 * sieveDepth B m fuel + 1) * exp(-conf)` for all `d ∈ {1, 2}`
  and `m > 0`.
-/

public section

namespace Papers.arxiv_2304_12900

open Finset Cslib.Quantum Cslib.Probability
open scoped NNReal ENNReal

/-! ### Exact Sub-Uniformity of Prefix Extraction and Classical Stage -/

/-- Exact uniformity of `takeFirstM'` applied to `P` i.i.d. draws of an `Option α` distribution
whose `some` branch is uniform with total probability `p`. -/
private theorem takeFirstM'_iid_subUniform {α : Type*} [Fintype α] [Nonempty α]
    {μ : PMF (Option α)} {p : ℝ≥0∞} (hμ : ∀ a : α, μ (some a) = p * (Fintype.card α : ℝ≥0∞)⁻¹)
    (P M' : ℕ) (w : Fin M' → α) :
    ((PMF.iid μ P).map (takeFirstM' M')) (some w) =
      ((PMF.iid (μ.map Option.isSome) P).toOuterMeasure
        {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card}) *
      (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' := by
  classical
  have hsum_some : ∑ a : α, μ (some a) = p := by
    simp_rw [hμ, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  have hmask_true : (μ.map Option.isSome) true = p := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_option]
    simp [hsum_some]
  have hmask_false : (μ.map Option.isSome) false = μ none := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_option]
    simp
  rw [PMF.map_apply, tsum_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin P → Bool)))
    (g := fun (ys : Fin P → Option α) t => (ys t).isSome) (fun _ _ => mem_univ _)]
  have hper_mask : ∀ m : Fin P → Bool,
      (∑ ys ∈ univ.filter (fun ys : Fin P → Option α => (fun t => (ys t).isSome) = m),
        if some w = takeFirstM' M' ys then PMF.iid μ P ys else 0) =
      if M' ≤ (univ.filter fun t => m t = true).card then
        PMF.iid (μ.map Option.isSome) P m * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M'
      else 0 := by
    intro m
    set idxs : List (Fin P) := (List.finRange P).filter fun t => m t
    have hidxs_len : idxs.length = (univ.filter fun t => m t = true).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange P).filter _)]
      congr 1; ext t; simp
    by_cases hM' : M' ≤ (univ.filter fun t => m t = true).card
    · simp only [hM', ↓reduceIte]
      have hlen : M' ≤ idxs.length := by omega
      set fixed : Finset (Fin P) :=
        (univ : Finset (Fin M')).image fun j : Fin M' => idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)
      have hinj : Function.Injective (fun j : Fin M' =>
          idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)) := by
        intro j₁ j₂ hj
        have hnodup : idxs.Nodup := (List.nodup_finRange P).filter _
        have hfl := List.nodup_iff_injective_getElem.mp hnodup
        exact Fin.ext (congrArg (Fin.val : Fin idxs.length → ℕ)
          (@hfl ⟨_, lt_of_lt_of_le j₁.isLt hlen⟩ ⟨_, lt_of_lt_of_le j₂.isLt hlen⟩ hj))
      have hfixed_card : fixed.card = M' := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      set free : Finset (Fin P) := (univ.filter fun t => m t = true) \ fixed
      have hfixed_sub : fixed ⊆ univ.filter fun t => m t = true := by
        intro t ht
        rcases mem_image.mp ht with ⟨j, _, rfl⟩
        have hmem : idxs[j.val]'(lt_of_lt_of_le j.isLt hlen) ∈ idxs :=
          List.getElem_mem (lt_of_lt_of_le j.isLt hlen)
        exact mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp hmem).2⟩
      let build : (free → α) → (Fin P → Option α) := fun g t =>
        if hmt : m t = true then
          if hfx : ∃ j : Fin M', idxs[j.val]'(lt_of_lt_of_le j.isLt hlen) = t then
            some (w hfx.choose)
          else
            some (g ⟨t, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmt⟩, fun ht => by
              rcases mem_image.mp ht with ⟨j, _, hj⟩; exact hfx ⟨j, hj⟩⟩⟩)
        else none
      have hsum_eq :
          (∑ ys ∈ univ.filter (fun ys : Fin P → Option α => (fun t => (ys t).isSome) = m),
            if some w = takeFirstM' M' ys then PMF.iid μ P ys else 0) =
          ∑ g : free → α, PMF.iid μ P (build g) := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun g _ => build g) ?_ ?_ ?_ ?_
        · intro g _
          have hm_b : (fun t => (build g t).isSome) = m := by
            funext t; dsimp only [build]; split_ifs with hmt _
            · exact hmt.symm
            · exact hmt.symm
            · exact (Bool.eq_false_iff.mpr hmt).symm
          have hmatch : some w = takeFirstM' M' (build g) := by
            have hfilt : ((List.finRange P).filter fun u => (build g u).isSome) = idxs := by
              simp only [idxs, congrFun hm_b]
            have hlen' : M' ≤ ((List.finRange P).filter fun u => (build g u).isSome).length := by
              rw [hfilt]; exact hlen
            rw [takeFirstM'_eq_some M' (build g) hlen', Option.some.injEq]
            funext j
            have hidx_eq :
                ((List.finRange P).filter fun u => (build g u).isSome)[j.val]'(
                  lt_of_lt_of_le j.isLt hlen') = idxs[j.val]'(lt_of_lt_of_le j.isLt hlen) := by
              congr 1
            set t := idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)
            have hmt : m t = true :=
              (List.mem_filter.mp (List.getElem_mem (lt_of_lt_of_le j.isLt hlen))).2
            have hfx : ∃ j' : Fin M', idxs[j'.val]'(lt_of_lt_of_le j'.isLt hlen) = t := ⟨j, rfl⟩
            have hj' : hfx.choose = j := hinj hfx.choose_spec
            dsimp only
            simp only [hidx_eq]
            simp [build, hmt, hfx, hj']
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm_b⟩, hmatch⟩
        · intro g₁ _ g₂ _ hEq
          funext ⟨t, ht⟩
          have hmem := mem_sdiff.mp ht
          have hmt : m t = true := (mem_filter.mp hmem.1).2
          have hnotfx : ¬ ∃ j : Fin M', idxs[j.val]'(lt_of_lt_of_le j.isLt hlen) = t := by
            rintro ⟨j, hj⟩
            exact hmem.2 (mem_image.mpr ⟨j, mem_univ j, hj⟩)
          have hpt := congrFun hEq t
          simp only [build, hmt, hnotfx, ↓reduceDIte, Option.some.injEq] at hpt
          exact hpt
        · intro ys hys
          have hys' := mem_filter.mp hys
          have hm_ys : (fun t => (ys t).isSome) = m := (mem_filter.mp hys'.1).2
          have hmatch : some w = takeFirstM' M' ys := hys'.2
          refine ⟨fun ⟨t, ht⟩ => (ys t).get (by
            have hmt : m t = true := (mem_filter.mp (mem_sdiff.mp ht).1).2
            rw [← congrFun hm_ys t] at hmt; exact hmt), mem_univ _, ?_⟩
          funext t
          dsimp only [build]
          by_cases hmt : m t = true
          · simp only [hmt, ↓reduceDIte]
            by_cases hfx : ∃ j : Fin M', idxs[j.val]'(lt_of_lt_of_le j.isLt hlen) = t
            · simp only [hfx, ↓reduceDIte]
              have hj := hfx.choose_spec
              have htf := hmatch.symm
              have hfilt : ((List.finRange P).filter fun u => (ys u).isSome) = idxs := by
                simp only [idxs, congrFun hm_ys]
              have hlen' : M' ≤ ((List.finRange P).filter fun u => (ys u).isSome).length := by
                rw [hfilt]; exact hlen
              rw [takeFirstM'_eq_some M' ys hlen', Option.some.injEq] at htf
              have hwj := congrFun htf hfx.choose
              have hidx_eq :
                  ((List.finRange P).filter fun u => (ys u).isSome)[hfx.choose.val]'(
                    lt_of_lt_of_le hfx.choose.isLt hlen') = t := by
                simpa only [hfilt] using hj
              dsimp only at hwj
              simp only [hidx_eq] at hwj
              rw [← hwj, Option.some_get]
            · simp only [hfx, ↓reduceDIte, Option.some_get]
          · split_ifs
            have hf : (ys t).isSome = false := by
              rw [congrFun hm_ys t]; exact Bool.eq_false_iff.mpr hmt
            cases hyt : ys t with
            | none => rfl
            | some _ => simp [hyt] at hf
        · intro _ _; rfl
      rw [hsum_eq]
      have hterm : ∀ g : free → α,
          PMF.iid μ P (build g) =
          PMF.iid (μ.map Option.isSome) P m *
            (Fintype.card α : ℝ≥0∞)⁻¹ ^ (univ.filter fun t => m t = true).card := by
        intro g
        rw [PMF.iid_apply, PMF.iid_apply]
        have hfactor : ∀ t : Fin P,
            μ (build g t) = (μ.map Option.isSome) (m t) *
              (if m t = true then (Fintype.card α : ℝ≥0∞)⁻¹ else 1) := by
          intro t
          dsimp only [build]
          by_cases hmt : m t = true
          · simp only [hmt, ↓reduceDIte, ↓reduceIte, hmask_true]
            split_ifs <;> exact hμ _
          · have hmf : m t = false := Bool.eq_false_iff.mpr hmt
            split_ifs
            rw [hmf, hmask_false]; simp
        simp_rw [hfactor, prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const]
      simp_rw [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul]
      have hfree_card : free.card + M' = (univ.filter fun t => m t = true).card := by
        rw [← hfixed_card, card_sdiff_add_card_eq_card hfixed_sub]
      have hcancel :
          (Fintype.card α : ℝ≥0∞) ^ free.card * (Fintype.card α : ℝ≥0∞)⁻¹ ^ free.card = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_pow]
      rw [← hfree_card, pow_add, Nat.cast_pow]
      calc (Fintype.card α : ℝ≥0∞) ^ free.card *
            (PMF.iid (μ.map Option.isSome) P m *
              ((Fintype.card α : ℝ≥0∞)⁻¹ ^ free.card * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M'))
          = ((Fintype.card α : ℝ≥0∞) ^ free.card * (Fintype.card α : ℝ≥0∞)⁻¹ ^ free.card) *
            (PMF.iid (μ.map Option.isSome) P m * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M') := by ring
        _ = PMF.iid (μ.map Option.isSome) P m * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' := by
            rw [hcancel, one_mul]
    · simp only [hM', ↓reduceIte]
      refine sum_eq_zero fun ys hys => ?_
      have hm_ys : (fun t => (ys t).isSome) = m := (mem_filter.mp hys).2
      have htf : takeFirstM' M' ys = none := by
        rw [takeFirstM'_eq_none_iff]
        have hfilt : ((List.finRange P).filter fun u => (ys u).isSome) = idxs := by
          simp only [idxs, congrFun hm_ys]
        rw [hfilt]; omega
      simp [htf]
  calc _ = ∑ m : Fin P → Bool,
          (if M' ≤ (univ.filter fun t => m t = true).card then
            PMF.iid (μ.map Option.isSome) P m else 0) * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' := by
        refine sum_congr rfl fun m _ => ?_
        trans (if M' ≤ (univ.filter fun t => m t = true).card then
          PMF.iid (μ.map Option.isSome) P m * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' else 0)
        · convert hper_mask m
        · split_ifs <;> simp
    _ = (∑ m : Fin P → Bool,
          if M' ≤ (univ.filter fun t => m t = true).card then
            PMF.iid (μ.map Option.isSome) P m else 0) * (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' := by
        rw [← sum_mul]
    _ = (PMF.iid (μ.map Option.isSome) P).toOuterMeasure
          {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card} *
          (Fintype.card α : ℝ≥0∞)⁻¹ ^ M' := by
        congr 1
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
        refine sum_congr rfl fun m _ => ?_
        by_cases hM' : M' ≤ (univ.filter fun t => m t = true).card <;> simp [hM']

/-- One classical sieve stage preserves exact uniformity across all outputs `w`, with survival
probability bounded below via Hoeffding's inequality on trim count and pair survival count. -/
private theorem classicalStage_subUniform {d W B M' : ℕ} [NeZero d] [NeZero W]
    [NeZero ((W / B) / 2)] (hWB : 4 * B ≤ W) (hB : 0 < B) (hBeven : 2 ∣ B) :
    let M := 64 * M' + 4 * B
    let P := 16 * M' + B / 2
    let W'' := (W / B) / 2
    ∃ q : ℝ≥0∞,
      (∀ w : Fin M' → ZMod d × Fin W'',
        ((PMF.uniformOfFintype (Fin M → ZMod d × Fin W)).bind
          (classicalStage d W B M P M')) (some w) =
        q * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M') ∧
      1 - ENNReal.ofReal (Real.exp (-(M : ℝ) / 8) + Real.exp (-(P : ℝ) / 200)) ≤ q := by
  classical
  intro M P W''
  set W' := W / B
  have hW'ge : 4 ≤ W' := (Nat.le_div_iff_mul_le hB).mpr hWB
  have hW'pos : 0 < W' := by omega
  have : NeZero W' := ⟨by omega⟩
  let bkOf : (Fin M → ZMod d × Fin W) → (Fin M → Option (Fin B)) := fun v i =>
    bucketOfNat B W' (v i).2.val
  let pairMarginal : PMF (Option (ZMod d × Fin W'')) :=
    (PMF.uniformOfFintype ((ZMod d × Fin W') × (ZMod d × Fin W'))).bind
      fun p => classicalPairStep d W' W'' p.1 p.2
  have hpm : ∀ a : ZMod d × Fin W'',
      pairMarginal (some a) =
        ENNReal.ofReal (pairSurviveProb W') * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ :=
    fun a => classicalPairStep_uniform hW'ge a
  let q_trim : ℝ≥0∞ :=
    (PMF.uniformOfFintype (Fin M → ZMod d × Fin W)).toOuterMeasure
      {v | (bucketPairs (P := P) (bkOf v)).isSome}
  let q_surv : ℝ≥0∞ :=
    (PMF.iid (pairMarginal.map Option.isSome) P).toOuterMeasure
      {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card}
  refine ⟨q_trim * q_surv, ?_, ?_⟩
  · intro w
    rw [PMF.bind_apply, tsum_fintype]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Fin M → Option (Fin B))))
      (g := bkOf) (fun _ _ => mem_univ _)]
    have hper_bk : ∀ bk : Fin M → Option (Fin B),
        (∑ v ∈ univ.filter (fun v => bkOf v = bk),
          PMF.uniformOfFintype (Fin M → ZMod d × Fin W) v *
            classicalStage d W B M P M' v (some w)) =
        if (bucketPairs (P := P) bk).isSome then
          ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞) *
            (Fintype.card (Fin M → ZMod d × Fin W) : ℝ≥0∞)⁻¹ *
            (q_surv * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M')
        else 0 := by
      intro bk
      cases hbp : bucketPairs (P := P) bk with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine sum_eq_zero fun v hv => ?_
        have hbv : bkOf v = bk := (mem_filter.mp hv).2
        have hstage_none : classicalStage d W B M P M' v = PMF.pure none :=
          classicalStage_of_bucketPairs_none (by
            rwa [show (fun i : Fin M => bucketOfNat B (W / B) (v i).2.val) = bk from hbv])
        rw [hstage_none, PMF.pure_apply]
        simp
      | some ps =>
        simp only [Option.isSome_some, ↓reduceIte]
        have ⟨hps_same, hps_inj⟩ := bucketPairs_spec hbp
        let pairedEmb : Fin P × Bool ↪ Fin M :=
          ⟨fun u => if u.2 then (ps u.1).2 else (ps u.1).1, hps_inj⟩
        let pairedSet : Finset (Fin M) := univ.map pairedEmb
        let restSet : Finset (Fin M) := univ \ pairedSet
        have hpaired_some : ∀ u : Fin P × Bool, ∃ b : Fin B, bk (pairedEmb u) = some b := by
          intro ⟨t, c⟩
          obtain ⟨b, hb1, hb2⟩ := hps_same t
          cases c
          · exact ⟨b, by simpa [pairedEmb] using hb1⟩
          · exact ⟨b, by simpa [pairedEmb] using hb2⟩
        let bucketVal : Fin P × Bool → Fin B := fun u => (hpaired_some u).choose
        have hbucketVal : ∀ u : Fin P × Bool, bk (pairedEmb u) = some (bucketVal u) :=
          fun u => (hpaired_some u).choose_spec
        let coordFiber (i : Fin M) : Type :=
          {x : ZMod d × Fin W // bucketOfNat B W' x.2.val = bk i}
        let pairFiberEquiv (u : Fin P × Bool) : ZMod d × Fin W' ≃ coordFiber (pairedEmb u) :=
          { toFun := fun (q, r) =>
              ⟨(q, ⟨(bucketVal u).val * W' + r.val, by
                have hbw : B * W' ≤ W := Nat.mul_div_le W B
                have h1 : (bucketVal u).val + 1 ≤ B := (bucketVal u).isLt
                have h2 : r.val < W' := r.isLt
                nlinarith⟩), by
                have hlt : (bucketVal u).val * W' + r.val < B * W' := by
                  have h1 : (bucketVal u).val + 1 ≤ B := (bucketVal u).isLt
                  have h2 : r.val < W' := r.isLt
                  nlinarith
                have hdiv : ((bucketVal u).val * W' + r.val) / W' = (bucketVal u).val := by
                  rw [mul_comm (bucketVal u).val W', Nat.mul_add_div hW'pos,
                    Nat.div_eq_of_lt r.isLt, add_zero]
                rw [hbucketVal u, bucketOfNat_eq_some_iff]
                exact ⟨hlt, hdiv⟩⟩
            invFun := fun ⟨x, _⟩ => (x.1, ⟨x.2.val % W', Nat.mod_lt _ hW'pos⟩)
            left_inv := fun (q, r) => by
              ext
              · rfl
              · simp [mul_comm (bucketVal u).val W', Nat.mod_eq_of_lt r.isLt]
            right_inv := fun ⟨⟨q, r⟩, hx⟩ => by
              ext
              · rfl
              · rw [hbucketVal u, bucketOfNat_eq_some_iff] at hx
                dsimp only
                rw [← hx.2, mul_comm, Nat.div_add_mod] }
        let fiberEquiv :
            ((Fin P → (ZMod d × Fin W') × (ZMod d × Fin W')) ×
              ((i : restSet) → coordFiber i.1)) ≃
            {v : Fin M → ZMod d × Fin W // bkOf v = bk} :=
          { toFun := fun (psVals, restVals) =>
              ⟨fun i =>
                if hi : i ∈ pairedSet then
                  let u : Fin P × Bool := (mem_map.mp hi).choose
                  let pairVal := if u.2 then (psVals u.1).2 else (psVals u.1).1
                  (pairFiberEquiv u pairVal).1
                else
                  (restVals ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).1, by
                funext i
                by_cases hi : i ∈ pairedSet
                · simp only [bkOf, hi, ↓reduceDIte]
                  set u := (mem_map.mp hi).choose
                  have hu : pairedEmb u = i := (mem_map.mp hi).choose_spec.2
                  have hprop := (pairFiberEquiv u
                    (if u.2 then (psVals u.1).2 else (psVals u.1).1)).2
                  exact hprop.trans (congrArg bk hu)
                · simp only [bkOf, hi, ↓reduceDIte]
                  exact (restVals ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩).2⟩
            invFun := fun ⟨v, hv⟩ =>
              (fun t =>
                (((v (ps t).1).1, ⟨(v (ps t).1).2.val % W', Nat.mod_lt _ hW'pos⟩),
                 ((v (ps t).2).1, ⟨(v (ps t).2).2.val % W', Nat.mod_lt _ hW'pos⟩)),
               fun ⟨i, _⟩ => ⟨v i, congrFun hv i⟩)
            left_inv := fun (psVals, restVals) => by
              ext t
              · have hmem : (ps t).1 ∈ pairedSet := mem_map.mpr ⟨(t, false), mem_univ _, rfl⟩
                have hu : (mem_map.mp hmem).choose = (t, false) :=
                  hps_inj (mem_map.mp hmem).choose_spec.2
                simp only [hmem, ↓reduceDIte, pairFiberEquiv, Equiv.coe_fn_mk]
                rw [hu]; rfl
              · have hmem : (ps t).1 ∈ pairedSet := mem_map.mpr ⟨(t, false), mem_univ _, rfl⟩
                have hu : (mem_map.mp hmem).choose = (t, false) :=
                  hps_inj (mem_map.mp hmem).choose_spec.2
                simp only [hmem, ↓reduceDIte, pairFiberEquiv, Equiv.coe_fn_mk]
                rw [hu]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [mul_comm _ W', Nat.mul_add_mod, Nat.mod_eq_of_lt (psVals t).1.2.isLt]
              · have hmem : (ps t).2 ∈ pairedSet := mem_map.mpr ⟨(t, true), mem_univ _, rfl⟩
                have hu : (mem_map.mp hmem).choose = (t, true) :=
                  hps_inj (mem_map.mp hmem).choose_spec.2
                simp only [hmem, ↓reduceDIte, pairFiberEquiv, Equiv.coe_fn_mk]
                rw [hu]; rfl
              · have hmem : (ps t).2 ∈ pairedSet := mem_map.mpr ⟨(t, true), mem_univ _, rfl⟩
                have hu : (mem_map.mp hmem).choose = (t, true) :=
                  hps_inj (mem_map.mp hmem).choose_spec.2
                simp only [hmem, ↓reduceDIte, pairFiberEquiv, Equiv.coe_fn_mk]
                rw [hu]
                simp only [↓reduceIte]
                rw [mul_comm _ W', Nat.mul_add_mod, Nat.mod_eq_of_lt (psVals t).2.2.isLt]
              · have hnot : t.1 ∉ pairedSet := (mem_sdiff.mp t.2).2
                simp [hnot]
              · have hnot : t.1 ∉ pairedSet := (mem_sdiff.mp t.2).2
                simp [hnot]
            right_inv := fun ⟨v, hv⟩ => by
              ext i
              · by_cases hi : i ∈ pairedSet
                · simp only [hi, ↓reduceDIte]
                  set u := (mem_map.mp hi).choose
                  have hu : pairedEmb u = i := (mem_map.mp hi).choose_spec.2
                  cases hc : u.2 <;> simp [pairFiberEquiv, hc, ← hu, pairedEmb]
                · simp [hi]
              · by_cases hi : i ∈ pairedSet
                · simp only [hi, ↓reduceDIte]
                  set u := (mem_map.mp hi).choose
                  have hu : pairedEmb u = i := (mem_map.mp hi).choose_spec.2
                  have hbi : bk i = some (bucketVal u) := by rw [← hu]; exact hbucketVal u
                  have hvi := congrFun hv i
                  rw [hbi] at hvi
                  dsimp only [bkOf] at hvi
                  rw [bucketOfNat_eq_some_iff] at hvi
                  have hdiv : (v i).2.val / W' = (bucketVal u).val := hvi.2
                  cases hc : u.2
                  · simp only [pairFiberEquiv, Bool.false_eq_true, ↓reduceIte,
                      Equiv.coe_fn_mk]
                    have hpi : (ps u.1).1 = i := by simpa [pairedEmb, hc] using hu
                    rw [hpi, ← hdiv, mul_comm, Nat.div_add_mod]
                  · simp only [pairFiberEquiv, ↓reduceIte, Equiv.coe_fn_mk]
                    have hpi : (ps u.1).2 = i := by simpa [pairedEmb, hc] using hu
                    rw [hpi, ← hdiv, mul_comm, Nat.div_add_mod]
                · simp [hi] }
        have hstage_eq : ∀ (psVals : Fin P → (ZMod d × Fin W') × (ZMod d × Fin W'))
            (restVals : (i : restSet) → coordFiber i.1),
            classicalStage d W B M P M' (fiberEquiv (psVals, restVals)).1 (some w) =
            ((PMF.piFin fun t : Fin P =>
              classicalPairStep d W' W'' (psVals t).1 (psVals t).2).map (takeFirstM' M'))
              (some w) := by
          intro psVals restVals
          have hbk_eq : (fun i : Fin M =>
              bucketOfNat B (W / B) ((fiberEquiv (psVals, restVals)).1 i).2.val) = bk :=
            (fiberEquiv (psVals, restVals)).2
          rw [classicalStage_of_bucketPairs_some hW'pos (by rw [hbk_eq]; exact hbp)]
          congr 2
          refine congrArg PMF.piFin (funext fun t => ?_)
          have hlinv := fiberEquiv.left_inv (psVals, restVals)
          have h1 : (((fiberEquiv (psVals, restVals)).1 (ps t).1).1,
              (⟨((fiberEquiv (psVals, restVals)).1 (ps t).1).2.val % W',
                Nat.mod_lt _ hW'pos⟩ : Fin W')) = (psVals t).1 :=
            congrArg (fun x => (x.1 t).1) hlinv
          have h2 : (((fiberEquiv (psVals, restVals)).1 (ps t).2).1,
              (⟨((fiberEquiv (psVals, restVals)).1 (ps t).2).2.val % W',
                Nat.mod_lt _ hW'pos⟩ : Fin W')) = (psVals t).2 :=
            congrArg (fun x => (x.1 t).2) hlinv
          rw [h1, h2]
        have hsum_fiber :
            (∑ v ∈ univ.filter (fun v => bkOf v = bk),
              PMF.uniformOfFintype (Fin M → ZMod d × Fin W) v *
                classicalStage d W B M P M' v (some w)) =
            (Fintype.card (Fin M → ZMod d × Fin W) : ℝ≥0∞)⁻¹ *
              (Fintype.card ((i : restSet) → coordFiber i.1) : ℝ≥0∞) *
              ∑ psVals : Fin P → (ZMod d × Fin W') × (ZMod d × Fin W'),
                ((PMF.piFin fun t : Fin P =>
                  classicalPairStep d W' W'' (psVals t).1 (psVals t).2).map
                  (takeFirstM' M')) (some w) := by
          simp only [PMF.uniformOfFintype_apply, ← mul_sum]
          rw [mul_assoc]
          congr 1
          rw [← Finset.sum_coe_sort (univ.filter fun v => bkOf v = bk)]
          have hcoe :
              (∑ v : {v : Fin M → ZMod d × Fin W // v ∈ univ.filter fun v => bkOf v = bk},
                classicalStage d W B M P M' v.1 (some w)) =
              ∑ v : {v : Fin M → ZMod d × Fin W // bkOf v = bk},
                classicalStage d W B M P M' v.1 (some w) :=
            Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => by simp) _ _ fun _ => rfl
          rw [hcoe, Fintype.sum_equiv fiberEquiv.symm
            (fun v => classicalStage d W B M P M' v.1 (some w))
            (fun x => classicalStage d W B M P M' (fiberEquiv x).1 (some w))
            (fun v => by simp)]
          rw [Fintype.sum_prod_type]
          simp_rw [hstage_eq, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        rw [hsum_fiber]
        have hiid_sum :
            (∑ psVals : Fin P → (ZMod d × Fin W') × (ZMod d × Fin W'),
              ((PMF.piFin fun t : Fin P =>
                classicalPairStep d W' W'' (psVals t).1 (psVals t).2).map
                (takeFirstM' M')) (some w)) =
            (Fintype.card (Fin P → (ZMod d × Fin W') × (ZMod d × Fin W')) : ℝ≥0∞) *
              ((PMF.iid pairMarginal P).map (takeFirstM' M')) (some w) := by
          have hbind :
              ((PMF.iid pairMarginal P).map (takeFirstM' M')) =
              (PMF.uniformOfFintype (Fin P → (ZMod d × Fin W') × (ZMod d × Fin W'))).bind
                fun psVals =>
                  (PMF.piFin fun t : Fin P =>
                    classicalPairStep d W' W'' (psVals t).1 (psVals t).2).map (takeFirstM' M') := by
            rw [← PMF.map_bind]
            congr 1
            rw [← PMF.iid_uniformOfFintype, ← PMF.piFin_const, ← PMF.piFin_const]
            symm
            exact PMF.piFin_bind
              (fun _ : Fin P => PMF.uniformOfFintype ((ZMod d × Fin W') × (ZMod d × Fin W')))
              (fun _ p => classicalPairStep d W' W'' p.1 p.2)
          rw [hbind, PMF.bind_apply, tsum_fintype]
          simp only [PMF.uniformOfFintype_apply, ← mul_sum]
          rw [← mul_assoc, ENNReal.mul_inv_cancel
            (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
        rw [hiid_sum, takeFirstM'_iid_subUniform hpm P M' w]
        have hcard_fiber :
            ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞) =
            (Fintype.card ((i : restSet) → coordFiber i.1) : ℝ≥0∞) *
              (Fintype.card (Fin P → (ZMod d × Fin W') × (ZMod d × Fin W')) : ℝ≥0∞) := by
          have hc : (univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card =
              Fintype.card ((Fin P → (ZMod d × Fin W') × (ZMod d × Fin W')) ×
                ((i : restSet) → coordFiber i.1)) := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr ((Equiv.subtypeEquivRight fun v => by simp).trans
              fiberEquiv.symm)
          rw [hc, Fintype.card_prod, Nat.cast_mul, mul_comm]
        rw [hcard_fiber]
        ring
    simp_rw [hper_bk]
    have hsum_q :
        (∑ bk : Fin M → Option (Fin B),
          if (bucketPairs (P := P) bk).isSome then
            ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞) *
              (Fintype.card (Fin M → ZMod d × Fin W) : ℝ≥0∞)⁻¹ *
              (q_surv * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M')
          else 0) =
        q_trim * (q_surv * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M') := by
      have hfactor : ∀ bk : Fin M → Option (Fin B),
          (if (bucketPairs (P := P) bk).isSome then
            ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞) *
              (Fintype.card (Fin M → ZMod d × Fin W) : ℝ≥0∞)⁻¹ *
              (q_surv * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M')
          else 0) =
          (if (bucketPairs (P := P) bk).isSome then
            ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞) *
              (Fintype.card (Fin M → ZMod d × Fin W) : ℝ≥0∞)⁻¹
          else 0) * (q_surv * (Fintype.card (ZMod d × Fin W'') : ℝ≥0∞)⁻¹ ^ M') := by
        intro bk; split_ifs <;> simp
      simp_rw [hfactor, ← sum_mul]
      congr 1
      dsimp only [q_trim]
      rw [PMF.toOuterMeasure_uniformOfFintype]
      simp only [Set.mem_ofPred_eq]
      have hcard_sum :
          ((univ.filter fun v : Fin M → ZMod d × Fin W =>
            (bucketPairs (P := P) (bkOf v)).isSome).card : ℝ≥0∞) =
          ∑ bk : Fin M → Option (Fin B),
            if (bucketPairs (P := P) bk).isSome then
              ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞)
            else 0 := by
        have hite : ∀ bk : Fin M → Option (Fin B),
            (if (bucketPairs (P := P) bk).isSome then
              ((univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card : ℝ≥0∞)
            else 0) =
            ((if (bucketPairs (P := P) bk).isSome then
              (univ.filter fun v : Fin M → ZMod d × Fin W => bkOf v = bk).card
            else 0 : ℕ) : ℝ≥0∞) := fun bk => by split_ifs <;> simp
        simp_rw [hite]
        rw [← Nat.cast_sum]
        congr 1
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := bkOf)
          (s := univ.filter fun v : Fin M → ZMod d × Fin W =>
            (bucketPairs (P := P) (bkOf v)).isSome)
          (t := univ) (fun _ _ => mem_univ _)
        rw [hfib]
        refine sum_congr rfl fun bk _ => ?_
        by_cases hbk : (bucketPairs (P := P) bk).isSome
        · simp only [hbk, ↓reduceIte]
          congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rw [h]; exact hbk, h⟩⟩
        · split_ifs
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v hv hEq
          have hv' := (mem_filter.mp hv).2
          rw [hEq] at hv'
          exact hbk hv'
      rw [hcard_sum, sum_mul]
      refine sum_congr rfl fun bk _ => by split_ifs <;> simp
    rw [hsum_q, mul_assoc]
  · -- Hoeffding lower bound on `q_trim * q_surv`.
    have hq_trim : 1 - ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) ≤ q_trim := by
      have hcompl : (PMF.uniformOfFintype (Fin M → ZMod d × Fin W)).toOuterMeasure
          {v | (bucketPairs (P := P) (bkOf v)).isSome}ᶜ ≤
          ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) := by
        rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
        have hhoeff := PMF.pi_sum_le_mean_sub_card_mul
          (fun _ : Fin M => PMF.uniformOfFintype (ZMod d × Fin W))
          (fun _ (x : ZMod d × Fin W) => if x.2.val < B * W' then (1 : ℝ) else 0)
          (fun _ x _ => by split_ifs <;> norm_num)
          (γ := (1 / 4 : ℝ)) (by norm_num)
        have hpi_eq : PMF.pi (fun _ : Fin M => PMF.uniformOfFintype (ZMod d × Fin W)) =
            PMF.uniformOfFintype (Fin M → ZMod d × Fin W) := by
          rw [← PMF.iid_eq_pi, PMF.iid_uniformOfFintype]
        rw [hpi_eq] at hhoeff
        have hmean_one :
            (∑ x : ZMod d × Fin W,
              (PMF.uniformOfFintype (ZMod d × Fin W) x).toReal *
                if x.2.val < B * W' then (1 : ℝ) else 0) ≥ 3 / 4 := by
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_ite, mul_one, mul_zero,
            sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
          have hcard : (univ.filter fun x : ZMod d × Fin W => x.2.val < B * W').card =
              d * (B * W') := by
            let e : ZMod d × Fin (B * W') ≃
                {x : ZMod d × Fin W // x.2.val < B * W'} :=
              { toFun := fun (q, r) =>
                  ⟨(q, ⟨r.val, lt_of_lt_of_le r.isLt (Nat.mul_div_le W B)⟩), r.isLt⟩
                invFun := fun ⟨x, hx⟩ => (x.1, ⟨x.2.val, hx⟩)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            calc (univ.filter fun x : ZMod d × Fin W => x.2.val < B * W').card
                = Fintype.card {x : ZMod d × Fin W // x.2.val < B * W'} :=
                  (Fintype.card_subtype _).symm
              _ = Fintype.card (ZMod d × Fin (B * W')) := (Fintype.card_congr e).symm
              _ = d * (B * W') := by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
          rw [hcard]
          have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
          have hWR : (0 : ℝ) < W := Nat.cast_pos.mpr (NeZero.pos W)
          have hBW_ge : (3 : ℝ) * W ≤ 4 * ((B * W' : ℕ) : ℝ) := by
            have hrem : W < B * W' + B := by
              have hdm := Nat.div_add_mod W B
              have hlt := Nat.mod_lt W hB
              have : B * (W / B) = B * W' := rfl
              omega
            have h4B : 4 * B ≤ W := hWB
            have : 3 * W ≤ 4 * (B * W') := by omega
            exact_mod_cast this
          have hmul_eq : ((d * (B * W') : ℕ) : ℝ) * ((d * W : ℕ) : ℝ)⁻¹ =
              ((B * W' : ℕ) : ℝ) / (W : ℝ) := by
            push_cast; field_simp [hdR.ne', hWR.ne']
          rw [hmul_eq, ge_iff_le, div_le_div_iff₀ (by norm_num) hWR]
          linarith
        have hsub : {v : Fin M → ZMod d × Fin W | (bucketPairs (P := P) (bkOf v)).isSome}ᶜ ⊆
            {v : Fin M → ZMod d × Fin W |
              (∑ i : Fin M, if (v i).2.val < B * W' then (1 : ℝ) else 0) ≤
              (∑ _i : Fin M, ∑ x : ZMod d × Fin W,
                (PMF.uniformOfFintype (ZMod d × Fin W) x).toReal *
                  if x.2.val < B * W' then (1 : ℝ) else 0) -
                Fintype.card (Fin M) * (1 / 4 : ℝ)} := by
          intro v hv
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv ⊢
          have hcard_lt : (univ.filter fun i : Fin M => (bkOf v i).isSome).card < 2 * P + B := by
            by_contra hge
            push Not at hge
            exact hv (bucketPairs_isSome_of_card (bkOf v) hge)
          have hfilt_eq : (univ.filter fun i : Fin M => (bkOf v i).isSome) =
              univ.filter fun i : Fin M => (v i).2.val < B * W' := by
            ext i
            simp only [mem_filter, mem_univ, true_and, bkOf, bucketOfNat_isSome_iff]
          rw [hfilt_eq] at hcard_lt
          have h2PB : 2 * P + B = M / 2 := by
            obtain ⟨b, hb⟩ := hBeven
            dsimp only [M, P]
            omega
          have hsum_card : (∑ i : Fin M, if (v i).2.val < B * W' then (1 : ℝ) else 0) =
              ((univ.filter fun i : Fin M => (v i).2.val < B * W').card : ℝ) := by
            simp
          rw [hsum_card, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hltR : ((univ.filter fun i : Fin M => (v i).2.val < B * W').card : ℝ) ≤
              (M : ℝ) / 2 := by
            have hlt_half : (univ.filter fun i : Fin M => (v i).2.val < B * W').card < M / 2 := by
              rw [← h2PB]; exact hcard_lt
            have hlt_nat : 2 * (univ.filter fun i : Fin M => (v i).2.val < B * W').card ≤ M := by
              omega
            have h2 : (2 : ℝ) * ((univ.filter fun i : Fin M => (v i).2.val < B * W').card : ℝ) ≤
                M := by exact_mod_cast hlt_nat
            linarith
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          nlinarith
        refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          ((PMF.uniformOfFintype (Fin M → ZMod d × Fin W)).toOuterMeasure.mono hsub)).trans ?_
        refine hhoeff.trans_eq ?_
        congr 1
        rw [Fintype.card_fin]
        ring
      have hadd := PMF.toOuterMeasure_add_compl_ennreal
        (PMF.uniformOfFintype (Fin M → ZMod d × Fin W))
        {v | (bucketPairs (P := P) (bkOf v)).isSome}
      exact tsub_le_iff_right.mpr (by rw [← hadd]; exact add_le_add le_rfl hcompl)
    have hq_surv : 1 - ENNReal.ofReal (Real.exp (-(P : ℝ) / 200)) ≤ q_surv := by
      have hcompl : (PMF.iid (pairMarginal.map Option.isSome) P).toOuterMeasure
          {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card}ᶜ ≤
          ENNReal.ofReal (Real.exp (-(P : ℝ) / 200)) := by
        rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
        have hhoeff := PMF.pi_sum_le_mean_sub_card_mul
          (fun _ : Fin P => pairMarginal.map Option.isSome)
          (fun _ (b : Bool) => if b = true then (1 : ℝ) else 0)
          (fun _ b _ => by split_ifs <;> norm_num)
          (γ := (1 / 20 : ℝ)) (by norm_num)
        rw [← PMF.iid_eq_pi] at hhoeff
        have htrue : (pairMarginal.map Option.isSome true).toReal = pairSurviveProb W' := by
          have hpm_sum : (pairMarginal.map Option.isSome) true =
              ENNReal.ofReal (pairSurviveProb W') := by
            rw [PMF.map_apply, tsum_fintype, Fintype.sum_option]
            simp only [Option.isSome_none, Bool.true_eq_false, ↓reduceIte, Option.isSome_some,
              zero_add, hpm, sum_const, card_univ, nsmul_eq_mul]
            rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), mul_one]
          rw [hpm_sum, ENNReal.toReal_ofReal (by linarith [pairSurviveProb_ge hW'ge])]
        have hmean_one :
            (∑ a : Bool, ((pairMarginal.map Option.isSome) a).toReal *
              if a = true then (1 : ℝ) else 0) ≥ 3 / 25 := by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero, htrue]
          exact pairSurviveProb_ge hW'ge
        have hsub : {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card}ᶜ ⊆
            {m : Fin P → Bool |
              (∑ t : Fin P, if m t = true then (1 : ℝ) else 0) ≤
              (∑ _t : Fin P, ∑ a : Bool, ((pairMarginal.map Option.isSome) a).toReal *
                if a = true then (1 : ℝ) else 0) - Fintype.card (Fin P) * (1 / 20 : ℝ)} := by
          intro m hm
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hm ⊢
          have hsum_card : (∑ t : Fin P, if m t = true then (1 : ℝ) else 0) =
              ((univ.filter fun t : Fin P => m t = true).card : ℝ) := by
            simp
          rw [hsum_card, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hltR : ((univ.filter fun t : Fin P => m t = true).card : ℝ) ≤ M' := by
            exact_mod_cast le_of_lt hm
          have hMP : (16 : ℝ) * M' ≤ P := by
            have : 16 * M' ≤ P := by dsimp only [P]; omega
            exact_mod_cast this
          have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
          nlinarith
        refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          ((PMF.iid (pairMarginal.map Option.isSome) P).toOuterMeasure.mono hsub)).trans ?_
        refine hhoeff.trans_eq ?_
        congr 1
        rw [Fintype.card_fin]
        ring
      have hadd := PMF.toOuterMeasure_add_compl_ennreal
        (PMF.iid (pairMarginal.map Option.isSome) P)
        {m : Fin P → Bool | M' ≤ (univ.filter fun t => m t = true).card}
      exact tsub_le_iff_right.mpr (by rw [← hadd]; exact add_le_add le_rfl hcompl)
    have hmul_tsub : ∀ (a b x y : ℝ≥0∞), 1 - a ≤ x → 1 - b ≤ y → 1 - (a + b) ≤ x * y := by
      intro a b x y hx hy
      refine le_trans ?_ (mul_le_mul' hx hy)
      rcases le_total 1 (a + b) with hab | hab
      · rw [tsub_eq_zero_of_le hab]; exact bot_le
      · have ha : a ≤ 1 := le_trans le_self_add hab
        have hb : b ≤ 1 := le_trans le_add_self hab
        have hto : (1 - (a + b)).toReal ≤ ((1 - a) * (1 - b)).toReal := by
          have ha_ne : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
          have hb_ne : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
          have hab_ne : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha_ne, hb_ne⟩
          rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hab ENNReal.one_ne_top,
            ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,
            ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top,
            ENNReal.toReal_add ha_ne hb_ne, ENNReal.toReal_one]
          nlinarith [ENNReal.toReal_nonneg (a := a), ENNReal.toReal_nonneg (a := b)]
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
          (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
            (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))).mp hto
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hmul_tsub _ _ q_trim q_surv hq_trim hq_surv

/-! ### Multi-Stage Exact-Uniformity Sieve Schedule and Target Extraction -/

/-- Width remaining after `j` sieve stages starting from `m` with bucket factor `B`. -/
def sieveWidth (B m : ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => (sieveWidth B m j / B) / 2

/-- Number of sieve stages executed starting from width `m` with bucket factor `B` and step budget
`fuel`. Stops as soon as the width drops below `4 * B`. -/
def sieveDepth (B : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, fuel + 1 => if m < 4 * B then 0 else 1 + sieveDepth B ((m / B) / 2) fuel

/-- Required top-level batch size for `rem` remaining stages to output `M_bottom` items at the
bottom stage. -/
def sieveBatchSize (B M_bottom : ℕ) : ℕ → ℕ
  | 0 => M_bottom
  | rem + 1 => 64 * sieveBatchSize B M_bottom rem + 4 * B

theorem sieveDepth_le (B m fuel : ℕ) : sieveDepth B m fuel ≤ fuel := by
  induction fuel generalizing m with
  | zero => simp [sieveDepth]
  | succ f ih =>
    simp only [sieveDepth]
    split_ifs
    · exact Nat.zero_le _
    · have := ih ((m / B) / 2); omega

theorem sieveWidth_shift (B m j : ℕ) :
    sieveWidth B ((m / B) / 2) j = sieveWidth B m (j + 1) := by
  induction j with
  | zero => rfl
  | succ k ih => simp only [sieveWidth, ih]

theorem sieveWidth_le_start (B m j : ℕ) : sieveWidth B m j ≤ m := by
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (Nat.div_le_self _ 2) (le_trans (Nat.div_le_self _ B) ih)

theorem sieveWidth_lt_four_mul {B m fuel : ℕ} (hB : 0 < B) (hlt : m < B ^ fuel) :
    sieveWidth B m (sieveDepth B m fuel) < 4 * B := by
  induction fuel generalizing m with
  | zero =>
    simp only [pow_zero] at hlt
    simp only [sieveDepth, sieveWidth]
    omega
  | succ f ih =>
    simp only [sieveDepth]
    split_ifs with h4
    · simpa [sieveWidth] using h4
    · rw [Nat.add_comm 1, ← sieveWidth_shift]
      refine ih ?_
      have h1 : (m / B) / 2 ≤ m / B := Nat.div_le_self _ 2
      have h2 : m / B < B ^ f := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [← pow_succ]; exact hlt)
      omega

theorem sieveWidth_pos {B m fuel : ℕ} (hm : 0 < m) (hB : 0 < B) :
    0 < sieveWidth B m (sieveDepth B m fuel) := by
  induction fuel generalizing m with
  | zero => simpa [sieveDepth, sieveWidth] using hm
  | succ f ih =>
    simp only [sieveDepth]
    split_ifs with h4
    · simpa [sieveWidth] using hm
    · rw [Nat.add_comm 1, ← sieveWidth_shift]
      have hW' : 4 ≤ m / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
      exact ih (by omega)

theorem sieveWidth_ge_two {B m fuel : ℕ} (hm : 2 ≤ m) (hB : 0 < B) :
    2 ≤ sieveWidth B m (sieveDepth B m fuel) := by
  induction fuel generalizing m with
  | zero => simpa [sieveDepth, sieveWidth] using hm
  | succ f ih =>
    simp only [sieveDepth]
    split_ifs with h4
    · simpa [sieveWidth] using hm
    · rw [Nat.add_comm 1, ← sieveWidth_shift]
      have hW' : 4 ≤ m / B := (Nat.le_div_iff_mul_le hB).mpr (by omega)
      exact ih (by omega)

theorem sieveBatchSize_le {B M_bottom : ℕ} (hBM : B ≤ M_bottom) (r : ℕ) :
    sieveBatchSize B M_bottom r ≤ 68 ^ r * M_bottom := by
  induction r with
  | zero => simp [sieveBatchSize]
  | succ k ih =>
    have hge : B ≤ sieveBatchSize B M_bottom k := by
      clear ih
      induction k with
      | zero => exact hBM
      | succ j ihj => simp only [sieveBatchSize]; omega
    simp only [sieveBatchSize, pow_succ]
    nlinarith

theorem sieveBatchSize_ge (B M_bottom r : ℕ) : M_bottom ≤ sieveBatchSize B M_bottom r := by
  induction r with
  | zero => exact le_rfl
  | succ k ih => simp only [sieveBatchSize]; omega

/-- Fold `rem` consecutive `quantumStage` applications starting at width `W`. -/
noncomputable def runSieveStages (d m B M_bottom : ℕ) :
    (W : ℕ) → (rem : ℕ) →
    PMF (Option (Fin (sieveBatchSize B M_bottom rem) → QubitItem (d * m))) →
    PMF (Option (Fin M_bottom → QubitItem (d * m)))
  | _, 0, μ => μ
  | W, rem + 1, μ =>
    let M := sieveBatchSize B M_bottom (rem + 1)
    let M' := sieveBatchSize B M_bottom rem
    let P := 16 * M' + B / 2
    runSieveStages d m B M_bottom ((W / B) / 2) rem
      (μ.bind (Option.elim' (PMF.pure none) (quantumStage d m W B M P M')))

/-- Multi-stage quantum sieve taking `sieveBatchSize B M_bottom (sieveDepth B m fuel)` fresh
oracle queries to `(f₀, f₁)` and outputting `M_bottom` items of final width
`sieveWidth B m (sieveDepth B m fuel)`. -/
noncomputable def runSieve (d m B fuel M_bottom : ℕ) [NeZero d] [NeZero m]
    {S : Type*} [Fintype S] [DecidableEq S] (f₀ f₁ : ZMod (d * m) → S) :
    PMF (Option (Fin M_bottom → QubitItem (d * m))) :=
  let r := sieveDepth B m fuel
  let M₀ := sieveBatchSize B M_bottom r
  have : NeZero (d * m) := ⟨by have := NeZero.pos d; have := NeZero.pos m; positivity⟩
  runSieveStages d m B M_bottom m r ((PMF.iid (prepareQubitPMF f₀ f₁) M₀).map some)

/-- Deterministically extract the first `K` items whose frequency label equals `target`. -/
def extractTarget {n M : ℕ} (target : ZMod n) (K : ℕ) (arr : Fin M → QubitItem n) :
    Option (Fin K → QubitItem n) :=
  takeFirstM' K fun i => if (arr i).1 = target then some (arr i) else none

/-- Bottom-stage batch size chosen so that hitting any single target in `ZMod d × Fin W_r`
(`d ≤ 2, W_r < 4 B`) succeeds `K` times except with probability `≤ exp(-conf)`. -/
def sieveBottomSize (B conf K : ℕ) : ℕ :=
  128 * B ^ 2 * conf + 16 * B * K

/-- Explicit formula for `sieveBottomSize B conf K`. -/
theorem sieveBottomSize_eq (B conf K : ℕ) :
    sieveBottomSize B conf K = 128 * B ^ 2 * conf + 16 * B * K := by
  rfl

/-- Full quantum target-frequency generator: runs `runSieve` and extracts `K` phase qubits at
frequency `target`. Uses `sieveBatchSize B (sieveBottomSize B conf K) (sieveDepth B m fuel)`
coherent oracle queries to `(f₀, f₁)`. -/
noncomputable def sieveTarget (d m B fuel conf K : ℕ) [NeZero d] [NeZero m]
    {S : Type*} [Fintype S] [DecidableEq S] (target : ZMod (d * m)) (f₀ f₁ : ZMod (d * m) → S) :
    PMF (Option (Fin K → QubitItem (d * m))) :=
  (runSieve d m B fuel (sieveBottomSize B conf K) f₀ f₁).map
    fun opt => opt.bind (extractTarget target K)

/-- Sub-uniformity invariant maintained by `runSieveStages`: every `some arr` in the support
carries valid phase qubits with encoded labels in `ZMod d × Fin W`, and the decoded label
marginal is exact sub-uniform with total mass `q`. -/
private def IsGoodStage (d m W M : ℕ) [NeZero d] [NeZero W]
    (s : ZMod (d * m)) (q : ℝ≥0∞)
    (μ : PMF (Option (Fin M → QubitItem (d * m)))) : Prop :=
  (∀ arr, some arr ∈ μ.support →
    ∃ v : Fin M → ZMod d × Fin W, ∀ i,
      (arr i).1 = encodeLabel d m W (v i) ∧ IsPhaseQubit (d * m) s (arr i).1 (arr i).2) ∧
  ∀ v : Fin M → ZMod d × Fin W,
    (μ.map (Option.map fun arr i => decodeLabel d m W (arr i).1)) (some v) =
      q * (Fintype.card (ZMod d × Fin W) : ℝ≥0∞)⁻¹ ^ M

private theorem isGoodStage_step {d m W B M' : ℕ} [NeZero d] [NeZero (d * m)] [NeZero W]
    [NeZero ((W / B) / 2)] (hWm : W ≤ m) (hWB : 4 * B ≤ W) (hB : 0 < B) (hBeven : 2 ∣ B)
    {s : ZMod (d * m)} {q : ℝ≥0∞}
    {μ : PMF (Option (Fin (64 * M' + 4 * B) → QubitItem (d * m)))}
    (hgood : IsGoodStage d m W (64 * M' + 4 * B) s q μ) :
    let M := 64 * M' + 4 * B
    let P := 16 * M' + B / 2
    let W'' := (W / B) / 2
    ∃ q_stage : ℝ≥0∞,
      1 - ENNReal.ofReal (Real.exp (-(M : ℝ) / 8) + Real.exp (-(P : ℝ) / 200)) ≤ q_stage ∧
      IsGoodStage d m W'' M' s (q * q_stage)
        (μ.bind (Option.elim' (PMF.pure none) (quantumStage d m W B M P M'))) := by
  intro M P W''
  obtain ⟨q_stage, hq_unif, hq_lb⟩ :=
    classicalStage_subUniform (d := d) (M' := M') hWB hB hBeven
  refine ⟨q_stage, hq_lb, ?_, ?_⟩
  · intro out hout
    rw [PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨opt, hopt, hout'⟩
    cases opt with
    | none => simp at hout'
    | some arr =>
      obtain ⟨v, hv⟩ := hgood.1 arr hopt
      exact (quantumStage_commutes hWm hWB hB hv).1 out hout'
  · intro w
    have hmap_comm :
        ((μ.bind (Option.elim' (PMF.pure none) (quantumStage d m W B M P M'))).map
          (Option.map fun out j => decodeLabel d m W'' (out j).1)) (some w) =
        ((μ.map (Option.map fun arr i => decodeLabel d m W (arr i).1)).bind
          (Option.elim' (PMF.pure none) (classicalStage d W B M P M'))) (some w) := by
      rw [PMF.map_bind, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun opt => ?_
      by_cases hsupp : opt ∈ μ.support
      · congr 1
        cases opt with
        | none => simp
        | some arr =>
          obtain ⟨v, hv⟩ := hgood.1 arr hsupp
          have hdec : (fun i => decodeLabel d m W (arr i).1) = v := by
            funext i; rw [(hv i).1, decodeLabel_encodeLabel hWm]
          simp only [Function.comp_apply, Option.map_some, Option.elim'_some]
          rw [(quantumStage_commutes hWm hWB hB hv).2, hdec]
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [hsupp]
    rw [hmap_comm, PMF.bind_apply]
    have htsum :
        (∑' opt : Option (Fin M → ZMod d × Fin W),
          (μ.map (Option.map fun arr i => decodeLabel d m W (arr i).1)) opt *
            Option.elim' (PMF.pure none) (classicalStage d W B M P M') opt (some w)) =
        ∑ v : Fin M → ZMod d × Fin W,
          (μ.map (Option.map fun arr i => decodeLabel d m W (arr i).1)) (some v) *
            classicalStage d W B M P M' v (some w) := by
      rw [tsum_fintype, Fintype.sum_option]
      simp [PMF.pure_apply]
    rw [htsum]
    simp_rw [hgood.2, mul_assoc]
    rw [← mul_sum]
    have hunif_sum :
        (∑ v : Fin M → ZMod d × Fin W,
          (Fintype.card (ZMod d × Fin W) : ℝ≥0∞)⁻¹ ^ M *
            classicalStage d W B M P M' v (some w)) =
        ((PMF.uniformOfFintype (Fin M → ZMod d × Fin W)).bind
          (classicalStage d W B M P M')) (some w) := by
      rw [PMF.bind_apply, tsum_fintype]
      refine sum_congr rfl fun v _ => ?_
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ENNReal.inv_pow]
    rw [hunif_sum, hq_unif w, ← mul_assoc]

private theorem runSieveStages_good {d m B M_bottom : ℕ} [NeZero d] [NeZero (d * m)]
    (hB : 0 < B) (hBeven : 2 ∣ B) :
    ∀ (rem W : ℕ) [NeZero W] [NeZero (sieveWidth B W rem)],
      W ≤ m → (∀ j < rem, 4 * B ≤ sieveWidth B W j) →
      ∀ {s : ZMod (d * m)} {q : ℝ≥0∞}
        {μ : PMF (Option (Fin (sieveBatchSize B M_bottom rem) → QubitItem (d * m)))},
        IsGoodStage d m W (sieveBatchSize B M_bottom rem) s q μ →
        ∃ q_out : ℝ≥0∞,
          IsGoodStage d m (sieveWidth B W rem) M_bottom s q_out
            (runSieveStages d m B M_bottom W rem μ) ∧
          (1 - q_out) ≤ (1 - q) +
            (rem : ℝ≥0∞) *
              ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2))) := by
  intro rem
  induction rem with
  | zero =>
    intro W _ _ _ _ s q μ hgood
    exact ⟨q, hgood, by simp⟩
  | succ r ih =>
    intro W _ _ hWm hsteps s q μ hgood
    have hWB : 4 * B ≤ W := hsteps 0 (Nat.zero_lt_succ r)
    have hW'ge : 4 ≤ W / B := (Nat.le_div_iff_mul_le hB).mpr hWB
    have : NeZero ((W / B) / 2) := ⟨by omega⟩
    have hW''le : (W / B) / 2 ≤ m :=
      le_trans (Nat.div_le_self _ 2) (le_trans (Nat.div_le_self W B) hWm)
    obtain ⟨q_stage, hq_lb, hgood_next⟩ :=
      isGoodStage_step (M' := sieveBatchSize B M_bottom r) hWm hWB hB hBeven hgood
    have hsteps_next : ∀ j < r, 4 * B ≤ sieveWidth B ((W / B) / 2) j := fun j hj => by
      rw [sieveWidth_shift]; exact hsteps (j + 1) (Nat.succ_lt_succ hj)
    have hwidth_eq : sieveWidth B ((W / B) / 2) r = sieveWidth B W (r + 1) :=
      sieveWidth_shift B W r
    have : NeZero (sieveWidth B ((W / B) / 2) r) := by rw [hwidth_eq]; infer_instance
    obtain ⟨q_out, hgood_out, hfail_out⟩ := ih ((W / B) / 2) hW''le hsteps_next hgood_next
    refine ⟨q_out, ?_, ?_⟩
    · change IsGoodStage d m (sieveWidth B W (r + 1)) M_bottom s q_out
        (runSieveStages d m B M_bottom ((W / B) / 2) r
          (μ.bind (Option.elim' (PMF.pure none)
            (quantumStage d m W B (64 * sieveBatchSize B M_bottom r + 4 * B)
              (16 * sieveBatchSize B M_bottom r + B / 2) (sieveBatchSize B M_bottom r)))))
      convert hgood_out using 1
      · exact hwidth_eq.symm
      · rfl
    · set M := 64 * sieveBatchSize B M_bottom r + 4 * B
      set P := 16 * sieveBatchSize B M_bottom r + B / 2
      have hM_ge : M_bottom ≤ sieveBatchSize B M_bottom r := sieveBatchSize_ge B M_bottom r
      have hstage_err :
          ENNReal.ofReal (Real.exp (-(M : ℝ) / 8) + Real.exp (-(P : ℝ) / 200)) ≤
          ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
          have : 1 ≤ B ^ 2 := by nlinarith
          exact_mod_cast this
        have hP_ge : (M_bottom : ℝ) / (128 * (B : ℝ) ^ 2) ≤ (P : ℝ) / 200 := by
          have h16 : 16 * M_bottom ≤ P := by dsimp only [P]; omega
          have h16R : (16 : ℝ) * M_bottom ≤ P := by exact_mod_cast h16
          have h1 : (M_bottom : ℝ) / (128 * (B : ℝ) ^ 2) ≤ (M_bottom : ℝ) / 128 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by nlinarith)
          linarith
        have hM_ge' : (P : ℝ) / 200 ≤ (M : ℝ) / 8 := by
          have hPM : P ≤ M := by dsimp only [M, P]; omega
          have hPMR : (P : ℝ) ≤ M := by exact_mod_cast hPM
          linarith
        have he1 : Real.exp (-(M : ℝ) / 8) ≤ Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)
        have he2 : Real.exp (-(P : ℝ) / 200) ≤ Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2)) :=
          Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)
        linarith
      have h1sub : 1 - q * q_stage ≤ (1 - q) + (1 - q_stage) := by
        rcases le_or_gt 1 q with hq1 | hq1
        · rw [tsub_eq_zero_of_le hq1, zero_add]
          exact tsub_le_tsub_left (le_mul_of_one_le_left' hq1) 1
        · rcases le_or_gt 1 q_stage with hqs1 | hqs1
          · rw [tsub_eq_zero_of_le hqs1, add_zero]
            exact tsub_le_tsub_left (le_mul_of_one_le_right' hqs1) 1
          · have hmul_le : q * q_stage ≤ 1 := by
              simpa using mul_le_mul' (le_of_lt hq1) (le_of_lt hqs1)
            refine (ENNReal.toReal_le_toReal
              (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
              (ENNReal.add_ne_top.mpr
                ⟨ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self,
                 ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self⟩)).mp ?_
            rw [ENNReal.toReal_sub_of_le hmul_le ENNReal.one_ne_top, ENNReal.toReal_mul,
              ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
                (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
              ENNReal.toReal_sub_of_le (le_of_lt hq1) ENNReal.one_ne_top,
              ENNReal.toReal_sub_of_le (le_of_lt hqs1) ENNReal.one_ne_top, ENNReal.toReal_one]
            have hqR : q.toReal ≤ 1 := by
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top (le_of_lt hq1)
            have hqsR : q_stage.toReal ≤ 1 := by
              simpa using ENNReal.toReal_mono ENNReal.one_ne_top (le_of_lt hqs1)
            nlinarith [ENNReal.toReal_nonneg (a := q), ENNReal.toReal_nonneg (a := q_stage)]
      have hqs_err : 1 - q_stage ≤
          ENNReal.ofReal (Real.exp (-(M : ℝ) / 8) + Real.exp (-(P : ℝ) / 200)) :=
        tsub_le_iff_right.mpr (by rw [add_comm]; exact tsub_le_iff_right.mp hq_lb)
      refine hfail_out.trans ?_
      calc (1 - q * q_stage) + (r : ℝ≥0∞) *
              ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2)))
          ≤ ((1 - q) + ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2)))) +
              (r : ℝ≥0∞) *
                ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2))) :=
            add_le_add (h1sub.trans (add_le_add le_rfl (hqs_err.trans hstage_err))) le_rfl
        _ = (1 - q) + ((r + 1 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal (2 * Real.exp (-(M_bottom : ℝ) / (128 * (B : ℝ) ^ 2))) := by
            push_cast; ring

/-- **Main Exact-Uniformity Sieve Theorem**: given `HidesShift f₀ f₁ s` on `ZMod (d * m)`
(`d ∈ {1, 2}`, `m > 0`, `B` positive even with `m < B^fuel`), `sieveTarget` outputs `K` valid
phase qubits at `target` except with failure probability at most
`(2 * sieveDepth B m fuel + 1) * exp(-conf)`, using
`sieveBatchSize B (sieveBottomSize B conf K) (sieveDepth B m fuel)` coherent oracle queries. -/
theorem sieveTarget_spec {d m B fuel conf K : ℕ} [NeZero d] [NeZero m] [NeZero (d * m)]
    (hd2 : d ≤ 2) (hB : 0 < B) (hBeven : 2 ∣ B) (hmB : m < B ^ fuel)
    {S : Type*} [Fintype S] [DecidableEq S] {f₀ f₁ : ZMod (d * m) → S}
    {s : ZMod (d * m)} (H : HidesShift f₀ f₁ s)
    (tgt : ZMod d × Fin (sieveWidth B m (sieveDepth B m fuel))) :
    let W_r := sieveWidth B m (sieveDepth B m fuel)
    let target := encodeLabel d m W_r tgt
    let μ := sieveTarget d m B fuel conf K target f₀ f₁
    (∀ out, some out ∈ μ.support →
      ∀ j : Fin K, (out j).1 = target ∧ IsPhaseQubit (d * m) s target (out j).2) ∧
    (μ none).toReal ≤ (2 * (sieveDepth B m fuel : ℝ) + 1) * Real.exp (-(conf : ℝ)) := by
  classical
  intro W_r target μ
  have hWr_pos : 0 < W_r := sieveWidth_pos (NeZero.pos m) hB
  have hWr_lt : W_r < 4 * B := sieveWidth_lt_four_mul hB hmB
  have hWr_le : W_r ≤ m := sieveWidth_le_start B m _
  have : NeZero W_r := ⟨by omega⟩
  let r := sieveDepth B m fuel
  let M_bot := sieveBottomSize B conf K
  let M₀ := sieveBatchSize B M_bot r
  have hinit : IsGoodStage d m m M₀ s 1 ((PMF.iid (prepareQubitPMF f₀ f₁) M₀).map some) := by
    constructor
    · intro arr harr
      rw [PMF.mem_support_map_iff] at harr
      rcases harr with ⟨arr', harr', hEq⟩
      rw [Option.some.inj hEq] at harr'
      rw [PMF.mem_support_iid_iff] at harr'
      refine ⟨fun i => decodeLabel d m m (arr i).1, fun i => ?_⟩
      have hbi := encodeLabel_bijective d m
      have hinv : encodeLabel d m m (decodeLabel d m m (arr i).1) = (arr i).1 := by
        obtain ⟨x, hx⟩ := hbi.2 (arr i).1
        rw [← hx, decodeLabel_encodeLabel le_rfl]
      exact ⟨hinv.symm, prepareQubitPMF_support_isPhaseQubit H (harr' i)⟩
    · intro v
      rw [PMF.map_comp]
      have hcomp : ((Option.map fun (arr : Fin M₀ → QubitItem (d * m)) (i : Fin M₀) =>
            decodeLabel d m m (arr i).1) ∘ some) =
          some ∘ (fun arr i => decodeLabel d m m (arr i).1) := rfl
      rw [hcomp, ← PMF.map_comp]
      have hsome_apply : ∀ (ν : PMF (Fin M₀ → ZMod d × Fin m)) (a : Fin M₀ → ZMod d × Fin m),
          (ν.map some) (some a) = ν a := by
        intro ν a
        rw [PMF.map_apply, tsum_eq_single a]
        · simp
        · intro b' hb'; simp [Ne.symm hb']
      rw [hsome_apply]
      have hmap_iid :
          ((PMF.iid (prepareQubitPMF f₀ f₁) M₀).map fun arr i => decodeLabel d m m (arr i).1) =
          PMF.uniformOfFintype (Fin M₀ → ZMod d × Fin m) := by
        rw [← PMF.iid_map (g := fun x : QubitItem (d * m) => decodeLabel d m m x.1),
          ← PMF.iid_uniformOfFintype]
        congr 1
        have hcomp2 : (fun x : QubitItem (d * m) => decodeLabel d m m x.1) =
            decodeLabel d m m ∘ Prod.fst := rfl
        rw [hcomp2, ← PMF.map_comp, prepareQubitPMF_map_fst H]
        refine PMF.ext fun x => ?_
        have hbi := encodeLabel_bijective d m
        rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
        rw [sum_eq_single (encodeLabel d m m x)]
        · rw [decodeLabel_encodeLabel le_rfl, PMF.uniformOfFintype_apply,
            Fintype.card_congr (Equiv.ofBijective _ hbi)]
          simp only [↓reduceIte]
        · intro k _ hk
          have hne : x ≠ decodeLabel d m m k := fun h => hk (by
            have := congrArg (encodeLabel d m m) h
            obtain ⟨y, hy⟩ := hbi.2 k
            rw [← hy, decodeLabel_encodeLabel le_rfl] at this
            exact hy ▸ this.symm)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hmap_iid, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ENNReal.inv_pow, one_mul]
  have hsteps : ∀ j < r, 4 * B ≤ sieveWidth B m j := by
    have haux : ∀ (f m₀ j : ℕ), j < sieveDepth B m₀ f → 4 * B ≤ sieveWidth B m₀ j := by
      intro f
      induction f with
      | zero => intro m₀ j hj; simp [sieveDepth] at hj
      | succ f' ih =>
        intro m₀ j hj
        simp only [sieveDepth] at hj
        split_ifs at hj with h4
        · omega
        · cases j with
          | zero => simpa [sieveWidth] using (not_lt.mp h4)
          | succ j' =>
            rw [← sieveWidth_shift]
            exact ih ((m₀ / B) / 2) j' (by omega)
    exact fun j hj => haux fuel m j hj
  obtain ⟨q_out, hgood_out, hfail_sieve⟩ :=
    runSieveStages_good (M_bottom := M_bot) hB hBeven r m le_rfl hsteps hinit
  have hgood2 : ∀ v : Fin M_bot → ZMod d × Fin W_r,
      ((runSieve d m B fuel M_bot f₀ f₁).map
        (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) (some v) =
      q_out * (Fintype.card (ZMod d × Fin W_r) : ℝ≥0∞)⁻¹ ^ M_bot := hgood_out.2
  constructor
  · intro out hout j
    dsimp only [μ, sieveTarget] at hout
    rw [PMF.mem_support_map_iff] at hout
    rcases hout with ⟨opt, hopt, hEq⟩
    cases opt with
    | none => simp at hEq
    | some arr =>
      simp only [Option.bind_some] at hEq
      obtain ⟨v, hv⟩ := hgood_out.1 arr hopt
      rw [extractTarget] at hEq
      by_cases hlen : K ≤ ((List.finRange M_bot).filter fun i =>
          (if (arr i).1 = target then some (arr i) else none).isSome).length
      · rw [takeFirstM'_eq_some K _ hlen] at hEq
        injection hEq with hEq'
        subst hEq'
        set idxs := (List.finRange M_bot).filter fun i =>
          (if (arr i).1 = target then some (arr i) else none).isSome
        set idx := idxs[j.val]'(lt_of_lt_of_le j.isLt hlen)
        have hmem : idx ∈ idxs := List.getElem_mem (lt_of_lt_of_le j.isLt hlen)
        have his : (if (arr idx).1 = target then some (arr idx) else none).isSome :=
          (List.mem_filter.mp hmem).2
        have heq_t : (arr idx).1 = target := by
          split_ifs at his with ht
          · exact ht
          · simp at his
        have hval : (if (arr idx).1 = target then some (arr idx) else none).get his = arr idx := by
          simp [heq_t]
        dsimp only
        rw [hval]
        exact ⟨heq_t, heq_t ▸ (hv idx).2⟩
      · rw [(takeFirstM'_eq_none_iff K _).mpr (not_le.mp hlen)] at hEq
        simp at hEq
  · have hnone_eq :
        μ none =
        (runSieve d m B fuel M_bot f₀ f₁) none +
          q_out * (PMF.uniformOfFintype (Fin M_bot → ZMod d × Fin W_r)).toOuterMeasure
            {v | (univ.filter fun i => v i = tgt).card < K} := by
      dsimp only [μ, sieveTarget]
      rw [PMF.map_apply, tsum_eq_add_tsum_ite (b := none)]
      simp only [Option.bind_none, ↓reduceIte]
      congr 1
      have hsome_sum :
          (∑' opt : Option (Fin M_bot → QubitItem (d * m)),
            if opt = none then 0
            else if none = opt.bind (extractTarget target K) then
              runSieve d m B fuel M_bot f₀ f₁ opt else 0) =
          ∑ v : Fin M_bot → ZMod d × Fin W_r,
            if (univ.filter fun i => v i = tgt).card < K then
              ((runSieve d m B fuel M_bot f₀ f₁).map
                (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) (some v)
            else 0 := by
        have hmap_none :
            ((runSieve d m B fuel M_bot f₀ f₁).map fun opt =>
              Option.map (fun arr i => decodeLabel d m W_r (arr i).1) opt).toOuterMeasure
              {o | ∃ v, o = some v ∧ (univ.filter fun i => v i = tgt).card < K} =
            ∑ v : Fin M_bot → ZMod d × Fin W_r,
              if (univ.filter fun i => v i = tgt).card < K then
                ((runSieve d m B fuel M_bot f₀ f₁).map
                  (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) (some v)
              else 0 := by
          rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_option]
          simp [Set.indicator]
        rw [← hmap_none, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun opt => ?_
        by_cases hsupp : opt ∈ (runSieve d m B fuel M_bot f₀ f₁).support
        · cases opt with
          | none => simp [Set.indicator]
          | some arr =>
            obtain ⟨v, hv⟩ := hgood_out.1 arr hsupp
            have hdec : (fun i => decodeLabel d m W_r (arr i).1) = v := by
              funext i; rw [(hv i).1, decodeLabel_encodeLabel hWr_le]
            have hextract_iff :
                extractTarget target K arr = none ↔
                  (univ.filter fun i => v i = tgt).card < K := by
              rw [extractTarget, takeFirstM'_eq_none_iff]
              have hlen : ((List.finRange M_bot).filter fun i =>
                  (if (arr i).1 = target then some (arr i) else none).isSome).length =
                  (univ.filter fun i => v i = tgt).card := by
                rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M_bot).filter _)]
                congr 1; ext i
                simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                  mem_filter, mem_univ]
                have heq_iff : (arr i).1 = target ↔ v i = tgt := by
                  constructor
                  · intro h
                    have := congrArg (decodeLabel d m W_r) h
                    rw [(hv i).1, decodeLabel_encodeLabel hWr_le,
                      decodeLabel_encodeLabel hWr_le] at this
                    exact this
                  · intro h; rw [(hv i).1, h]
                split_ifs with ht
                · simp [heq_iff.mp ht]
                · simp [mt heq_iff.mpr ht]
              rw [hlen]
            simp only [reduceCtorEq, ↓reduceIte, Option.bind_some, Set.indicator,
              Set.mem_preimage, Option.map_some, hdec, Set.mem_ofPred_eq, Option.some.injEq,
              exists_eq_left']
            by_cases hlt : (univ.filter fun i => v i = tgt).card < K
            · simp [hextract_iff.mpr hlt, hlt]
            · have hne : extractTarget target K arr ≠ none := fun h => hlt (hextract_iff.mp h)
              simp [hne.symm, hlt]
        · rw [PMF.mem_support_iff, not_not] at hsupp
          simp [hsupp, Set.indicator]
      trans (∑ v : Fin M_bot → ZMod d × Fin W_r,
        if (univ.filter fun i => v i = tgt).card < K then
          ((runSieve d m B fuel M_bot f₀ f₁).map
            (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) (some v)
        else 0)
      · convert hsome_sum
      simp_rw [hgood2]
      have hlhs :
          (∑ v : Fin M_bot → ZMod d × Fin W_r,
            if (univ.filter fun i => v i = tgt).card < K then
              q_out * (Fintype.card (ZMod d × Fin W_r) : ℝ≥0∞)⁻¹ ^ M_bot
            else 0) =
          q_out * ∑ v : Fin M_bot → ZMod d × Fin W_r,
            if (univ.filter fun i => v i = tgt).card < K then
              (Fintype.card (Fin M_bot → ZMod d × Fin W_r) : ℝ≥0∞)⁻¹
            else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs
        · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]
        · simp
      rw [hlhs, PMF.toOuterMeasure_apply, tsum_fintype]
      congr 1
      refine sum_congr rfl fun v _ => by simp [Set.indicator, PMF.uniformOfFintype_apply]
    have hsum_some_q :
        (∑ v : Fin M_bot → ZMod d × Fin W_r,
          ((runSieve d m B fuel M_bot f₀ f₁).map
            (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) (some v)) = q_out := by
      simp_rw [hgood2, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      rw [mul_left_comm, ← mul_pow,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_pow, mul_one]
    have hrun_tot :
        (runSieve d m B fuel M_bot f₀ f₁) none + q_out = 1 := by
      have htot := ((runSieve d m B fuel M_bot f₀ f₁).map
        (Option.map fun arr i => decodeLabel d m W_r (arr i).1)).tsum_coe
      rw [tsum_fintype, Fintype.sum_option] at htot
      have hnone_map :
          ((runSieve d m B fuel M_bot f₀ f₁).map
            (Option.map fun arr i => decodeLabel d m W_r (arr i).1)) none =
          (runSieve d m B fuel M_bot f₀ f₁) none := by
        rw [PMF.map_apply, tsum_eq_single none]
        · simp
        · intro opt hopt; cases opt with
          | none => exact absurd rfl hopt
          | some _ => simp
      rw [hnone_map, hsum_some_q] at htot
      exact htot
    have hq_le_one : q_out ≤ 1 := le_of_le_of_eq le_add_self hrun_tot
    have hrun_none : (runSieve d m B fuel M_bot f₀ f₁) none = 1 - q_out :=
      ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hq_le_one) hrun_tot
    have hhit_tail :
        (PMF.uniformOfFintype (Fin M_bot → ZMod d × Fin W_r)).toOuterMeasure
          {v | (univ.filter fun i => v i = tgt).card < K} ≤
        ENNReal.ofReal (Real.exp (-(conf : ℝ))) := by
      rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
      have hhoeff := PMF.pi_sum_le_mean_sub_card_mul
        (fun _ : Fin M_bot => PMF.uniformOfFintype (ZMod d × Fin W_r))
        (fun _ (x : ZMod d × Fin W_r) => if x = tgt then (1 : ℝ) else 0)
        (fun _ x _ => by split_ifs <;> norm_num)
        (γ := (1 / (16 * (B : ℝ)))) (by positivity)
      have hpi_eq : PMF.pi (fun _ : Fin M_bot => PMF.uniformOfFintype (ZMod d × Fin W_r)) =
          PMF.uniformOfFintype (Fin M_bot → ZMod d × Fin W_r) := by
        rw [← PMF.iid_eq_pi, PMF.iid_uniformOfFintype]
      rw [hpi_eq] at hhoeff
      have hmean_ge :
          (∑ x : ZMod d × Fin W_r,
            (PMF.uniformOfFintype (ZMod d × Fin W_r) x).toReal *
              if x = tgt then (1 : ℝ) else 0) ≥ 1 / (8 * (B : ℝ)) := by
        rw [sum_eq_single tgt]
        · simp only [↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Fintype.card_prod, ZMod.card, Fintype.card_fin]
          rw [ge_iff_le, one_div, inv_le_inv₀ (by positivity)
            (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos d) hWr_pos))]
          have hprod : d * W_r ≤ 8 * B := by nlinarith
          exact_mod_cast hprod
        · intro x _ hxt; simp [hxt]
        · intro h; exact absurd (mem_univ tgt) h
      have hsub : {v : Fin M_bot → ZMod d × Fin W_r | (univ.filter fun i => v i = tgt).card < K} ⊆
          {v : Fin M_bot → ZMod d × Fin W_r |
            (∑ i : Fin M_bot, if v i = tgt then (1 : ℝ) else 0) ≤
            (∑ _i : Fin M_bot, ∑ x : ZMod d × Fin W_r,
              (PMF.uniformOfFintype (ZMod d × Fin W_r) x).toReal *
                if x = tgt then (1 : ℝ) else 0) -
              Fintype.card (Fin M_bot) * (1 / (16 * (B : ℝ)))} := by
        intro v hv
        simp only [Set.mem_ofPred_eq] at hv ⊢
        have hsum_card : (∑ i : Fin M_bot, if v i = tgt then (1 : ℝ) else 0) =
            ((univ.filter fun i : Fin M_bot => v i = tgt).card : ℝ) := by simp
        rw [hsum_card, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hltR : ((univ.filter fun i : Fin M_bot => v i = tgt).card : ℝ) ≤ K := by
          exact_mod_cast le_of_lt hv
        have hM_ge : (16 : ℝ) * B * K ≤ M_bot := by
          have : 16 * B * K ≤ M_bot := by dsimp only [M_bot, sieveBottomSize]; omega
          exact_mod_cast this
        have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        have hK_le : (K : ℝ) ≤ (M_bot : ℝ) * (1 / (16 * (B : ℝ))) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        have hM0 : (0 : ℝ) ≤ M_bot := Nat.cast_nonneg M_bot
        have hstep : (M_bot : ℝ) * (1 / (8 * (B : ℝ))) - (M_bot : ℝ) * (1 / (16 * (B : ℝ))) =
            (M_bot : ℝ) * (1 / (16 * (B : ℝ))) := by field_simp [hBpos.ne']; ring
        nlinarith
      refine (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((PMF.uniformOfFintype (Fin M_bot → ZMod d × Fin W_r)).toOuterMeasure.mono hsub)).trans ?_
      refine hhoeff.trans ?_
      refine Real.exp_le_exp.mpr ?_
      rw [Fintype.card_fin]
      have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      have hM_ge : (128 : ℝ) * (B : ℝ) ^ 2 * conf ≤ M_bot := by
        have : 128 * B ^ 2 * conf ≤ M_bot := by dsimp only [M_bot, sieveBottomSize]; omega
        exact_mod_cast this
      have hcalc : -2 * (M_bot : ℝ) * (1 / (16 * (B : ℝ))) ^ 2 =
          -(M_bot : ℝ) / (128 * (B : ℝ) ^ 2) := by
        field_simp [hBpos.ne']; ring
      rw [hcalc, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have hexp_sieve :
        ENNReal.ofReal (2 * Real.exp (-(M_bot : ℝ) / (128 * (B : ℝ) ^ 2))) ≤
        ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (by norm_num))
      have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
      have hM_ge : (128 : ℝ) * (B : ℝ) ^ 2 * conf ≤ M_bot := by
        have : 128 * B ^ 2 * conf ≤ M_bot := by dsimp only [M_bot, sieveBottomSize]; omega
        exact_mod_cast this
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have hnone_le :
        μ none ≤ ENNReal.ofReal ((2 * (r : ℝ) + 1) * Real.exp (-(conf : ℝ))) := by
      rw [hnone_eq, hrun_none]
      have h1 : 1 - q_out ≤ (r : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(conf : ℝ))) := by
        refine hfail_sieve.trans ?_
        simp only [tsub_self, zero_add]
        exact mul_le_mul' le_rfl hexp_sieve
      have h2 : q_out * (PMF.uniformOfFintype (Fin M_bot → ZMod d × Fin W_r)).toOuterMeasure
          {v | (univ.filter fun i => v i = tgt).card < K} ≤
          ENNReal.ofReal (Real.exp (-(conf : ℝ))) :=
        (mul_le_mul' hq_le_one hhit_tail).trans (by rw [one_mul])
      refine (add_le_add h1 h2).trans ?_
      rw [← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg r),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      ring_nf; exact le_rfl
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mp hnone_le

end Papers.arxiv_2304_12900
