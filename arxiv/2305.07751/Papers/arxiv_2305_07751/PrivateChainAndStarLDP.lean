module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.ChainAndStarReconstruction

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Private 1-Bit Local Differential Privacy Chain Entropy Estimation

Formalization of the sequentially interactive $1$-bit $\alpha$-locally differentially private
Shannon entropy estimation protocol for chain-structured distributions from Section 5.3 and
Appendix C of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and
Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`), together with
reusable 3-coordinate marginal bridges and adaptive 1-bit Rademacher LDP primitives.

## Main declarations

- **Marginal bridges and adaptive 1-bit $\alpha$-LDP protocols**:
  `Papers.arxiv_2305_07751.tripleMarginalFin`,
  `Papers.arxiv_2305_07751.isProbDist_tripleMarginalFin`,
  `Papers.arxiv_2305_07751.finiteCondMutualInfo_tripleMarginalFin`,
  `Papers.arxiv_2305_07751.rademacherSeqProtocol`,
  `Papers.arxiv_2305_07751.rademacherSeqProtocol_isPureDP`.
- **Private chain entropy estimator (repaired Algorithm `\ref{alg:markov_chain}` & Theorem
  `\ref{thm:markov_chain}`)**:
  `Papers.arxiv_2305_07751.privateChainEst`,
  `Papers.arxiv_2305_07751.privateChainMeasure`,
  `Papers.arxiv_2305_07751.privateChainTranscriptChannel`,
  `Papers.arxiv_2305_07751.PrivateChainUserAdj`,
  `Papers.arxiv_2305_07751.privateChain_isPureDP`,
  `Papers.arxiv_2305_07751.privateChain_guarantee_of_margin`,
  `Papers.arxiv_2305_07751.privateChain_guarantee`,
  `Papers.arxiv_2305_07751.privateChainTotalSamples`,
  `Papers.arxiv_2305_07751.privateChain_totalSamples_le`,
  `Papers.arxiv_2305_07751.privateChain_totalSamples_bound`.

## Source correspondence

- Section 5.3 & Appendix C:
  `privateChainEst`, `privateChainMeasure`, `privateChain_isPureDP`, `privateChain_guarantee`,
  `privateChain_totalSamples_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Marginal Bridges and Adaptive 1-Bit $\alpha$-LDP Sequential Protocols -/

section TripleBridgeAndSeqLDP

/-- Two-coordinate marginal distribution of `(X_u, X_v)` on `Fin c × Fin c`. -/
def csPairMarginalFin {d c : ℕ} (p : (Fin d → Fin c) → ℝ) (u v : Fin d)
    (ab : Fin c × Fin c) : ℝ :=
  ∑ x : Fin d → Fin c, if x u = ab.1 ∧ x v = ab.2 then p x else 0

/-- `csPairMarginalFin p u v` is a valid probability distribution on `Fin c × Fin c`. -/
theorem isProbDist_csPairMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) (u v : Fin d) : IsProbDist (csPairMarginalFin p u v) := by
  refine isProbDist_iff.2 ⟨fun ab ↦ Finset.sum_nonneg fun x _ ↦ ?_, ?_⟩
  · split_ifs
    · exact hp.nonneg x
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    dsimp [csPairMarginalFin]
    trans ∑ a : Fin c, ∑ x : Fin d → Fin c, ∑ b : Fin c,
        if x u = a ∧ x v = b then p x else 0
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hp.sum_eq_one
      have h1 : ∀ a : Fin c, (∑ b : Fin c, if x u = a ∧ x v = b then p x else 0) =
          if x u = a then p x else 0 := fun a ↦ by
        by_cases hu : x u = a <;> simp [hu]
      simp_rw [h1]
      simp

/-- Bridge identifying `finiteMutualInfo (csPairMarginalFin p u v)` with
`(mutualInfoRV (fun x ↦ x u) (fun x ↦ x v) hp.toPMF.toMeasure).toReal`. -/
theorem finiteMutualInfo_csPairMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) (u v : Fin d) :
    finiteMutualInfo (csPairMarginalFin p u v) =
      (mutualInfoRV (fun x : Fin d → Fin c ↦ x u) (fun x : Fin d → Fin c ↦ x v)
        hp.toPMF.toMeasure).toReal := by
  let P := hp.toPMF.toMeasure
  rw [finiteMutualInfo_def, toReal_mutualInfoRV_eq_add_sub_joint
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have h1 : finiteShannonEntropy (pairMargFst (csPairMarginalFin p u v)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x u) P := by
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ x u) (pairMargFst (csPairMarginalFin p u v)) fun a ↦ ?_).symm
    dsimp [csPairMarginalFin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hu : x u = a <;> simp [hu]
  have h2 : finiteShannonEntropy (pairMargSnd (csPairMarginalFin p u v)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x v) P := by
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ x v) (pairMargSnd (csPairMarginalFin p u v)) fun b ↦ ?_).symm
    dsimp [csPairMarginalFin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hv : x v = b <;> simp [hv]
  have h12 : finiteShannonEntropy (pairJointFlat (csPairMarginalFin p u v)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ (x u, x v)) P := by
    let e : (Fin c × Fin c) ≃ᵐ Fin (c * c) :=
      ⟨finProdFinEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
    rw [← shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable]
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ finProdFinEquiv (x u, x v))
      (pairJointFlat (csPairMarginalFin p u v)) fun k ↦ ?_).symm
    dsimp [csPairMarginalFin]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (finProdFinEquiv (x u, x v) = k) ↔
        (x u = (finProdFinEquiv.symm k).1 ∧ x v = (finProdFinEquiv.symm k).2) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨hu, hv⟩; rw [hu, hv, finProdFinEquiv.apply_symm_apply]
    by_cases hk : finProdFinEquiv (x u, x v) = k
    · rw [ite_eq_left hk, ite_eq_left (heq.mp hk)]
    · rw [ite_eq_right hk, ite_eq_right (mt heq.mpr hk)]
  rw [h1, h2, h12]

/-- Three-coordinate marginal distribution of `(X_a, X_b, X_{c₀})` on `Fin c × Fin c × Fin c`. -/
def tripleMarginalFin {d c : ℕ} (p : (Fin d → Fin c) → ℝ) (a b c₀ : Fin d)
    (xyz : Fin c × Fin c × Fin c) : ℝ :=
  ∑ x : Fin d → Fin c, if x a = xyz.1 ∧ x b = xyz.2.1 ∧ x c₀ = xyz.2.2 then p x else 0

/-- `tripleMarginalFin p a b c₀` is a probability distribution on `Fin c × Fin c × Fin c`. -/
theorem isProbDist_tripleMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) (a b c₀ : Fin d) : IsProbDist (tripleMarginalFin p a b c₀) := by
  refine isProbDist_iff.2 ⟨fun xyz ↦ Finset.sum_nonneg fun x _ ↦ ?_, ?_⟩
  · split_ifs
    · exact hp.nonneg x
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp [tripleMarginalFin]
    trans ∑ u : Fin c, ∑ v : Fin c, ∑ x : Fin d → Fin c, ∑ w : Fin c,
        if x a = u ∧ x b = v ∧ x c₀ = w then p x else 0
    · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    · trans ∑ u : Fin c, ∑ x : Fin d → Fin c, ∑ v : Fin c,
          if x a = u ∧ x b = v then p x else 0
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : x a = u ∧ x b = v
        · simp [huv]
        · rw [ite_eq_right huv]
          exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun ⟨ha, hb, _⟩ ↦ huv ⟨ha, hb⟩
      · rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hp.sum_eq_one
        have h1 : ∀ u : Fin c, (∑ v : Fin c, if x a = u ∧ x b = v then p x else 0) =
            if x a = u then p x else 0 := fun u ↦ by
          by_cases hu : x a = u <;> simp [hu]
        simp_rw [h1]
        simp

/-- Bridge identifying `finiteCondMutualInfo (tripleMarginalFin p a b c₀)` with
`condMutualInfoRVReal (fun x ↦ x a) (fun x ↦ x b) (fun x ↦ x c₀) hp.toPMF.toMeasure`. -/
theorem finiteCondMutualInfo_tripleMarginalFin {d c : ℕ} {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) (a b c₀ : Fin d) :
    finiteCondMutualInfo (tripleMarginalFin p a b c₀) =
      condMutualInfoRVReal (fun x : Fin d → Fin c ↦ x a) (fun x : Fin d → Fin c ↦ x b)
        (fun x : Fin d → Fin c ↦ x c₀) hp.toPMF.toMeasure := by
  let P := hp.toPMF.toMeasure
  rw [finiteCondMutualInfo_def, condMutualInfo_eq_joint
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  let e2 : (Fin c × Fin c) ≃ᵐ Fin (c * c) :=
    ⟨finProdFinEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
  let e3 : (Fin c × Fin c × Fin c) ≃ᵐ Fin (c * c * c) :=
    ⟨((Equiv.prodAssoc (Fin c) (Fin c) (Fin c)).symm.trans
        (finProdFinEquiv.prodCongr (Equiv.refl (Fin c)))).trans finProdFinEquiv,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have h13 : finiteShannonEntropy (tripleMarg13 (tripleMarginalFin p a b c₀)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ (x a, x c₀)) P := by
    rw [← shannonEntropyRVReal_comp_equiv e2 Measurable.of_discrete.aemeasurable]
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ finProdFinEquiv (x a, x c₀))
      (tripleMarg13 (tripleMarginalFin p a b c₀)) fun k ↦ ?_).symm
    dsimp [tripleMarginalFin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (finProdFinEquiv (x a, x c₀) = k) ↔
        (x a = (finProdFinEquiv.symm k).1 ∧ x c₀ = (finProdFinEquiv.symm k).2) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨ha, hc'⟩; rw [ha, hc', finProdFinEquiv.apply_symm_apply]
    by_cases hk : finProdFinEquiv (x a, x c₀) = k
    · obtain ⟨ha, hc'⟩ := heq.mp hk
      rw [ite_eq_left hk]
      simp [ha, hc']
    · have hnot : ¬ (x a = (finProdFinEquiv.symm k).1 ∧ x c₀ = (finProdFinEquiv.symm k).2) :=
        mt heq.mpr hk
      rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun ⟨ha, _, hc'⟩ ↦ hnot ⟨ha, hc'⟩
  have h23 : finiteShannonEntropy (tripleMarg23 (tripleMarginalFin p a b c₀)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ (x b, x c₀)) P := by
    rw [← shannonEntropyRVReal_comp_equiv e2 Measurable.of_discrete.aemeasurable]
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ finProdFinEquiv (x b, x c₀))
      (tripleMarg23 (tripleMarginalFin p a b c₀)) fun k ↦ ?_).symm
    dsimp [tripleMarginalFin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (finProdFinEquiv (x b, x c₀) = k) ↔
        (x b = (finProdFinEquiv.symm k).1 ∧ x c₀ = (finProdFinEquiv.symm k).2) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨hb, hc'⟩; rw [hb, hc', finProdFinEquiv.apply_symm_apply]
    by_cases hk : finProdFinEquiv (x b, x c₀) = k
    · obtain ⟨hb, hc'⟩ := heq.mp hk
      rw [ite_eq_left hk]
      simp [hb, hc']
    · have hnot : ¬ (x b = (finProdFinEquiv.symm k).1 ∧ x c₀ = (finProdFinEquiv.symm k).2) :=
        mt heq.mpr hk
      rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun ⟨_, hb, hc'⟩ ↦ hnot ⟨hb, hc'⟩
  have h123 : finiteShannonEntropy (tripleJointFlat (tripleMarginalFin p a b c₀)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ (x a, x b, x c₀)) P := by
    rw [← shannonEntropyRVReal_comp_equiv e3 Measurable.of_discrete.aemeasurable]
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ e3 (x a, x b, x c₀))
      (tripleJointFlat (tripleMarginalFin p a b c₀)) fun k ↦ ?_).symm
    dsimp [tripleMarginalFin]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : (e3 (x a, x b, x c₀) = k) ↔
        (x a = (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 ∧
         x b = (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2 ∧
         x c₀ = (finProdFinEquiv.symm k).2) := by
      constructor
      · rintro rfl; simp [e3]
      · rintro ⟨ha, hb, hc'⟩
        dsimp [e3]
        simp only [Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_apply]
        rw [ha, hb, hc', finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]
    by_cases hk : e3 (x a, x b, x c₀) = k
    · rw [ite_eq_left hk, ite_eq_left (heq.mp hk)]
    · rw [ite_eq_right hk, ite_eq_right (mt heq.mpr hk)]
  have h3 : finiteShannonEntropy (tripleMarg3 (tripleMarginalFin p a b c₀)) =
      shannonEntropyRVReal (fun x : Fin d → Fin c ↦ x c₀) P := by
    refine (shannonEntropyRVReal_eq_finiteShannonEntropy_of_push hp
      (fun x ↦ x c₀) (tripleMarg3 (tripleMarginalFin p a b c₀)) fun z ↦ ?_).symm
    dsimp [tripleMarginalFin]
    trans ∑ u : Fin c, ∑ x : Fin d → Fin c, ∑ v : Fin c,
        if x a = u ∧ x b = v ∧ x c₀ = z then p x else 0
    · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hu : ∀ u : Fin c, (∑ v : Fin c, if x a = u ∧ x b = v ∧ x c₀ = z then p x else 0) =
          if x a = u ∧ x c₀ = z then p x else 0 := fun u ↦ by
        by_cases h1 : x a = u ∧ x c₀ = z
        · simp [h1]
        · rw [ite_eq_right h1]
          exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun ⟨ha, _, hz⟩ ↦ h1 ⟨ha, hz⟩
      simp_rw [hu]
      by_cases hz : x c₀ = z
      · simp [hz]
      · rw [ite_eq_right hz]
        exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun ⟨_, h⟩ ↦ hz h
  rw [h13, h23, h123, h3]

lemma sum_bool_rademacherBitKernel (C : ℕ) (α : ℝ) (s : Fin C → Bool) (v : Fin C) :
    (∑ zHat : Bool, (ENNReal.ofReal (rademacherBitKernel C α s v zHat))) = 1 := by
  have hden : 0 < Real.exp α + 1 := by positivity
  rw [Fintype.sum_bool, rademacherBitKernel_apply, rademacherBitKernel_apply]
  cases hsv : s v <;>
    simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self, ↓reduceIte] <;>
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one] <;>
    congr 1
  · rw [add_comm (1 / (Real.exp α + 1)), ← add_div, div_self hden.ne']
  · rw [← add_div, div_self hden.ne']

/-- General $N$-user adaptive 1-bit $\alpha$-locally differentially private sequentially interactive
protocol (`HasCommBits (Y := Bool) 1`) using the 1-bit Rademacher randomizer on adaptive
projections `proj t h : (Fin d → Fin c) → Fin (arity t)` and public coins `coin t h`. -/
def rademacherSeqProtocol (d c N : ℕ) (α : ℝ) (arity : Fin N → ℕ)
    (proj : ∀ t : Fin N, (Fin t → Bool) → (Fin d → Fin c) → Fin (arity t))
    (coin : ∀ t : Fin N, (Fin t → Bool) → (Fin (arity t) → Bool))
    (estimator : (Fin N → Bool) → ℝ) :
    SeqInteractiveProtocol (Fin d → Fin c) Bool N where
  queryUser t _ := t
  distinct_users _ := Function.injective_id
  channel t h x := PMF.ofFintype
    (fun zHat : Bool ↦
      ENNReal.ofReal (rademacherBitKernel (arity t) α (coin t h) (proj t h x) zHat))
    (sum_bool_rademacherBitKernel (arity t) α (coin t h) (proj t h x))
  estimator := estimator

/-- Every `rademacherSeqProtocol` transmits $1$ bit per user (`HasCommBits 1`), satisfies
round-by-round $\alpha$-LDP (`IsLocalDP`), and satisfies pure $\alpha$-DP on the full transcript
distribution (`IsPureDP SingleUserAdj`). -/
theorem rademacherSeqProtocol_isPureDP (d c N : ℕ) {α : ℝ} (hα : 0 ≤ α) (arity : Fin N → ℕ)
    (proj : ∀ t : Fin N, (Fin t → Bool) → (Fin d → Fin c) → Fin (arity t))
    (coin : ∀ t : Fin N, (Fin t → Bool) → (Fin (arity t) → Bool))
    (estimator : (Fin N → Bool) → ℝ) :
    HasCommBits (Y := Bool) 1 ∧
    (rademacherSeqProtocol d c N α arity proj coin estimator).IsLocalDP α ∧
    IsPureDP (SingleUserAdj (X := Fin d → Fin c) (n := N))
      (fun x o ↦
        ((rademacherSeqProtocol d c N α arity proj coin estimator).transcriptPMF x o).toReal)
      α := by
  set P := rademacherSeqProtocol d c N α arity proj coin estimator
  have hden : 0 < Real.exp α + 1 := by positivity
  have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hch : ∀ t h x zHat, (P.channel t h x zHat).toReal =
      rademacherBitKernel (arity t) α (coin t h) (proj t h x) zHat := fun t h x zHat ↦ by
    change ((PMF.ofFintype
      (fun zHat : Bool ↦
        ENNReal.ofReal (rademacherBitKernel (arity t) α (coin t h) (proj t h x) zHat))
      (sum_bool_rademacherBitKernel (arity t) α (coin t h) (proj t h x))) zHat).toReal = _
    rw [PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (by rw [rademacherBitKernel_apply]; split_ifs <;> positivity)]
  have hLDP : P.IsLocalDP α := by
    intro t h
    rw [isLocalDP_iff, isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨⟨fun x zHat ↦ ENNReal.toReal_nonneg, fun x ↦ ?_⟩, fun x x' zHat ↦ ?_⟩
    · simp_rw [hch]
      rw [Fintype.sum_bool, rademacherBitKernel_apply, rademacherBitKernel_apply]
      cases hcv : coin t h (proj t h x)
      · simp only [Bool.true_eq_false, eq_self, ↓reduceIte]
        rw [add_comm (1 / (Real.exp α + 1)), ← add_div, div_self hden.ne']
      · simp only [Bool.false_eq_true, eq_self, ↓reduceIte]
        rw [← add_div, div_self hden.ne']
    · rw [hch, hch, rademacherBitKernel_apply, rademacherBitKernel_apply]
      rcases zHat with _ | _ <;>
        cases h1 : coin t h (proj t h x) <;>
        cases h2 : coin t h (proj t h x') <;>
        simp only [Bool.true_eq_false, Bool.false_eq_true, eq_self, ↓reduceIte]
      all_goals first
        | exact le_mul_of_one_le_left (by positivity) hexp
        | rw [mul_one_div]
        | (rw [div_le_iff₀ hden, mul_div_assoc', div_mul_cancel₀ _ hden.ne'];
           exact one_le_mul_of_one_le_of_one_le hexp hexp)
  exact ⟨hasCommBits_bool, hLDP, P.isPureDP_transcriptPMF hα hLDP⟩

end TripleBridgeAndSeqLDP

/-! ### 2. Shared Privacy, Concentration, and Sample-Complexity Helpers -/

section SharedEstimationHelpers

/-- Any subset of a countable `MeasurableSingletonClass` space is measurable. -/
lemma measurableSet_of_countable_cs {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s := by
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ measurableSet_singleton x

scoped instance measurableSingletonClass_pi_cs {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ι → α) := by
  cases nonempty_fintype ι
  refine ⟨fun g ↦ ?_⟩
  have heq : ({g} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {g i} := by
    ext f; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (g i))

/-- Union bound over a finite product measure `Measure.pi μ` where each coordinate event
holds with probability at least `1 - δ / Fintype.card ι`. -/
lemma measurePi_forall_le_cs {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (P : ∀ i, Ω i → Prop) {δ : ℝ}
    (hδ : ∀ i, 1 - δ / (Fintype.card ι : ℝ) ≤ (μ i).real {x | P i x}) :
    1 - δ ≤ (Measure.pi μ).real {ω : ∀ i, Ω i | ∀ i, P i (ω i)} := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let G : Set (∀ i, Ω i) := {ω | ∀ i, P i (ω i)}
  have hsub : Gᶜ = ⋃ i : ι, {ω : ∀ j, Ω j | ¬ P i (ω i)} := by
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion]
  have hcoord : ∀ i : ι,
      (Measure.pi μ).real {ω : ∀ j, Ω j | ¬ P i (ω i)} ≤ δ / (Fintype.card ι : ℝ) := fun i ↦ by
    have hmp := measurePreserving_eval μ i
    have hpre : {ω : ∀ j, Ω j | ¬ P i (ω i)} = (Function.eval i) ⁻¹' {x | P i x}ᶜ := by
      ext ω; rfl
    rw [hpre, hmp.measureReal_preimage (measurableSet_of_countable_cs _).nullMeasurableSet,
      measureReal_compl (measurableSet_of_countable_cs _), probReal_univ]
    linarith [hδ i]
  have hunion : (Measure.pi μ).real Gᶜ ≤ δ := by
    rw [hsub]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ i : ι, (Measure.pi μ).real {ω : ∀ j, Ω j | ¬ P i (ω i)}
        ≤ ∑ _ : ι, (δ / (Fintype.card ι : ℝ)) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (Fintype.card ι : ℝ) * (δ / (Fintype.card ι : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = δ := by field_simp [hcard_pos.ne']
  have hc := measureReal_compl (μ := Measure.pi μ) (measurableSet_of_countable_cs G)
  rw [probReal_univ] at hc
  linarith

/-- Shared union-bound helper for product measures. -/
lemma union_two_compl_le_cs {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Set Ω₁} {E₂ : Set Ω₂} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {δ₁ δ₂ : ℝ} (h₁ : 1 - δ₁ ≤ μ₁.real E₁) (h₂ : 1 - δ₂ ≤ μ₂.real E₂) :
    1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (E₁ ×ˢ E₂) := by
  set B₁ : Set (Ω₁ × Ω₂) := Prod.fst ⁻¹' E₁ᶜ
  set B₂ : Set (Ω₁ × Ω₂) := Prod.snd ⁻¹' E₂ᶜ
  have hB₁ : (μ₁.prod μ₂).real B₁ ≤ δ₁ := by
    have hm : (μ₁.prod μ₂) B₁ = μ₁ E₁ᶜ := by
      calc (μ₁.prod μ₂) (Prod.fst ⁻¹' E₁ᶜ) = (μ₁.prod μ₂).fst E₁ᶜ :=
            (Measure.fst_apply hE₁.compl).symm
        _ = μ₁ E₁ᶜ := by rw [Measure.fst_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₁, probReal_univ]; linarith
  have hB₂ : (μ₁.prod μ₂).real B₂ ≤ δ₂ := by
    have hm : (μ₁.prod μ₂) B₂ = μ₂ E₂ᶜ := by
      calc (μ₁.prod μ₂) (Prod.snd ⁻¹' E₂ᶜ) = (μ₁.prod μ₂).snd E₂ᶜ :=
            (Measure.snd_apply hE₂.compl).symm
        _ = μ₂ E₂ᶜ := by rw [Measure.snd_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₂, probReal_univ]; linarith
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ E₁ ×ˢ E₂ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not,
      Set.mem_prod, B₁, B₂] at hω ⊢
    exact hω
  have hc : 1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl ((measurable_fst hE₁.compl).union (measurable_snd hE₂.compl)),
      probReal_univ]
    linarith [measureReal_union_le B₁ B₂ (μ := μ₁.prod μ₂)]
  exact hc.trans (measureReal_mono hsub)

/-- Dependent triple helper for 3-batch channel arguments. -/
def vec3 {α : Fin 3 → Type*} (a : α 0) (b : α 1) (c : α 2) : ∀ i : Fin 3, α i
  | 0 => a
  | 1 => b
  | 2 => c

/-- Dependent quadruple helper for 4-batch channel arguments. -/
def vec4 {α : Fin 4 → Type*} (a : α 0) (b : α 1) (c : α 2) (d : α 3) : ∀ i : Fin 4, α i
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Upper bound on `privateEntropySampleCount C₀ α₀ η₀ θ₀`. -/
lemma privateEntropySampleCount_bound_cs {C₀ : ℕ} (hC₀ : 2 ≤ C₀) {α₀ η₀ θ₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : α₀ < 1) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) :
    (privateEntropySampleCount C₀ α₀ η₀ θ₀ : ℝ) ≤
      1024 * (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
        Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2) := by
  rw [privateEntropySampleCount_def]
  have hC_ge : (2 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog_e_ge : 1 ≤ Real.log (2 * (C₀ : ℝ) / η₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hη₀]; nlinarith)
  have hlog_d_ge : 1 ≤ Real.log (2 * (C₀ : ℝ) / θ₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hθ₀]; nlinarith)
  have hexp_ge : (3 : ℝ) ≤ Real.exp 1 + 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden_pos : 0 < α₀ ^ 2 * η₀ ^ 2 := by positivity
  have hden_le : α₀ ^ 2 * η₀ ^ 2 ≤ 1 := by
    have : α₀ ^ 2 ≤ 1 := by nlinarith
    have : η₀ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  set X : ℝ := 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
    (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2)
  have hnum_ge : 1 ≤ 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
      (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) := by
    calc (1 : ℝ) ≤ 32 * 3 ^ 2 * 2 ^ 2 * 1 ^ 2 * 1 := by norm_num
      _ ≤ 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
            (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) := by gcongr
  have hX_ge : 1 ≤ X := (le_div_iff₀ hden_pos).mpr (by linarith)
  have hceil_le : (Nat.ceil X : ℝ) ≤ 2 * X := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  have hexp_sq : (Real.exp 1 + 1) ^ 2 ≤ 16 := by nlinarith
  refine hceil_le.trans ?_
  rw [show 2 * X = (64 * (Real.exp 1 + 1) ^ 2) * ((C₀ : ℝ) ^ 2 *
      (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀)) / (α₀ ^ 2 * η₀ ^ 2) by
    dsimp [X]; ring]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hm := mul_le_mul_of_nonneg_right (by linarith [hexp_sq] : 64 * (Real.exp 1 + 1) ^ 2 ≤ 1024)
    (by positivity : 0 ≤ (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
      Real.log (2 * (C₀ : ℝ) / θ₀))
  linarith

/-- Per-batch sample count for marginal entropy queries in `privateChainEst` and
`privateStarEst`. -/
def treeMargBatchSamples (d c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateEntropySampleCount c α (ε / 2) (δ / (3 * (d : ℝ)))

/-- Per-batch sample count for Chow–Liu edge MI queries in `privateChainEst` and
`privateStarEst`. -/
def treeEdgeBatchSamples (d c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateMISampleCountPerBatch c α (ε / 2) (δ / (3 * (d : ℝ) ^ 2))

private lemma log_pow_div_le (A B : ℝ) {x : ℝ} (hA : 2 ≤ A) (hx : 0 < x) (hx1 : x ≤ 1)
    (k m : ℕ) (hkm : k + 1 ≤ m) (hB₀ : 0 < B) (hBm : B ≤ (2 : ℝ) ^ (m + 1)) :
    Real.log (B * A ^ k / x) ≤ m * Real.log (2 * A / x) := by
  have hm : 0 < m := by omega
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  rw [div_pow]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_of_le_one hx.le hx1 hm.ne')
  calc B * A ^ k ≤ (2 : ℝ) ^ (m + 1) * A ^ k := mul_le_mul_of_nonneg_right hBm (by positivity)
    _ = (2 : ℝ) ^ m * (2 * A ^ k) := by ring
    _ ≤ (2 : ℝ) ^ m * (A * A ^ k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ m * A ^ (k + 1) := by ring
    _ ≤ (2 : ℝ) ^ m * A ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) hkm) (by positivity)
    _ = (2 * A) ^ m := by ring

/-- Closed-form bound on `treeMargBatchSamples d c α ε δ`. -/
lemma treeMargBatchSamples_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (treeMargBatchSamples d c α ε δ : ℝ) ≤
      32768 * (c : ℝ) ^ 2 * (Real.log (2 * (c : ℝ) / ε)) ^ 2 *
        Real.log (2 * (c : ℝ) * (d : ℝ) / δ) / (α ^ 2 * ε ^ 2) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  set Lε := Real.log (2 * (c : ℝ) / ε)
  set Lδ := Real.log (2 * (c : ℝ) * (d : ℝ) / δ)
  have h1 := privateEntropySampleCount_bound_cs hc hα₀ hα₁ (by positivity : 0 < ε / 2)
    (by linarith) (div_pos hδ₀ (by positivity))
    ((div_lt_one (by positivity : 0 < 3 * (d : ℝ))).mpr (by nlinarith))
  have hle1 : Real.log (2 * (c : ℝ) / (ε / 2)) ≤ 2 * Lε := by
    rw [show 2 * (c : ℝ) / (ε / 2) = 4 * (c : ℝ) ^ 1 / ε by ring]
    exact log_pow_div_le (c : ℝ) 4 hc_ge hε₀ (by linarith)
      1 2 (by omega) (by norm_num) (by norm_num)
  have hle2 : Real.log (2 * (c : ℝ) / (δ / (3 * (d : ℝ)))) ≤ 2 * Lδ := by
    rw [show 2 * (c : ℝ) / (δ / (3 * (d : ℝ))) = 6 * ((c : ℝ) * (d : ℝ)) ^ 1 / δ by
      field_simp [hδ₀.ne']; ring]
    simpa [Lδ, mul_assoc] using log_pow_div_le ((c : ℝ) * (d : ℝ)) 6 (by nlinarith) hδ₀ hδ₁.le
      1 2 (by omega) (by norm_num) (by norm_num)
  have hden : α ^ 2 * (ε / 2) ^ 2 = α ^ 2 * ε ^ 2 / 4 := by ring
  rw [hden, div_div_eq_mul_div] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hlog1_nn : 0 ≤ Real.log (2 * (c : ℝ) / (ε / 2)) :=
    Real.log_nonneg (by rw [one_le_div (by positivity : 0 < ε / 2)]; linarith)
  have hlog2_nn : 0 ≤ Real.log (2 * (c : ℝ) / (δ / (3 * (d : ℝ)))) :=
    Real.log_nonneg (by
      rw [one_le_div (by positivity : 0 < δ / (3 * (d : ℝ))), div_le_iff₀ (by positivity)]
      nlinarith)
  calc 1024 * (c : ℝ) ^ 2 * (Real.log (2 * (c : ℝ) / (ε / 2))) ^ 2 *
        Real.log (2 * (c : ℝ) / (δ / (3 * (d : ℝ)))) * 4
      ≤ 1024 * (c : ℝ) ^ 2 * (2 * Lε) ^ 2 * (2 * Lδ) * 4 := by gcongr
    _ = 32768 * (c : ℝ) ^ 2 * Lε ^ 2 * Lδ := by ring

/-- Closed-form bound on `treeEdgeBatchSamples d c α ε δ`. -/
lemma treeEdgeBatchSamples_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (treeEdgeBatchSamples d c α ε δ : ℝ) ≤
      1327104 * (c : ℝ) ^ 4 * (Real.log (2 * (c : ℝ) / ε)) ^ 2 *
        Real.log (2 * (c : ℝ) * (d : ℝ) / δ) / (α ^ 2 * ε ^ 2) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc2 : 2 ≤ c * c := by nlinarith
  set Lε := Real.log (2 * (c : ℝ) / ε)
  set Lδ := Real.log (2 * (c : ℝ) * (d : ℝ) / δ)
  have hd2_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 2 := by positivity
  have hd2_ge : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge
  have hc2_cast : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
  have h1 : (treeEdgeBatchSamples d c α ε δ : ℝ) ≤
      1024 * ((c : ℝ) ^ 2) ^ 2 * (Real.log (2 * (c : ℝ) ^ 2 / (ε / 2 / 3))) ^ 2 *
        Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) / (α ^ 2 * (ε / 2 / 3) ^ 2) := by
    rw [← hc2_cast]
    dsimp only [treeEdgeBatchSamples]
    rw [privateMISampleCountPerBatch_def]
    exact privateEntropySampleCount_bound_cs hc2 hα₀ hα₁ (by positivity) (by linarith)
      (div_pos (div_pos hδ₀ hd2_pos) (by positivity))
      ((div_lt_one (by positivity)).mpr
        ((div_lt_one hd2_pos).mpr (by linarith) |>.trans (by norm_num)))
  have hle1 : Real.log (2 * (c : ℝ) ^ 2 / (ε / 2 / 3)) ≤ 3 * Lε := by
    rw [show 2 * (c : ℝ) ^ 2 / (ε / 2 / 3) = 12 * (c : ℝ) ^ 2 / ε by ring]
    exact log_pow_div_le (c : ℝ) 12 hc_ge hε₀ (by linarith)
      2 3 (by omega) (by norm_num) (by norm_num)
  have hle2 : Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) ≤ 4 * Lδ := by
    rw [show 2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3) = 18 * ((c : ℝ) * (d : ℝ)) ^ 2 / δ by
      field_simp [hδ₀.ne']; ring]
    simpa [Lδ, mul_assoc] using log_pow_div_le ((c : ℝ) * (d : ℝ)) 18 (by nlinarith) hδ₀ hδ₁.le
      2 4 (by omega) (by norm_num) (by norm_num)
  have hden : α ^ 2 * (ε / 2 / 3) ^ 2 = α ^ 2 * ε ^ 2 / 36 := by ring
  rw [hden, div_div_eq_mul_div] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have hc2_ge : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have hlog1_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 2 / (ε / 2 / 3)) :=
    Real.log_nonneg (by rw [one_le_div (by positivity : 0 < ε / 2 / 3)]; linarith)
  have hden2_pos : 0 < δ / (3 * (d : ℝ) ^ 2) / 3 := by positivity
  have hden2 : δ / (3 * (d : ℝ) ^ 2) / 3 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ hd2_pos]; linarith
  have hlog2_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) :=
    Real.log_nonneg (by rw [one_le_div hden2_pos]; linarith)
  calc 1024 * ((c : ℝ) ^ 2) ^ 2 * (Real.log (2 * (c : ℝ) ^ 2 / (ε / 2 / 3))) ^ 2 *
        Real.log (2 * (c : ℝ) ^ 2 / (δ / (3 * (d : ℝ) ^ 2) / 3)) * 36
      ≤ 1024 * ((c : ℝ) ^ 2) ^ 2 * (3 * Lε) ^ 2 * (4 * Lδ) * 36 := by gcongr
    _ = 1327104 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ := by ring

/-- Parametric union bound over all `d` marginal entropy blocks. -/
lemma treeMarg_union_bound_aux {d c nMarg : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p)
    (hn : privateEntropySampleCount c α (ε / 2) (δ / (3 * (d : ℝ))) ≤ nMarg) :
    1 - δ / 3 ≤ (Measure.pi fun v : Fin d ↦
      rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) nMarg).real
      {ω : Fin d → (Fin nMarg → RademacherObs c) |
        ∀ v : Fin d,
          |rademacherEntropyEst c α nMarg (ω v) -
            finiteShannonEntropy (nodeMarginal p v)| ≤ ε / 2} := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine measurePi_forall_le_cs
    (fun v : Fin d ↦ rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) nMarg)
    (fun v x ↦ |rademacherEntropyEst c α nMarg x -
      finiteShannonEntropy (nodeMarginal p v)| ≤ ε / 2)
    fun v ↦ ?_
  rw [Fintype.card_fin, div_div]
  exact privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by positivity) (by linarith)
    (div_pos hδ₀ (by positivity)) ((div_lt_one (by positivity)).mpr (by nlinarith))
    (isProbDist_nodeMarginal hp v) hn

/-- Shared union bound over all `d` marginal entropy blocks. -/
lemma treeMarg_union_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    1 - δ / 3 ≤ (Measure.pi fun v : Fin d ↦
      rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v)
        (treeMargBatchSamples d c α ε δ)).real
      {ω : Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c) |
        ∀ v : Fin d,
          |rademacherEntropyEst c α (treeMargBatchSamples d c α ε δ) (ω v) -
            finiteShannonEntropy (nodeMarginal p v)| ≤ ε / 2} :=
  treeMarg_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp le_rfl

private lemma privateEntropySampleCount_mono_card_cs {c₁ c₂ : ℕ} (hc₁ : 2 ≤ c₁)
    (hc₁₂ : c₁ ≤ c₂) {α ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    privateEntropySampleCount c₁ α ε δ ≤ privateEntropySampleCount c₂ α ε δ := by
  rw [privateEntropySampleCount_def, privateEntropySampleCount_def]
  apply Nat.ceil_mono
  have hc1R : (2 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hc12R : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₁₂
  have hlog_e_nn : 0 ≤ Real.log (2 * (c₁ : ℝ) / ε) :=
    Real.log_nonneg (by rw [one_le_div hε₀]; linarith)
  have hlog_d_nn : 0 ≤ Real.log (2 * (c₁ : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  have hlog_e_le : Real.log (2 * (c₁ : ℝ) / ε) ≤ Real.log (2 * (c₂ : ℝ) / ε) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlog_d_le : Real.log (2 * (c₁ : ℝ) / δ) ≤ Real.log (2 * (c₂ : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  gcongr

/-- Monotonicity in sample count `n` for `privateMutualInfo_guarantee`. -/
lemma privateMutualInfo_guarantee_of_le {c n : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c × Fin c → ℝ} (hp : IsProbDist p)
    (hn : privateMISampleCountPerBatch c α ε δ ≤ n) :
    1 - δ ≤ (rademacherMutualInfoMeasure c α hp n).real
      {ω | |rademacherMutualInfoEst c α n ω - finiteMutualInfo p| ≤ ε} := by
  have hc2 : 2 ≤ c * c := by nlinarith
  have hn_joint : privateEntropySampleCount (c * c) α (ε / 3) (δ / 3) ≤ n := by
    rw [← privateMISampleCountPerBatch_def]; exact hn
  have hn_c : privateEntropySampleCount c α (ε / 3) (δ / 3) ≤ n :=
    (privateEntropySampleCount_mono_card_cs hc (Nat.le_mul_self c)
      (by linarith) (by linarith) (by linarith) (by linarith)).trans hn_joint
  have hb₁ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_pairMargFst hp) hn_c
  have hb₂ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_pairMargSnd hp) hn_c
  have hb₃ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁
    (ε := ε / 3) (δ := δ / 3) (by linarith) (by linarith) (by linarith) (by linarith)
    (isProbDist_pairJointFlat hp) hn_joint
  have h23 := union_two_compl_le_cs _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet hb₂ hb₃
  have h123 := union_two_compl_le_cs _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet) hb₁ h23
  have hge : 1 - δ ≤ (rademacherMutualInfoMeasure c α hp n).real
      ({ω | |rademacherEntropyEst c α n ω - finiteShannonEntropy (pairMargFst p)| ≤ ε / 3} ×ˢ
        ({ω | |rademacherEntropyEst c α n ω - finiteShannonEntropy (pairMargSnd p)| ≤ ε / 3} ×ˢ
          {ω | |rademacherEntropyEst (c * c) α n ω -
            finiteShannonEntropy (pairJointFlat p)| ≤ ε / 3})) := by
    change 1 - δ ≤ ((rademacherSampleMeasure c α (isProbDist_pairMargFst hp) n).prod
      ((rademacherSampleMeasure c α (isProbDist_pairMargSnd hp) n).prod
        (rademacherSampleMeasure (c * c) α (isProbDist_pairJointFlat hp) n))).real _
    linarith
  refine hge.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
  rcases hω with ⟨h₁, h₂, h₃⟩
  change |(rademacherEntropyEst c α n ω.1 + rademacherEntropyEst c α n ω.2.1 -
      rademacherEntropyEst (c * c) α n ω.2.2) - finiteMutualInfo p| ≤ ε
  rw [finiteMutualInfo_def]
  have habs3 : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
      |(x₁ + x₂ - x₃) - (y₁ + y₂ - y₃)| ≤ |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃| :=
    fun x₁ x₂ x₃ y₁ y₂ y₃ ↦ by
      rw [show (x₁ + x₂ - x₃) - (y₁ + y₂ - y₃) = ((x₁ - y₁) + (x₂ - y₂)) - (x₃ - y₃) by ring]
      exact (abs_sub ((x₁ - y₁) + (x₂ - y₂)) (x₃ - y₃)).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [habs3 (rademacherEntropyEst c α n ω.1) (rademacherEntropyEst c α n ω.2.1)
    (rademacherEntropyEst (c * c) α n ω.2.2) (finiteShannonEntropy (pairMargFst p))
    (finiteShannonEntropy (pairMargSnd p)) (finiteShannonEntropy (pairJointFlat p))]

/-- Monotonicity in sample count `n` for `privateCondMutualInfo_guarantee`. -/
lemma privateCondMutualInfo_guarantee_of_le {c n : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p)
    (hn : privateCMISampleCountPerBatch c α ε δ ≤ n) :
    1 - δ ≤ (rademacherCondMutualInfoMeasure c α hp n).real
      {ω | |rademacherCondMutualInfoEst c α n ω - finiteCondMutualInfo p| ≤ ε} := by
  have hc2 : 2 ≤ c * c := by nlinarith
  have hc3 : 2 ≤ c * c * c := by nlinarith
  have hn_joint : privateEntropySampleCount (c * c * c) α (ε / 4) (δ / 4) ≤ n := by
    rw [← privateCMISampleCountPerBatch_def]; exact hn
  have hn_c : privateEntropySampleCount c α (ε / 4) (δ / 4) ≤ n :=
    (privateEntropySampleCount_mono_card_cs hc (by nlinarith)
      (by linarith) (by linarith) (by linarith) (by linarith)).trans hn_joint
  have hn_cc : privateEntropySampleCount (c * c) α (ε / 4) (δ / 4) ≤ n :=
    (privateEntropySampleCount_mono_card_cs hc2 (Nat.le_mul_of_pos_right (c * c) (by omega))
      (by linarith) (by linarith) (by linarith) (by linarith)).trans hn_joint
  have hb₁ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg13 hp) hn_cc
  have hb₂ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg23 hp) hn_cc
  have hb₃ := privateShannonEntropy_guarantee_of_le hc3 hα₀ hα₁
    (ε := ε / 4) (δ := δ / 4) (by linarith) (by linarith) (by linarith) (by linarith)
    (isProbDist_tripleJointFlat hp) hn_joint
  have hb₄ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg3 hp) hn_c
  have h34 := union_two_compl_le_cs _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet hb₃ hb₄
  have h234 := union_two_compl_le_cs _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet) hb₂ h34
  have h1234 := union_two_compl_le_cs _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod
      ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet)) hb₁ h234
  have hge : 1 - δ ≤ (rademacherCondMutualInfoMeasure c α hp n).real
      ({ω | |rademacherEntropyEst (c * c) α n ω -
          finiteShannonEntropy (tripleMarg13 p)| ≤ ε / 4} ×ˢ
        ({ω | |rademacherEntropyEst (c * c) α n ω -
            finiteShannonEntropy (tripleMarg23 p)| ≤ ε / 4} ×ˢ
          ({ω | |rademacherEntropyEst (c * c * c) α n ω -
              finiteShannonEntropy (tripleJointFlat p)| ≤ ε / 4} ×ˢ
            {ω | |rademacherEntropyEst c α n ω -
              finiteShannonEntropy (tripleMarg3 p)| ≤ ε / 4}))) := by
    change 1 - δ ≤ ((rademacherSampleMeasure (c * c) α (isProbDist_tripleMarg13 hp) n).prod
      ((rademacherSampleMeasure (c * c) α (isProbDist_tripleMarg23 hp) n).prod
        ((rademacherSampleMeasure (c * c * c) α (isProbDist_tripleJointFlat hp) n).prod
          (rademacherSampleMeasure c α (isProbDist_tripleMarg3 hp) n)))).real _
    linarith
  refine hge.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
  rcases hω with ⟨h₁, h₂, h₃, h₄⟩
  change |(rademacherEntropyEst (c * c) α n ω.1 + rademacherEntropyEst (c * c) α n ω.2.1 -
      rademacherEntropyEst (c * c * c) α n ω.2.2.1 -
      rademacherEntropyEst c α n ω.2.2.2) - finiteCondMutualInfo p| ≤ ε
  rw [finiteCondMutualInfo_def]
  have habs4 : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ,
      |(x₁ + x₂ - x₃ - x₄) - (y₁ + y₂ - y₃ - y₄)| ≤
        |x₁ - y₁| + |x₂ - y₂| + |x₃ - y₃| + |x₄ - y₄| :=
    fun x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ ↦ by
      rw [show (x₁ + x₂ - x₃ - x₄) - (y₁ + y₂ - y₃ - y₄) =
        ((x₁ - y₁) + (x₂ - y₂)) - ((x₃ - y₃) + (x₄ - y₄)) by ring]
      have h := (abs_sub ((x₁ - y₁) + (x₂ - y₂)) ((x₃ - y₃) + (x₄ - y₄))).trans
        (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      linarith
  linarith [habs4 (rademacherEntropyEst (c * c) α n ω.1)
    (rademacherEntropyEst (c * c) α n ω.2.1) (rademacherEntropyEst (c * c * c) α n ω.2.2.1)
    (rademacherEntropyEst c α n ω.2.2.2) (finiteShannonEntropy (tripleMarg13 p))
    (finiteShannonEntropy (tripleMarg23 p)) (finiteShannonEntropy (tripleJointFlat p))
    (finiteShannonEntropy (tripleMarg3 p))]

/-- Parametric union bound over all `d * d` ordered pair MI blocks. -/
lemma treeEdge_union_bound_aux {d c nEdge : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p)
    (hn : privateMISampleCountPerBatch c α (ε / 2) (δ / (3 * (d : ℝ) ^ 2)) ≤ nEdge) :
    1 - δ / 3 ≤ (Measure.pi fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nEdge).real
      {ω | ∀ uv : Fin d × Fin d,
        |rademacherMutualInfoEst c α nEdge (ω uv) -
          (mutualInfoRV (fun x : Fin d → Fin c ↦ x uv.1)
            (fun x : Fin d → Fin c ↦ x uv.2) hp.toPMF.toMeasure).toReal| ≤ ε / 2} := by
  let _ : Nonempty (Fin d × Fin d) := ⟨(⟨0, hd⟩, ⟨0, hd⟩)⟩
  have hd2_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 2 := by positivity
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine measurePi_forall_le_cs
    (fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nEdge)
    (fun uv x ↦ |rademacherMutualInfoEst c α nEdge x -
      (mutualInfoRV (fun y : Fin d → Fin c ↦ y uv.1)
        (fun y : Fin d → Fin c ↦ y uv.2) hp.toPMF.toMeasure).toReal| ≤ ε / 2)
    fun uv ↦ ?_
  have hcard : (Fintype.card (Fin d × Fin d) : ℝ) = (d : ℝ) ^ 2 := by
    simp [Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard, div_div, ← finiteMutualInfo_csPairMarginalFin hp uv.1 uv.2]
  exact privateMutualInfo_guarantee_of_le hc hα₀ hα₁ (by positivity) (by linarith)
    (div_pos hδ₀ hd2_pos) ((div_lt_one hd2_pos).mpr (by nlinarith))
    (isProbDist_csPairMarginalFin hp uv.1 uv.2) hn

/-- Shared union bound over all `d * d` ordered pair MI blocks. -/
lemma treeEdge_union_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    1 - δ / 3 ≤ (Measure.pi fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2)
        (treeEdgeBatchSamples d c α ε δ)).real
      {ω | ∀ uv : Fin d × Fin d,
        |rademacherMutualInfoEst c α (treeEdgeBatchSamples d c α ε δ) (ω uv) -
          (mutualInfoRV (fun x : Fin d → Fin c ↦ x uv.1)
            (fun x : Fin d → Fin c ↦ x uv.2) hp.toPMF.toMeasure).toReal| ≤ ε / 2} :=
  treeEdge_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp le_rfl

/-- Per-batch sample count for triple CMI queries in `privateChainEst`. -/
def chainCMIBatchSamples (d c : ℕ) (α γ δ : ℝ) : ℕ :=
  privateCMISampleCountPerBatch c α (γ / 3) (δ / (3 * (d : ℝ) ^ 3))

/-- Transcript type for a 4-batch 1-bit $\alpha$-LDP CMI query. -/
abbrev CMITranscript (c n : ℕ) : Type :=
  (Fin n → RademacherObs (c * c)) × (Fin n → RademacherObs (c * c)) ×
    (Fin n → RademacherObs (c * c * c)) × (Fin n → RademacherObs c)

/-- Transcript type for a 3-batch 1-bit $\alpha$-LDP mutual information query. -/
abbrev MITranscript (c n : ℕ) : Type :=
  (Fin n → RademacherObs c) × (Fin n → RademacherObs c) ×
    (Fin n → RademacherObs (c * c))

/-- Parametric union bound over all `d * d * d` triple CMI blocks. -/
lemma chainCMI_union_bound_aux {d c nCMI : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p)
    (hn : privateCMISampleCountPerBatch c α (γ / 3) (δ / (3 * (d : ℝ) ^ 3)) ≤ nCMI) :
    1 - δ / 3 ≤ (Measure.pi fun t : Fin d × Fin d × Fin d ↦
      rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2)
        nCMI).real
      {ω : Fin d × Fin d × Fin d → CMITranscript c nCMI |
        ∀ t : Fin d × Fin d × Fin d,
          |rademacherCondMutualInfoEst c α nCMI (ω t) -
            condMutualInfoRVReal (fun x : Fin d → Fin c ↦ x t.1)
              (fun x : Fin d → Fin c ↦ x t.2.1)
              (fun x : Fin d → Fin c ↦ x t.2.2) hp.toPMF.toMeasure| ≤ γ / 3} := by
  let _ : Nonempty (Fin d × Fin d × Fin d) := ⟨(⟨0, hd⟩, ⟨0, hd⟩, ⟨0, hd⟩)⟩
  have hd3_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 3 := by positivity
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd3_ge : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1_ge
  refine measurePi_forall_le_cs
    (fun t : Fin d × Fin d × Fin d ↦
      rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2) nCMI)
    (fun t x ↦ |rademacherCondMutualInfoEst c α nCMI x -
      condMutualInfoRVReal (fun y : Fin d → Fin c ↦ y t.1)
        (fun y : Fin d → Fin c ↦ y t.2.1)
        (fun y : Fin d → Fin c ↦ y t.2.2) hp.toPMF.toMeasure| ≤ γ / 3)
    fun t ↦ ?_
  have hcard : (Fintype.card (Fin d × Fin d × Fin d) : ℝ) = (d : ℝ) ^ 3 := by
    simp [Fintype.card_prod, Fintype.card_fin]; ring
  rw [hcard, div_div, ← finiteCondMutualInfo_tripleMarginalFin hp t.1 t.2.1 t.2.2]
  exact privateCondMutualInfo_guarantee_of_le hc hα₀ hα₁ (by positivity) (by linarith)
    (div_pos hδ₀ hd3_pos) ((div_lt_one hd3_pos).mpr (by linarith))
    (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2) hn

/-- Shared union bound over all `d * d * d` triple CMI blocks. -/
lemma chainCMI_union_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    1 - δ / 3 ≤ (Measure.pi fun t : Fin d × Fin d × Fin d ↦
      rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2)
        (chainCMIBatchSamples d c α γ δ)).real
      {ω : Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α γ δ) |
        ∀ t : Fin d × Fin d × Fin d,
          |rademacherCondMutualInfoEst c α (chainCMIBatchSamples d c α γ δ) (ω t) -
            condMutualInfoRVReal (fun x : Fin d → Fin c ↦ x t.1)
              (fun x : Fin d → Fin c ↦ x t.2.1)
              (fun x : Fin d → Fin c ↦ x t.2.2) hp.toPMF.toMeasure| ≤ γ / 3} :=
  chainCMI_union_bound_aux hd hc hα₀ hα₁ hγ₀ hγ₁ hδ₀ hδ₁ hp le_rfl

end SharedEstimationHelpers

/-! ### 3. Private Chain Entropy Estimator (`alg:markov_chain`, `thm:markov_chain`) -/

section PrivateChainEstimation

/-- **Private chain entropy estimator** (repaired Algorithm `\ref{alg:markov_chain}`): reconstructs
the chain vertex ordering via `repairedChainOrder d cmiEst γ` and evaluates the Chow–Liu formula
from private marginal and chain-edge mutual information estimates. -/
def privateChainEst (d c : ℕ) (α γ ε δ : ℝ)
    (z : ((Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α γ δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) : ℝ :=
  let nCMI := chainCMIBatchSamples d c α γ δ
  let nMarg := treeMargBatchSamples d c α ε δ
  let nEdge := treeEdgeBatchSamples d c α ε δ
  let cmiEst : Fin d → Fin d → Fin d → ℝ :=
    fun a b c₀ ↦ rademacherCondMutualInfoEst c α nCMI (z.1.1 (a, b, c₀))
  let xs := repairedChainOrder d cmiEst γ
  let sHat := ∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)
  let wHat := ∑ i : Fin (d - 1),
    rademacherMutualInfoEst c α nEdge
      (z.2 (xs.getD i.1 ⟨0, by have := i.2; omega⟩,
            xs.getD (i.1 + 1) ⟨0, by have := i.2; omega⟩))
  sHat - wHat

/-- Joint probability measure over all private 1-bit $\alpha$-LDP transcript batches of
`privateChainEst`. -/
def privateChainMeasure {d c : ℕ} (α γ ε δ : ℝ) {p : (Fin d → Fin c) → ℝ}
    (hp : IsProbDist p) :=
  ((Measure.pi fun t : Fin d × Fin d × Fin d ↦
      rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2)
        (chainCMIBatchSamples d c α γ δ)).prod
    (Measure.pi fun v : Fin d ↦
      rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v)
        (treeMargBatchSamples d c α ε δ))).prod
    (Measure.pi fun uv : Fin d × Fin d ↦
      rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2)
        (treeEdgeBatchSamples d c α ε δ))

instance privateChainMeasure_isProbabilityMeasure {d c : ℕ} (α γ ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    IsProbabilityMeasure (privateChainMeasure α γ ε δ hp) := by
  dsimp only [privateChainMeasure]; infer_instance

/-- Full user-level transcript channel of `privateChainEst` across all CMI, marginal, and edge
batches, where every user transmits a single bit (`HasCommBits (Y := Bool) 1`). -/
def privateChainTranscriptChannel (d c : ℕ) (α γ ε δ : ℝ)
    (S : ((Fin d × Fin d × Fin d →
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin c)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → Fin c))) ×
      (Fin d × Fin d →
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin (c * c))))
    (T : ((Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α γ δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) : ℝ :=
  ((∏ t : Fin d × Fin d × Fin d,
      rademacherMultiBatchChannel 4 ![c * c, c * c, c * c * c, c] α
        (chainCMIBatchSamples d c α γ δ)
        (vec4 (S.1.1 t).1 (S.1.1 t).2.1 (S.1.1 t).2.2.1 (S.1.1 t).2.2.2)
        (vec4 (T.1.1 t).1 (T.1.1 t).2.1 (T.1.1 t).2.2.1 (T.1.1 t).2.2.2)) *
    (∏ v : Fin d,
      rademacherProdChannel c α (treeMargBatchSamples d c α ε δ) (S.1.2 v) (T.1.2 v))) *
    (∏ uv : Fin d × Fin d,
      rademacherMultiBatchChannel 3 ![c, c, c * c] α
        (treeEdgeBatchSamples d c α ε δ)
        (vec3 (S.2 uv).1 (S.2 uv).2.1 (S.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2))

/-- Single-user replacement adjacency across all user batches of `privateChainTranscriptChannel`. -/
def PrivateChainUserAdj (d c : ℕ) (α γ ε δ : ℝ)
    (S S' : ((Fin d × Fin d × Fin d →
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin (c * c * c)) ×
        (Fin (chainCMIBatchSamples d c α γ δ) → Fin c)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → Fin c))) ×
      (Fin d × Fin d →
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin c) ×
        (Fin (treeEdgeBatchSamples d c α ε δ) → Fin (c * c)))) : Prop :=
  (S.1.2 = S'.1.2 ∧ S.2 = S'.2 ∧ ∃ t₀ : Fin d × Fin d × Fin d,
    (∀ t, t ≠ t₀ → S.1.1 t = S'.1.1 t) ∧
      MultiBatchAdjacent ![c * c, c * c, c * c * c, c] (chainCMIBatchSamples d c α γ δ)
        (vec4 (S.1.1 t₀).1 (S.1.1 t₀).2.1 (S.1.1 t₀).2.2.1 (S.1.1 t₀).2.2.2)
        (vec4 (S'.1.1 t₀).1 (S'.1.1 t₀).2.1 (S'.1.1 t₀).2.2.1 (S'.1.1 t₀).2.2.2)) ∨
  (S.1.1 = S'.1.1 ∧ S.2 = S'.2 ∧ ∃ v₀ : Fin d,
    (∀ v, v ≠ v₀ → S.1.2 v = S'.1.2 v) ∧ AdjacentDatasets (S.1.2 v₀) (S'.1.2 v₀)) ∨
  (S.1 = S'.1 ∧ ∃ uv₀ : Fin d × Fin d,
    (∀ uv, uv ≠ uv₀ → S.2 uv = S'.2 uv) ∧
      MultiBatchAdjacent ![c, c, c * c] (treeEdgeBatchSamples d c α ε δ)
        (vec3 (S.2 uv₀).1 (S.2 uv₀).2.1 (S.2 uv₀).2.2)
        (vec3 (S'.2 uv₀).1 (S'.2 uv₀).2.1 (S'.2 uv₀).2.2))

private lemma prod_single_dp_le {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (i₀ : ι) (α : ℝ) (hi₀ : f i₀ ≤ Real.exp α * g i₀)
    (hrest : ∀ i, i ≠ i₀ → f i = g i) (hnn : ∀ i, 0 ≤ g i) :
    (∏ i : ι, f i) ≤ Real.exp α * ∏ i : ι, g i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₀),
    Finset.prod_congr rfl fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi)]
  have hr_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, g i := Finset.prod_nonneg fun i _ ↦ hnn i
  calc f i₀ * ∏ i ∈ Finset.univ.erase i₀, g i
      ≤ (Real.exp α * g i₀) * ∏ i ∈ Finset.univ.erase i₀, g i :=
        mul_le_mul_of_nonneg_right hi₀ hr_nn
    _ = Real.exp α * (g i₀ * ∏ i ∈ Finset.univ.erase i₀, g i) := by ring

/-- **Pure $\alpha$-local differential privacy of `privateChainEst`**: uses $1$-bit communication
per user (`HasCommBits (Y := Bool) 1`) and satisfies pure $\alpha$-DP under single-user
replacement. -/
theorem privateChain_isPureDP (d c : ℕ) {α : ℝ} (hα : 0 ≤ α) (γ ε δ : ℝ) :
    HasCommBits (Y := Bool) 1 ∧
    IsPureDP (PrivateChainUserAdj d c α γ ε δ) (privateChainTranscriptChannel d c α γ ε δ) α := by
  let nC := chainCMIBatchSamples d c α γ δ
  let nM := treeMargBatchSamples d c α ε δ
  let nE := treeEdgeBatchSamples d c α ε δ
  have hKC :=
    rademacherMultiBatchChannel_isDiscreteMarkovKernel 4 ![c * c, c * c, c * c * c, c] α nC
  have hKM := rademacherProdChannel_isDiscreteMarkovKernel c α nM
  have hKE := rademacherMultiBatchChannel_isDiscreteMarkovKernel 3 ![c, c, c * c] α nE
  have hDPC := rademacherMultiBatchChannel_isPureDP 4 ![c * c, c * c, c * c * c, c] hα nC
  have hDPM := rademacherProdChannel_isPureDP c hα nM
  have hDPE := rademacherMultiBatchChannel_isPureDP 3 ![c, c, c * c] hα nE
  refine ⟨hasCommBits_bool, ?_⟩
  rw [isPureDP_iff_pointwise]
  rintro S S' (⟨h12, h2, t₀, hrest, hadj⟩ | ⟨h11, h2, v₀, hrest, hadj⟩ | ⟨h1, uv₀, hrest, hadj⟩) T
  · simp_rw [privateChainTranscriptChannel, h12, h2]
    have hM_nn : 0 ≤ ∏ v : Fin d, rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v) :=
      Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _
    have hE_nn : 0 ≤ ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) :=
      Finset.prod_nonneg fun uv _ ↦ hKE.nonneg _ _
    have hC_le := prod_single_dp_le
      (fun t ↦ rademacherMultiBatchChannel 4 ![c * c, c * c, c * c * c, c] α nC
        (vec4 (S.1.1 t).1 (S.1.1 t).2.1 (S.1.1 t).2.2.1 (S.1.1 t).2.2.2)
        (vec4 (T.1.1 t).1 (T.1.1 t).2.1 (T.1.1 t).2.2.1 (T.1.1 t).2.2.2))
      (fun t ↦ rademacherMultiBatchChannel 4 ![c * c, c * c, c * c * c, c] α nC
        (vec4 (S'.1.1 t).1 (S'.1.1 t).2.1 (S'.1.1 t).2.2.1 (S'.1.1 t).2.2.2)
        (vec4 (T.1.1 t).1 (T.1.1 t).2.1 (T.1.1 t).2.2.1 (T.1.1 t).2.2.2))
      t₀ α (hDPC.pointwise hadj _) (fun t ht ↦ by rw [hrest t ht]) (fun t ↦ hKC.nonneg _ _)
    calc _ ≤ ((Real.exp α * _) * _) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hM_nn) hE_nn
      _ = _ := by ring
  · simp_rw [privateChainTranscriptChannel, h11, h2]
    have hC_nn : 0 ≤ ∏ t : Fin d × Fin d × Fin d,
        rademacherMultiBatchChannel 4 ![c * c, c * c, c * c * c, c] α nC
          (vec4 (S'.1.1 t).1 (S'.1.1 t).2.1 (S'.1.1 t).2.2.1 (S'.1.1 t).2.2.2)
          (vec4 (T.1.1 t).1 (T.1.1 t).2.1 (T.1.1 t).2.2.1 (T.1.1 t).2.2.2) :=
      Finset.prod_nonneg fun t _ ↦ hKC.nonneg _ _
    have hE_nn : 0 ≤ ∏ uv : Fin d × Fin d, rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2) :=
      Finset.prod_nonneg fun uv _ ↦ hKE.nonneg _ _
    have hM_le := prod_single_dp_le
      (fun v ↦ rademacherProdChannel c α nM (S.1.2 v) (T.1.2 v))
      (fun v ↦ rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v))
      v₀ α (hDPM.pointwise hadj _) (fun v hv ↦ by rw [hrest v hv]) (fun v ↦ hKM.nonneg _ _)
    calc _ ≤ (_ * (Real.exp α * _)) * _ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hC_nn) hE_nn
      _ = _ := by ring
  · simp_rw [privateChainTranscriptChannel, h1]
    have hCM_nn : 0 ≤ (∏ t : Fin d × Fin d × Fin d,
          rademacherMultiBatchChannel 4 ![c * c, c * c, c * c * c, c] α nC
            (vec4 (S'.1.1 t).1 (S'.1.1 t).2.1 (S'.1.1 t).2.2.1 (S'.1.1 t).2.2.2)
            (vec4 (T.1.1 t).1 (T.1.1 t).2.1 (T.1.1 t).2.2.1 (T.1.1 t).2.2.2)) *
        (∏ v : Fin d, rademacherProdChannel c α nM (S'.1.2 v) (T.1.2 v)) :=
      mul_nonneg (Finset.prod_nonneg fun t _ ↦ hKC.nonneg _ _)
        (Finset.prod_nonneg fun v _ ↦ hKM.nonneg _ _)
    have hE_le := prod_single_dp_le
      (fun uv ↦ rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S.2 uv).1 (S.2 uv).2.1 (S.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2))
      (fun uv ↦ rademacherMultiBatchChannel 3 ![c, c, c * c] α nE
        (vec3 (S'.2 uv).1 (S'.2 uv).2.1 (S'.2 uv).2.2)
        (vec3 (T.2 uv).1 (T.2 uv).2.1 (T.2 uv).2.2))
      uv₀ α (hDPE.pointwise hadj _) (fun uv huv ↦ by rw [hrest uv huv]) (fun uv ↦ hKE.nonneg _ _)
    calc _ ≤ _ * (Real.exp α * _) := mul_le_mul_of_nonneg_left hE_le hCM_nn
      _ = _ := by ring

private lemma chain_edge_sum_eq {d : ℕ} {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : (Fin d → α) → ℝ} (hp : IsProbDist p)
    {T : SimpleGraph (Fin d)} (hT : T.IsTree) (root : Fin d) {xs : List (Fin d)}
    (hlen : xs.length = d) (hnodup : xs.Nodup) (hgraph : chainGraphOfOrder xs = T) :
    (∑ i : Fin (d - 1),
        (mutualInfoRV (fun x : Fin d → α ↦ x (xs[i.1]'(by omega)))
          (fun x : Fin d → α ↦ x (xs[i.1 + 1]'(by omega))) hp.toPMF.toMeasure).toReal) =
      ∑ v ∈ Finset.univ.erase root,
        (mutualInfoRV (fun x : Fin d → α ↦ x v)
          (fun x : Fin d → α ↦ x (hT.treeParent root v)) hp.toPMF.toMeasure).toReal := by
  classical
  let P := hp.toPMF.toMeasure
  let mi : Sym2 (Fin d) → ℝ := Sym2.lift
    ⟨fun u v ↦ (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v) P).toReal,
     fun u v ↦ congrArg ENNReal.toReal
       (mutualInfoRV_comm Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable)⟩
  have hmi_mk : ∀ u v : Fin d, mi s(u, v) =
      (mutualInfoRV (fun x : Fin d → α ↦ x u) (fun x : Fin d → α ↦ x v) P).toReal := fun _ _ ↦ rfl
  have h1 : (∑ i : Fin (d - 1),
      (mutualInfoRV (fun x : Fin d → α ↦ x (xs[i.1]'(by omega)))
        (fun x : Fin d → α ↦ x (xs[i.1 + 1]'(by omega))) P).toReal) =
      ∑ e ∈ T.edgeFinset, mi e := by
    let f : Fin (d - 1) → Sym2 (Fin d) :=
      fun i ↦ s(xs[i.1]'(by omega), xs[i.1 + 1]'(by omega))
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))), f i ∈ T.edgeFinset := fun i _ ↦ by
      rw [← hgraph, mem_edgeFinset, SimpleGraph.mem_edgeSet, chainGraphOfOrder_adj,
        mem_chainEdgeList_iff]
      refine ⟨⟨i.1, by omega, by omega, rfl⟩, fun heq ↦ ?_⟩
      exact absurd (Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ heq)) (by omega)
    have hf_inj : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (d - 1))), f i = f j → i = j := fun i _ j _ hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨hA, _⟩ | ⟨hA, hB⟩
      · exact Fin.ext (Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hA))
      · have h1 := Fin.mk.inj (@hinj ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩ hA)
        have h2 := Fin.mk.inj (@hinj ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ hB)
        omega
    have hf_surj : ∀ e ∈ T.edgeFinset, ∃ i, ∃ (_ : i ∈ (Finset.univ : Finset (Fin (d - 1)))),
        f i = e := fun e he ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        rw [← hgraph, mem_edgeFinset, SimpleGraph.mem_edgeSet, chainGraphOfOrder_adj,
          mem_chainEdgeList_iff] at he
        obtain ⟨⟨i, hi1, hi2, hsym⟩, _⟩ := he
        exact ⟨⟨i, by omega⟩, Finset.mem_univ _, hsym.symm⟩
    exact Finset.sum_bij (fun i _ ↦ f i) hf_mem hf_inj hf_surj
      fun i _ ↦ (hmi_mk (xs[i.1]'(by omega)) (xs[i.1 + 1]'(by omega))).symm
  have h2 : (∑ v ∈ Finset.univ.erase root,
      (mutualInfoRV (fun x : Fin d → α ↦ x v)
        (fun x : Fin d → α ↦ x (hT.treeParent root v)) P).toReal) =
      ∑ e ∈ T.edgeFinset, mi e := by
    let g : Fin d → Sym2 (Fin d) := fun v ↦ s(v, hT.treeParent root v)
    have hg_mem : ∀ v ∈ Finset.univ.erase root, g v ∈ T.edgeFinset := fun v hv ↦ by
      rw [mem_edgeFinset]
      exact (hT.isChild_treeParent (Finset.mem_erase.mp hv).1).adj.symm
    have hg_inj : ∀ u ∈ Finset.univ.erase root, ∀ v ∈ Finset.univ.erase root,
        g u = g v → u = v := fun u hu v hv huv ↦ by
      have hur := (Finset.mem_erase.mp hu).1
      have hvr := (Finset.mem_erase.mp hv).1
      rcases Sym2.eq_iff.mp huv with ⟨rfl, _⟩ | ⟨huv1, huv2⟩
      · rfl
      · have hlu := hT.vertexLength_treeParent_add_one hur
        have hlv := hT.vertexLength_treeParent_add_one hvr
        rw [← huv1, ← huv2] at hlv
        omega
    have hg_surj : ∀ e ∈ T.edgeFinset, ∃ v, ∃ (_ : v ∈ Finset.univ.erase root), g v = e :=
      fun e he ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          rcases (hT.adj_iff_isChild_or_isChild (o := root)).mp (T.mem_edgeFinset.mp he) with
            hab | hba
          · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne_root, Finset.mem_univ _⟩,
              by dsimp [g]; rw [hT.isAncestor_treeParent_of_isChild hab]; exact Sym2.eq_swap⟩
          · exact ⟨a, Finset.mem_erase.mpr ⟨hba.ne_root, Finset.mem_univ _⟩,
              by dsimp [g]; rw [hT.isAncestor_treeParent_of_isChild hba]⟩
    exact Finset.sum_bij (fun v _ ↦ g v) hg_mem hg_inj hg_surj
      fun v _ ↦ (hmi_mk v (hT.treeParent root v)).symm
  exact h1.trans h2.symm

private lemma privateChain_guarantee_of_margin_aux {d c nCMI nMarg nEdge : ℕ}
    (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {p : (Fin d → Fin c) → ℝ} {T : SimpleGraph (Fin d)} (hChain : IsChainGraph T)
    {root : Fin d} (hTS : IsTreeStructured p T hChain.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ γ)
    (hnC : privateCMISampleCountPerBatch c α (γ / 3) (δ / (3 * (d : ℝ) ^ 3)) ≤ nCMI)
    (hnM : privateEntropySampleCount c α (ε / 2) (δ / (3 * (d : ℝ))) ≤ nMarg)
    (hnE : privateMISampleCountPerBatch c α (ε / 2) (δ / (3 * (d : ℝ) ^ 2)) ≤ nEdge) :
    1 - δ ≤ (((Measure.pi fun t : Fin d × Fin d × Fin d ↦
        rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hTS.1 t.1 t.2.1 t.2.2)
          nCMI).prod
      (Measure.pi fun v : Fin d ↦
        rademacherSampleMeasure c α (isProbDist_nodeMarginal hTS.1 v) nMarg)).prod
      (Measure.pi fun uv : Fin d × Fin d ↦
        rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hTS.1 uv.1 uv.2)
          nEdge)).real
      {z | |(∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
        (∑ i : Fin (d - 1), rademacherMutualInfoEst c α nEdge
          (z.2 ((repairedChainOrder d (fun a b c₀ ↦
              rademacherCondMutualInfoEst c α nCMI (z.1.1 (a, b, c₀))) γ).getD i.1
                ⟨0, by have := i.2; omega⟩,
            (repairedChainOrder d (fun a b c₀ ↦
              rademacherCondMutualInfoEst c α nCMI (z.1.1 (a, b, c₀))) γ).getD (i.1 + 1)
                ⟨0, by have := i.2; omega⟩))) -
        finiteShannonEntropy p| ≤ ε * (d : ℝ)} := by
  classical
  have hp : IsProbDist p := hTS.1
  let μCMI := Measure.pi fun t : Fin d × Fin d × Fin d ↦
    rademacherCondMutualInfoMeasure c α (isProbDist_tripleMarginalFin hp t.1 t.2.1 t.2.2) nCMI
  let μMarg := Measure.pi fun v : Fin d ↦
    rademacherSampleMeasure c α (isProbDist_nodeMarginal hp v) nMarg
  let μEdge := Measure.pi fun uv : Fin d × Fin d ↦
    rademacherMutualInfoMeasure c α (isProbDist_csPairMarginalFin hp uv.1 uv.2) nEdge
  let GoodCMI : Set (Fin d × Fin d × Fin d → CMITranscript c nCMI) :=
    {ω | ∀ t : Fin d × Fin d × Fin d,
      |rademacherCondMutualInfoEst c α nCMI (ω t) -
        condMutualInfoRVReal (fun x : Fin d → Fin c ↦ x t.1) (fun x : Fin d → Fin c ↦ x t.2.1)
          (fun x : Fin d → Fin c ↦ x t.2.2) hp.toPMF.toMeasure| ≤ γ / 3}
  let GoodMarg : Set (Fin d → (Fin nMarg → RademacherObs c)) :=
    {ω | ∀ v : Fin d, |rademacherEntropyEst c α nMarg (ω v) -
      finiteShannonEntropy (nodeMarginal p v)| ≤ ε / 2}
  let GoodEdge : Set (Fin d × Fin d → MITranscript c nEdge) :=
    {ω | ∀ uv : Fin d × Fin d,
      |rademacherMutualInfoEst c α nEdge (ω uv) -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x uv.1)
          (fun x : Fin d → Fin c ↦ x uv.2) hp.toPMF.toMeasure).toReal| ≤ ε / 2}
  have hGoodCMI := chainCMI_union_bound_aux hd hc hα₀ hα₁ hγ₀ hγ₁ hδ₀ hδ₁ hp hnC
  have hGoodMarg := treeMarg_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp hnM
  have hGoodEdge := treeEdge_union_bound_aux hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp hnE
  have h12 := union_two_compl_le_cs μCMI μMarg (measurableSet_of_countable_cs GoodCMI)
    (measurableSet_of_countable_cs GoodMarg) hGoodCMI hGoodMarg
  have h123 := union_two_compl_le_cs (μCMI.prod μMarg) μEdge
    ((measurableSet_of_countable_cs GoodCMI).prod (measurableSet_of_countable_cs GoodMarg))
    (measurableSet_of_countable_cs GoodEdge) h12 hGoodEdge
  have hprob : 1 - δ ≤ ((μCMI.prod μMarg).prod μEdge).real
      ((GoodCMI ×ˢ GoodMarg) ×ˢ GoodEdge) := by linarith
  refine hprob.trans (measureReal_mono fun z hz ↦ ?_)
  rcases hz with ⟨⟨hC, hM⟩, hE⟩
  simp only [Set.mem_ofPred_eq] at hC hM hE ⊢
  let cmiEst : Fin d → Fin d → Fin d → ℝ := fun a b c₀ ↦
    rademacherCondMutualInfoEst c α nCMI (z.1.1 (a, b, c₀))
  have hcmi_lt : ∀ a b c₀ : Fin d, a ≠ b → b ≠ c₀ → a ≠ c₀ →
      |cmiEst a b c₀ - condMutualInfoRVReal (fun x : Fin d → Fin c ↦ x a)
        (fun x : Fin d → Fin c ↦ x b) (fun x : Fin d → Fin c ↦ x c₀)
        hp.toPMF.toMeasure| < γ / 2 :=
    fun a b c₀ _ _ _ ↦ (hC (a, b, c₀)).trans_lt (by linarith)
  obtain ⟨hlen, hnodup, hgraph⟩ :=
    repairedChainOrder_correct hChain hTS hγ₀ hMargin cmiEst hcmi_lt
  set xs := repairedChainOrder d cmiEst γ
  have hcl := hTS.shannonEntropy_eq_sum_sub_sum_mutualInfo
  have hedge_sum := chain_edge_sum_eq hp hChain.isTree root hlen hnodup hgraph
  have hs_err : |(∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
      ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)| ≤ (d : ℝ) * (ε / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v : Fin d,
          |rademacherEntropyEst c α nMarg (z.1.2 v) - finiteShannonEntropy (nodeMarginal p v)|
        ≤ ∑ _ : Fin d, (ε / 2) := Finset.sum_le_sum fun v _ ↦ hM v
      _ = (d : ℝ) * (ε / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hw_err : |(∑ i : Fin (d - 1),
        rademacherMutualInfoEst c α nEdge
          (z.2 (xs.getD i.1 ⟨0, by omega⟩, xs.getD (i.1 + 1) ⟨0, by omega⟩))) -
      ∑ i : Fin (d - 1),
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x (xs[i.1]'(by omega)))
          (fun x : Fin d → Fin c ↦ x (xs[i.1 + 1]'(by omega)))
          hp.toPMF.toMeasure).toReal| ≤ ((d - 1 : ℕ) : ℝ) * (ε / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin (d - 1),
          |rademacherMutualInfoEst c α nEdge
              (z.2 (xs.getD i.1 ⟨0, by omega⟩, xs.getD (i.1 + 1) ⟨0, by omega⟩)) -
            (mutualInfoRV (fun x : Fin d → Fin c ↦ x (xs[i.1]'(by omega)))
              (fun x : Fin d → Fin c ↦ x (xs[i.1 + 1]'(by omega)))
              hp.toPMF.toMeasure).toReal|
        ≤ ∑ _ : Fin (d - 1), (ε / 2) := Finset.sum_le_sum fun i _ ↦ by
            have hget1 : xs.getD i.1 ⟨0, by omega⟩ = xs[i.1]'(by omega) :=
              List.getD_eq_getElem _ _ (by omega)
            have hget2 : xs.getD (i.1 + 1) ⟨0, by omega⟩ = xs[i.1 + 1]'(by omega) :=
              List.getD_eq_getElem _ _ (by omega)
            rw [hget1, hget2]
            exact hE (xs[i.1]'(by omega), xs[i.1 + 1]'(by omega))
      _ = ((d - 1 : ℕ) : ℝ) * (ε / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  have htot : (d : ℝ) * (ε / 2) + ((d - 1 : ℕ) : ℝ) * (ε / 2) ≤ ε * (d : ℝ) := by
    nlinarith
  have hid : (∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
      (∑ i : Fin (d - 1), rademacherMutualInfoEst c α nEdge
        (z.2 (xs.getD i.1 ⟨0, by omega⟩, xs.getD (i.1 + 1) ⟨0, by omega⟩))) -
      finiteShannonEntropy p =
      ((∑ v : Fin d, rademacherEntropyEst c α nMarg (z.1.2 v)) -
        ∑ v : Fin d, finiteShannonEntropy (nodeMarginal p v)) -
      ((∑ i : Fin (d - 1),
          rademacherMutualInfoEst c α nEdge
            (z.2 (xs.getD i.1 ⟨0, by omega⟩, xs.getD (i.1 + 1) ⟨0, by omega⟩))) -
        ∑ i : Fin (d - 1),
          (mutualInfoRV (fun x : Fin d → Fin c ↦ x (xs[i.1]'(by omega)))
            (fun x : Fin d → Fin c ↦ x (xs[i.1 + 1]'(by omega)))
            hp.toPMF.toMeasure).toReal) := by
    rw [hcl, hedge_sum]
    ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

/-- **Accuracy guarantee for `privateChainEst` (repaired Theorem `\ref{thm:markov_chain}`,
general margin `γ`)**: for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$, $\gamma \in (0, 3/2]$,
$\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$, and any chain-structured distribution `p` with
MI-difference margin $\ge \gamma$,
$\Pr[|\mathrm{privateChainEst} - H(p)| \le \varepsilon d] \ge 1 - \delta$. -/
theorem privateChain_guarantee_of_margin {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α γ ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {p : (Fin d → Fin c) → ℝ} {T : SimpleGraph (Fin d)} (hChain : IsChainGraph T)
    {root : Fin d} (hTS : IsTreeStructured p T hChain.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ γ) :
    1 - δ ≤ (privateChainMeasure α γ ε δ hTS.1).real
      {z | |privateChainEst d c α γ ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)} :=
  privateChain_guarantee_of_margin_aux hd hc hα₀ hα₁ hγ₀ hγ₁ hε₀ hε₁ hδ₀ hδ₁
    hChain hTS hMargin le_rfl le_rfl le_rfl

/-- **Accuracy guarantee for `privateChainEst` (repaired Theorem `\ref{thm:markov_chain}`,
diagonal case `γ = ε`)**: for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$,
$\delta \in (0, 1)$, and any chain-structured distribution `p` with
$|I(X_i; X_j) - I(X_j; X_k)| \ge \varepsilon$,
$\Pr[|\mathrm{privateChainEst} - H(p)| \le \varepsilon d] \ge 1 - \delta$. -/
theorem privateChain_guarantee {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ}
    {T : SimpleGraph (Fin d)} (hChain : IsChainGraph T) {root : Fin d}
    (hTS : IsTreeStructured p T hChain.isTree root)
    (hMargin : ∀ i j k : Fin d, i ≠ j → j ≠ k → i ≠ k →
      |(mutualInfoRV (fun x : Fin d → Fin c ↦ x i) (fun x : Fin d → Fin c ↦ x j)
          hTS.1.toPMF.toMeasure).toReal -
        (mutualInfoRV (fun x : Fin d → Fin c ↦ x j) (fun x : Fin d → Fin c ↦ x k)
          hTS.1.toPMF.toMeasure).toReal| ≥ ε) :
    1 - δ ≤ (privateChainMeasure α ε ε δ hTS.1).real
      {z | |privateChainEst d c α ε ε δ z - finiteShannonEntropy p| ≤ ε * (d : ℝ)} :=
  privateChain_guarantee_of_margin hd hc hα₀ hα₁ hε₀ (by linarith) hε₀ hε₁ hδ₀ hδ₁
    hChain hTS hMargin

/-- Total number of 1-bit $\alpha$-LDP user samples requested by `privateChainEst` on outcome
`z`. -/
def privateChainTotalSamples (d c : ℕ) (α γ ε δ : ℝ)
    (z : ((Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α γ δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) : ℕ :=
  let cmiEst : Fin d → Fin d → Fin d → ℝ := fun a b c₀ ↦
    rademacherCondMutualInfoEst c α (chainCMIBatchSamples d c α γ δ) (z.1.1 (a, b, c₀))
  d * treeMargBatchSamples d c α ε δ + (d - 1) * 3 * treeEdgeBatchSamples d c α ε δ +
    4 * chainCMIBatchSamples d c α γ δ * repairedChainOrderQueries d cmiEst γ

/-- Worst-case deterministic sample bound for `privateChainTotalSamples`. -/
theorem privateChain_totalSamples_le (d c : ℕ) (α γ ε δ : ℝ)
    (z : ((Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α γ δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) :
    privateChainTotalSamples d c α γ ε δ z ≤
      d * treeMargBatchSamples d c α ε δ + (d - 1) * 3 * treeEdgeBatchSamples d c α ε δ +
        4 * chainCMIBatchSamples d c α γ δ *
          (if d ≤ 2 then 0 else 3 + (d - 3) * (2 + Nat.clog 2 d)) := by
  rw [privateChainTotalSamples]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (repairedChainOrderQueries_le d _ γ)) _

private lemma clog_two_le_one_add_two_log (d : ℕ) (hd : 1 ≤ d) :
    (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  rcases eq_or_lt_of_le hd with rfl | hd1
  · simp
  · have hclog_pos : 0 < Nat.clog 2 d := Nat.clog_pos (by norm_num) hd1
    have hlt_pow : 2 ^ (Nat.clog 2 d - 1) < d :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hclog_pos zero_lt_one)
    have hpow_le : ((2 : ℝ) ^ (Nat.clog 2 d - 1)) ≤ (d : ℝ) := by
      exact_mod_cast le_of_lt hlt_pow
    have hlog_pow : ((Nat.clog 2 d - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log d := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcast : ((Nat.clog 2 d - 1 : ℕ) : ℝ) = (Nat.clog 2 d : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    rw [hcast] at hlog_pow
    nlinarith

/-- **Closed-form sample complexity bound for `privateChainEst`
(Theorem `\ref{thm:markov_chain}`)**: for $d \ge 1$, $c \ge 2$, $\alpha \in (0, 1)$,
$\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$, every run of `privateChainEst` uses at most
$$2 \cdot 10^8 \cdot \frac{d \, (1 + \log d) \, c^6 \, (\log(2c/\varepsilon))^2 \,
\log(2cd/\delta)}{\alpha^2 \varepsilon^2}$$
$1$-bit $\alpha$-LDP samples, scaling as $\tilde{O}(d \log(d/\delta) / (\alpha^2 \varepsilon^2))$
for constant alphabet size $c$. -/
theorem privateChain_totalSamples_bound {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (z : ((Fin d × Fin d × Fin d → CMITranscript c (chainCMIBatchSamples d c α ε δ)) ×
      (Fin d → (Fin (treeMargBatchSamples d c α ε δ) → RademacherObs c))) ×
      (Fin d × Fin d → MITranscript c (treeEdgeBatchSamples d c α ε δ))) :
    (privateChainTotalSamples d c α ε ε δ z : ℝ) ≤
      2 * (10 : ℝ) ^ 8 * (d : ℝ) * (1 + Real.log d) * (c : ℝ) ^ 6 *
        (Real.log (2 * (c : ℝ) / ε)) ^ 2 * Real.log (2 * (c : ℝ) * (d : ℝ) / δ) /
        (α ^ 2 * ε ^ 2) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc3 : 2 ≤ c * c * c := by nlinarith
  set Lε := Real.log (2 * (c : ℝ) / ε)
  set Lδ := Real.log (2 * (c : ℝ) * (d : ℝ) / δ)
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hLε_ge : 1 ≤ Lε := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hε₀]; nlinarith)
  have hLδ_ge : 1 ≤ Lδ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by rw [le_div_iff₀ hδ₀]; nlinarith)
  have hlogd_nn : 0 ≤ Real.log d := Real.log_nonneg hd_ge
  have h1logd_ge : 1 ≤ 1 + Real.log d := by linarith
  have hnM := treeMargBatchSamples_bound hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁
  have hnE := treeEdgeBatchSamples_bound hd hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁
  have hnC : (chainCMIBatchSamples d c α ε δ : ℝ) ≤
      9437184 * (c : ℝ) ^ 6 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2) := by
    have hd3_pos : (0 : ℝ) < 3 * (d : ℝ) ^ 3 := by positivity
    have hd3_ge : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd_ge
    have hc3_cast : ((c * c * c : ℕ) : ℝ) = (c : ℝ) ^ 3 := by push_cast; ring
    have h1 : (chainCMIBatchSamples d c α ε δ : ℝ) ≤
        1024 * ((c : ℝ) ^ 3) ^ 2 * (Real.log (2 * (c : ℝ) ^ 3 / (ε / 3 / 4))) ^ 2 *
          Real.log (2 * (c : ℝ) ^ 3 / (δ / (3 * (d : ℝ) ^ 3) / 4)) / (α ^ 2 * (ε / 3 / 4) ^ 2) := by
      rw [← hc3_cast]
      dsimp only [chainCMIBatchSamples]
      rw [privateCMISampleCountPerBatch_def]
      exact privateEntropySampleCount_bound_cs hc3 hα₀ hα₁ (by positivity) (by linarith)
        (div_pos (div_pos hδ₀ hd3_pos) (by positivity))
        ((div_lt_one (by positivity)).mpr
          ((div_lt_one hd3_pos).mpr (by linarith) |>.trans (by norm_num)))
    have hle1 : Real.log (2 * (c : ℝ) ^ 3 / (ε / 3 / 4)) ≤ 4 * Lε := by
      rw [show 2 * (c : ℝ) ^ 3 / (ε / 3 / 4) = 24 * (c : ℝ) ^ 3 / ε by ring]
      exact log_pow_div_le (c : ℝ) 24 hc_ge hε₀ (by linarith)
        3 4 (by omega) (by norm_num) (by norm_num)
    have hle2 : Real.log (2 * (c : ℝ) ^ 3 / (δ / (3 * (d : ℝ) ^ 3) / 4)) ≤ 4 * Lδ := by
      rw [show 2 * (c : ℝ) ^ 3 / (δ / (3 * (d : ℝ) ^ 3) / 4) = 24 * ((c : ℝ) * (d : ℝ)) ^ 3 / δ by
        field_simp [hδ₀.ne']; ring]
      simpa [Lδ, mul_assoc] using log_pow_div_le ((c : ℝ) * (d : ℝ)) 24 (by nlinarith) hδ₀ hδ₁.le
        3 4 (by omega) (by norm_num) (by norm_num)
    have hden : α ^ 2 * (ε / 3 / 4) ^ 2 = α ^ 2 * ε ^ 2 / 144 := by ring
    rw [hden, div_div_eq_mul_div] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hc3_ge : (1 : ℝ) ≤ (c : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have hlog1_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 3 / (ε / 3 / 4)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity : 0 < ε / 3 / 4)]; linarith)
    have hden2_pos : 0 < δ / (3 * (d : ℝ) ^ 3) / 4 := by positivity
    have hden2 : δ / (3 * (d : ℝ) ^ 3) / 4 ≤ 1 := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ hd3_pos]; linarith
    have hlog2_nn : 0 ≤ Real.log (2 * (c : ℝ) ^ 3 / (δ / (3 * (d : ℝ) ^ 3) / 4)) :=
      Real.log_nonneg (by rw [one_le_div hden2_pos]; linarith)
    calc 1024 * ((c : ℝ) ^ 3) ^ 2 * (Real.log (2 * (c : ℝ) ^ 3 / (ε / 3 / 4))) ^ 2 *
          Real.log (2 * (c : ℝ) ^ 3 / (δ / (3 * (d : ℝ) ^ 3) / 4)) * 144
        ≤ 1024 * ((c : ℝ) ^ 3) ^ 2 * (4 * Lε) ^ 2 * (4 * Lδ) * 144 := by gcongr
      _ = 9437184 * (c : ℝ) ^ 6 * Lε ^ 2 * Lδ := by ring
  have hQ_le : ((if d ≤ 2 then 0 else 3 + (d - 3) * (2 + Nat.clog 2 d) : ℕ) : ℝ) ≤
      3 * (d : ℝ) * (1 + Real.log d) := by
    split_ifs with hd2
    · rw [Nat.cast_zero]; positivity
    · have hclog := clog_two_le_one_add_two_log d hd
      have hd3_nat : 3 ≤ d := by omega
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hd3_nat]
      push_cast; nlinarith
  have hbase : (privateChainTotalSamples d c α ε ε δ z : ℝ) ≤
      (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) +
        (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) +
        12 * (d : ℝ) * (1 + Real.log d) * (chainCMIBatchSamples d c α ε δ : ℝ) := by
    have hle : (privateChainTotalSamples d c α ε ε δ z : ℝ) ≤
        (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) +
          ((d - 1 : ℕ) : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) +
          4 * (chainCMIBatchSamples d c α ε δ : ℝ) *
            ((if d ≤ 2 then 0 else 3 + (d - 3) * (2 + Nat.clog 2 d) : ℕ) : ℝ) := by
      exact_mod_cast privateChain_totalSamples_le d c α ε ε δ z
    have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have h1 : ((d - 1 : ℕ) : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) ≤
        (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left hQ_le
      (by positivity : 0 ≤ 4 * (chainCMIBatchSamples d c α ε δ : ℝ))
    linarith
  have hc26 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc46 : (c : ℝ) ^ 4 ≤ (c : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hden_pos : 0 < α ^ 2 * ε ^ 2 := by positivity
  have hd_log : (d : ℝ) ≤ (d : ℝ) * (1 + Real.log d) :=
    le_mul_of_one_le_right (by positivity) h1logd_ge
  have hd3_log : (d : ℝ) * 3 ≤ (d : ℝ) * (1 + Real.log d) * 3 := by gcongr
  set B : ℝ := (d : ℝ) * (1 + Real.log d) * (c : ℝ) ^ 6 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)
  have hM6 : (d : ℝ) * (treeMargBatchSamples d c α ε δ : ℝ) ≤ 32768 * B := by
    have hm := mul_le_mul_of_nonneg_left hnM (by positivity : 0 ≤ (d : ℝ))
    rw [show (d : ℝ) * (32768 * (c : ℝ) ^ 2 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) =
        32768 * ((d : ℝ) * (c : ℝ) ^ 2 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) by ring] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    dsimp only [B]
    exact div_le_div_of_nonneg_right (by gcongr) hden_pos.le
  have hE6 : (d : ℝ) * 3 * (treeEdgeBatchSamples d c α ε δ : ℝ) ≤ 3 * 1327104 * B := by
    have hm := mul_le_mul_of_nonneg_left hnE (by positivity : 0 ≤ (d : ℝ) * 3)
    rw [show (d : ℝ) * 3 * (1327104 * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) =
        (3 * 1327104) * ((d : ℝ) * (c : ℝ) ^ 4 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) by ring] at hm
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    dsimp only [B]
    exact div_le_div_of_nonneg_right (by gcongr) hden_pos.le
  have hC6 : 12 * (d : ℝ) * (1 + Real.log d) * (chainCMIBatchSamples d c α ε δ : ℝ) ≤
      12 * 9437184 * B := by
    have hm := mul_le_mul_of_nonneg_left hnC
      (by positivity : 0 ≤ 12 * (d : ℝ) * (1 + Real.log d))
    rwa [show 12 * (d : ℝ) * (1 + Real.log d) *
        (9437184 * (c : ℝ) ^ 6 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) = 12 * 9437184 * B by
      dsimp [B]; ring] at hm
  have hfin : 117260288 * B ≤ 2 * (10 : ℝ) ^ 8 * B :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [show 2 * (10 : ℝ) ^ 8 * B =
      2 * (10 : ℝ) ^ 8 * (d : ℝ) * (1 + Real.log d) * (c : ℝ) ^ 6 * Lε ^ 2 * Lδ /
        (α ^ 2 * ε ^ 2) by dsimp [B]; ring] at hfin
  linarith

end PrivateChainEstimation

end Papers.arxiv_2305_07751
end
