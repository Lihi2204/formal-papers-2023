module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.PublicWaterFilling

/-!
# Iterative Binary-Indicator Condensation for Public Observation

Iterative binary-indicator condensation schemes for arbitrary finite private alphabets
(`Proposition 3`, `Eqs. (68)-(73)`, `main.tex:1528-1555`) and the greedy realization-selection
heuristic (`Algorithm 4`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.publicChannelComp`,
  `Papers.arxiv_2301_11754.binaryIndJoint`,
  `Papers.arxiv_2301_11754.publicCondenseStep`: Markov channel composition, binary-indicator
  joint distribution $(\mathbf{1}_{X = x_0}, U)$, and single-realization water-filling condensation
  step (`Proposition 3`).
- `Papers.arxiv_2301_11754.publicCondenseStep_indep`,
  `Papers.arxiv_2301_11754.publicCondenseStep_indep_of_indep`,
  `Papers.arxiv_2301_11754.publicCondenseStep_utility_ge`,
  `Papers.arxiv_2301_11754.publicCondenseStep_leakage_le`: indicator independence, preservation
  of prior indicator independences, utility drop bound $I(Y; V) \ge I(Y; U) - 1$
  (`Eqs. (68)-(69)`), and privacy-leakage drop bound $I(X; V) \le I(X; U) - I(\hat{X}; U)$
  (`Eqs. (70)-(73)`).
- `Papers.arxiv_2301_11754.publicCondenseSeq`,
  `Papers.arxiv_2301_11754.isKIndependent_publicCondenseSeq`,
  `Papers.arxiv_2301_11754.prop3Points`,
  `Papers.arxiv_2301_11754.prop3_achievable`,
  `Papers.arxiv_2301_11754.prop3AllPoints`,
  `Papers.arxiv_2301_11754.prop3AllPoints_achievable`: sequential condensation along ordered
  realization tuples, $k$-independence at step $k$, per-tuple achievable set $\mathcal{P}_S$, and
  full union $\mathcal{P} = \bigcup_S \mathcal{P}_S \cup \{(I(X; Y), H(Y))\}$ (`Proposition 3`).
- `Papers.arxiv_2301_11754.alg4Prefix`, `Papers.arxiv_2301_11754.alg4List`,
  `Papers.arxiv_2301_11754.alg4_achievable`: greedy $\arg\max_{x} I(\mathbf{1}_{X = x}; U_{i-1})$
  condensation schedule and trade-off lower bound (`Algorithm 4`).

## Source correspondence

- Section IV (`Proposition 3`, `Eqs. (68)-(73)`, `main.tex:1528-1555`): `binaryIndJoint`,
  `publicCondenseStep`, `publicCondenseStep_indep`, `publicCondenseStep_indep_of_indep`,
  `publicCondenseStep_utility_ge`, `publicCondenseStep_leakage_le`, `publicCondenseSeq`,
  `isKIndependent_publicCondenseSeq`, `prop3Points`, `prop3_achievable`, `prop3AllPoints`,
  `prop3Points_subset_prop3AllPoints`, `prop3AllPoints_achievable`.
- Section IV (`Algorithm 4`, `main.tex:1568-1587`): `alg4Prefix`, `alg4List`, `alg4_achievable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Binary-Indicator Condensation (`Proposition 3`, `Eqs. (68)-(73)`, `Algorithm 4`) -/

section Prop3AndAlg4

variable {X Y U V Z : Type*}

/-- Sequential composition $(W_2 \circ W_1)(v \mid y) = \sum_{u} W_2(v \mid u) W_1(u \mid y)$ of
two discrete channels. -/
@[nolint defsWithUnderscore]
def publicChannelComp (W₁ : Y → PMF U) (W₂ : U → PMF V) : Y → PMF V :=
  fun y ↦ (W₁ y).bind W₂

/-- Pointwise bind evaluation of `publicChannelComp`. -/
@[simp] lemma publicChannelComp_apply (W₁ : Y → PMF U) (W₂ : U → PMF V) (y : Y) :
    publicChannelComp W₁ W₂ y = (W₁ y).bind W₂ := by
  rw [publicChannelComp]

private lemma pmfReal_publicChannelComp [Fintype U] (W₁ : Y → PMF U) (W₂ : U → PMF V)
    (y : Y) (v : V) :
    pmfReal (publicChannelComp W₁ W₂ y) v = ∑ u : U, pmfReal (W₁ y) u * pmfReal (W₂ u) v := by
  rw [pmfReal_def, publicChannelComp, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [ENNReal.toReal_mul, pmfReal_def, pmfReal_def]

private lemma bind_snd_eq_publicXU (pZU : PMF (Z × U)) (W₂ : U → PMF V) :
    (pZU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) = publicXU pZU W₂ := by
  rw [publicXU_def, fullXU_def, fullJoint_def, channelJoint_def, PMF.map_bind]
  simp_rw [PMF.map_comp]
  congr 1; funext ⟨z, u⟩; rw [publicToFull_apply]; rfl

private lemma pmfReal_bind_snd [Fintype U] (pZU : PMF (Z × U)) (W₂ : U → PMF V)
    (z : Z) (v : V) :
    pmfReal (pZU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) (z, v) =
      ∑ u : U, pmfReal pZU (z, u) * pmfReal (W₂ u) v := by
  rw [bind_snd_eq_publicXU, pmfReal_publicXU]

private lemma pmfReal_bind_fst (pU : PMF U) (W₂ : U → PMF V) (u : U) (v : V) :
    pmfReal (pU.bind fun u' ↦ (W₂ u').map (u', ·)) (u, v) = pmfReal pU u * pmfReal (W₂ u) v := by
  rw [← channelJoint_def, pmfReal_channelJoint]

private lemma publicXU_comp [Finite Y] [Finite U]
    (pXY : PMF (X × Y)) (W₁ : Y → PMF U) (W₂ : U → PMF V) :
    publicXU pXY (publicChannelComp W₁ W₂) =
      (publicXU pXY W₁).bind fun p ↦ (W₂ p.2).map (p.1, ·) := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite U
  refine pmf_ext_real fun ⟨x, v⟩ ↦ ?_
  rw [pmfReal_publicXU, pmfReal_bind_snd]
  simp_rw [pmfReal_publicChannelComp, Finset.mul_sum, pmfReal_publicXU, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma publicYU_comp [Finite Y] [Finite U]
    (pXY : PMF (X × Y)) (W₁ : Y → PMF U) (W₂ : U → PMF V) :
    publicYU pXY (publicChannelComp W₁ W₂) =
      (publicYU pXY W₁).bind fun p ↦ (W₂ p.2).map (p.1, ·) := by
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite U
  refine pmf_ext_real fun ⟨y, v⟩ ↦ ?_
  rw [pmfReal_publicYU, pmfReal_bind_snd, pmfReal_publicChannelComp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [pmfReal_publicYU, mul_assoc]

/-- Joint distribution of $(\mathbf{1}_{X = x_0}, U)$ on `Bool × U` induced by `pXU : PMF (X × U)`
and a target realization `x₀ : X`. -/
@[nolint defsWithUnderscore]
def binaryIndJoint [DecidableEq X] (pXU : PMF (X × U)) (x₀ : X) : PMF (Bool × U) :=
  pXU.map fun p ↦ (decide (p.1 = x₀), p.2)

private lemma pmfReal_binaryIndJoint [DecidableEq X] [Fintype X]
    (pXU : PMF (X × U)) (x₀ : X) (b : Bool) (u : U) :
    pmfReal (binaryIndJoint pXU x₀) (b, u) =
      ∑ x : X, if decide (x = x₀) = b then pmfReal pXU (x, u) else 0 := by
  classical
  have hsum : (binaryIndJoint pXU x₀) (b, u) =
      ∑ x : X, if decide (x = x₀) = b then pXU (x, u) else 0 := by
    rw [binaryIndJoint, PMF.map_apply,
      Summable.tsum_prod' CompleteLattice.summable fun _ ↦ CompleteLattice.summable, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    refine (tsum_eq_single u fun u' hu' ↦
      ite_eq_right fun h ↦ hu' (Prod.mk.inj h).2.symm).trans ?_
    by_cases hb : decide (x = x₀) = b
    · simp [hb]
    · have hne : (b, u) ≠ (decide (x = x₀), u) := fun h ↦ hb (Prod.mk.inj h).1.symm
      simp [hb, hne]
  rw [pmfReal_def, hsum, ENNReal.toReal_sum fun _ _ ↦ by
    split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [rw [pmfReal_def]; rw [ENNReal.toReal_zero]]

private lemma binaryIndJoint_bind_snd [DecidableEq X] [Finite X] [Finite U]
    (pXU : PMF (X × U)) (W₂ : U → PMF V) (x₀ : X) :
    binaryIndJoint (pXU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) x₀ =
      (binaryIndJoint pXU x₀).bind fun p ↦ (W₂ p.2).map (p.1, ·) := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite U
  refine pmf_ext_real fun ⟨b, v⟩ ↦ ?_
  rw [pmfReal_binaryIndJoint, pmfReal_bind_snd]
  simp_rw [pmfReal_bind_snd, pmfReal_binaryIndJoint, Finset.sum_mul]
  rw [eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hb : decide (x = x₀) = b <;> simp [hb]

private lemma jointSnd_binaryIndJoint [DecidableEq X]
    (pXU : PMF (X × U)) (x₀ : X) : jointSnd (binaryIndJoint pXU x₀) = jointSnd pXU := by
  rw [jointSnd_def, binaryIndJoint, PMF.map_comp]; rfl

private lemma jointFst_binaryIndJoint_true [DecidableEq X] [Finite X] [Finite U]
    (pXU : PMF (X × U)) (x₀ : X) :
    pmfReal (jointFst (binaryIndJoint pXU x₀)) true = pmfReal (jointFst pXU) x₀ := by
  let _ := Fintype.ofFinite X; let _ := Fintype.ofFinite U
  rw [pmfReal_jointFst, pmfReal_jointFst]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [pmfReal_binaryIndJoint]; simp

private lemma mutualInfo2_binaryIndJoint_eq_zero_iff [DecidableEq X] [Finite X] [Fintype U]
    (pXU : PMF (X × U)) (x₀ : X) :
    mutualInfo2 (binaryIndJoint pXU x₀) = 0 ↔
      ∀ u, pmfReal pXU (x₀, u) = pmfReal (jointFst pXU) x₀ * pmfReal (jointSnd pXU) u := by
  let _ := Fintype.ofFinite X
  rw [mutualInfo2_eq_zero_iff, jointSnd_binaryIndJoint]
  have ht : ∀ u, pmfReal (binaryIndJoint pXU x₀) (true, u) = pmfReal pXU (x₀, u) := fun u ↦ by
    rw [pmfReal_binaryIndJoint]
    exact (Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀) fun x _ hx ↦ by
      simp [hx]).trans (by simp)
  refine ⟨fun h u ↦ by simpa [ht, jointFst_binaryIndJoint_true] using h true u, fun h b u ↦ ?_⟩
  cases b
  · have hsumU : pmfReal (binaryIndJoint pXU x₀) (false, u) +
        pmfReal (binaryIndJoint pXU x₀) (true, u) = pmfReal (jointSnd pXU) u := by
      rw [← jointSnd_binaryIndJoint pXU x₀, pmfReal_jointSnd, Fintype.sum_bool, add_comm]
    have hsumB : pmfReal (jointFst (binaryIndJoint pXU x₀)) false +
        pmfReal (jointFst (binaryIndJoint pXU x₀)) true = 1 := by
      have hs := sum_pmfReal_eq_one (jointFst (binaryIndJoint pXU x₀))
      rw [Fintype.sum_bool, add_comm] at hs; exact hs
    rw [ht] at hsumU
    rw [jointFst_binaryIndJoint_true] at hsumB
    rw [h u] at hsumU
    have hf1 : pmfReal (jointFst (binaryIndJoint pXU x₀)) false =
        1 - pmfReal (jointFst pXU) x₀ := by
      linarith
    rw [hf1]; linarith
  · rw [ht, jointFst_binaryIndJoint_true, h u]

private lemma mutualInfo2_eq_zero_of_forall_binaryInd [DecidableEq X] [Fintype X] [Fintype U]
    {pXU : PMF (X × U)} (h : ∀ x : X, mutualInfo2 (binaryIndJoint pXU x) = 0) :
    mutualInfo2 pXU = 0 := by
  rw [mutualInfo2_eq_zero_iff]; intro x u
  exact (mutualInfo2_binaryIndJoint_eq_zero_iff pXU x).1 (h x) u

private lemma markov_bind_snd (pZU : PMF (Z × U)) (W₂ : U → PMF V) :
    ∃ pZUV : PMF (Z × U × V),
      (∀ z u v, pmfReal pZUV (z, u, v) = pmfReal pZU (z, u) * pmfReal (W₂ u) v) ∧
      tripleXY pZUV = pZU ∧
      tripleXZ pZUV = (pZU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) ∧
      tripleYZ pZUV = ((jointSnd pZU).bind fun u ↦ (W₂ u).map (u, ·)) ∧
      IsMarkovChain pZUV := by
  refine ⟨publicXYZ pZU W₂, pmfReal_publicXYZ pZU W₂, ?_, ?_, ?_, isMarkovChain_publicXYZ pZU W₂⟩
  · have h1 : tripleXY (publicXYZ pZU W₂) = jointFst (channelJoint pZU (publicToFull W₂)) := by
      rw [tripleXY_def, publicXYZ_def, fullJoint_def, jointFst_def, PMF.map_comp]; rfl
    rw [h1, jointFst_channelJoint]
  · rw [bind_snd_eq_publicXU, tripleXZ_def, publicXYZ_def, publicXU_def, fullXU_def,
      PMF.map_comp]; rfl
  · rw [tripleYZ_def, publicXYZ_def, PMF.map_comp, fullJoint_def, channelJoint_def,
      PMF.map_bind, jointSnd_def, PMF.bind_map]
    simp_rw [PMF.map_comp]; congr 1; funext ⟨z, u⟩; rw [publicToFull_apply]; rfl

private lemma mutualInfo2_bind_snd_le [Fintype Z] [Fintype U] [Fintype V]
    (pZU : PMF (Z × U)) (W₂ : U → PMF V) :
    mutualInfo2 (pZU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) ≤ mutualInfo2 pZU := by
  obtain ⟨pZUV, _, hXY, hXZ, _, hmc⟩ := markov_bind_snd pZU W₂
  rw [← hXZ, ← hXY]; exact (mutualInfo2_data_processing hmc).1

private lemma condEntropy2_bind_snd_sub_le [Fintype Y] [Fintype U] [Fintype V]
    (pYU : PMF (Y × U)) (W₂ : U → PMF V) :
    mutualInfo2 pYU - condEntropy2 ((jointSnd pYU).bind fun u ↦ (W₂ u).map (u, ·)) ≤
      mutualInfo2 (pYU.bind fun p ↦ (W₂ p.2).map (p.1, ·)) := by
  obtain ⟨pYUV, _, hXY, hXZ, hYZ, hmc⟩ := markov_bind_snd pYU W₂
  have hcm0 : condMutualInfo2 (pYUV.map fun t ↦ (t.1, t.2.2, t.2.1)) = 0 :=
    (isMarkovChain_iff_condMutualInfo2_eq_zero pYUV).1 hmc
  let q := pYUV.map fun t ↦ (t.1, t.2.2, t.2.1)
  have hinj_q : Function.Injective (fun t : Y × U × V ↦ (t.1, t.2.2, t.2.1)) :=
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1
      (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1)
  have hq_ent : entropy2 q = entropy2 pYUV := entropy2_map_inj pYUV hinj_q
  have hqXZ : tripleXZ q = tripleXY pYUV := by rw [tripleXZ_def, tripleXY_def, PMF.map_comp]; rfl
  have hqYZ : tripleYZ q = (tripleYZ pYUV).map (Equiv.prodComm U V) := by
    rw [tripleYZ_def, tripleYZ_def, PMF.map_comp, PMF.map_comp]; rfl
  have hqZ : tripleZ q = tripleY pYUV := by rw [tripleZ_def, tripleY_def, PMF.map_comp]; rfl
  rw [condMutualInfo2_def, hq_ent, hqXZ, hqYZ, hqZ, entropy2_map_equiv] at hcm0
  have hce_nn : 0 ≤ condEntropy2 (pYUV.map fun t ↦ (t.2.1, (t.1, t.2.2))) :=
    condEntropy2_nonneg _
  have hce_eq : condEntropy2 (pYUV.map fun t ↦ (t.2.1, (t.1, t.2.2))) =
      entropy2 pYUV - entropy2 (tripleXZ pYUV) := by
    rw [condEntropy2_def]
    have hinj1 : Function.Injective (fun t : Y × U × V ↦ (t.2.1, (t.1, t.2.2))) :=
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
        (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
    have h2 : jointSnd (pYUV.map fun t ↦ (t.2.1, (t.1, t.2.2))) = tripleXZ pYUV := by
      rw [jointSnd_def, tripleXZ_def, PMF.map_comp]; rfl
    rw [entropy2_map_inj pYUV hinj1, h2]
  have hFst1 : jointFst (tripleXY pYUV) = tripleX pYUV := by
    rw [jointFst_def, tripleXY_def, tripleX_def, PMF.map_comp]; rfl
  have hFst2 : jointFst (tripleXZ pYUV) = tripleX pYUV := by
    rw [jointFst_def, tripleXZ_def, tripleX_def, PMF.map_comp]; rfl
  have hSnd1 : jointSnd (tripleXY pYUV) = tripleY pYUV := by
    rw [jointSnd_def, tripleXY_def, tripleY_def, PMF.map_comp]; rfl
  have hSnd2 : jointSnd (tripleXZ pYUV) = tripleZ pYUV := by
    rw [jointSnd_def, tripleXZ_def, tripleZ_def, PMF.map_comp]; rfl
  have hSnd3 : jointSnd (tripleYZ pYUV) = tripleZ pYUV := by
    rw [jointSnd_def, tripleYZ_def, tripleZ_def, PMF.map_comp]; rfl
  rw [← hXZ, ← hYZ, ← hXY, mutualInfo2_def, mutualInfo2_def, condEntropy2_def,
    hFst1, hFst2, hSnd1, hSnd2, hSnd3]
  linarith

private lemma condMutualInfo2_eq_sum [Fintype X] [Fintype Y] [Fintype Z]
    (pXYZ : PMF (X × Y × Z)) :
    condMutualInfo2 pXYZ = ∑ z : Z, if hz : tripleZ pXYZ z ≠ 0 then
      pmfReal (tripleZ pXYZ) z * mutualInfo2 (condPMF (pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)) z
        (by simpa [jointSnd_def, tripleZ_def, PMF.map_comp] using hz)) else 0 := by
  let q := pXYZ.map fun t ↦ ((t.1, t.2.1), t.2.2)
  have hSnd_q : jointSnd q = tripleZ pXYZ := by
    dsimp [q]; rw [jointSnd_def, tripleZ_def, PMF.map_comp]; rfl
  have hSnd_XZ : jointSnd (tripleXZ pXYZ) = tripleZ pXYZ := by
    rw [jointSnd_def, tripleXZ_def, tripleZ_def, PMF.map_comp]; rfl
  have hSnd_YZ : jointSnd (tripleYZ pXYZ) = tripleZ pXYZ := by
    rw [jointSnd_def, tripleYZ_def, tripleZ_def, PMF.map_comp]; rfl
  have hq_ent : entropy2 q = entropy2 pXYZ :=
    entropy2_map_inj pXYZ (Equiv.prodAssoc X Y Z).symm.injective
  have hce1 : entropy2 (tripleXZ pXYZ) - entropy2 (tripleZ pXYZ) =
      condEntropy2 (tripleXZ pXYZ) := by rw [condEntropy2_def, hSnd_XZ]
  have hce2 : entropy2 (tripleYZ pXYZ) - entropy2 (tripleZ pXYZ) =
      condEntropy2 (tripleYZ pXYZ) := by rw [condEntropy2_def, hSnd_YZ]
  have hce3 : entropy2 pXYZ - entropy2 (tripleZ pXYZ) = condEntropy2 q := by
    rw [condEntropy2_def, hSnd_q, hq_ent]
  rw [condMutualInfo2_def, show entropy2 (tripleXZ pXYZ) + entropy2 (tripleYZ pXYZ) -
      entropy2 pXYZ - entropy2 (tripleZ pXYZ) =
      (entropy2 (tripleXZ pXYZ) - entropy2 (tripleZ pXYZ)) +
        (entropy2 (tripleYZ pXYZ) - entropy2 (tripleZ pXYZ)) -
        (entropy2 pXYZ - entropy2 (tripleZ pXYZ)) by ring,
    hce1, hce2, hce3, condEntropy2_eq_sum, condEntropy2_eq_sum, condEntropy2_eq_sum]
  simp_rw [hSnd_XZ, hSnd_YZ, hSnd_q]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : tripleZ pXYZ z = 0
  · simp [hz]
  · rw [dite_eq_left hz, dite_eq_left hz, dite_eq_left hz, dite_eq_left hz]
    have hzj : jointSnd q z ≠ 0 := hSnd_q ▸ hz
    have hFst : jointFst (condPMF q z hzj) =
        condPMF (tripleXZ pXYZ) z (hSnd_XZ ▸ hz) := pmf_ext_real fun x ↦ by
      rw [pmfReal_jointFst, pmfReal_condPMF, hSnd_XZ]
      simp_rw [pmfReal_condPMF, hSnd_q, ← Finset.sum_div]
      congr 1
      have h1 : pmfReal (tripleXZ pXYZ) (x, z) = ∑ y : Y, pmfReal pXYZ (x, y, z) := by
        rw [pmfReal_tripleXZ]
      rw [h1]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      change pmfReal (pXYZ.map (Equiv.prodAssoc X Y Z).symm) ((x, y), z) = pmfReal pXYZ (x, y, z)
      rw [pmfReal_map_equiv]; rfl
    have hSnd : jointSnd (condPMF q z hzj) =
        condPMF (tripleYZ pXYZ) z (hSnd_YZ ▸ hz) := pmf_ext_real fun y ↦ by
      rw [pmfReal_jointSnd, pmfReal_condPMF, hSnd_YZ]
      simp_rw [pmfReal_condPMF, hSnd_q, ← Finset.sum_div]
      congr 1
      have h1 : pmfReal (tripleYZ pXYZ) (y, z) = ∑ x : X, pmfReal pXYZ (x, y, z) := by
        rw [pmfReal_tripleYZ]
      rw [h1]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      change pmfReal (pXYZ.map (Equiv.prodAssoc X Y Z).symm) ((x, y), z) = pmfReal pXYZ (x, y, z)
      rw [pmfReal_map_equiv]; rfl
    dsimp only [q] at hzj hFst hSnd ⊢
    rw [mutualInfo2_def, hFst, hSnd]; ring

private lemma condMutualInfo2_binaryInd_eq {X V' : Type*} [Fintype X] [DecidableEq X] [Fintype V']
    (pXV : PMF (X × V')) (x₀ : X) :
    condMutualInfo2 (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) =
      mutualInfo2 pXV - mutualInfo2 (binaryIndJoint pXV x₀) := by
  let pXVB : PMF (X × V' × Bool) := pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))
  have hinj1 : Function.Injective (fun x : X ↦ (x, decide (x = x₀))) :=
    fun x₁ x₂ h ↦ (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun p : X × V' ↦ (p.1, p.2, decide (p.1 = x₀))) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (congrArg Prod.fst (Prod.mk.inj h).2)
  have hXZ : tripleXZ pXVB = (jointFst pXV).map (fun x : X ↦ (x, decide (x = x₀))) := by
    dsimp [pXVB]; rw [tripleXZ_def, jointFst_def, PMF.map_comp, PMF.map_comp]; rfl
  have hYZ : tripleYZ pXVB =
      (binaryIndJoint pXV x₀).map (Equiv.prodComm (α := Bool) (β := V')) := by
    dsimp [pXVB]; rw [tripleYZ_def, binaryIndJoint, PMF.map_comp, PMF.map_comp]; rfl
  have hZ : tripleZ pXVB = jointFst (binaryIndJoint pXV x₀) := by
    dsimp [pXVB]; rw [tripleZ_def, jointFst_def, binaryIndJoint, PMF.map_comp, PMF.map_comp]; rfl
  rw [condMutualInfo2_def, hXZ, hYZ, hZ, entropy2_map_inj _ hinj1, entropy2_map_equiv,
    entropy2_map_inj _ hinj2, mutualInfo2_def, mutualInfo2_def, jointSnd_binaryIndJoint pXV x₀]
  ring

private def publicCondenseBU [DecidableEq X] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) :
    PMF (Bool × (Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0)) :=
  let S : Finset U := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
  PMF.ofFintype
    (fun p : Bool × S ↦ ENNReal.ofReal (pmfReal (binaryIndJoint (publicXU pXY W) x₀) (p.1, p.2.1)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ pmfReal_nonneg _ (p.1, p.2.1))]
      have hprod :
          (∑ p : Bool × S, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (p.1, p.2.1)) = 1 := by
        calc (∑ p : Bool × S, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (p.1, p.2.1))
            = ∑ b : Bool, ∑ u : S, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1) :=
                Fintype.sum_prod_type _
          _ = ∑ u : S, ∑ b : Bool, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1) :=
                Finset.sum_comm
          _ = ∑ u : S, pmfReal (publicU pXY W) u.1 := Finset.sum_congr rfl fun u _ ↦ by
                rw [← pmfReal_jointSnd, jointSnd_binaryIndJoint, jointSnd_publicXU]
          _ = ∑ u ∈ S, pmfReal (publicU pXY W) u := Finset.sum_coe_sort S _
          _ = ∑ u ∈ (Finset.univ : Finset U), pmfReal (publicU pXY W) u :=
                Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦
                  (pmfReal_eq_zero_iff _ _).2 (by simpa [S] using hu)
          _ = 1 := sum_pmfReal_eq_one _
      rw [hprod, ENNReal.ofReal_one])

private lemma pmfReal_publicCondenseBU [DecidableEq X] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) (b : Bool)
    (u : Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0) :
    pmfReal (publicCondenseBU pXY W x₀) (b, u) =
      pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1) := by
  dsimp only [publicCondenseBU]
  rw [pmfReal_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal (pmfReal_nonneg _ _)]

private lemma publicCondenseBU_snd_ne_zero [DecidableEq X] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X)
    (u : Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0) :
    jointSnd (publicCondenseBU pXY W x₀) u ≠ 0 :=
  (pmfReal_pos_iff _ _).1 (by
    let pBU := publicCondenseBU pXY W x₀
    rw [pmfReal_jointSnd, Fintype.sum_bool fun b ↦ pmfReal pBU (b, u),
      pmfReal_publicCondenseBU, pmfReal_publicCondenseBU]
    have hsum_b : pmfReal (binaryIndJoint (publicXU pXY W) x₀) (true, u.1) +
        pmfReal (binaryIndJoint (publicXU pXY W) x₀) (false, u.1) =
        pmfReal (publicU pXY W) u.1 := by
      calc pmfReal (binaryIndJoint (publicXU pXY W) x₀) (true, u.1) +
            pmfReal (binaryIndJoint (publicXU pXY W) x₀) (false, u.1)
          = ∑ b : Bool, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1) :=
              (Fintype.sum_bool fun b ↦
                pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1)).symm
        _ = pmfReal (jointSnd (binaryIndJoint (publicXU pXY W) x₀)) u.1 :=
              (pmfReal_jointSnd _ u.1).symm
        _ = pmfReal (publicU pXY W) u.1 :=
              congrArg (fun p ↦ pmfReal p u.1)
                ((jointSnd_binaryIndJoint _ _).trans (jointSnd_publicXU pXY W))
    rw [hsum_b]
    exact (pmfReal_pos_iff _ _).2 (Finset.mem_filter.1 u.2).2)

/-- Single binary-indicator condensation step: given a public mechanism `W : Y → PMF U` and a
target private realization `x₀ : X`, post-composes `W` with the binary water-filling channel on
active realizations of $U$ so that $I(\mathbf{1}_{X = x_0}; V) = 0$. -/
@[nolint defsWithUnderscore]
def publicCondenseStep [DecidableEq X] [Fintype U] [DecidableEq U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) : Y → PMF (Fin (Fintype.card U)) :=
  let S : Finset U := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
  let pBU := publicCondenseBU pXY W x₀
  let hUPlus := publicCondenseBU_snd_ne_zero pXY W x₀
  let hle : Fintype.card S ≤ Fintype.card U := (Fintype.card_coe S).trans_le (Finset.card_le_univ S)
  let hle1 : Fintype.card S - 1 ≤ Fintype.card U := (Nat.sub_le _ 1).trans hle
  let W₂Plus : S → PMF (Fin (Fintype.card U)) := by
    classical
    exact if hI : mutualInfo2 pBU = 0 then
      fun u ↦ PMF.pure (Fin.castLE hle (Fintype.equivFin S u))
    else
      fun u ↦ (alg3Channel pBU true rfl hUPlus hI u).map (Fin.castLE hle1)
  publicChannelComp W fun u ↦ if hu : u ∈ S then W₂Plus ⟨u, hu⟩ else
    PMF.pure ⟨0, Fintype.card_pos_iff.2 ⟨u⟩⟩

private lemma publicCondenseStep_aux [Finite X] [DecidableEq X] [Finite Y] [Fintype U]
    [DecidableEq U] (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) :
    let S : Finset U := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
    ∃ (pBU : PMF (Bool × S)) (W₂Plus : S → PMF (Fin (Fintype.card U)))
      (W₂ : U → PMF (Fin (Fintype.card U))),
      publicCondenseStep pXY W x₀ = publicChannelComp W W₂ ∧
      (∀ u : S, W₂ u.1 = W₂Plus u) ∧
      (∀ u : U, u ∉ S → ∀ y : Y, pmfReal (jointSnd pXY) y * pmfReal (W y) u = 0 ∧
        ∀ x : X, pmfReal pXY (x, y) * pmfReal (W y) u = 0) ∧
      (∀ b : Bool, ∀ u : S, pmfReal pBU (b, u) =
        pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1)) ∧
      mutualInfo2 (publicXU pBU W₂Plus) = 0 ∧
      condEntropy2 (publicYU pBU W₂Plus) ≤ 1 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let S : Finset U := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
  let pBU := publicCondenseBU pXY W x₀
  let hUPlus := publicCondenseBU_snd_ne_zero pXY W x₀
  let hle : Fintype.card S ≤ Fintype.card U := (Fintype.card_coe S).trans_le (Finset.card_le_univ S)
  let hle1 : Fintype.card S - 1 ≤ Fintype.card U := (Nat.sub_le _ 1).trans hle
  let W₂Plus : S → PMF (Fin (Fintype.card U)) :=
    if hI : mutualInfo2 pBU = 0 then
      fun u ↦ PMF.pure (Fin.castLE hle (Fintype.equivFin S u))
    else
      fun u ↦ (alg3Channel pBU true rfl hUPlus hI u).map (Fin.castLE hle1)
  let W₂ : U → PMF (Fin (Fintype.card U)) :=
    fun u ↦ if hu : u ∈ S then W₂Plus ⟨u, hu⟩ else PMF.pure ⟨0, Fintype.card_pos_iff.2 ⟨u⟩⟩
  refine ⟨pBU, W₂Plus, W₂, rfl, fun u ↦ by dsimp only [W₂]; rw [dite_eq_left u.2],
    fun u hu y ↦ ?_, pmfReal_publicCondenseBU pXY W x₀, ?_, ?_⟩
  · have hu0 : publicU pXY W u = 0 := by simpa [S, Finset.mem_filter] using hu
    have hur : pmfReal (publicU pXY W) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu0
    have hYu : pmfReal (jointSnd pXY) y * pmfReal (W y) u = 0 :=
      le_antisymm (hur ▸ pmfReal_publicU pXY W u ▸ Finset.single_le_sum
        (f := fun y' ↦ pmfReal (jointSnd pXY) y' * pmfReal (W y') u)
        (fun _ _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _)) (Finset.mem_univ y))
        (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
    exact ⟨hYu, fun x ↦ le_antisymm ((mul_le_mul_of_nonneg_right (pmfReal_jointSnd pXY y ▸
      Finset.single_le_sum (f := fun x' ↦ pmfReal pXY (x', y)) (fun _ _ ↦ pmfReal_nonneg _ _)
        (Finset.mem_univ x)) (pmfReal_nonneg _ _)).trans_eq hYu)
      (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))⟩
  · dsimp only [W₂Plus]; split_ifs with hI
    · have hinj : Function.Injective (fun u : S ↦
          Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
            (Fintype.equivFin S u)) :=
        fun a b h ↦ (Fintype.equivFin S).injective (Fin.castLE_injective _ h)
      have hWmap : (fun u : S ↦
          PMF.pure (Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
            (Fintype.equivFin S u))) =
          fun u ↦ (PMF.pure u).map
            (fun u ↦ Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
              (Fintype.equivFin S u)) := by
        ext u v; simp [PMF.pure_map]
      rw [hWmap, (mutualInfo2_public_map_inj pBU (fun u ↦ PMF.pure u) hinj).1,
        (mutualInfo2_id_public pBU).1]
      exact hI
    · rw [(mutualInfo2_public_map_inj pBU _ (Fin.castLE_injective _)).1]
      exact mutualInfo2_publicXU_alg3Channel pBU true rfl _ hI
  · dsimp only [W₂Plus]; split_ifs with hI
    · have hinj : Function.Injective (fun u : S ↦
          Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
            (Fintype.equivFin S u)) :=
        fun a b h ↦ (Fintype.equivFin S).injective (Fin.castLE_injective _ h)
      have hWmap : (fun u : S ↦
          PMF.pure (Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
            (Fintype.equivFin S u))) =
          fun u ↦ (PMF.pure u).map
            (fun u ↦ Fin.castLE ((Fintype.card_coe S).trans_le (Finset.card_le_univ S))
              (Fintype.equivFin S u)) := by
        ext u v; simp [PMF.pure_map]
      rw [hWmap]
      have hI_eq := ((mutualInfo2_public_map_inj pBU (fun u ↦ PMF.pure u) hinj).2).trans
        (mutualInfo2_id_public pBU).2
      rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU] at hI_eq
      linarith
    · have hI_eq := (mutualInfo2_public_map_inj pBU
        (alg3Channel pBU true rfl hUPlus hI) (Fin.castLE_injective hle1)).2
      rw [mutualInfo2_eq_entropy_sub_condEntropy, mutualInfo2_eq_entropy_sub_condEntropy,
        jointFst_publicYU, jointFst_publicYU] at hI_eq
      have hce1 := (condEntropy2_publicYU_alg3Channel_le pBU true rfl hUPlus hI).1.trans
        (condEntropy2_publicYU_alg3Channel_le pBU true rfl hUPlus hI).2
      linarith

/-- Statistical independence $I(\mathbf{1}_{X = x_0}; V) = 0$ between the binary indicator of `x₀`
and the condensed output $V$ of `publicCondenseStep pXY W x₀`. -/
theorem publicCondenseStep_indep [Finite X] [DecidableEq X] [Finite Y] [Fintype U] [DecidableEq U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) :
    mutualInfo2 (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x₀) = 0 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  obtain ⟨pBU, W₂Plus, W₂, hcomp, hW₂, hzero, hpBU, hXU, _⟩ := publicCondenseStep_aux pXY W x₀
  let S := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
  have heq : binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x₀ =
      publicXU pBU W₂Plus := pmf_ext_real fun ⟨b, v⟩ ↦ by
    rw [hcomp, publicXU_comp, binaryIndJoint_bind_snd, pmfReal_bind_snd, pmfReal_publicXU]
    rw [← sum_dite_eq_sum_coe S
      (fun u hu ↦ pmfReal pBU (b, ⟨u, hu⟩) * pmfReal (W₂Plus ⟨u, hu⟩) v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · simp [hu, hpBU, hW₂ ⟨u, hu⟩]
    · simp only [hu, ↓reduceDIte]
      have hbin0 : pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u) = 0 := by
        rw [pmfReal_binaryIndJoint]
        exact Finset.sum_eq_zero fun x _ ↦ by
          split_ifs
          · rw [pmfReal_publicXU]; exact Finset.sum_eq_zero fun y _ ↦ (hzero u hu y).2 x
          · rfl
      rw [hbin0, zero_mul]
  rw [heq]; exact hXU

/-- Preservation of prior binary-indicator independence $I(\mathbf{1}_{X = x'}; U) = 0$ across a
subsequent condensation step at `x₀`. -/
theorem publicCondenseStep_indep_of_indep [Finite X] [DecidableEq X] [Finite Y] [Fintype U]
    [DecidableEq U] (pXY : PMF (X × Y)) (W : Y → PMF U) {x₀ x' : X}
    (hx' : mutualInfo2 (binaryIndJoint (publicXU pXY W) x') = 0) :
    mutualInfo2 (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x') = 0 := by
  obtain ⟨_, _, W₂, hcomp, _⟩ := publicCondenseStep_aux pXY W x₀
  rw [hcomp, publicXU_comp, binaryIndJoint_bind_snd]
  exact le_antisymm ((mutualInfo2_bind_snd_le _ W₂).trans_eq hx') (mutualInfo2_nonneg _)

/-- Stepwise utility lower bound $I(Y; V) \ge I(Y; U) - 1$ for a single binary-indicator
condensation step. -/
theorem publicCondenseStep_utility_ge [Finite X] [DecidableEq X] [Fintype Y] [Fintype U]
    [DecidableEq U] (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) :
    mutualInfo2 (publicYU pXY W) - 1 ≤
      mutualInfo2 (publicYU pXY (publicCondenseStep pXY W x₀)) := by
  classical
  obtain ⟨pBU, W₂Plus, W₂, hcomp, hW₂, hzero, hpBU, _, hce1⟩ := publicCondenseStep_aux pXY W x₀
  let S := Finset.univ.filter fun u : U ↦ publicU pXY W u ≠ 0
  obtain ⟨pYUPlus, hpYUPlus⟩ := pmf_ofFintype_real_eq
    (fun p : Y × S ↦ pmfReal (publicYU pXY W) (p.1, p.2.1))
    (fun _ ↦ pmfReal_nonneg _ _)
    (by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : (∑ u : S, ∑ y : Y, pmfReal (publicYU pXY W) (y, u.1)) =
          ∑ u : S, pmfReal (publicU pXY W) u.1 := Finset.sum_congr rfl fun u _ ↦ by
        rw [← pmfReal_jointSnd, jointSnd_publicYU]
      rw [h1, ← sum_dite_eq_sum_coe S (fun u _ ↦ pmfReal (publicU pXY W) u)]
      have h2 : (∑ u : U, if hu : u ∈ S
          then pmfReal (publicU pXY W) u else 0) = ∑ u : U, pmfReal (publicU pXY W) u :=
        Finset.sum_congr rfl fun u _ ↦ by
          by_cases hu : u ∈ S
          · simp [hu]
          · have hu0 : publicU pXY W u = 0 := by simpa [S, Finset.mem_filter] using hu
            simp [hu, (pmfReal_eq_zero_iff _ _).2 hu0]
      rw [h2, sum_pmfReal_eq_one])
  have hpYU_map : publicYU pXY W = pYUPlus.map (Prod.map id Subtype.val) :=
    pmf_ext_real fun ⟨y, u⟩ ↦ by
      by_cases hu : u ∈ S
      · rw [show (y, u) = Prod.map (id : Y → Y) Subtype.val (y, ⟨u, hu⟩) from rfl,
          pmfReal_map_inj _ (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
            Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)), hpYUPlus]; rfl
      · have hnv : (y, u) ∉ Set.range (Prod.map (id : Y → Y) (Subtype.val : S → U)) :=
          fun ⟨p, h⟩ ↦ hu ((Prod.mk.inj h).2 ▸ p.2.2)
        rw [pmfReal_map_not_mem _ hnv, pmfReal_publicYU, (hzero u hu y).1]
  have hIU : mutualInfo2 (publicYU pXY W) = mutualInfo2 pYUPlus := by
    have hinj : Function.Injective (Prod.map (id : Y → Y) (Subtype.val : S → U)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
    have hFst : jointFst (pYUPlus.map (Prod.map id Subtype.val)) = jointFst pYUPlus := by
      rw [jointFst_def, jointFst_def, PMF.map_comp]; rfl
    have hSnd : jointSnd (pYUPlus.map (Prod.map id Subtype.val)) =
        (jointSnd pYUPlus).map Subtype.val := by
      rw [jointSnd_def, jointSnd_def, PMF.map_comp, PMF.map_comp]; rfl
    nth_rw 1 [hpYU_map]
    rw [mutualInfo2_def, mutualInfo2_def, hFst, hSnd,
      entropy2_map_inj _ hinj, entropy2_map_inj _ Subtype.val_injective]
  have hpYV : publicYU pXY (publicCondenseStep pXY W x₀) =
      pYUPlus.bind fun p ↦ (W₂Plus p.2).map (p.1, ·) := pmf_ext_real fun ⟨y, v⟩ ↦ by
    rw [hcomp, publicYU_comp, pmfReal_bind_snd, pmfReal_bind_snd]
    rw [← sum_dite_eq_sum_coe S
      (fun u hu ↦ pmfReal pYUPlus (y, ⟨u, hu⟩) * pmfReal (W₂Plus ⟨u, hu⟩) v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ S
    · simp [hu, hpYUPlus, hW₂ ⟨u, hu⟩]
    · simp only [hu, ↓reduceDIte]
      rw [pmfReal_publicYU, (hzero u hu y).1, zero_mul]
  have hSnd_eq : (jointSnd pYUPlus).bind (fun u ↦ (W₂Plus u).map (u, ·)) =
       publicYU pBU W₂Plus := pmf_ext_real fun ⟨u, v⟩ ↦ by
    have hsnd1 : pmfReal (jointSnd pYUPlus) u = pmfReal (publicU pXY W) u.1 := by
      rw [pmfReal_jointSnd]; simp_rw [hpYUPlus, pmfReal_publicYU]
      exact (pmfReal_publicU pXY W u.1).symm
    have hsnd2 : pmfReal (jointSnd pBU) u = pmfReal (publicU pXY W) u.1 := by
      calc pmfReal (jointSnd pBU) u
          = ∑ b : Bool, pmfReal pBU (b, u) := pmfReal_jointSnd pBU u
        _ = pmfReal pBU (true, u) + pmfReal pBU (false, u) :=
              Fintype.sum_bool fun b ↦ pmfReal pBU (b, u)
        _ = pmfReal (binaryIndJoint (publicXU pXY W) x₀) (true, u.1) +
              pmfReal (binaryIndJoint (publicXU pXY W) x₀) (false, u.1) := by
              rw [hpBU true u, hpBU false u]
        _ = ∑ b : Bool, pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1) :=
              (Fintype.sum_bool fun b ↦
                pmfReal (binaryIndJoint (publicXU pXY W) x₀) (b, u.1)).symm
        _ = pmfReal (jointSnd (binaryIndJoint (publicXU pXY W) x₀)) u.1 :=
              (pmfReal_jointSnd _ u.1).symm
        _ = pmfReal (publicU pXY W) u.1 := by rw [jointSnd_binaryIndJoint, jointSnd_publicXU]
    rw [pmfReal_bind_fst, pmfReal_publicYU, hsnd1, hsnd2]
  have hsub := condEntropy2_bind_snd_sub_le pYUPlus W₂Plus
  rw [← hIU, ← hpYV, hSnd_eq] at hsub
  linarith

/-- Stepwise privacy-leakage reduction
$I(X; V) \le I(X; U) - I(\mathbf{1}_{X = x_0}; U)$ for a single binary-indicator condensation
step. -/
theorem publicCondenseStep_leakage_le [Fintype X] [DecidableEq X] [Finite Y] [Fintype U]
    [DecidableEq U] (pXY : PMF (X × Y)) (W : Y → PMF U) (x₀ : X) :
    mutualInfo2 (publicXU pXY (publicCondenseStep pXY W x₀)) ≤
      mutualInfo2 (publicXU pXY W) - mutualInfo2 (binaryIndJoint (publicXU pXY W) x₀) := by
  classical
  let _ := Fintype.ofFinite Y
  obtain ⟨_, _, W₂, hcomp, _⟩ := publicCondenseStep_aux pXY W x₀
  let pXU := publicXU pXY W
  let pXV := publicXU pXY (publicCondenseStep pXY W x₀)
  have hXV_bind : pXV = pXU.bind fun p ↦ (W₂ p.2).map (p.1, ·) := by
    dsimp [pXV, pXU]; rw [hcomp, publicXU_comp]
  have h1 := condMutualInfo2_binaryInd_eq pXU x₀
  have h2 := condMutualInfo2_binaryInd_eq pXV x₀
  rw [publicCondenseStep_indep pXY W x₀, sub_zero] at h2
  rw [← h2, ← h1, condMutualInfo2_eq_sum, condMutualInfo2_eq_sum]
  let qU := (pXU.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))).map fun t ↦ ((t.1, t.2.1), t.2.2)
  let qV := (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))).map fun t ↦ ((t.1, t.2.1), t.2.2)
  have hZU : tripleZ (pXU.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) =
      (jointFst pXY).map (fun x : X ↦ decide (x = x₀)) := by
    rw [tripleZ_def, PMF.map_comp, ← jointFst_publicXU (pXY := pXY) (W := W), jointFst_def,
      PMF.map_comp]; rfl
  have hZV : tripleZ (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) =
      (jointFst pXY).map (fun x : X ↦ decide (x = x₀)) := by
    rw [tripleZ_def, PMF.map_comp,
      ← jointFst_publicXU (pXY := pXY) (W := publicCondenseStep pXY W x₀), jointFst_def,
      PMF.map_comp]; rfl
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb : ((jointFst pXY).map fun x : X ↦ decide (x = x₀)) b = 0
  · have hbU : ¬ tripleZ (pXU.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) b ≠ 0 :=
      not_not.2 (hZU ▸ hb)
    have hbV : ¬ tripleZ (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) b ≠ 0 :=
      not_not.2 (hZV ▸ hb)
    simp [hbU, hbV]
  · have hbU : tripleZ (pXU.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) b ≠ 0 := hZU ▸ hb
    have hbV : tripleZ (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀))) b ≠ 0 := hZV ▸ hb
    rw [dite_eq_left hbV, dite_eq_left hbU]
    have hZeq : pmfReal (tripleZ (pXV.map fun p ↦ (p.1, p.2, decide (p.1 = x₀)))) b =
        pmfReal (tripleZ (pXU.map fun p ↦ (p.1, p.2, decide (p.1 = x₀)))) b := by
      rw [hZV, hZU]
    rw [hZeq]
    refine mul_le_mul_of_nonneg_left ?_ (pmfReal_nonneg _ _)
    have hSV : jointSnd qV b ≠ 0 := by
      dsimp [qV]; rw [jointSnd_def, PMF.map_comp]; rwa [tripleZ_def] at hbV
    have hSU : jointSnd qU b ≠ 0 := by
      dsimp [qU]; rw [jointSnd_def, PMF.map_comp]; rwa [tripleZ_def] at hbU
    have hcond_bind : condPMF qV b hSV =
        (condPMF qU b hSU).bind fun p ↦ (W₂ p.2).map (p.1, ·) := pmf_ext_real fun ⟨x, v⟩ ↦ by
      rw [pmfReal_condPMF, pmfReal_bind_snd]
      have hSndV : pmfReal (jointSnd qV) b =
          pmfReal ((jointFst pXY).map fun x : X ↦ decide (x = x₀)) b := by
        congr 1; rw [← hZV]; dsimp [qV]; rw [jointSnd_def, tripleZ_def, PMF.map_comp]; rfl
      have hSndU : pmfReal (jointSnd qU) b =
          pmfReal ((jointFst pXY).map fun x : X ↦ decide (x = x₀)) b := by
        congr 1; rw [← hZU]; dsimp [qU]; rw [jointSnd_def, tripleZ_def, PMF.map_comp]; rfl
      have hqV_eq : qV = pXV.map fun p ↦ ((p.1, p.2), decide (p.1 = x₀)) := by
        dsimp [qV]; rw [PMF.map_comp]; rfl
      have hqU_eq : qU = pXU.map fun p ↦ ((p.1, p.2), decide (p.1 = x₀)) := by
        dsimp [qU]; rw [PMF.map_comp]; rfl
      have hinjX : Function.Injective
          (fun p : X × Fin (Fintype.card U) ↦ ((p.1, p.2), decide (p.1 = x₀))) :=
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ (Prod.mk.inj h).1
      have hinjU : Function.Injective (fun p : X × U ↦ ((p.1, p.2), decide (p.1 = x₀))) :=
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ (Prod.mk.inj h).1
      by_cases hbx : decide (x = x₀) = b
      · subst hbx
        rw [hSndV, hqV_eq, pmfReal_map_inj pXV hinjX (x, v), hXV_bind, pmfReal_bind_snd,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [pmfReal_condPMF, hSndU, hqU_eq, pmfReal_map_inj pXU hinjU (x, u)]; ring
      · have hnv : ((x, v), b) ∉
            Set.range (fun p : X × Fin (Fintype.card U) ↦ ((p.1, p.2), decide (p.1 = x₀))) :=
          fun ⟨⟨x', _⟩, h⟩ ↦ by
            have hx' : x' = x := (Prod.mk.inj (Prod.mk.inj h).1).1
            exact hbx (hx' ▸ (Prod.mk.inj h).2)
        have hnu : ∀ u, ((x, u), b) ∉
            Set.range (fun p : X × U ↦ ((p.1, p.2), decide (p.1 = x₀))) :=
          fun u ⟨⟨x', _⟩, h⟩ ↦ by
            have hx' : x' = x := (Prod.mk.inj (Prod.mk.inj h).1).1
            exact hbx (hx' ▸ (Prod.mk.inj h).2)
        rw [hqV_eq, pmfReal_map_not_mem pXV hnv, zero_div]
        exact (Finset.sum_eq_zero fun u _ ↦ by
          rw [pmfReal_condPMF, hqU_eq, pmfReal_map_not_mem pXU (hnu u), zero_div, zero_mul]).symm
    exact (congrArg mutualInfo2 hcond_bind).le.trans (mutualInfo2_bind_snd_le _ W₂)

private def publicCondenseFinStep [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (W : Y → PMF (Fin (Fintype.card Y))) (x₀ : X) :
    Y → PMF (Fin (Fintype.card Y)) :=
  fun y ↦ (publicCondenseStep pXY W x₀ y).map (Fin.cast (Fintype.card_fin _))

private lemma publicCondenseFinStep_eqs [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (W : Y → PMF (Fin (Fintype.card Y))) (x₀ : X) :
    mutualInfo2 (publicXU pXY (publicCondenseFinStep pXY W x₀)) =
      mutualInfo2 (publicXU pXY (publicCondenseStep pXY W x₀)) ∧
    mutualInfo2 (publicYU pXY (publicCondenseFinStep pXY W x₀)) =
      mutualInfo2 (publicYU pXY (publicCondenseStep pXY W x₀)) ∧
    ∀ x : X, mutualInfo2 (binaryIndJoint (publicXU pXY (publicCondenseFinStep pXY W x₀)) x) =
      mutualInfo2 (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x) := by
  let fc := finCongr (Fintype.card_fin (Fintype.card Y))
  have hinjF : Function.Injective (Fin.cast (Fintype.card_fin (Fintype.card Y))) :=
    Fin.cast_injective (Fintype.card_fin (Fintype.card Y))
  have hm := mutualInfo2_public_map_inj pXY (publicCondenseStep pXY W x₀) hinjF
  refine ⟨hm.1, hm.2, fun x ↦ ?_⟩
  let e : Bool × Fin (Fintype.card (Fin (Fintype.card Y))) ≃ Bool × Fin (Fintype.card Y) :=
    Equiv.prodCongr (Equiv.refl Bool) fc
  have hmap : binaryIndJoint (publicXU pXY (publicCondenseFinStep pXY W x₀)) x =
      (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x).map e :=
    pmf_ext_real fun ⟨b, u⟩ ↦ by
      rw [pmfReal_map_equiv]
      change pmfReal (binaryIndJoint (publicXU pXY (publicCondenseFinStep pXY W x₀)) x) (b, u) =
        pmfReal (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x) (b, fc.symm u)
      rw [pmfReal_binaryIndJoint, pmfReal_binaryIndJoint]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      by_cases hb : decide (x' = x) = b
      · rw [ite_eq_left hb, ite_eq_left hb, pmfReal_publicXU, pmfReal_publicXU]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 1
        dsimp only [publicCondenseFinStep]
        change pmfReal ((publicCondenseStep pXY W x₀ y).map fc) u = _
        rw [pmfReal_map_equiv]
      · simp [hb]
  have hF : jointFst ((binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x).map e) =
      jointFst (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x) := by
    rw [jointFst_def, jointFst_def, PMF.map_comp]; rfl
  have hS : jointSnd ((binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x).map e) =
      (jointSnd (binaryIndJoint (publicXU pXY (publicCondenseStep pXY W x₀)) x)).map fc := by
    rw [jointSnd_def, jointSnd_def, PMF.map_comp, PMF.map_comp]; rfl
  rw [hmap, mutualInfo2_def, mutualInfo2_def, hF, hS,
    entropy2_map_equiv, entropy2_map_equiv]

/-- Public channel generated by iteratively applying binary-indicator condensation along
`xs : List X`, initialized at the lossless relabeling of $Y$ onto `Fin (Fintype.card Y)`. -/
@[nolint defsWithUnderscore]
def publicCondenseSeq [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (xs : List X) : Y → PMF (Fin (Fintype.card Y)) :=
  xs.foldl (publicCondenseFinStep pXY) (fun y ↦ (PMF.pure y).map (Fintype.equivFin Y))

private lemma publicCondenseSeq_indep_of_mem [Finite X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (xs : List X) :
    ∀ x ∈ xs, mutualInfo2 (binaryIndJoint (publicXU pXY (publicCondenseSeq pXY xs)) x) = 0 := by
  let _ := Fintype.ofFinite X
  induction xs using List.reverseRecOn with
  | nil => intro x hx; cases hx
  | append_singleton xs a ih =>
    intro x hx
    dsimp [publicCondenseSeq]; rw [List.foldl_concat]
    rw [(publicCondenseFinStep_eqs pXY _ a).2.2 x]
    rcases List.mem_append.1 hx with hxs | ha
    · exact publicCondenseStep_indep_of_indep pXY _ (ih x hxs)
    · rw [List.mem_singleton.1 ha]; exact publicCondenseStep_indep pXY _ _

/-- After condensing along any duplicate-free list `xs : List X`, the private variable $X$ is at
least `xs.length`-independent of the released variable $U$. -/
theorem isKIndependent_publicCondenseSeq [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {xs : List X} (hnodup : xs.Nodup) :
    IsKIndependent (publicXU pXY (publicCondenseSeq pXY xs)) xs.length := by
  rw [isKIndependent_def, ← List.toFinset_card_of_nodup hnodup, Finset.filter_congr_decidable]
  refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
  exact (mutualInfo2_binaryIndJoint_eq_zero_iff _ x).1
    (publicCondenseSeq_indep_of_mem pXY xs x (List.mem_toFinset.1 hx))

private lemma publicCondenseSeq_zero_leakage [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {xs : List X} (hnodup : xs.Nodup)
    (hlen : Fintype.card X - 1 ≤ xs.length) :
    mutualInfo2 (publicXU pXY (publicCondenseSeq pXY xs)) = 0 := by
  have hind := publicCondenseSeq_indep_of_mem pXY xs
  have hcard : Fintype.card X - 1 ≤ xs.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hnodup]
  refine mutualInfo2_eq_zero_of_forall_binaryInd fun x₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ xs.toFinset
  · exact hind x₀ (List.mem_toFinset.1 hx₀)
  · rw [mutualInfo2_binaryIndJoint_eq_zero_iff]; intro u
    have huniv : Finset.univ = insert x₀ xs.toFinset := by
      refine (Finset.eq_univ_of_card _ ?_).symm
      rw [Finset.card_insert_of_notMem hx₀]
      have hle := Finset.card_le_univ (insert x₀ xs.toFinset)
      rw [Finset.card_insert_of_notMem hx₀] at hle; omega
    have hsumU : pmfReal (jointSnd (publicXU pXY (publicCondenseSeq pXY xs))) u =
        pmfReal (publicXU pXY (publicCondenseSeq pXY xs)) (x₀, u) +
          ∑ x ∈ xs.toFinset, pmfReal (publicXU pXY (publicCondenseSeq pXY xs)) (x, u) := by
      rw [pmfReal_jointSnd, huniv, Finset.sum_insert hx₀]
    have hsumX : (1 : ℝ) = pmfReal (jointFst (publicXU pXY (publicCondenseSeq pXY xs))) x₀ +
        ∑ x ∈ xs.toFinset, pmfReal (jointFst (publicXU pXY (publicCondenseSeq pXY xs))) x := by
      rw [← sum_pmfReal_eq_one (jointFst (publicXU pXY (publicCondenseSeq pXY xs))),
        huniv, Finset.sum_insert hx₀]
    have hother : ∑ x ∈ xs.toFinset, pmfReal (publicXU pXY (publicCondenseSeq pXY xs)) (x, u) =
        (∑ x ∈ xs.toFinset, pmfReal (jointFst (publicXU pXY (publicCondenseSeq pXY xs))) x) *
          pmfReal (jointSnd (publicXU pXY (publicCondenseSeq pXY xs))) u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦
        (mutualInfo2_binaryIndJoint_eq_zero_iff _ x).1 (hind x (List.mem_toFinset.1 hx)) u
    rw [hother] at hsumU
    have hrem : ∑ x ∈ xs.toFinset,
        pmfReal (jointFst (publicXU pXY (publicCondenseSeq pXY xs))) x =
        1 - pmfReal (jointFst (publicXU pXY (publicCondenseSeq pXY xs))) x₀ := by linarith
    rw [hrem] at hsumU; nlinarith

/-- Finite set of achievable privacy-utility pairs generated by the prefixes of `xs : List X`,
together with the full-revelation endpoint $(I(X; Y), H(Y))$. -/
@[nolint defsWithUnderscore]
def prop3Points [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (xs : List X) : Finset (ℝ × ℝ) :=
  insert (mutualInfo2 pXY, entropy2 (jointSnd pXY))
    ((Finset.range (xs.length + 1)).image fun i ↦
      let W := publicCondenseSeq pXY (xs.take i)
      (mutualInfo2 (publicXU pXY W), mutualInfo2 (publicYU pXY W)))

/-- Achievability and stepwise privacy-utility bounds for iterative binary-indicator condensation
along any duplicate-free list `xs` of length $|\mathcal{X}| - 1$: every point of
`prop3Points pXY xs` and its upper concave envelope on $[0, I(X; Y)]$ are achievable, the stepwise
utility and leakage recurrences hold at each iteration, and the final channel satisfies
$I(X; U) = 0$ and $(H(Y) - (|\mathcal{X}| - 1))^+ \le I(Y; U) \le g_0(X, Y)$. -/
theorem prop3_achievable [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {xs : List X} (hnodup : xs.Nodup)
    (hlen : xs.length = Fintype.card X - 1) :
    (∀ P ∈ prop3Points pXY xs, IsPublicAchievable pXY P) ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) (mutualInfo2 pXY),
      IsPublicAchievable pXY (ε, upperConcaveEnvelope (prop3Points pXY xs) ε) ∧
      upperConcaveEnvelope (prop3Points pXY xs) ε ≤ publicTradeoff pXY ε) ∧
    (∀ i ≤ xs.length, posPart (entropy2 (jointSnd pXY) - (i : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (xs.take i)))) ∧
    (∀ (i : ℕ) (hi : i < xs.length),
      let W₀ := publicCondenseSeq pXY (xs.take i)
      let W₁ := publicCondenseSeq pXY (xs.take (i + 1))
      mutualInfo2 (publicYU pXY W₀) - 1 ≤ mutualInfo2 (publicYU pXY W₁) ∧
      mutualInfo2 (publicXU pXY W₁) ≤
        mutualInfo2 (publicXU pXY W₀) - mutualInfo2 (binaryIndJoint (publicXU pXY W₀) xs[i])) ∧
    mutualInfo2 (publicXU pXY (publicCondenseSeq pXY xs)) = 0 ∧
    posPart (entropy2 (jointSnd pXY) - ((Fintype.card X - 1 : ℕ) : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY xs)) ∧
    mutualInfo2 (publicYU pXY (publicCondenseSeq pXY xs)) ≤ publicTradeoff pXY 0 := by
  have hP_ach : ∀ P ∈ prop3Points pXY xs, IsPublicAchievable pXY P := fun P hP ↦ by
    rcases Finset.mem_insert.1 hP with rfl | hIm
    · exact rightmost_isPublicAchievable pXY
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hIm
      exact isPublicAchievable_of_channel pXY (publicCondenseSeq pXY (xs.take i))
  have hstep : ∀ (i : ℕ) (hi : i < xs.length),
      let W₀ := publicCondenseSeq pXY (xs.take i)
      let W₁ := publicCondenseSeq pXY (xs.take (i + 1))
      mutualInfo2 (publicYU pXY W₀) - 1 ≤ mutualInfo2 (publicYU pXY W₁) ∧
      mutualInfo2 (publicXU pXY W₁) ≤
        mutualInfo2 (publicXU pXY W₀) -
          mutualInfo2 (binaryIndJoint (publicXU pXY W₀) xs[i]) := fun i hi ↦ by
    dsimp only
    have htake : xs.take (i + 1) = xs.take i ++ [xs[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hW1 : publicCondenseSeq pXY (xs.take (i + 1)) =
        publicCondenseFinStep pXY (publicCondenseSeq pXY (xs.take i)) xs[i] := by
      dsimp [publicCondenseSeq]; rw [htake, List.foldl_concat]
    rw [hW1, (publicCondenseFinStep_eqs pXY _ _).1, (publicCondenseFinStep_eqs pXY _ _).2.1]
    exact ⟨publicCondenseStep_utility_ge pXY _ _, publicCondenseStep_leakage_le pXY _ _⟩
  have hutil : ∀ i ≤ xs.length, posPart (entropy2 (jointSnd pXY) - (i : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (xs.take i))) := fun i ↦ by
    induction i with
    | zero =>
      intro _
      have hid : mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (xs.take 0))) =
          entropy2 (jointSnd pXY) := by
        rw [List.take_zero, publicCondenseSeq, List.foldl_nil]
        have heq := (mutualInfo2_public_map_inj pXY (fun y : Y ↦ PMF.pure y)
          (Fintype.equivFin Y).injective).2
        have hYid : publicYU pXY (fun y : Y ↦ PMF.pure y) =
            (jointSnd pXY).map (fun y : Y ↦ (y, y)) := pmf_ext_real fun ⟨y₁, y₂⟩ ↦ by
          rw [pmfReal_publicYU, pmfReal_def (PMF.pure y₁), PMF.pure_apply]
          by_cases h : y₁ = y₂
          · subst h; rw [show (y₁, y₁) = (fun y : Y ↦ (y, y)) y₁ from rfl,
              pmfReal_map_inj _ (fun _ _ h' ↦ (Prod.mk.inj h').1)]; simp
          · have hne : y₂ ≠ y₁ := fun h' ↦ h h'.symm
            rw [pmfReal_map_not_mem _ fun ⟨y, h'⟩ ↦ h ((Prod.mk.inj h').1.symm.trans
              (Prod.mk.inj h').2), ite_eq_right hne]; simp
        have hF : jointFst ((jointSnd pXY).map fun y : Y ↦ (y, y)) = jointSnd pXY := by
          rw [jointFst_def, PMF.map_comp]; exact PMF.map_id _
        have hS : jointSnd ((jointSnd pXY).map fun y : Y ↦ (y, y)) = jointSnd pXY := by
          rw [jointSnd_def, PMF.map_comp]; exact PMF.map_id _
        rw [heq, hYid, mutualInfo2_def, hF, hS,
          entropy2_map_inj _ (fun _ _ h' ↦ (Prod.mk.inj h').1)]; ring
      rw [Nat.cast_zero, sub_zero, hid, posPart_def]
      exact max_le (entropy2_nonneg _) le_rfl
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := (hstep i hi).1
      rw [posPart_def] at h1 ⊢
      have hi_le : entropy2 (jointSnd pXY) - (i : ℝ) ≤
          mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (xs.take i))) :=
        (le_max_right _ _).trans h1
      exact max_le (mutualInfo2_nonneg _) (by push_cast; linarith)
  have hzero : mutualInfo2 (publicXU pXY (publicCondenseSeq pXY xs)) = 0 :=
    publicCondenseSeq_zero_leakage pXY hnodup (le_of_eq hlen.symm)
  have hfinal_u : posPart (entropy2 (jointSnd pXY) - ((Fintype.card X - 1 : ℕ) : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY xs)) := by
    have h := hutil xs.length le_rfl
    rwa [List.take_length, hlen] at h
  let P := prop3Points pXY xs
  have hne : P.Nonempty := ⟨(mutualInfo2 pXY, entropy2 (jointSnd pXY)), Finset.mem_insert_self _ _⟩
  let P_end : ℝ × ℝ :=
    (mutualInfo2 (publicXU pXY (publicCondenseSeq pXY (xs.take xs.length))),
     mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (xs.take xs.length))))
  have hP_end : P_end ∈ P := Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨xs.length, Finset.mem_range.2 (Nat.lt_succ_self _), rfl⟩)
  have hmin0 : (P.image Prod.fst).min' (hne.image Prod.fst) ≤ 0 := by
    have h0 : P_end.1 = 0 := by dsimp only [P_end]; rw [List.take_length, hzero]
    exact (Finset.min'_le (P.image Prod.fst) P_end.1
      (Finset.mem_image_of_mem Prod.fst hP_end)).trans_eq h0
  have hmaxI : mutualInfo2 pXY ≤ (P.image Prod.fst).max' (hne.image Prod.fst) :=
    Finset.le_max' (P.image Prod.fst) (mutualInfo2 pXY)
      (Finset.mem_image_of_mem Prod.fst (Finset.mem_insert_self _ _))
  exact ⟨hP_ach, fun ε hε ↦ upperConcaveEnvelope_publicAchievable pXY hne hP_ach
    ⟨hmin0.trans hε.1, hε.2.trans hmaxI⟩, hutil, hstep, hzero, hfinal_u,
    le_publicTradeoff (le_of_eq hzero)⟩

/-- Prefix constructor that greedily appends an uncondensed private realization maximizing
$I(\mathbf{1}_{X = x}; U_{k-1})$. -/
@[nolint defsWithUnderscore]
def alg4Prefix [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : ℕ → List X
  | 0 => []
  | k + 1 =>
    let prev := alg4Prefix pXY k
    let W := publicCondenseSeq pXY prev
    let rem : Finset X := Finset.univ \ prev.toFinset
    let xBest := if h : rem.Nonempty then
      (rem.exists_max_image (fun x ↦ mutualInfo2 (binaryIndJoint (publicXU pXY W) x)) h).choose
    else pXY.support_nonempty.some.1
    prev ++ [xBest]

/-- Greedy $(|\mathcal{X}| - 1)$-step realization schedule selecting at each step an uncondensed
realization $x \in \mathcal{X}$ maximizing $I(\mathbf{1}_{X = x}; U_{i-1})$. -/
@[nolint defsWithUnderscore]
def alg4List [Fintype X] [DecidableEq X] [Fintype Y] (pXY : PMF (X × Y)) : List X :=
  alg4Prefix pXY (Fintype.card X - 1)

private lemma alg4Prefix_spec [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) (k : ℕ) (hk : k ≤ Fintype.card X - 1) :
    (alg4Prefix pXY k).length = k ∧ (alg4Prefix pXY k).Nodup := by
  induction k with
  | zero => simp [alg4Prefix]
  | succ k ih =>
    obtain ⟨hlen, hnd⟩ := ih (Nat.le_of_succ_le hk)
    dsimp [alg4Prefix]
    let rem : Finset X := Finset.univ \ (alg4Prefix pXY k).toFinset
    have hrem : rem.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
      have hcard := Finset.card_le_card hem
      rw [Finset.card_univ, List.toFinset_card_of_nodup hnd, hlen] at hcard; omega
    let xBest := if h : rem.Nonempty then
      (rem.exists_max_image (fun x ↦ mutualInfo2 (binaryIndJoint
        (publicXU pXY (publicCondenseSeq pXY (alg4Prefix pXY k))) x)) h).choose
      else pXY.support_nonempty.some.1
    have hx_mem : xBest ∈ rem := by
      dsimp [xBest]; rw [dite_eq_left hrem]
      exact (rem.exists_max_image _ hrem).choose_spec.1
    have hx_not : xBest ∉ alg4Prefix pXY k := fun hm ↦
      (Finset.mem_sdiff.1 hx_mem).2 (List.mem_toFinset.2 hm)
    refine ⟨by simp [hlen], List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb heq ↦
      hx_not (by have hba : b = xBest := List.mem_singleton.1 hb; rw [hba] at heq; rwa [← heq])⟩⟩

/-- Union $\mathcal{P} = \bigcup_S \mathcal{P}_S \cup \{(I(X; Y), H(Y))\}$ of all privacy-utility
points generated across every ordered $(|\mathcal{X}| - 1)$-tuple $S$ of distinct realizations of
$X$, together with the full-revelation endpoint. -/
@[nolint defsWithUnderscore]
def prop3AllPoints [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) : Finset (ℝ × ℝ) :=
  insert (mutualInfo2 pXY, entropy2 (jointSnd pXY))
    (((Finset.univ : Finset (Fin (Fintype.card X - 1) → X)).filter Function.Injective).biUnion
      fun f ↦ prop3Points pXY (List.ofFn f))

/-- Inclusion $\mathcal{P}_S \subseteq \mathcal{P}$ of `prop3Points pXY xs` inside
`prop3AllPoints pXY` for every duplicate-free list `xs` of length $|\mathcal{X}| - 1$. -/
lemma prop3Points_subset_prop3AllPoints [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) {xs : List X} (hnodup : xs.Nodup)
    (hlen : xs.length = Fintype.card X - 1) :
    prop3Points pXY xs ⊆ prop3AllPoints pXY := fun P hP ↦ by
  let f : Fin (Fintype.card X - 1) → X := fun i ↦ xs[i.1]'(by omega)
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 hij)
  have hof : List.ofFn f = xs :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [f]
  rw [← hof] at hP
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
    ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ f, hf_inj⟩, hP⟩)

/-- Achievability and trade-off lower bound for the full condensation union `prop3AllPoints pXY`:
every point $P \in \mathcal{P}$ is achievable under public observation, and for every
$\epsilon \in [0, I(X; Y)]$, $(\epsilon, \mathrm{uce}_{[\mathcal{P}]}(\epsilon))$ is achievable with
$\mathrm{uce}_{[\mathcal{P}]}(\epsilon) \le g_\epsilon(X, Y)$. -/
theorem prop3AllPoints_achievable [Fintype X] [DecidableEq X] [Fintype Y]
    (pXY : PMF (X × Y)) :
    (∀ P ∈ prop3AllPoints pXY, IsPublicAchievable pXY P) ∧
    ∀ ε ∈ Set.Icc (0 : ℝ) (mutualInfo2 pXY),
      IsPublicAchievable pXY (ε, upperConcaveEnvelope (prop3AllPoints pXY) ε) ∧
      upperConcaveEnvelope (prop3AllPoints pXY) ε ≤ publicTradeoff pXY ε := by
  let Pall := prop3AllPoints pXY
  have hAll_ach : ∀ P ∈ Pall, IsPublicAchievable pXY P := fun P hP ↦ by
    rcases Finset.mem_insert.1 hP with rfl | hU
    · exact rightmost_isPublicAchievable pXY
    · obtain ⟨f, hf, hPf⟩ := Finset.mem_biUnion.1 hU
      have hfn : (List.ofFn f).Nodup := List.nodup_ofFn.2 (Finset.mem_filter.1 hf).2
      exact (prop3_achievable pXY hfn List.length_ofFn).1 P hPf
  have hne : Pall.Nonempty :=
    ⟨(mutualInfo2 pXY, entropy2 (jointSnd pXY)), Finset.mem_insert_self _ _⟩
  obtain ⟨hlen, hnd⟩ := alg4Prefix_spec pXY (Fintype.card X - 1) le_rfl
  have hsub : prop3Points pXY (alg4List pXY) ⊆ Pall :=
    prop3Points_subset_prop3AllPoints pXY hnd hlen
  have hzero : mutualInfo2 (publicXU pXY (publicCondenseSeq pXY (alg4List pXY))) = 0 :=
    (prop3_achievable pXY hnd hlen).2.2.2.2.1
  let P_end : ℝ × ℝ :=
    (mutualInfo2 (publicXU pXY (publicCondenseSeq pXY ((alg4List pXY).take (alg4List pXY).length))),
     mutualInfo2 (publicYU pXY (publicCondenseSeq pXY ((alg4List pXY).take (alg4List pXY).length))))
  have hP_end : P_end ∈ Pall := hsub (Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨(alg4List pXY).length, Finset.mem_range.2 (Nat.lt_succ_self _), rfl⟩))
  have hmin0 : (Pall.image Prod.fst).min' (hne.image Prod.fst) ≤ 0 := by
    have h0 : P_end.1 = 0 := by dsimp only [P_end]; rw [List.take_length, hzero]
    exact (Finset.min'_le (Pall.image Prod.fst) P_end.1
      (Finset.mem_image_of_mem Prod.fst hP_end)).trans_eq h0
  have hmaxI : mutualInfo2 pXY ≤ (Pall.image Prod.fst).max' (hne.image Prod.fst) :=
    Finset.le_max' (Pall.image Prod.fst) (mutualInfo2 pXY)
      (Finset.mem_image_of_mem Prod.fst (Finset.mem_insert_self _ _))
  exact ⟨hAll_ach, fun ε hε ↦ upperConcaveEnvelope_publicAchievable pXY hne hAll_ach
    ⟨hmin0.trans hε.1, hε.2.trans hmaxI⟩⟩

/-- Achievability and trade-off lower bounds for the greedy condensation schedule `alg4List pXY`,
terminating in $|\mathcal{X}| - 1$ steps with $I(X; U) = 0$ and
$(H(Y) - (|\mathcal{X}| - 1))^+ \le I(Y; U) \le g_0(X, Y)$. -/
theorem alg4_achievable [Fintype X] [DecidableEq X] [Fintype Y] (pXY : PMF (X × Y)) :
    (∀ P ∈ prop3Points pXY (alg4List pXY), IsPublicAchievable pXY P) ∧
    (∀ ε ∈ Set.Icc (0 : ℝ) (mutualInfo2 pXY),
      IsPublicAchievable pXY (ε, upperConcaveEnvelope (prop3Points pXY (alg4List pXY)) ε) ∧
      upperConcaveEnvelope (prop3Points pXY (alg4List pXY)) ε ≤ publicTradeoff pXY ε) ∧
    (∀ i ≤ (alg4List pXY).length, posPart (entropy2 (jointSnd pXY) - (i : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY ((alg4List pXY).take i)))) ∧
    mutualInfo2 (publicXU pXY (publicCondenseSeq pXY (alg4List pXY))) = 0 ∧
    posPart (entropy2 (jointSnd pXY) - ((Fintype.card X - 1 : ℕ) : ℝ)) ≤
      mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (alg4List pXY))) ∧
    mutualInfo2 (publicYU pXY (publicCondenseSeq pXY (alg4List pXY))) ≤ publicTradeoff pXY 0 := by
  obtain ⟨hlen, hnd⟩ := alg4Prefix_spec pXY (Fintype.card X - 1) le_rfl
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := prop3_achievable pXY hnd hlen
  exact ⟨h1, h2, h3, h5, h6, h7⟩

end Prop3AndAlg4

end Papers.arxiv_2301_11754
