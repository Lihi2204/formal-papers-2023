module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01728.Subcubes

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Uniform.Permutation

/-!
# Randomly Twisted Hypercubes: Subcube Marginals and Quasirandomness Probability Bounds

Probabilistic layer for Aragão, Collares, Dahia, and Marciano,
*The diameter of randomly twisted hypercubes* (`main.tex`,
Section 2, lines 151–237).

## Main declarations

* **Support-restricted probability monotonicity**:
  `Papers.arxiv_2306_01728.eventProb_inter_support`,
  `Papers.arxiv_2306_01728.eventProb_mono_of_support`.
* **Subcube marginal distribution**:
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.map_subcubeGraph`.
* **Random-matching hypergeometric disjointness bounds**:
  `Papers.arxiv_2306_01728.toMeasure_uniformFintype_perm`,
  `Papers.arxiv_2306_01728.eventProb_uniformFintype_perm_disjoint_le`,
  `Papers.arxiv_2306_01728.eventProb_uniformFintype_perm_disjoint_symm_le`.
* **Pairwise bad-event and union-bound quasirandomness estimates**:
  `Papers.arxiv_2306_01728.pairGoodEvent`,
  `Papers.arxiv_2306_01728.pairGoodEvent_def`,
  `Papers.arxiv_2306_01728.mem_pairGoodEvent_iff`,
  `Papers.arxiv_2306_01728.compl_quasirandomEvent_subset_biUnion`,
  `Papers.arxiv_2306_01728.pairGoodEvent_subcubeGraph`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_pairGoodEvent_top_le`,
  `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le_of_bounds`.

## Source correspondence

* `main.tex` (Section 2, lines 151–237):
  * Induced subcubes of $\mathbf{G}_n$ follow $\mathbf{G}_m$ (lines 152–153):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.map_subcubeGraph`.
  * Per-pair bad event $A(u, v)$ and its hypergeometric zero-intersection bound in top
    dimension (lines 220–231): `Papers.arxiv_2306_01728.pairGoodEvent`,
    `Papers.arxiv_2306_01728.eventProb_uniformFintype_perm_disjoint_le`,
    `Papers.arxiv_2306_01728.eventProb_uniformFintype_perm_disjoint_symm_le`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_pairGoodEvent_top_le`.
  * Reduction to subcube $\mathbf{G}_k$ and union bound over pairs with $\alpha(u, v) = k$
    (lines 221, 232–235): `Papers.arxiv_2306_01728.compl_quasirandomEvent_subset_biUnion`,
    `Papers.arxiv_2306_01728.pairGoodEvent_subcubeGraph`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le_of_bounds`.
-/

public section

namespace Papers.arxiv_2306_01728

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Support-restricted monotonicity for `eventProb` -/

section SupportMono

/-- Intersecting an event with `p.support` preserves `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_inter_support {α : Type*} (p : PMF α) (s : Set α) :
    eventProb p (s ∩ p.support) = eventProb p s := by
  rw [eventProb_def, eventProb_def, p.toOuterMeasure_apply, p.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases has : a ∈ s <;> simp [ha, has]
  · have hpa : p a = 0 := (p.apply_eq_zero_iff a).mpr ha
    by_cases has : a ∈ s <;> simp [ha, has, hpa]

/-- Support-restricted monotonicity for `Papers.arxiv_2306_01728.eventProb`. -/
theorem eventProb_mono_of_support {α : Type*} (p : PMF α) {s t : Set α}
    (hst : s ∩ p.support ⊆ t) : eventProb p s ≤ eventProb p t := by
  rw [← eventProb_inter_support p s]
  exact eventProb_mono p hst

end SupportMono

/-! ### Subcube marginal distribution -/

section SubcubeMarginal

/-- Any `m`-dimensional subcube of a random twisted hypercube `μ n` (`m ≤ n`) has marginal
distribution `μ m`. -/
theorem IsTwistedHypercubeSeq.map_subcubeGraph
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {m n : ℕ} (hmn : m ≤ n) (u : Fin n → Bool) :
    (μ n).map (fun G ↦ subcubeGraph G hmn u) = μ m := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    simp_rw [subcubeGraph_le_self]
    exact PMF.map_id _
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp_rw [subcubeGraph_le_self]
      exact PMF.map_id _
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      obtain ⟨ν, hfst, hsnd, hstep⟩ := hμ.exists_step n
      rw [hstep]
      cases hu : u (Fin.last n)
      · have hleft :
            (twistedStepPMF ν).map (fun G ↦ subcubeGraph G hmn u) =
              ((twistedStepPMF ν).map leftHalfGraph).map
                (fun G₀ ↦ subcubeGraph G₀ hmn' (Fin.init u)) := by
          rw [twistedStepPMF_map, PMF.map_comp, twistedStepPMF_map]
          refine congrArg (ν.bind ·) (funext fun p ↦
            congrArg ((PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map ·) ?_)
          funext π
          simp [subcubeGraph_twistJoin_false hmn' hmn p.1 p.2 π hu]
        rw [hleft, leftHalfGraph_map_twistedStepPMF, hfst, ih hmn' (Fin.init u)]
      · have hright :
            (twistedStepPMF ν).map (fun G ↦ subcubeGraph G hmn u) =
              ((twistedStepPMF ν).map rightHalfGraph).map
                (fun G₁ ↦ subcubeGraph G₁ hmn' (Fin.init u)) := by
          rw [twistedStepPMF_map, PMF.map_comp, twistedStepPMF_map]
          refine congrArg (ν.bind ·) (funext fun p ↦
            congrArg ((PMF.uniformFintype (Equiv.Perm (Fin n → Bool))).map ·) ?_)
          funext π
          simp [subcubeGraph_twistJoin_true hmn' hmn p.1 p.2 π hu]
        rw [hright, rightHalfGraph_map_twistedStepPMF, hsnd, ih hmn' (Fin.init u)]

end SubcubeMarginal

/-! ### Hypergeometric disjointness bounds under `PMF.uniformFintype` -/

section UniformPermDisjoint

/-- Under the discrete (`⊤`) measurable space,
`(PMF.uniformFintype (Equiv.Perm (Fin m → Bool))).toMeasure` agrees with the uniform counting
measure on `Equiv.Perm (Fin m → Bool)`. -/
theorem toMeasure_uniformFintype_perm (m : ℕ) :
    @PMF.toMeasure (Equiv.Perm (Fin m → Bool)) ⊤
        (PMF.uniformFintype (Equiv.Perm (Fin m → Bool))) =
      @ProbabilityTheory.uniformOn (Equiv.Perm (Fin m → Bool)) ⊤ Set.univ := by
  let _ : MeasurableSpace (Equiv.Perm (Fin m → Bool)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin m → Bool)) := ⟨fun _ ↦ trivial⟩
  apply Measure.ext_of_singleton
  intro π
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton π), PMF.uniformFintype_apply,
    ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

/-- Under a uniformly random permutation `π` of `Fin m → Bool`, the probability that `π(A)` and
`B` are disjoint is at most `exp (-|A| * |B| / 2 ^ m)`. -/
theorem eventProb_uniformFintype_perm_disjoint_le (m : ℕ) (A B : Finset (Fin m → Bool)) :
    eventProb (PMF.uniformFintype (Equiv.Perm (Fin m → Bool)))
        {π | Disjoint (A.map π.toEmbedding) B} ≤
      Real.exp (-((A.card : ℝ) * B.card / (2 : ℝ) ^ m)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin m → Bool)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin m → Bool)) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Finset (Fin m → Bool)) := ⊤
  have _ : MeasurableSingletonClass (Finset (Fin m → Bool)) := ⟨fun _ ↦ trivial⟩
  let f : Equiv.Perm (Fin m → Bool) → Finset (Fin m → Bool) := fun π ↦ A.map π.toEmbedding
  let g : Finset (Fin m → Bool) → ℕ := fun U ↦ (U ∩ B).card
  have hf_meas : Measurable f := fun _ _ ↦ trivial
  have hg_meas : Measurable g := fun _ _ ↦ trivial
  have hpre : {π : Equiv.Perm (Fin m → Bool) | Disjoint (A.map π.toEmbedding) B} =
      (g ∘ f) ⁻¹' {k : ℕ | (k : ℝ) ≤ 0} := by
    ext π
    simp [f, g, Finset.disjoint_iff_inter_eq_empty]
  have hpow :
      Set.powersetCard (Fin m → Bool) A.card =
        ((Finset.univ.powersetCard A.card : Finset (Finset (Fin m → Bool))) :
          Set (Finset (Fin m → Bool))) := by
    ext U
    simp
  have hlaw : (uniformOn (Set.univ : Set (Equiv.Perm (Fin m → Bool)))).map (g ∘ f) =
      TauCeti.Probability.hypergeometricMeasure (2 ^ m) B.card A.card := by
    rw [← Measure.map_map hg_meas hf_meas, Finset.map_uniformOn_perm A, hpow,
      Finset.map_card_inter_uniformOn_powersetCard (Finset.univ : Finset (Fin m → Bool)) B A.card]
    simp [Fintype.card_bool, Fintype.card_fin]
  have hA : A.card ≤ 2 ^ m :=
    (Finset.card_le_univ A).trans_eq (by simp [Fintype.card_bool])
  have hB : B.card ≤ 2 ^ m :=
    (Finset.card_le_univ B).trans_eq (by simp [Fintype.card_bool])
  have hprob : eventProb (PMF.uniformFintype (Equiv.Perm (Fin m → Bool)))
        {π | Disjoint (A.map π.toEmbedding) B} =
      (TauCeti.Probability.hypergeometricMeasure (2 ^ m) B.card A.card).real
        {k : ℕ | (k : ℝ) ≤ 0} := by
    rw [eventProb_def, ← PMF.toMeasure_apply_eq_toOuterMeasure, toMeasure_uniformFintype_perm m,
      ← measureReal_def, hpre,
      ← map_measureReal_apply (hg_meas.comp hf_meas) MeasurableSet.of_discrete, hlaw]
  rw [hprob]
  refine (TauCeti.Probability.hypergeometricMeasure_real_le_zero_le_exp_neg hB hA).trans_eq ?_
  congr 1
  push_cast
  ring

/-- Inverse-permutation version of
`Papers.arxiv_2306_01728.eventProb_uniformFintype_perm_disjoint_le`:
`Disjoint (A.map π.symm.toEmbedding) B` occurs with probability at most
`exp (-|A| * |B| / 2 ^ m)`. -/
theorem eventProb_uniformFintype_perm_disjoint_symm_le (m : ℕ) (A B : Finset (Fin m → Bool)) :
    eventProb (PMF.uniformFintype (Equiv.Perm (Fin m → Bool)))
        {π | Disjoint (A.map π.symm.toEmbedding) B} ≤
      Real.exp (-((A.card : ℝ) * B.card / (2 : ℝ) ^ m)) := by
  have heq : {π : Equiv.Perm (Fin m → Bool) | Disjoint (A.map π.symm.toEmbedding) B} =
      {π : Equiv.Perm (Fin m → Bool) | Disjoint (B.map π.toEmbedding) A} := by
    ext π
    simp only [Set.mem_ofPred_eq, Finset.disjoint_left, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro h _ ⟨b, hb, rfl⟩ ha
      exact h ⟨π b, ha, by simp⟩ hb
    · rintro h _ ⟨a, ha, rfl⟩ hb
      exact h ⟨π.symm a, hb, by simp⟩ ha
  rw [heq]
  refine (eventProb_uniformFintype_perm_disjoint_le m B A).trans_eq ?_
  congr 1
  ring

end UniformPermDisjoint

/-! ### Pairwise good event and quasirandomness probability bounds -/

section QuasirandomProb

/-- Good-pair condition for `(u, v)` at scale `k` and radius `t`: there exists `w` in the
`(k - 1)`-subcube around `u` within induced distance `t` of `u` such that
`α(η_k(w), v) ≤ k - (t - 2) * log₂ k`. -/
def pairGoodEvent {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (t : ℕ) (u v : Fin n → Bool) :
    Set (SimpleGraph (Fin n → Bool)) :=
  {G | ∃ w : subcubeVerts (k - 1) u,
    (G.induce (subcubeVerts (k - 1) u)).edist ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
    (maxDiffCoord (flipPartner G
        ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
      (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k}

/-- Definitional expansion of `Papers.arxiv_2306_01728.pairGoodEvent`. -/
theorem pairGoodEvent_def {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (t : ℕ) (u v : Fin n → Bool) :
    pairGoodEvent hk0 hkn t u v =
      {G | ∃ w : subcubeVerts (k - 1) u,
        (G.induce (subcubeVerts (k - 1) u)).edist
          ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
        (maxDiffCoord (flipPartner G
            ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
          (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k} := (rfl)

/-- Membership characterization of `Papers.arxiv_2306_01728.pairGoodEvent`. -/
@[simp, grind =] theorem mem_pairGoodEvent_iff {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    (t : ℕ) (u v : Fin n → Bool) {G : SimpleGraph (Fin n → Bool)} :
    G ∈ pairGoodEvent hk0 hkn t u v ↔
      ∃ w : subcubeVerts (k - 1) u,
        (G.induce (subcubeVerts (k - 1) u)).edist
          ⟨u, self_mem_subcubeVerts (k - 1) u⟩ w ≤ (t : ℕ∞) ∧
        (maxDiffCoord (flipPartner G
            ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩ w.1) v : ℝ) ≤
          (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k := Iff.rfl

/-- Decomposing the failure of `quasirandomEvent n k t` into the finite union of pairwise bad
events over pairs `(u, v)` with `maxDiffCoord u v = k`. -/
theorem compl_quasirandomEvent_subset_biUnion {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (t : ℕ) :
    (quasirandomEvent n k t)ᶜ ⊆
      ⋃ p ∈ Finset.univ.filter
          (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ maxDiffCoord p.1 p.2 = k),
        (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ := by
  intro G hG
  rw [Set.mem_compl_iff, mem_quasirandomEvent_iff_of_pos_le hk0 hkn] at hG
  push Not at hG
  obtain ⟨u, v, huv, hbad⟩ := hG
  refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩) ?_
  simpa [mem_pairGoodEvent_iff] using hbad

/-- Lifting `pairGoodEvent` from the `k`-dimensional subcube `subcubeGraph G hkn u` back to `G`
whenever `G` is a twisted hypercube and `maxDiffCoord u v = k`. -/
theorem pairGoodEvent_subcubeGraph {n k t : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G)
    {u v : Fin n → Bool} (huv : maxDiffCoord u v = k)
    (hsub : subcubeGraph G hkn u ∈
      pairGoodEvent hk0 le_rfl t (subcubeProj hkn u) (subcubeProj hkn v)) :
    G ∈ pairGoodEvent hk0 hkn t u v := by
  rw [mem_pairGoodEvent_iff] at hsub ⊢
  obtain ⟨w, hdist, halpha⟩ := hsub
  have hw_mem : subcubeEmbed hkn u w.1 ∈ subcubeVerts (k - 1) u := by
    rw [mem_subcubeVerts_iff]
    intro i hi
    by_cases hik : i.1 < k
    · rw [subcubeEmbed_apply_lt hkn u w.1 hik]
      have hw_eq :=
        (mem_subcubeVerts_iff (k - 1) (subcubeProj hkn u) w.1).mp w.2 ⟨i.1, hik⟩ hi
      rw [subcubeProj_apply] at hw_eq
      exact hw_eq
    · exact subcubeEmbed_apply_ge hkn u w.1 (Nat.not_lt.mp hik)
  refine ⟨⟨subcubeEmbed hkn u w.1, hw_mem⟩, ?_, ?_⟩
  · have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    have hk1n : k - 1 ≤ n := hk1.trans hkn
    let e₁ := subcubeIsoInduce (subcubeGraph G hkn u) hk1 (subcubeProj hkn u)
    let e₂ := subcubeIsoInduce G hk1n u
    have hu_emb : subcubeEmbed hkn u (subcubeProj hkn u) = u :=
      subcubeEmbed_subcubeProj_of_mem hkn (self_mem_subcubeVerts k u)
    have hgraph :
        subcubeGraph (subcubeGraph G hkn u) hk1 (subcubeProj hkn u) = subcubeGraph G hk1n u := by
      rw [subcubeGraph_subcubeEmbed G hk1 hkn u (subcubeProj hkn u), hu_emb]
    have hproj : subcubeProj hk1 (subcubeProj hkn u) = subcubeProj hk1n u := by
      ext i; simp only [subcubeProj_apply]; rfl
    have hleft_eq :
        e₁.symm ⟨subcubeProj hkn u, self_mem_subcubeVerts (k - 1) (subcubeProj hkn u)⟩ =
          e₂.symm ⟨u, self_mem_subcubeVerts (k - 1) u⟩ := by
      simp [e₁, e₂, hproj]
    have hright_eq : e₁.symm w = e₂.symm ⟨subcubeEmbed hkn u w.1, hw_mem⟩ := by
      ext i
      simp only [e₁, e₂, subcubeIsoInduce_symm_apply, subcubeProj_apply]
      rw [subcubeEmbed_apply_lt hkn u w.1 (lt_of_lt_of_le i.isLt hk1)]
      rfl
    have hed₁ :
        ((subcubeGraph G hkn u).induce (subcubeVerts (k - 1) (subcubeProj hkn u))).edist
            ⟨subcubeProj hkn u, self_mem_subcubeVerts (k - 1) (subcubeProj hkn u)⟩ w =
          (subcubeGraph (subcubeGraph G hkn u) hk1 (subcubeProj hkn u)).edist
            (e₁.symm ⟨subcubeProj hkn u, self_mem_subcubeVerts (k - 1) (subcubeProj hkn u)⟩)
            (e₁.symm w) :=
      (e₁.symm.edist_eq _ _).symm
    have hed₂ :
        (G.induce (subcubeVerts (k - 1) u)).edist
            ⟨u, self_mem_subcubeVerts (k - 1) u⟩ ⟨subcubeEmbed hkn u w.1, hw_mem⟩ =
          (subcubeGraph G hk1n u).edist
            (e₂.symm ⟨u, self_mem_subcubeVerts (k - 1) u⟩)
            (e₂.symm ⟨subcubeEmbed hkn u w.1, hw_mem⟩) :=
      (e₂.symm.edist_eq _ _).symm
    rw [hed₂, ← hleft_eq, ← hright_eq, ← hgraph, ← hed₁]
    exact hdist
  · have hv_mem : v ∈ subcubeVerts k u :=
      (mem_subcubeVerts_iff_maxDiffCoord_le k u v).mpr (by rw [maxDiffCoord_comm, huv])
    have hv_emb : subcubeEmbed hkn u (subcubeProj hkn v) = v :=
      subcubeEmbed_subcubeProj_of_mem hkn hv_mem
    have hflip :=
      subcubeEmbed_flipPartner hG hkn u
        ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) le_rfl⟩ w.1
    change subcubeEmbed hkn u
        (flipPartner (subcubeGraph G hkn u)
          ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) le_rfl⟩ w.1) =
        flipPartner G ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hkn⟩
          (subcubeEmbed hkn u w.1) at hflip
    rw [← hflip, ← hv_emb, maxDiffCoord_subcubeEmbed]
    exact halpha

private theorem subcubeEmbed_succ_eq_snoc {m : ℕ} (u : Fin (m + 1) → Bool) (x : Fin m → Bool) :
    subcubeEmbed (Nat.le_succ m) u x = Fin.snoc x (u (Fin.last m)) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, subcubeEmbed_apply_ge (Nat.le_succ m) u x (by simp)]
  | cast i₀ =>
    rw [Fin.snoc_castSucc, subcubeEmbed_apply_lt (Nat.le_succ m) u x i₀.isLt]
    rfl

private theorem snoc_init_eq_of_last {m : ℕ} (u : Fin (m + 1) → Bool) {b : Bool}
    (hu : u (Fin.last m) = b) : Fin.snoc (Fin.init u) b = u := by
  rw [← hu, Fin.snoc_init_self]

/-- Top-dimension pairwise bad-event bound (`main.tex` lines 220–231): for any `u, v` differing at
the top coordinate `m + 1`, given deterministic lower bounds `a` on closed `t`-balls in `G₀`/`G₁`
and `b` on the target `maxDiffCoord` ball in `Fin m → Bool`, the bad event has probability at most
`exp (-a * b / 2 ^ m)`. -/
theorem IsTwistedHypercubeSeq.eventProb_compl_pairGoodEvent_top_le
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {m t : ℕ} {u v : Fin (m + 1) → Bool} (huv : maxDiffCoord u v = m + 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ (G' : SimpleGraph (Fin m → Bool)) (x : Fin m → Bool),
      IsTwistedHypercube G' → a ≤ ((metricBall G' x t).ncard : ℝ))
    (hb : ∀ y : Fin m → Bool,
      b ≤ ((Finset.univ.filter fun z : Fin m → Bool ↦
        (maxDiffCoord z y : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) - ((t : ℝ) - 2) * Real.logb 2 (m + 1)).card : ℝ)) :
    eventProb (μ (m + 1)) (pairGoodEvent (Nat.succ_pos m) le_rfl t u v)ᶜ ≤
      Real.exp (-(a * b / (2 : ℝ) ^ m)) := by
  classical
  have hlast_ne : u (Fin.last m) ≠ v (Fin.last m) :=
    ne_of_succ_val_eq_maxDiffCoord (by simpa [Fin.val_last] using huv.symm)
  obtain ⟨ν, hfst, hsnd, hstep⟩ := hμ.exists_step m
  rw [hstep, twistedStepPMF_def]
  refine eventProb_bind_le ν _ _ (Real.exp_pos _).le fun p hp ↦ ?_
  rw [eventProb_map]
  have hp1 : IsTwistedHypercube p.1 :=
    hμ.isTwistedHypercube_of_mem_support m p.1
      (hfst ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩)
  have hp2 : IsTwistedHypercube p.2 :=
    hμ.isTwistedHypercube_of_mem_support m p.2
      (hsnd ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨p, hp, rfl⟩)
  let B₀ : Finset (Fin m → Bool) :=
    Finset.univ.filter fun z : Fin m → Bool ↦
      (maxDiffCoord z (Fin.init v) : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) - ((t : ℝ) - 2) * Real.logb 2 (m + 1)
  have hb_card : b ≤ (B₀.card : ℝ) := hb (Fin.init v)
  cases hu : u (Fin.last m)
  · have hv : v (Fin.last m) = true := by
      cases hv' : v (Fin.last m)
      · exact absurd (hu.trans hv'.symm) hlast_ne
      · rfl
    have hv_snoc : Fin.snoc (Fin.init v) true = v := snoc_init_eq_of_last v hv
    let A₀ : Finset (Fin m → Bool) := (Set.toFinite (metricBall p.1 (Fin.init u) t)).toFinset
    have ha_card : a ≤ (A₀.card : ℝ) := by
      have hnc : A₀.card = (metricBall p.1 (Fin.init u) t).ncard := by
        rw [← Set.ncard_eq_toFinset_card]
      simpa [hnc] using ha p.1 (Fin.init u) hp1
    have hsub :
        (fun π : Equiv.Perm (Fin m → Bool) ↦ twistJoin p.1 p.2 π) ⁻¹'
            (pairGoodEvent (Nat.succ_pos m) le_rfl t u v)ᶜ ⊆
          {π | Disjoint (A₀.map π.toEmbedding) B₀} := by
      intro π hπ
      rw [Set.mem_preimage, Set.mem_compl_iff, mem_pairGoodEvent_iff] at hπ
      rw [Set.mem_ofPred_eq, Finset.disjoint_left]
      rintro z hz_map hz_B
      rw [Finset.mem_map] at hz_map
      obtain ⟨x, hxA, rfl⟩ := hz_map
      have hx_ball : x ∈ metricBall p.1 (Fin.init u) t := by
        simpa [A₀] using hxA
      let G := twistJoin p.1 p.2 π
      let e := subcubeIsoInduce G (Nat.le_succ m) u
      have hsub_eq : subcubeGraph G (Nat.le_succ m) u = p.1 := by
        rw [subcubeGraph_twistJoin_false le_rfl (Nat.le_succ m) p.1 p.2 π hu,
          subcubeGraph_le_self]
      have hu_emb : e (Fin.init u) = ⟨u, self_mem_subcubeVerts m u⟩ := by
        ext i
        dsimp only [e]
        rw [subcubeIsoInduce_apply]
        dsimp only
        rw [subcubeEmbed_succ_eq_snoc, Fin.snoc_init_self]
      have hdist_p1 : p.1.edist (Fin.init u) x ≤ (t : ℕ∞) :=
        mem_metricBall_iff.mp hx_ball
      have hdist_ind :
          (G.induce (subcubeVerts m u)).edist ⟨u, self_mem_subcubeVerts m u⟩ (e x) ≤ (t : ℕ∞) := by
        rw [← hu_emb, e.edist_eq, hsub_eq]
        exact hdist_p1
      have hex_snoc : (e x).1 = Fin.snoc x false := by
        dsimp only [e]
        rw [subcubeIsoInduce_apply]
        dsimp only
        rw [subcubeEmbed_succ_eq_snoc, hu]
      have hflip_eq :
          flipPartner G ⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos m)
              Nat.zero_lt_one) le_rfl⟩ (e x).1 = Fin.snoc (π x) true := by
        have hidx : (⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos m)
            Nat.zero_lt_one) le_rfl⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
        rw [hidx, hex_snoc]
        exact flipPartner_twistJoin_last_false p.1 p.2 π x
      have halpha :
          (maxDiffCoord (flipPartner G ⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt
              (Nat.succ_pos m) Nat.zero_lt_one) le_rfl⟩ (e x).1) v : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) - ((t : ℝ) - 2) * Real.logb 2 (m + 1) := by
        rw [hflip_eq, ← hv_snoc, maxDiffCoord_snoc_same]
        exact (Finset.mem_filter.mp hz_B).2
      exact hπ ⟨e x, hdist_ind, by simpa [Nat.cast_add_one] using halpha⟩
    refine (eventProb_mono (PMF.uniformFintype (Equiv.Perm (Fin m → Bool))) hsub).trans ?_
    refine (eventProb_uniformFintype_perm_disjoint_le m A₀ B₀).trans ?_
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hab : a * b ≤ (A₀.card : ℝ) * B₀.card :=
      mul_le_mul ha_card hb_card hb0 (ha0.trans ha_card)
    exact div_le_div_of_nonneg_right hab (by positivity)
  · have hv : v (Fin.last m) = false := by
      cases hv' : v (Fin.last m)
      · rfl
      · exact absurd (hu.trans hv'.symm) hlast_ne
    have hv_snoc : Fin.snoc (Fin.init v) false = v := snoc_init_eq_of_last v hv
    let A₁ : Finset (Fin m → Bool) := (Set.toFinite (metricBall p.2 (Fin.init u) t)).toFinset
    have ha_card : a ≤ (A₁.card : ℝ) := by
      have hnc : A₁.card = (metricBall p.2 (Fin.init u) t).ncard := by
        rw [← Set.ncard_eq_toFinset_card]
      simpa [hnc] using ha p.2 (Fin.init u) hp2
    have hsub :
        (fun π : Equiv.Perm (Fin m → Bool) ↦ twistJoin p.1 p.2 π) ⁻¹'
            (pairGoodEvent (Nat.succ_pos m) le_rfl t u v)ᶜ ⊆
          {π | Disjoint (A₁.map π.symm.toEmbedding) B₀} := by
      intro π hπ
      rw [Set.mem_preimage, Set.mem_compl_iff, mem_pairGoodEvent_iff] at hπ
      rw [Set.mem_ofPred_eq, Finset.disjoint_left]
      rintro z hz_map hz_B
      rw [Finset.mem_map] at hz_map
      obtain ⟨x, hxA, rfl⟩ := hz_map
      have hx_ball : x ∈ metricBall p.2 (Fin.init u) t := by
        simpa [A₁] using hxA
      let G := twistJoin p.1 p.2 π
      let e := subcubeIsoInduce G (Nat.le_succ m) u
      have hsub_eq : subcubeGraph G (Nat.le_succ m) u = p.2 := by
        rw [subcubeGraph_twistJoin_true le_rfl (Nat.le_succ m) p.1 p.2 π hu,
          subcubeGraph_le_self]
      have hu_emb : e (Fin.init u) = ⟨u, self_mem_subcubeVerts m u⟩ := by
        ext i
        dsimp only [e]
        rw [subcubeIsoInduce_apply]
        dsimp only
        rw [subcubeEmbed_succ_eq_snoc, Fin.snoc_init_self]
      have hdist_p2 : p.2.edist (Fin.init u) x ≤ (t : ℕ∞) :=
        mem_metricBall_iff.mp hx_ball
      have hdist_ind :
          (G.induce (subcubeVerts m u)).edist ⟨u, self_mem_subcubeVerts m u⟩ (e x) ≤ (t : ℕ∞) := by
        rw [← hu_emb, e.edist_eq, hsub_eq]
        exact hdist_p2
      have hex_snoc : (e x).1 = Fin.snoc x true := by
        dsimp only [e]
        rw [subcubeIsoInduce_apply]
        dsimp only
        rw [subcubeEmbed_succ_eq_snoc, hu]
      have hflip_eq :
          flipPartner G ⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos m)
              Nat.zero_lt_one) le_rfl⟩ (e x).1 = Fin.snoc (π.symm x) false := by
        have hidx : (⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos m)
            Nat.zero_lt_one) le_rfl⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
        rw [hidx, hex_snoc]
        exact flipPartner_twistJoin_last_true p.1 p.2 π x
      have halpha :
          (maxDiffCoord (flipPartner G ⟨(m + 1) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt
              (Nat.succ_pos m) Nat.zero_lt_one) le_rfl⟩ (e x).1) v : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) - ((t : ℝ) - 2) * Real.logb 2 (m + 1) := by
        rw [hflip_eq, ← hv_snoc, maxDiffCoord_snoc_same]
        exact (Finset.mem_filter.mp hz_B).2
      exact hπ ⟨e x, hdist_ind, by simpa [Nat.cast_add_one] using halpha⟩
    refine (eventProb_mono (PMF.uniformFintype (Equiv.Perm (Fin m → Bool))) hsub).trans ?_
    refine (eventProb_uniformFintype_perm_disjoint_symm_le m A₁ B₀).trans ?_
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hab : a * b ≤ (A₁.card : ℝ) * B₀.card :=
      mul_le_mul ha_card hb_card hb0 (ha0.trans ha_card)
    exact div_le_div_of_nonneg_right hab (by positivity)

/-- General-dimension union bound (`main.tex` lines 232–235): for `0 < k ≤ n`, given deterministic
lower bounds `a` on closed `t`-balls in `(k - 1)`-dimensional twisted hypercubes and `b` on the
`maxDiffCoord` ball in `Fin (k - 1) → Bool`, the failure probability of `quasirandomEvent n k t`
is at most `2 ^ (2 * n) * exp (-a * b / 2 ^ (k - 1))`. -/
theorem IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le_of_bounds
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {n k t : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ (G' : SimpleGraph (Fin (k - 1) → Bool)) (x : Fin (k - 1) → Bool),
      IsTwistedHypercube G' → a ≤ ((metricBall G' x t).ncard : ℝ))
    (hb : ∀ y : Fin (k - 1) → Bool,
      b ≤ ((Finset.univ.filter fun z : Fin (k - 1) → Bool ↦
        (maxDiffCoord z y : ℝ) ≤ (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k).card : ℝ)) :
    eventProb (μ n) (quasirandomEvent n k t)ᶜ ≤
      (2 : ℝ) ^ (2 * n) * Real.exp (-(a * b / (2 : ℝ) ^ (k - 1))) := by
  classical
  let I : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter fun p ↦ maxDiffCoord p.1 p.2 = k
  have h1 :
      eventProb (μ n) (quasirandomEvent n k t)ᶜ ≤
        ∑ p ∈ I, eventProb (μ n) (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ :=
    (eventProb_mono (μ n) (compl_quasirandomEvent_subset_biUnion hk0 hkn t)).trans
      (eventProb_biUnion_finset_le (μ n) I _)
  have hpair : ∀ p ∈ I,
      eventProb (μ n) (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ ≤
        Real.exp (-(a * b / (2 : ℝ) ^ (k - 1))) := by
    intro p hp
    have huv : maxDiffCoord p.1 p.2 = k := (Finset.mem_filter.mp hp).2
    have hsub_supp :
        (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ ∩ (μ n).support ⊆
          (fun G ↦ subcubeGraph G hkn p.1) ⁻¹'
            (pairGoodEvent hk0 le_rfl t (subcubeProj hkn p.1) (subcubeProj hkn p.2))ᶜ := by
      rintro G ⟨hbad, hsupp⟩
      have hG : IsTwistedHypercube G := hμ.isTwistedHypercube_of_mem_support n G hsupp
      intro hgood
      exact hbad (pairGoodEvent_subcubeGraph hk0 hkn hG huv hgood)
    have hmap :
        eventProb (μ n) (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ ≤
          eventProb (μ k)
            (pairGoodEvent hk0 le_rfl t (subcubeProj hkn p.1) (subcubeProj hkn p.2))ᶜ := by
      refine (eventProb_mono_of_support (μ n) hsub_supp).trans_eq ?_
      rw [← eventProb_map, hμ.map_subcubeGraph hkn p.1]
    have hproj_diff : maxDiffCoord (subcubeProj hkn p.1) (subcubeProj hkn p.2) = k := by
      have hu_emb : subcubeEmbed hkn p.1 (subcubeProj hkn p.1) = p.1 :=
        subcubeEmbed_subcubeProj_of_mem hkn (self_mem_subcubeVerts k p.1)
      have hv_mem : p.2 ∈ subcubeVerts k p.1 :=
        (mem_subcubeVerts_iff_maxDiffCoord_le k p.1 p.2).mpr (by rw [maxDiffCoord_comm, huv])
      have hv_emb : subcubeEmbed hkn p.1 (subcubeProj hkn p.2) = p.2 :=
        subcubeEmbed_subcubeProj_of_mem hkn hv_mem
      rw [← maxDiffCoord_subcubeEmbed hkn p.1 (subcubeProj hkn p.1) (subcubeProj hkn p.2),
        hu_emb, hv_emb, huv]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    have hb' : ∀ y : Fin m → Bool,
        b ≤ ((Finset.univ.filter fun z : Fin m → Bool ↦
          (maxDiffCoord z y : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) - ((t : ℝ) - 2) * Real.logb 2 (m + 1)).card : ℝ) := by
      intro y
      simpa [Nat.cast_add_one] using hb y
    exact hmap.trans (hμ.eventProb_compl_pairGoodEvent_top_le hproj_diff ha0 hb0 ha hb')
  have hsum :
      ∑ p ∈ I, eventProb (μ n) (pairGoodEvent hk0 hkn t p.1 p.2)ᶜ ≤
        (I.card : ℝ) * Real.exp (-(a * b / (2 : ℝ) ^ (k - 1))) := by
    refine (Finset.sum_le_sum hpair).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I.card : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    have hle : I.card ≤ 2 ^ (2 * n) := by
      calc
        I.card ≤ (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).card :=
          Finset.card_le_univ I
        _ = 2 ^ n * 2 ^ n := by
          simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    exact_mod_cast hle
  exact (h1.trans hsum).trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

end QuasirandomProb

end Papers.arxiv_2306_01728
