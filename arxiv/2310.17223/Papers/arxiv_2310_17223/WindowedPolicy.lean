module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.ProblemFormulation

/-!
# Windowed MLE, Exploration Schedules, and WCC Control Policy

This module formalizes the windowed maximum likelihood estimator (`eq:ML`), exploration
schedules (`sampling`), and the Windowed Chernoff-CuSum (WCC) control policy `A*`
(`eq:Anstar`) from Section 4 (`sec:Chernoff_CuSum`, `paper.tex:497-537`). All results hold
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».windowLogLik`, `Papers.«arxiv-2310.17223».mleθ`: windowed
  log-likelihood and deterministic least-index MLE (`eq:ML`).
* `Papers.«arxiv-2310.17223».WindowExploreSet`, `Papers.«arxiv-2310.17223».periodicExploreSet`,
  `Papers.«arxiv-2310.17223».wccPolicy`: exploration schedules (`sampling`) and WCC policy `A*`.
-/

open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u v w

public section

namespace Papers.arxiv_2310_17223

/-! ### Helper measurability lemmas -/

section MeasurabilityHelpers

private lemma measurable_uncurry_of_discrete' {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α] {g : α → β → γ} (hg : ∀ a, Measurable (g a)) :
    Measurable (fun q : α × β ↦ g q.1 q.2) := fun s hs ↦ by
  rw [show (fun q : α × β ↦ g q.1 q.2) ⁻¹' s = ⋃ a : α, {a} ×ˢ (g a ⁻¹' s) by ext ⟨a, x⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.prod (hg a hs)

private lemma measurable_comp_discrete_pair' {Ω α β γ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [DiscreteMeasurableSpace α] {g : α → β → γ} (hg : ∀ a, Measurable (g a))
    {f₁ : Ω → α} {f₂ : Ω → β} (hf₁ : Measurable[mΩ] f₁) (hf₂ : Measurable[mΩ] f₂) :
    Measurable[mΩ] (fun ω ↦ g (f₁ ω) (f₂ ω)) := by
  let _ : MeasurableSpace Ω := mΩ; exact (measurable_uncurry_of_discrete' hg).comp (hf₁.prodMk hf₂)

private lemma measurable_finset_sum_wrt' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable[mΩ] (f i)) :
    Measurable[mΩ] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := mΩ; exact Finset.measurable_sum s hf

/-- Observation coordinate `obs m` is measurable with respect to `preRandSigma 𝓧 k` when
`1 ≤ k` and `m ≤ k`. -/
theorem measurable_obs_preRandSigma_of_le {𝓧 : Type u} [MeasurableSpace 𝓧]
    {m k : ℕ} (hmk : m ≤ k) (hk : 1 ≤ k) : Measurable[preRandSigma 𝓧 k] (obs m) := by
  cases k with
  | zero => omega
  | succ r =>
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · exact measurable_obs_preRandSigma r
    · rw [preRandSigma_succ]
      have hproj : obs (𝓧 := 𝓧) m = fun ω ↦ (frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) r ω
          ⟨m, Finset.mem_Iic.2 (Nat.lt_succ_iff.mp hlt)⟩).1 := by
        ext ω; rw [obs_apply, frestrictLe_apply]
      rw [hproj]
      exact measurable_fst.comp
        ((measurable_pi_apply _).comp (measurable_fst.comp (comap_measurable _)))

/-- Control action `A.act m` is measurable with respect to `preRandSigma 𝓧 k` when
`1 ≤ m ≤ k`. -/
theorem measurable_act_preRandSigma_of_le {𝓧 : Type u} {𝔸 : Type v}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (A : ControlPolicy 𝓧 𝔸) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    Measurable[preRandSigma 𝓧 k] (A.act m) := by
  cases k with
  | zero => omega
  | succ r =>
    rcases m with _ | _ | j
    · omega
    · rw [preRandSigma_succ, show A.act 1 = fun ω : PathSpace 𝓧 ↦ A.initAct (frestrictLe
          (π := fun _ : ℕ ↦ 𝓧 × ℝ) r ω ⟨0, Finset.mem_Iic.2 (Nat.zero_le r)⟩).2 from
          funext fun ω ↦ by rw [ControlPolicy.act_one, randVar_apply, frestrictLe_apply]]
      exact A.measurable_initAct.comp (measurable_snd.comp
        ((measurable_pi_apply _).comp (measurable_fst.comp (comap_measurable _))))
    · exact (A.measurable_act_add_two j).mono (((obsFiltration 𝓧).mono
        (by omega : j + 1 ≤ r)).trans (obsFiltration_le_preRandSigma_succ r)) le_rfl

end MeasurabilityHelpers

/-! ### Windowed log-likelihood and deterministic MLE (`eq:ML`) -/

section WindowedMLE

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private noncomputable def argMaxSet [Fintype Θ] (L : Θ → ℝ) : Finset (Fin (Fintype.card Θ)) := by
  classical
  exact Finset.univ.filter fun i ↦
    ∀ j : Fin (Fintype.card Θ),
      L ((Fintype.equivFin Θ).symm j) ≤ L ((Fintype.equivFin Θ).symm i)

private lemma argMaxSet_nonempty [Fintype Θ] [Nonempty Θ] (L : Θ → ℝ) :
    (argMaxSet L).Nonempty := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin (Fintype.card Θ) ↦ L ((Fintype.equivFin Θ).symm i)) Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

private noncomputable def argMaxTheta [Fintype Θ] [Nonempty Θ] (L : Θ → ℝ) : Θ :=
  (Fintype.equivFin Θ).symm ((argMaxSet L).min' (argMaxSet_nonempty L))

private lemma le_argMaxTheta [Fintype Θ] [Nonempty Θ] (L : Θ → ℝ) (ϑ : Θ) :
    L ϑ ≤ L (argMaxTheta L) := by
  classical
  simpa [argMaxTheta, argMaxSet] using
    (Finset.mem_filter.mp (Finset.min'_mem _ (argMaxSet_nonempty L))).2 (Fintype.equivFin Θ ϑ)

private lemma argMaxTheta_eq_iff [Fintype Θ] [Nonempty Θ] (L : Θ → ℝ) (ϑ : Θ) :
    argMaxTheta L = ϑ ↔
      (∀ k : Fin (Fintype.card Θ), L ((Fintype.equivFin Θ).symm k) ≤ L ϑ) ∧
      (∀ j : Fin (Fintype.card Θ), j < Fintype.equivFin Θ ϑ →
        L ((Fintype.equivFin Θ).symm j) < L ϑ) := by
  classical
  let e := Fintype.equivFin Θ
  change e.symm ((argMaxSet L).min' (argMaxSet_nonempty L)) = ϑ ↔ _
  rw [e.symm_apply_eq]
  constructor
  · intro hmin
    have hm : e ϑ ∈ argMaxSet L := hmin ▸ Finset.min'_mem (argMaxSet L) (argMaxSet_nonempty L)
    have hle : ∀ k, L (e.symm k) ≤ L ϑ := fun k ↦ by
      simpa [e, argMaxSet] using (Finset.mem_filter.mp hm).2 k
    refine ⟨hle, fun j hj ↦ ?_⟩
    have hj_not : j ∉ argMaxSet L := fun hjS ↦ not_le.mpr (hmin ▸ hj) (Finset.min'_le _ j hjS)
    obtain ⟨k, hk⟩ : ∃ k, L (e.symm j) < L (e.symm k) := by simpa [argMaxSet] using hj_not
    by_contra hnone; exact (hk.trans_le (hle k)).not_ge (not_lt.mp hnone)
  · rintro ⟨hle, hlt⟩
    refine le_antisymm (Finset.min'_le _ (e ϑ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simpa [e] using hle j⟩)) ?_
    by_contra hlt_min
    have hm_le := (Finset.mem_filter.mp (Finset.min'_mem _ (argMaxSet_nonempty L))).2 (e ϑ)
    simp only [e, Equiv.symm_apply_apply] at hm_le; exact (hlt _ (not_le.mp hlt_min)).not_ge hm_le

private lemma measurableSet_argMaxTheta_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype Θ] [Nonempty Θ] {L : Ω → Θ → ℝ}
    (hL : ∀ ϑ : Θ, Measurable[mΩ] (fun ω ↦ L ω ϑ)) (ϑ : Θ) :
    MeasurableSet[mΩ] {ω | argMaxTheta (L ω) = ϑ} := by
  let e := Fintype.equivFin Θ
  rw [show {ω | argMaxTheta (L ω) = ϑ} =
      (⋂ k : Fin (Fintype.card Θ), {ω | L ω (e.symm k) ≤ L ω ϑ}) ∩
        (⋂ j : {j : Fin (Fintype.card Θ) // j < e ϑ}, {ω | L ω (e.symm j.1) < L ω ϑ}) by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    exact argMaxTheta_eq_iff (L ω) ϑ]
  let _ : MeasurableSpace Ω := mΩ
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le (hL (e.symm k)) (hL ϑ)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_lt (hL (e.symm j.1)) (hL ϑ))

/-- Windowed post-change log-likelihood over `{n - w, …, n - 1}` (`eq:ML`, `paper.tex:499`). -/
noncomputable def windowLogLik [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ)
    (ω : PathSpace 𝓧) (ϑ : Θ) : ℝ :=
  ∑ m ∈ Finset.Icc (n - w) (n - 1), Real.log (M.fPost ϑ (A.act m ω) (obs m ω))

/-- Definitional formula for `windowLogLik`. -/
theorem windowLogLik_def [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ) :
    windowLogLik M A w n = fun ω ϑ ↦
      ∑ m ∈ Finset.Icc (n - w) (n - 1), Real.log (M.fPost ϑ (A.act m ω) (obs m ω)) := by rfl

/-- Pointwise evaluation of `windowLogLik`. -/
@[simp]
theorem windowLogLik_apply [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ)
    (ω : PathSpace 𝓧) (ϑ : Θ) :
    windowLogLik M A w n ω ϑ =
      ∑ m ∈ Finset.Icc (n - w) (n - 1), Real.log (M.fPost ϑ (A.act m ω) (obs m ω)) := by rfl

/-- Deterministic windowed MLE `θ̂_n` (`eq:ML`, `paper.tex:499`), breaking ties by least
`Fintype.equivFin Θ` index without requiring `[LinearOrder Θ]`. -/
noncomputable def mleθ [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ) (ω : PathSpace 𝓧) : Θ :=
  argMaxTheta (windowLogLik M A w n ω)

/-- `mleθ` maximizes `windowLogLik M A w n ω` over `ϑ : Θ`. -/
theorem windowLogLik_le_mleθ [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ)
    (ω : PathSpace 𝓧) (ϑ : Θ) :
    windowLogLik M A w n ω ϑ ≤ windowLogLik M A w n ω (mleθ M A w n ω) :=
  le_argMaxTheta (windowLogLik M A w n ω) ϑ

/-- If `θ` strictly maximizes `windowLogLik M A w n ω`, then `mleθ M A w n ω = θ`. -/
theorem mleθ_eq_of_strict_max [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ) (ω : PathSpace 𝓧)
    {θ : Θ} (hstrict : ∀ ϑ : Θ, ϑ ≠ θ → windowLogLik M A w n ω ϑ < windowLogLik M A w n ω θ) :
    mleθ M A w n ω = θ := by
  by_contra hne; exact (hstrict (mleθ M A w n ω) hne).not_ge (windowLogLik_le_mleθ M A w n ω θ)

/-- If every window density factor is positive and all pairwise windowed log-likelihood ratios
`∑ log(f^θ / f^ϑ)` (`ϑ ≠ θ`) are positive, then `mleθ M A w n ω = θ`. -/
theorem mleθ_eq_of_llr_pos [Fintype Θ] [Nonempty Θ] [MeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) (w n : ℕ) (ω : PathSpace 𝓧) {θ : Θ}
    (hpos : ∀ ϑ : Θ, ∀ m ∈ Finset.Icc (n - w) (n - 1), 0 < M.fPost ϑ (A.act m ω) (obs m ω))
    (hllr : ∀ ϑ : Θ, ϑ ≠ θ →
      0 < ∑ m ∈ Finset.Icc (n - w) (n - 1),
        Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPost ϑ (A.act m ω) (obs m ω))) :
    mleθ M A w n ω = θ := mleθ_eq_of_strict_max M A w n ω fun ϑ hne ↦ by
  have hdiff : ∑ m ∈ Finset.Icc (n - w) (n - 1),
        Real.log (M.fPost θ (A.act m ω) (obs m ω) / M.fPost ϑ (A.act m ω) (obs m ω)) =
      windowLogLik M A w n ω θ - windowLogLik M A w n ω ϑ := by
    rw [windowLogLik_apply, windowLogLik_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ Real.log_div (hpos θ m hm).ne' (hpos ϑ m hm).ne'
  linarith [hllr ϑ hne]

/-- For `w < n`, `windowLogLik M A w n · ϑ` is `preRandSigma 𝓧 (n - 1)`-measurable. -/
theorem measurable_windowLogLik_preRandSigma [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) (ϑ : Θ) :
    Measurable[preRandSigma 𝓧 (n - 1)] (fun ω ↦ windowLogLik M A w n ω ϑ) := by
  rw [windowLogLik_def]
  exact measurable_finset_sum_wrt' (Finset.Icc (n - w) (n - 1)) fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    exact measurable_comp_discrete_pair' (fun a ↦ (M.measurable_fPost ϑ a).log)
      (measurable_act_preRandSigma_of_le A (by omega) hm.2)
      (measurable_obs_preRandSigma_of_le hm.2 (by omega))

/-- For `w < n`, `{ω | mleθ M A w n ω = ϑ}` is `preRandSigma 𝓧 (n - 1)`-measurable. -/
theorem measurableSet_mleθ_eq_preRandSigma [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) (ϑ : Θ) :
    MeasurableSet[preRandSigma 𝓧 (n - 1)] {ω | mleθ M A w n ω = ϑ} :=
  measurableSet_argMaxTheta_eq (fun u ↦ measurable_windowLogLik_preRandSigma M A hn u) ϑ

/-- For `w < n`, `{ω | mleθ M A w n ω = ϑ}` is `obsFiltration 𝓧 (n - 1)`-measurable. -/
theorem measurableSet_mleθ_eq_obsFiltration [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) (ϑ : Θ) :
    MeasurableSet[obsFiltration 𝓧 (n - 1)] {ω | mleθ M A w n ω = ϑ} :=
  preRandSigma_le_obsFiltration (n - 1) _ (measurableSet_mleθ_eq_preRandSigma M A hn ϑ)

/-- For `w < n`, `mleθ M A w n` is `preRandSigma 𝓧 (n - 1)`-measurable. -/
theorem measurable_mleθ_preRandSigma [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) :
    Measurable[preRandSigma 𝓧 (n - 1)] (mleθ M A w n) := fun s _ ↦ by
  classical
  rw [show mleθ M A w n ⁻¹' s =
    ⋃ ϑ ∈ (Finset.univ.filter (· ∈ s)), {ω | mleθ M A w n ω = ϑ} by ext ω; simp]
  let _ : MeasurableSpace (PathSpace 𝓧) := preRandSigma 𝓧 (n - 1)
  exact Finset.measurableSet_biUnion _ fun ϑ _ ↦ measurableSet_mleθ_eq_preRandSigma M A hn ϑ

/-- For `w < n`, `mleθ M A w n` is `obsFiltration 𝓧 (n - 1)`-measurable. -/
theorem measurable_mleθ [Countable 𝔸] [MeasurableSpace 𝔸]
    [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ]
    (M : DensityModel lam 𝔸 Θ) (A : ControlPolicy 𝓧 𝔸) {w n : ℕ} (hn : w < n) :
    Measurable[obsFiltration 𝓧 (n - 1)] (mleθ M A w n) :=
  (measurable_mleθ_preRandSigma M A hn).mono (preRandSigma_le_obsFiltration (n - 1)) le_rfl

end WindowedMLE

/-! ### Exploration sets and WCC control policy (`sampling`, `eq:Anstar`) -/

section ExploreSetsAndPolicy

/-- An exploration schedule `𝒩 ⊆ {w + 1, w + 2, …}` satisfying the sampling upper bound
(`sampling`, `paper.tex:506-508`) and meeting every window `[k, k + w)` (`k ≥ w + 1`) in at least
`q` elements (the minimal lower-bound repair required for `lem:cons`, `paper.tex:724-725`). -/
def WindowExploreSet (w q : ℕ) (𝒩 : Set ℕ) : Prop :=
  (∀ n ∈ 𝒩, w + 1 ≤ n) ∧
    (∀ n : ℕ, 1 ≤ n → ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q) ∧
    (∀ k : ℕ, w + 1 ≤ k → q ≤ (Set.Ico k (k + w) ∩ 𝒩).ncard)

/-- Definitional characterization of `WindowExploreSet`. -/
theorem windowExploreSet_iff (w q : ℕ) (𝒩 : Set ℕ) :
    WindowExploreSet w q 𝒩 ↔
      (∀ n ∈ 𝒩, w + 1 ≤ n) ∧
        (∀ n : ℕ, 1 ≤ n → ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q) ∧
        (∀ k : ℕ, w + 1 ≤ k → q ≤ (Set.Ico k (k + w) ∩ 𝒩).ncard) := by rfl

/-- Every element of `WindowExploreSet w q 𝒩` is at least `w + 1`. -/
theorem WindowExploreSet.le_of_mem {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    {n : ℕ} (hn : n ∈ 𝒩) : w + 1 ≤ n := h𝒩.1 n hn

/-- Sampling upper bound (`sampling`, `paper.tex:507`) for `WindowExploreSet w q 𝒩`. -/
theorem WindowExploreSet.ncard_Icc_sampling {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    {n : ℕ} (hn : 1 ≤ n) :
    ((Set.Icc (w + 1) (w + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q := h𝒩.2.1 n hn

/-- Every window `[k, k + w)` (`k ≥ w + 1`) meets `WindowExploreSet w q 𝒩` in at least `q` pts. -/
theorem WindowExploreSet.le_ncard_Ico {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    {k : ℕ} (hk : w + 1 ≤ k) : q ≤ (Set.Ico k (k + w) ∩ 𝒩).ncard := h𝒩.2.2 k hk

/-- The initial window `[w + 1, 2 * w + 1)` meets `WindowExploreSet w q 𝒩` in exactly `q`
points. -/
theorem WindowExploreSet.ncard_Ico_eq {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    {k : ℕ} (hk : k = w + 1) : (Set.Ico k (k + w) ∩ 𝒩).ncard = q := by
  subst hk
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hle := h𝒩.le_ncard_Ico (k := 1) le_rfl
    simp only [Nat.zero_add, Set.Ico_self, Set.empty_inter, Set.ncard_empty, Nat.le_zero] at hle ⊢
    exact hle.symm
  · have hup : ((Set.Ico (w + 1) (w + 1 + w) ∩ 𝒩).ncard : ℝ) ≤ q := by
      rw [show Set.Ico (w + 1) (w + 1 + w) = Set.Icc (w + 1) (w + w) by
        ext i; simp only [Set.mem_Ico, Set.mem_Icc]; omega]
      have hs := h𝒩.ncard_Icc_sampling (n := w) hw
      have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
      rwa [div_self hw0, one_mul] at hs
    have hup_nat : (Set.Ico (w + 1) (w + 1 + w) ∩ 𝒩).ncard ≤ q := by exact_mod_cast hup
    exact le_antisymm hup_nat (h𝒩.le_ncard_Ico le_rfl)

/-- Number of points of `WindowExploreSet w q 𝒩` in `[a + 1, a + n]` (`w ≤ a`) is `≤ n / w * q + q`.
-/
theorem WindowExploreSet.ncard_Icc_le {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    (hw : 1 ≤ w) {a : ℕ} (ha : w ≤ a) (n : ℕ) :
    ((Set.Icc (a + 1) (a + n) ∩ 𝒩).ncard : ℝ) ≤ (n : ℝ) / w * q + q := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [add_zero, Nat.add_one_le_iff, lt_self_iff_false, not_false_eq_true,
      Set.Icc_eq_empty, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div, zero_mul,
      zero_add]
    exact Nat.cast_nonneg q
  · let d : ℕ := (a - w) / w
    let r : ℕ := (a - w) % w
    have hdiv_mod : d * w + r = a - w := by
      have h := Nat.div_add_mod (a - w) w
      dsimp [d, r]
      linarith
    have hr_lt : r < w := Nat.mod_lt (a - w) hw
    let pref : Finset ℕ := (Finset.Icc (w + 1) a).filter (· ∈ 𝒩)
    let tail : Finset ℕ := (Finset.Icc (a + 1) (a + n)).filter (· ∈ 𝒩)
    let total : Finset ℕ := (Finset.Icc (w + 1) (a + n)).filter (· ∈ 𝒩)
    have hdisj_pt : Disjoint pref tail := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hi1 hi2; omega
    have hunion : pref ∪ tail = total := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, pref, tail, total]
      constructor
      · rintro (⟨⟨h1, h2⟩, h𝒩i⟩ | ⟨⟨h1, h2⟩, h𝒩i⟩) <;> exact ⟨⟨by omega, by omega⟩, h𝒩i⟩
      · rintro ⟨⟨h1, h2⟩, h𝒩i⟩
        by_cases hia : i ≤ a
        · exact Or.inl ⟨⟨h1, hia⟩, h𝒩i⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h𝒩i⟩
    have hcard_sum : pref.card + tail.card = total.card := by
      rw [← Finset.card_union_of_disjoint hdisj_pt, hunion]
    let blk (j : ℕ) : Finset ℕ :=
      (Finset.Ico (w + 1 + j * w) (w + 1 + j * w + w)).filter (· ∈ 𝒩)
    have hblk_sub : (Finset.range d).biUnion blk ⊆ pref := fun i hi ↦ by
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hij
      have hmul : (j + 1) * w ≤ d * w := Nat.mul_le_mul_right w hj
      have hjw : w + 1 + j * w + w ≤ a + 1 := by
        calc w + 1 + j * w + w = w + 1 + (j + 1) * w := by ring
          _ ≤ w + 1 + d * w := by omega
          _ ≤ w + 1 + (a - w) := by omega
          _ = a + 1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hij.2⟩
    have hblk_disj : Set.PairwiseDisjoint (↑(Finset.range d) : Set ℕ) blk := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (j₁ + 1) * w ≤ j₂ * w := Nat.mul_le_mul_right w hlt
        nlinarith [hi₁.1.2, hi₂.1.1]
      · have hmul : (j₂ + 1) * w ≤ j₁ * w := Nat.mul_le_mul_right w hgt
        nlinarith [hi₂.1.2, hi₁.1.1]
    have hpref_lb : d * q ≤ pref.card := by
      calc d * q = ∑ _j ∈ Finset.range d, q := by simp
        _ ≤ ∑ j ∈ Finset.range d, (blk j).card := Finset.sum_le_sum fun j _ ↦ by
            rw [← Set.ncard_coe_finset, show (blk j : Set ℕ) =
              Set.Ico (w + 1 + j * w) (w + 1 + j * w + w) ∩ 𝒩 by ext i; simp [blk]]
            exact h𝒩.le_ncard_Ico (by omega)
        _ = ((Finset.range d).biUnion blk).card := (Finset.card_biUnion hblk_disj).symm
        _ ≤ pref.card := Finset.card_le_card hblk_sub
    have htotal_eq : total.card = (Set.Icc (w + 1) (w + (a - w + n)) ∩ 𝒩).ncard := by
      rw [show w + (a - w + n) = a + n by omega]
      rw [← Set.ncard_coe_finset, show (total : Set ℕ) = Set.Icc (w + 1) (a + n) ∩ 𝒩 by
        ext i; simp [total]]
    have htail_eq : tail.card = (Set.Icc (a + 1) (a + n) ∩ 𝒩).ncard := by
      rw [← Set.ncard_coe_finset, show (tail : Set ℕ) = Set.Icc (a + 1) (a + n) ∩ 𝒩 by
        ext i; simp [tail]]
    have hsamp := h𝒩.ncard_Icc_sampling (n := a - w + n) (by omega)
    have hcast_sum : (pref.card : ℝ) + (tail.card : ℝ) = (total.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hcast_pref : (d : ℝ) * q ≤ pref.card := by exact_mod_cast hpref_lb
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have ha_rw : ((a - w + n : ℕ) : ℝ) = (d : ℝ) * w + r + n := by
      exact_mod_cast (by omega : a - w + n = d * w + r + n)
    have hstep : ((total.card : ℝ)) ≤ (d : ℝ) * q + (r : ℝ) / w * q + (n : ℝ) / w * q := by
      rw [htotal_eq]
      refine hsamp.trans_eq ?_
      rw [ha_rw]; field_simp [hw_pos.ne']
    have hr_le : (r : ℝ) / w * q ≤ q := by
      have hr_le1 : (r : ℝ) / w ≤ 1 := (div_le_one hw_pos).mpr (by exact_mod_cast hr_lt.le)
      nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
    rw [← htail_eq]
    linarith

/-- Every window `[k, k + w)` (`k ≥ w + 1`) meets `WindowExploreSet w q 𝒩` in at most `2 * q`
points. -/
theorem WindowExploreSet.ncard_Ico_le {w q : ℕ} {𝒩 : Set ℕ} (h𝒩 : WindowExploreSet w q 𝒩)
    {k : ℕ} (hk : w + 1 ≤ k) : (Set.Ico k (k + w) ∩ 𝒩).ncard ≤ 2 * q := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have hset : Set.Ico k (k + w) = Set.Icc ((k - 1) + 1) ((k - 1) + w) := by
      ext i; simp only [Set.mem_Ico, Set.mem_Icc]; omega
    have hle := h𝒩.ncard_Icc_le hw (a := k - 1) (by omega) w
    rw [← hset] at hle
    have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
    rw [div_self hw0, one_mul] at hle
    exact_mod_cast (show ((Set.Ico k (k + w) ∩ 𝒩).ncard : ℝ) ≤ ((2 * q : ℕ) : ℝ) by
      push_cast; linarith)

/-- Explicit periodic exploration schedule `𝒩 = {i ≥ w + 1 | w - q ≤ (i - (w + 1)) % w}`. -/
def periodicExploreSet (w q : ℕ) : Set ℕ :=
  {i | w + 1 ≤ i ∧ w - q ≤ (i - (w + 1)) % w}

/-- Definitional formula for `periodicExploreSet`. -/
theorem periodicExploreSet_def (w q : ℕ) :
    periodicExploreSet w q = {i | w + 1 ≤ i ∧ w - q ≤ (i - (w + 1)) % w} := by rfl

private lemma periodicExploreSet_card_Ico {w q : ℕ} (hqw : q ≤ w) {k : ℕ} (hk : w + 1 ≤ k) :
    (Set.Ico k (k + w) ∩ periodicExploreSet w q).ncard = q := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · simp [Nat.le_zero.mp hqw]
  · let s : Finset ℕ := Finset.Ico k (k + w); let f : ℕ → ℕ := fun i ↦ (i - (w + 1)) % w
    have hset_eq : Set.Ico k (k + w) ∩ periodicExploreSet w q =
        ((s.filter (fun i ↦ w - q ≤ f i)) : Set ℕ) := by
      ext i; simp only [Set.mem_inter_iff, Set.mem_Ico, periodicExploreSet_def, Set.mem_ofPred_eq,
        Finset.mem_coe, Finset.mem_filter, s, Finset.mem_Ico, f]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hk.trans h1.1, h3⟩⟩
    have hinj : Set.InjOn f (s : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; dsimp [f] at heq
      have hd1 := Nat.div_add_mod (i₁ - (w + 1)) w; have hd2 := Nat.div_add_mod (i₂ - (w + 1)) w
      rcases lt_trichotomy ((i₁ - (w + 1)) / w) ((i₂ - (w + 1)) / w) with hlt | heqd | hgt
      · have := Nat.mul_le_mul_left w hlt; rw [Nat.succ_eq_add_one, mul_add_one] at this; omega
      · rw [heqd, heq] at hd1; omega
      · have := Nat.mul_le_mul_left w hgt; rw [Nat.succ_eq_add_one, mul_add_one] at this; omega
    have himg : s.image f = Finset.range w := Finset.eq_of_subset_of_card_le
      (fun r hr ↦ let ⟨_, _, hr⟩ := Finset.mem_image.mp hr; hr ▸ Finset.mem_range.mpr
        (Nat.mod_lt _ hw_pos))
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ico]; omega)
    have hfilt : (s.filter (fun i ↦ w - q ≤ f i)).image f = Finset.Ico (w - q) w := by
      ext r; rw [Finset.mem_image, Finset.mem_Ico]
      refine ⟨fun ⟨i, hi, hir⟩ ↦ hir ▸ ⟨(Finset.mem_filter.mp hi).2, Nat.mod_lt _ hw_pos⟩,
        fun ⟨hr1, hr2⟩ ↦ let ⟨i, hi, hir⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hr2)
          ⟨i, Finset.mem_filter.mpr ⟨hi, by rwa [hir]⟩, hir⟩⟩
    rw [hset_eq, Set.ncard_coe_finset, ← Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))), hfilt, Nat.card_Ico]; omega

/-- Every length-`w` window `[k, k + w)` (`k ≥ w + 1`) meets `periodicExploreSet w q` in exactly
`q` points whenever `q ≤ w`. -/
theorem periodicExploreSet_ncard_Ico_eq {w q : ℕ} (hqw : q ≤ w) {k : ℕ} (hk : w + 1 ≤ k) :
    (Set.Ico k (k + w) ∩ periodicExploreSet w q).ncard = q :=
  periodicExploreSet_card_Ico hqw hk

/-- Exact bound (`sampling`, `paper.tex:507`): `∑_{i=w+1}^{w+n} 1{i ∈ 𝒩} ≤ (n / w) * q` for
`periodicExploreSet w q`. -/
theorem periodicExploreSet_ncard_Icc_le {w q : ℕ} (hw : 1 ≤ w) (hqw : q ≤ w) (n : ℕ) :
    ((Set.Icc (w + 1) (w + n) ∩ periodicExploreSet w q).ncard : ℝ) ≤ (n : ℝ) / w * q := by
  classical
  let d := n / w; let r := n % w
  have hn_eq : n = d * w + r := (Nat.div_add_mod n w).symm.trans (by ring)
  have hr_lt : r < w := Nat.mod_lt n hw
  let s := (Finset.Icc (w + 1) (w + n)).filter (· ∈ periodicExploreSet w q)
  let blk (j : ℕ) :=
    (Finset.Ico (w + 1 + j * w) (w + 1 + j * w + w)).filter (· ∈ periodicExploreSet w q)
  let rem := (Finset.Ico (w + 1 + d * w) (w + 1 + n)).filter (· ∈ periodicExploreSet w q)
  have hsub : s ⊆ (Finset.range d).biUnion blk ∪ rem := fun i hi ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hi; rw [Finset.mem_union]
    by_cases hid : i < w + 1 + d * w
    · refine Or.inl (Finset.mem_biUnion.mpr ⟨(i - (w + 1)) / w,
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega)), ?_⟩)
      have := Nat.div_add_mod (i - (w + 1)) w; have := Nat.mod_lt (i - (w + 1)) hw
      have : (i - (w + 1)) / w * w = w * ((i - (w + 1)) / w) := mul_comm _ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi.2⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨not_lt.mp hid, by omega⟩, hi.2⟩)
  have hrem_card : rem.card ≤ r - (w - q) := by
    let f (i : ℕ) := i - (w + 1 + d * w)
    have himg : rem.image f ⊆ Finset.Ico (w - q) r := fun _ ht ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht; rw [Finset.mem_filter, Finset.mem_Ico] at hi
      have hi𝒩 := hi.2.2; rw [show i - (w + 1) = d * w + f i by dsimp [f]; omega,
        Nat.mul_add_mod_of_lt (by dsimp [f]; omega)] at hi𝒩
      exact Finset.mem_Ico.mpr ⟨hi𝒩, by dsimp [f]; omega⟩
    have hinj : Set.InjOn f (rem : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂; dsimp [f] at heq; omega
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card himg).trans_eq (Nat.card_Ico _ _))
  have hblk_card : ((Finset.range d).biUnion blk).card ≤ d * q :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ q) fun j _ ↦ le_of_eq (by
      rw [← Set.ncard_coe_finset, show (blk j : Set ℕ) =
        Set.Ico (w + 1 + j * w) (w + 1 + j * w + w) ∩ periodicExploreSet w q by ext i; simp [blk]]
      exact periodicExploreSet_card_Ico hqw (by omega))).trans_eq (by simp))
  have hncard_nat : (Set.Icc (w + 1) (w + n) ∩ periodicExploreSet w q).ncard ≤
      d * q + (r - (w - q)) := by
    rw [show Set.Icc (w + 1) (w + n) ∩ periodicExploreSet w q = (s : Set ℕ) by ext i; simp [s],
      Set.ncard_coe_finset]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hblk_card hrem_card))
  have hmul_nat : (d * q + (r - (w - q))) * w ≤ n * q := by
    rcases le_or_gt (w - q) r with hrc | hrc
    · zify [hqw, hrc]; rw [hn_eq]; push_cast; nlinarith
    · rw [show r - (w - q) = 0 by omega, add_zero, hn_eq]; nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hw)]
  exact_mod_cast (Nat.mul_le_mul_right w hncard_nat).trans hmul_nat

/-- `periodicExploreSet w q` satisfies `WindowExploreSet w q` whenever `1 ≤ w` and `q ≤ w`. -/
theorem periodicExploreSet_isWindowExploreSet {w q : ℕ} (hw : 1 ≤ w) (hqw : q ≤ w) :
    WindowExploreSet w q (periodicExploreSet w q) :=
  ⟨fun _ hn ↦ hn.1,
    fun n _ ↦ periodicExploreSet_ncard_Icc_le hw hqw n,
    fun _ hk ↦ (periodicExploreSet_card_Ico hqw hk).ge⟩

variable {𝓧 : Type u} {𝔸 : Type v} {Θ : Type w} [MeasurableSpace 𝓧] {lam : Measure 𝓧}

private noncomputable def wccActSeq [Fintype 𝔸] [Nonempty 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) : ℕ → PathSpace 𝓧 → 𝔸
  | 0, _ => Classical.arbitrary 𝔸
  | 1, ω => unifAction 𝔸 (randVar 0 ω)
  | n + 2, ω => by
    classical
    exact if n + 2 ≤ w ∨ n + 2 ∈ 𝒩 then unifAction 𝔸 (randVar (n + 1) ω)
    else optAction M (argMaxTheta fun ϑ ↦ ∑ m ∈ Finset.Icc (n + 2 - w) (n + 1),
      Real.log (M.fPost ϑ (if hm : m < n + 2 then wccActSeq M w 𝒩 m ω
        else Classical.arbitrary 𝔸) (obs m ω)))
termination_by n _ => n
decreasing_by exact hm

private lemma measurable_wccActSeq [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) :
    ∀ k : ℕ, Measurable[obsFiltration 𝓧 (k + 1)] (wccActSeq M w 𝒩 (k + 2)) := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    classical
    rw [show wccActSeq (𝓧 := 𝓧) M w 𝒩 (k + 2) = fun ω ↦
      if k + 2 ≤ w ∨ k + 2 ∈ 𝒩 then unifAction 𝔸 (randVar (k + 1) ω)
      else optAction M (argMaxTheta fun ϑ ↦ ∑ m ∈ Finset.Icc (k + 2 - w) (k + 1),
        Real.log (M.fPost ϑ (if _ : m < k + 2 then wccActSeq M w 𝒩 m ω
          else Classical.arbitrary 𝔸) (obs m ω))) from funext fun ω ↦ by rw [wccActSeq]]
    by_cases hcond : k + 2 ≤ w ∨ k + 2 ∈ 𝒩
    · simp only [hcond, ↓reduceIte]
      exact measurable_unifAction.comp (measurable_randVar_of_le le_rfl (by omega))
    · simp only [hcond, ↓reduceIte]
      let L : PathSpace 𝓧 → Θ → ℝ := fun ω ϑ ↦ ∑ m ∈ Finset.Icc (k + 2 - w) (k + 1),
        Real.log (M.fPost ϑ (if _ : m < k + 2 then wccActSeq M w 𝒩 m ω
          else Classical.arbitrary 𝔸) (obs m ω))
      have hL_meas (ϑ : Θ) : Measurable[obsFiltration 𝓧 (k + 1)] (fun ω ↦ L ω ϑ) :=
        measurable_finset_sum_wrt' _ fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          have hm_act : Measurable[obsFiltration 𝓧 (k + 1)] (fun ω ↦ if _ : m < k + 2 then
              wccActSeq M w 𝒩 m ω else Classical.arbitrary 𝔸) := by
            rw [show (fun ω ↦ if _ : m < k + 2 then wccActSeq M w 𝒩 m ω else
                Classical.arbitrary 𝔸) = wccActSeq M w 𝒩 m by ext ω; simp [show m < k + 2 by omega]]
            rcases m with _ | _ | j
            · rw [show wccActSeq (𝓧 := 𝓧) M w 𝒩 0 = fun _ ↦ Classical.arbitrary 𝔸 from
                funext fun ω ↦ by rw [wccActSeq]]
              let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 (k + 1)
              exact measurable_const
            · rw [show wccActSeq (𝓧 := 𝓧) M w 𝒩 1 = fun ω ↦ unifAction 𝔸 (randVar 0 ω) from
                funext fun ω ↦ by rw [wccActSeq]]
              exact measurable_unifAction.comp (measurable_randVar_of_le (Nat.zero_le _) (by omega))
            · exact (ih j (by omega)).mono ((obsFiltration 𝓧).mono (by omega)) le_rfl
          exact measurable_comp_discrete_pair' (fun a ↦ (M.measurable_fPost ϑ a).log) hm_act
            (measurable_obs_of_le hm.2 (by omega))
      intro s _; rw [show (fun ω ↦ optAction M (argMaxTheta (L ω))) ⁻¹' s =
        ⋃ ϑ ∈ (Finset.univ.filter (fun ϑ ↦ optAction M ϑ ∈ s)),
          {ω | argMaxTheta (L ω) = ϑ} by ext ω; simp]
      let _ : MeasurableSpace (PathSpace 𝓧) := obsFiltration 𝓧 (k + 1)
      exact Finset.measurableSet_biUnion _ fun ϑ _ ↦ measurableSet_argMaxTheta_eq hL_meas ϑ

private noncomputable def wccExtendPrefix [Nonempty 𝓧] (k : ℕ)
    (x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ) : PathSpace 𝓧 :=
  fun i ↦ if h : i ≤ k + 1 then x ⟨i, Finset.mem_Iic.2 h⟩ else (Classical.arbitrary 𝓧, 0)

omit [MeasurableSpace 𝓧] in
private lemma frestrictLe_wccExtendPrefix [Nonempty 𝓧] (k : ℕ)
    (x : Π _ : Finset.Iic (k + 1), 𝓧 × ℝ) :
    frestrictLe (π := fun _ : ℕ ↦ 𝓧 × ℝ) (k + 1) (wccExtendPrefix k x) = x := by
  ext i <;> simp [frestrictLe_apply, wccExtendPrefix, Finset.mem_Iic.1 i.2]

private lemma measurable_wccExtendPrefix [Nonempty 𝓧] (k : ℕ) :
    Measurable (wccExtendPrefix (𝓧 := 𝓧) k) := measurable_pi_iff.mpr fun i ↦ by
  by_cases h : i ≤ k + 1
  · simpa [wccExtendPrefix, h] using measurable_pi_apply (⟨i, Finset.mem_Iic.2 h⟩ : Finset.Iic _)
  · simp [wccExtendPrefix, h]

/-- The Windowed Chernoff-CuSum (WCC) control policy `A*` (`eq:Anstar`, `paper.tex:526-537`). -/
noncomputable def wccPolicy [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) : ControlPolicy 𝓧 𝔸 where
  initAct := unifAction 𝔸
  measurable_initAct := measurable_unifAction
  map_initAct_uniform := map_unifAction_uniform
  stepAct k x := wccActSeq M w 𝒩 (k + 2) (wccExtendPrefix k x)
  measurable_stepAct k :=
    ((measurable_wccActSeq M w 𝒩 k).mono ((obsFiltration 𝓧).le (k + 1)) le_rfl).comp
      (measurable_wccExtendPrefix k)

/-- At `n = 1`, `wccPolicy` selects `unifAction 𝔸 (randVar 0 ω)`. -/
theorem wccPolicy_act_one [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) (ω : PathSpace 𝓧) :
    (wccPolicy M w 𝒩).act 1 ω = unifAction 𝔸 (randVar 0 ω) := by
  rw [ControlPolicy.act_one (wccPolicy M w 𝒩)]; rfl

private lemma wccPolicy_act_eq_wccActSeq [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) {n : ℕ} (hn : 1 ≤ n) (ω : PathSpace 𝓧) :
    (wccPolicy M w 𝒩).act n ω = wccActSeq M w 𝒩 n ω := by
  rcases n with _ | _ | k
  · omega
  · rw [wccPolicy_act_one, wccActSeq]
  · rw [ControlPolicy.act_add_two]
    change wccActSeq M w 𝒩 (k + 2) (wccExtendPrefix k (frestrictLe (k + 1) ω)) =
      wccActSeq M w 𝒩 (k + 2) ω
    have hmeas := measurable_wccActSeq (𝓧 := 𝓧) M w 𝒩 k
    rw [obsFiltration_succ, Filtration.piLE_eq_comap_frestrictLe] at hmeas
    exact hmeas.factorsThrough (by rw [frestrictLe_wccExtendPrefix])

/-- For `1 ≤ n` with `n ≤ w` or `n ∈ 𝒩`, `wccPolicy` selects `unifAction 𝔸 (randVar (n - 1) ω)`
(`paper.tex:528-529`). -/
theorem wccPolicy_act_of_le_or_mem [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) (w : ℕ) (𝒩 : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hcond : n ≤ w ∨ n ∈ 𝒩) (ω : PathSpace 𝓧) :
    (wccPolicy M w 𝒩).act n ω = unifAction 𝔸 (randVar (n - 1) ω) := by
  rcases n with _ | _ | k
  · omega
  · exact wccPolicy_act_one M w 𝒩 ω
  · classical
    rw [wccPolicy_act_eq_wccActSeq M w 𝒩 hn ω, wccActSeq]
    simp only [hcond, ↓reduceIte, Nat.add_sub_cancel]

/-- For `1 ≤ w`, `w < n`, and `n ∉ 𝒩`, `wccPolicy` selects
`optAction M (mleθ M (wccPolicy M w 𝒩) w n ω)` (`eq:Anstar`, `paper.tex:530-536`). -/
theorem wccPolicy_act_of_gt_of_notMem [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Fintype Θ] [Nonempty Θ]
    (M : DensityModel lam 𝔸 Θ) {w n : ℕ} (hw : 1 ≤ w) (hn : w < n) {𝒩 : Set ℕ}
    (hnot : n ∉ 𝒩) (ω : PathSpace 𝓧) :
    (wccPolicy M w 𝒩).act n ω = optAction M (mleθ M (wccPolicy M w 𝒩) w n ω) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  classical
  rw [wccPolicy_act_eq_wccActSeq M w 𝒩 (by omega) ω, wccActSeq]
  have hnot_cond : ¬ (k + 2 ≤ w ∨ k + 2 ∈ 𝒩) := by push Not; exact ⟨hn, hnot⟩
  simp only [hnot_cond, ↓reduceIte]; congr 1; rw [mleθ]; congr 1; ext ϑ; rw [windowLogLik_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm; have hm1 : 1 ≤ m := by omega
  simp only [show m < k + 2 by omega, ↓reduceDIte, wccPolicy_act_eq_wccActSeq M w 𝒩 hm1 ω]

end ExploreSetsAndPolicy

end Papers.arxiv_2310_17223
