module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.TBSGDeterminacy
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Soundness of Polytopic RMDP → TBSG Reduction (Theorem 2, Corollary 1, Remark 1 / Appendix C)

This module proves:
* Vertex convex-mixture representation for distributions in `M.uncert s a`
  (`exists_vertex_mixture`),
* Policy maps `phiAgentPolicy` (`Φ`) and `psiEnvPolicy` (`Ψ`) from RMDP agent/environment
  policies to Max/Min policies in `inducedTBSG M`, plus exact pure positional correspondences
  `phiPureMax` / `unphiPureMax` and `unpsiPureMin`,
* Exact pushforward trajectory measure equality under the even-step projection `projEven`
  (`map_projEven_inducedTBSG_eq_rmdp`),
* **Theorem 2** (`\label{thm:soundness}`, `rmdp_optValLimAvg_eq_inducedTBSG`):
  `rmdpOptValLimAvg M = tbsgOptValLimAvg (inducedTBSG M)`,
* **Corollary 1** (`\label{cor:rmdp-determinacy}`, `rmdp_pure_positional_determinacy`):
  pure positional optimal agent and vertex-selecting stationary optimal environment policies for
  long-run average polytopic RMDPs, together with equivalence of stationary, Markovian, and
  history-dependent environment policies,
* **Remark 1 & Appendix C** (`rmdp_optValDisc_eq_inducedDiscTBSG`,
  `rmdp_disc_pure_positional_determinacy`): exact discounted-sum reduction via `inducedDiscTBSG M`
  with discount factor `√γ` and pure positional determinacy for discounted-sum polytopic RMDPs.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2312_13912

section VertexMixture

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Every transition distribution `d ∈ M.uncert s a` is a convex mixture of vertices
`v ∈ M.vertices s a`, represented as a `PMF` over the finite vertex subtype. -/
theorem exists_vertex_mixture (M : PolytopicRMDP S A) (s : S) (a : A)
    {d : PMF S} (hd : d ∈ M.uncert s a) :
    ∃ w : PMF {v : PMF S // v ∈ M.vertices s a},
      w.bind Subtype.val = d := by
  classical
  have hmem : pmfToReal d ∈ convexHull ℝ (pmfToReal '' (M.vertices s a : Set (PMF S))) :=
    M.uncert_subset_convexHull s a ⟨d, hd, rfl⟩
  rw [← Finset.coe_image, Finset.convexHull_eq] at hmem
  rcases hmem with ⟨w₀, hw₀_nonneg, hw₀_sum, hcenter⟩
  rw [Finset.centerMass_eq_of_sum_1 (t := Finset.image pmfToReal (M.vertices s a)) (z := id)
    hw₀_sum] at hcenter
  let V : Finset (PMF S) := M.vertices s a
  let w : {v : PMF S // v ∈ V} → ℝ := fun v ↦ w₀ (pmfToReal v.1)
  have hw_nonneg : ∀ v, 0 ≤ w v := fun v ↦
    hw₀_nonneg (pmfToReal v.1) (Finset.mem_image_of_mem pmfToReal v.2)
  have hw_sum : ∑ v : {v : PMF S // v ∈ V}, w v = 1 := by
    have h1 : ∑ v : {v : PMF S // v ∈ V}, w v = ∑ v ∈ V, w₀ (pmfToReal v) :=
      Finset.sum_coe_sort V (fun v ↦ w₀ (pmfToReal v))
    rw [h1, ← Finset.sum_image (f := fun f : S → ℝ ↦ w₀ f) (g := pmfToReal)
      fun _ _ _ _ h ↦ pmfToReal_injective h]
    exact hw₀_sum
  have hw_enn_sum : ∑ v : {v : PMF S // v ∈ V}, ENNReal.ofReal (w v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hw_nonneg v), hw_sum, ENNReal.ofReal_one]
  let wPMF : PMF {v : PMF S // v ∈ V} := PMF.ofFintype (fun v ↦ ENNReal.ofReal (w v)) hw_enn_sum
  refine ⟨wPMF, ?_⟩
  apply pmfToReal_injective
  ext s'
  have hbind : pmfToReal (wPMF.bind Subtype.val) s' =
      ∑ v : {v : PMF S // v ∈ V}, w v * pmfToReal v.1 s' := by
    rw [pmfToReal_eq, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun v _ ↦ ENNReal.mul_ne_top (wPMF.apply_ne_top v) (v.1.apply_ne_top s')]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hwv : (wPMF v).toReal = w v := by
      simp [wPMF, ENNReal.toReal_ofReal (hw_nonneg v)]
    rw [ENNReal.toReal_mul, hwv, ← pmfToReal_eq]
  rw [hbind]
  have hcm := congrFun hcenter s'
  simp only [Finset.sum_apply, Pi.smul_apply, id_eq, smul_eq_mul] at hcm
  rw [← hcm]
  have h2 : ∑ v : {v : PMF S // v ∈ V}, w v * pmfToReal v.1 s' =
      ∑ v ∈ V, w₀ (pmfToReal v) * pmfToReal v s' :=
    Finset.sum_coe_sort V (fun v ↦ w₀ (pmfToReal v) * pmfToReal v s')
  rw [h2, ← Finset.sum_image (f := fun f : S → ℝ ↦ w₀ f * f s') (g := pmfToReal)
    fun _ _ _ _ h ↦ pmfToReal_injective h]

/-- Canonical vertex mixture `PMF` for `d ∈ M.uncert s a`: if `d` is already a vertex
`d ∈ M.vertices s a`, returns `PMF.pure ⟨d, hv⟩` so pure vertex policies embed strictly. -/
noncomputable def vertexMixture (M : PolytopicRMDP S A) (s : S) (a : A)
    {d : PMF S} (hd : d ∈ M.uncert s a) : PMF {v : PMF S // v ∈ M.vertices s a} := by
  classical
  exact if hv : d ∈ M.vertices s a then PMF.pure ⟨d, hv⟩
    else (exists_vertex_mixture M s a hd).choose

/-- `vertexMixture` integrates back to `d`. -/
theorem vertexMixture_bind (M : PolytopicRMDP S A) (s : S) (a : A)
    {d : PMF S} (hd : d ∈ M.uncert s a) :
    (vertexMixture M s a hd).bind Subtype.val = d := by
  unfold vertexMixture
  split_ifs with hv
  · exact PMF.pure_bind _ _
  · exact (exists_vertex_mixture M s a hd).choose_spec

/-- On a vertex `d ∈ M.vertices s a`, `vertexMixture` is the Dirac mass `PMF.pure ⟨d, hv⟩`. -/
theorem vertexMixture_of_mem (M : PolytopicRMDP S A) (s : S) (a : A)
    {d : PMF S} (hd : d ∈ M.uncert s a) (hv : d ∈ M.vertices s a) :
    vertexMixture M s a hd = PMF.pure ⟨d, hv⟩ := by
  unfold vertexMixture
  simp [hv]

end VertexMixture

section PolicyMaps

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Project a single TBSG state-action pair `(s, a)` in `inducedTBSG M` to an RMDP `(S × A)` pair
(extracting `(s, a)` on Max pairs `(Sum.inl s, Sum.inl a)` and falling back to a default pair). -/
noncomputable def toRMDPPair (M : PolytopicRMDP S A) :
    InducedState S A × InducedAction M → S × A
  | (Sum.inl s, Sum.inl a) => (s, a)
  | _ => (M.init, Classical.arbitrary A)

/-- Evaluation of `toRMDPPair` on a Max state-action pair. -/
theorem toRMDPPair_inl (M : PolytopicRMDP S A) (s : S) (a : A) :
    toRMDPPair M (Sum.inl s, Sum.inl a) = (s, a) := by rfl

/-- Extract the RMDP history from a TBSG history by taking every even-indexed entry belonging to a
completed 2-step `(Max, Min)` round. On a history of length `2k` OR `2k + 1`, this extracts the
first `k` RMDP `(s, a)` pairs. -/
noncomputable def extractEvenPairs (M : PolytopicRMDP S A) :
    List (InducedState S A × InducedAction M) → List (S × A)
  | x :: _ :: rest => toRMDPPair M x :: extractEvenPairs M rest
  | _ => []

/-- `extractEvenPairs` on the empty list is empty. -/
theorem extractEvenPairs_nil (M : PolytopicRMDP S A) :
    extractEvenPairs M [] = [] := by rfl

/-- Appending one `(Max, Min)` round to an even-length history appends one RMDP pair. -/
theorem extractEvenPairs_append_pair (M : PolytopicRMDP S A)
    (h : List (InducedState S A × InducedAction M)) (heven : Even h.length)
    (x y : InducedState S A × InducedAction M) :
    extractEvenPairs M (h ++ [x, y]) = extractEvenPairs M h ++ [toRMDPPair M x] := by
  obtain ⟨k, hk⟩ := heven
  induction k generalizing h with
  | zero =>
    have hnil : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | succ k ih =>
    rcases h with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hk
    · simp only [List.length_cons, List.length_nil] at hk; omega
    · simp only [List.length_cons] at hk
      simp only [List.cons_append, extractEvenPairs]
      congr 1
      exact ih rest (by omega)

/-- Appending a single Max step to an even-length history preserves `extractEvenPairs`. -/
theorem extractEvenPairs_append_single (M : PolytopicRMDP S A)
    (h : List (InducedState S A × InducedAction M)) (heven : Even h.length)
    (x : InducedState S A × InducedAction M) :
    extractEvenPairs M (h ++ [x]) = extractEvenPairs M h := by
  obtain ⟨k, hk⟩ := heven
  induction k generalizing h with
  | zero =>
    have hnil : h = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | succ k ih =>
    rcases h with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hk
    · simp only [List.length_cons, List.length_nil] at hk; omega
    · simp only [List.length_cons] at hk
      simp only [List.cons_append, extractEvenPairs]
      congr 1
      exact ih rest (by omega)

/-- Even-step projection from trajectories of `inducedTBSG M` to trajectories of `M`. -/
noncomputable def projEven (M : PolytopicRMDP S A)
    (ω : ℕ → Discrete (InducedState S A × InducedAction M)) : ℕ → Discrete (S × A) :=
  fun k ↦ Discrete.mk (toRMDPPair M (ω (2 * k)).val)

/-- Measurability of `projEven`. -/
theorem measurable_projEven (M : PolytopicRMDP S A) : Measurable (projEven M) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  exact (Measurable.of_discrete (f := fun d : Discrete (InducedState S A × InducedAction M) ↦
    Discrete.mk (toRMDPPair M d.val))).comp (measurable_pi_apply (2 * k))

/-- Forward agent-policy map `Φ : AgentPolicy S A → MaxPolicy (inducedTBSG M)`
(`arXiv:2312.13912`, Section 3.2 & Appendix A). -/
noncomputable def phiAgentPolicy (M : PolytopicRMDP S A) (σ : AgentPolicy S A) :
    MaxPolicy (inducedTBSG M) where
  choose h s hs :=
    match s, hs with
    | Sum.inl s', _ => PMF.map Sum.inl (σ.choose (extractEvenPairs M h) s')
    | Sum.inr _, hs => False.elim (by rw [inducedTBSG_isMax_inr] at hs; cases hs)
  support_subset h s hs a ha := by
    cases s with
    | inl s' =>
      simp only [PMF.mem_support_iff, PMF.map_apply] at ha
      rw [inducedTBSG_avail_inl]
      by_contra hnot
      apply ha
      rw [tsum_eq_zero_iff]
      intro a'
      split_ifs with heq
      · subst heq
        exfalso; exact hnot (Finset.mem_map.mpr ⟨a', Finset.mem_univ a', rfl⟩)
      · rfl
    | inr sa =>
      rw [inducedTBSG_isMax_inr] at hs; cases hs

/-- Forward environment-policy map `Ψ : EnvPolicy M → MinPolicy (inducedTBSG M)`
(`arXiv:2312.13912`, Section 3.2 & Appendix A), decomposing `π(h, s, a) ∈ M.uncert s a` into a
convex mixture over vertices `M.vertices s a`. -/
noncomputable def psiEnvPolicy (M : PolytopicRMDP S A) (π : EnvPolicy M) :
    MinPolicy (inducedTBSG M) where
  choose h s hs :=
    match s, hs with
    | Sum.inl _, hs => False.elim (by rw [inducedTBSG_isMax_inl] at hs; cases hs)
    | Sum.inr sa, _ =>
      PMF.map (fun v ↦ Sum.inr ⟨sa, v⟩)
        (vertexMixture M sa.1 sa.2 (π.mem_uncert (extractEvenPairs M h) sa.1 sa.2))
  support_subset h s hs x hx := by
    cases s with
    | inl s' =>
      rw [inducedTBSG_isMax_inl] at hs; cases hs
    | inr sa =>
      simp only [PMF.mem_support_iff, PMF.map_apply] at hx
      rw [Finset.mem_coe, inducedTBSG_avail_inr]
      by_contra hnot
      apply hx
      rw [tsum_eq_zero_iff]
      intro v
      split_ifs with heq
      · exfalso; exact hnot ⟨v, heq⟩
      · rfl

/-- Evaluation of `phiAgentPolicy` at a Max state. -/
theorem phiAgentPolicy_choose_inl (M : PolytopicRMDP S A) (σ : AgentPolicy S A)
    (h : List (InducedState S A × InducedAction M)) (s : S) :
    (phiAgentPolicy M σ).choose h (Sum.inl s) (inducedTBSG_isMax_inl M s) =
      PMF.map Sum.inl (σ.choose (extractEvenPairs M h) s) := by rfl

/-- Evaluation of `psiEnvPolicy` at a Min state. -/
theorem psiEnvPolicy_choose_inr (M : PolytopicRMDP S A) (π : EnvPolicy M)
    (h : List (InducedState S A × InducedAction M)) (sa : S × A) :
    (psiEnvPolicy M π).choose h (Sum.inr sa) (inducedTBSG_isMax_inr M sa) =
      PMF.map (fun v ↦ Sum.inr ⟨sa, v⟩)
        (vertexMixture M sa.1 sa.2 (π.mem_uncert (extractEvenPairs M h) sa.1 sa.2)) := by rfl

/-- Pure positional agent policy `f : S → A` viewed as a `PurePosMaxPolicy (inducedTBSG M)`. -/
def phiPureMax (M : PolytopicRMDP S A) (f : S → A) : PurePosMaxPolicy (inducedTBSG M) where
  act s hs :=
    match s, hs with
    | Sum.inl s', _ => Sum.inl (f s')
    | Sum.inr _, hs => False.elim (by rw [inducedTBSG_isMax_inr] at hs; cases hs)
  mem_avail s hs := by
    cases s with
    | inl s' =>
      rw [inducedTBSG_avail_inl]
      exact Finset.mem_map.mpr ⟨f s', Finset.mem_univ _, rfl⟩
    | inr sa =>
      rw [inducedTBSG_isMax_inr] at hs; cases hs

/-- Extract a pure positional RMDP agent policy `S → A` from any
`PurePosMaxPolicy (inducedTBSG M)`. -/
noncomputable def unphiPureMax (M : PolytopicRMDP S A)
    (σ : PurePosMaxPolicy (inducedTBSG M)) (s : S) : A :=
  match σ.act (Sum.inl s) (inducedTBSG_isMax_inl M s) with
  | Sum.inl a => a
  | Sum.inr _ => Classical.arbitrary A

/-- `phiPureMax` and `unphiPureMax` are right-inverses. -/
theorem phiPureMax_unphiPureMax (M : PolytopicRMDP S A)
    (σ : PurePosMaxPolicy (inducedTBSG M)) :
    phiPureMax M (unphiPureMax M σ) = σ := by
  ext s hs
  cases s with
  | inl s' =>
    have hmem := σ.mem_avail (Sum.inl s') hs
    rw [inducedTBSG_avail_inl, Finset.mem_map] at hmem
    obtain ⟨a, _, ha⟩ := hmem
    have hact : σ.act (Sum.inl s') hs = Sum.inl a := ha.symm
    simp only [phiPureMax, unphiPureMax, hact]
  | inr sa =>
    rw [inducedTBSG_isMax_inr] at hs; cases hs

/-- `phiPureMax` and `unphiPureMax` are left-inverses. -/
theorem unphiPureMax_phiPureMax (M : PolytopicRMDP S A) (f : S → A) :
    unphiPureMax M (phiPureMax M f) = f := by
  ext s; rfl

/-- `phiAgentPolicy` maps pure positional agent policies to pure positional Max policies. -/
theorem phiAgentPolicy_purePosAgentPolicy (M : PolytopicRMDP S A) (f : S → A) :
    phiAgentPolicy M (purePosAgentPolicy f) = (phiPureMax M f).toMaxPolicy := by
  ext h s hs a
  cases s with
  | inl s' =>
    rw [phiAgentPolicy_choose_inl, PurePosMaxPolicy.toMaxPolicy_choose, purePosAgentPolicy_choose]
    change (PMF.map Sum.inl (PMF.pure (f s'))) a = (PMF.pure (Sum.inl (f s'))) a
    rw [PMF.map_apply, tsum_eq_single (f s')]
    · simp [PMF.pure_apply]
    · intro b hb; simp [PMF.pure_apply, hb]
  | inr sa =>
    rw [inducedTBSG_isMax_inr] at hs; cases hs

/-- Extract a vertex-selecting stationary RMDP environment policy from any
`PurePosMinPolicy (inducedTBSG M)`. -/
noncomputable def unpsiPureMin (M : PolytopicRMDP S A)
    (π : PurePosMinPolicy (inducedTBSG M)) : PosEnvPolicy M where
  choose s a :=
    match π.act (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a)) with
    | Sum.inr ⟨_, v⟩ => v.1
    | Sum.inl _ => (M.vertices_nonempty s a).choose
  mem_uncert s a := by
    have hmem := π.mem_avail (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a))
    rw [inducedTBSG_avail_inr] at hmem
    obtain ⟨v, hv⟩ := hmem
    simp only [hv]
    exact M.vertices_subset s a v.2

/-- Every policy produced by `unpsiPureMin` selects a polytope vertex at every `(s, a)`. -/
theorem unpsiPureMin_isVertex (M : PolytopicRMDP S A)
    (π : PurePosMinPolicy (inducedTBSG M)) :
    (unpsiPureMin M π).toEnvPolicy.IsVertex := by
  rw [EnvPolicy.isVertex_iff]
  intro _ s a
  have hmem := π.mem_avail (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a))
  rw [inducedTBSG_avail_inr] at hmem
  obtain ⟨v, hv⟩ := hmem
  rw [PosEnvPolicy.toEnvPolicy_choose]
  simp only [unpsiPureMin, hv]
  exact v.2

/-- `psiEnvPolicy` maps `unpsiPureMin M π` strictly back to `π.toMinPolicy`. -/
theorem psiEnvPolicy_unpsiPureMin (M : PolytopicRMDP S A)
    (π : PurePosMinPolicy (inducedTBSG M)) :
    psiEnvPolicy M (unpsiPureMin M π).toEnvPolicy = π.toMinPolicy := by
  ext h s hs x
  cases s with
  | inl s' =>
    rw [inducedTBSG_isMax_inl] at hs; cases hs
  | inr sa =>
    have hmem := π.mem_avail (Sum.inr sa) hs
    rw [inducedTBSG_avail_inr] at hmem
    obtain ⟨v, hv⟩ := hmem
    have hchoose :
        (unpsiPureMin M π).toEnvPolicy.choose (extractEvenPairs M h) sa.1 sa.2 = v.1 := by
      rw [PosEnvPolicy.toEnvPolicy_choose]
      simp only [unpsiPureMin, hv]
    have hvert : (unpsiPureMin M π).toEnvPolicy.choose (extractEvenPairs M h) sa.1 sa.2 ∈
        M.vertices sa.1 sa.2 :=
      (EnvPolicy.isVertex_iff _).mp (unpsiPureMin_isVertex M π) (extractEvenPairs M h) sa.1 sa.2
    rw [psiEnvPolicy_choose_inr, PurePosMinPolicy.toMinPolicy_choose, hv]
    have hvm : vertexMixture M sa.1 sa.2
        ((unpsiPureMin M π).toEnvPolicy.mem_uncert (extractEvenPairs M h) sa.1 sa.2) =
        PMF.pure ⟨(unpsiPureMin M π).toEnvPolicy.choose (extractEvenPairs M h) sa.1 sa.2,
          hvert⟩ :=
      vertexMixture_of_mem M sa.1 sa.2 _ hvert
    rw [hvm]
    have hsub : (⟨(unpsiPureMin M π).toEnvPolicy.choose (extractEvenPairs M h) sa.1 sa.2,
        hvert⟩ : {w : PMF S // w ∈ M.vertices sa.1 sa.2}) = v := Subtype.ext hchoose
    rw [hsub, PMF.map_apply, tsum_eq_single v]
    · simp [PMF.pure_apply]
    · intro w hw; simp [PMF.pure_apply, hw]

end PolicyMaps

section TrajectoryCorrespondence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Validity invariant for a length-`(m + 1)` prefix of `inducedTBSG M`:
even indices are Max pairs `(Sum.inl s, Sum.inl a)` and odd indices `2k + 1` are Min pairs
`(Sum.inr (s_k, a_k), Sum.inr ⟨(s_k, a_k), v_k⟩)` matching the immediately preceding Max pair. -/
def IsValidPrefix (M : PolytopicRMDP S A) (m : ℕ)
    (y : Fin (m + 1) → InducedState S A × InducedAction M) : Prop :=
  ∀ j : Fin (m + 1),
    (Even j.1 → ∃ s a, y j = (Sum.inl s, Sum.inl a)) ∧
    (¬ Even j.1 → ∃ (sa : S × A) (v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}),
      y ⟨j.1 - 1, by omega⟩ = (Sum.inl sa.1, Sum.inl sa.2) ∧
      y j = (Sum.inr sa, Sum.inr ⟨sa, v⟩))

private lemma prefixProb_ne_zero_valid (M : PolytopicRMDP S A) (s₀ : S)
    (σ : MaxPolicy (inducedTBSG M)) (π : MinPolicy (inducedTBSG M)) :
    ∀ (m : ℕ) (y : Fin (m + 1) → InducedState S A × InducedAction M),
      prefixProb
        (PMF.map (fun a ↦ (Sum.inl s₀, a))
          (tbsgActionDist (inducedTBSG M) σ π [] (Sum.inl s₀)))
        (fun h sa ↦ PMF.bind ((inducedTBSG M).trans sa.1 sa.2) fun s' ↦
          PMF.map (fun a' ↦ (s', a')) (tbsgActionDist (inducedTBSG M) σ π (h ++ [sa]) s'))
        m y ≠ 0 →
      IsValidPrefix M m y := by
  intro m
  induction m with
  | zero =>
    intro y hne j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    refine ⟨fun _ ↦ ?_, fun hodd ↦ False.elim (hodd ⟨0, rfl⟩)⟩
    rw [prefixProb_zero, PMF.map_apply] at hne
    by_contra hbad
    apply hne
    rw [tsum_eq_zero_iff]
    intro act
    split_ifs with heq
    · rw [tbsgActionDist_of_isMax (inducedTBSG M) σ π [] (Sum.inl s₀)
        (inducedTBSG_isMax_inl M s₀)]
      refine (PMF.apply_eq_zero_iff _ _).mpr fun hsupp ↦ ?_
      have hav := σ.support_subset [] (Sum.inl s₀) (inducedTBSG_isMax_inl M s₀) hsupp
      rw [Finset.mem_coe, inducedTBSG_avail_inl, Finset.mem_map] at hav
      obtain ⟨a, _, ha⟩ := hav
      have hact' : act = Sum.inl a := ha.symm
      exact hbad ⟨s₀, a, by rw [heq, hact']⟩
    · rfl
  | succ m ih =>
    intro y hne
    rw [prefixProb_succ] at hne
    have hprev_ne : prefixProb _ _ m (fun i ↦ y i.castSucc) ≠ 0 := left_ne_zero_of_mul hne
    have hstep_ne :
        (PMF.bind ((inducedTBSG M).trans (y (Fin.last m).castSucc).1 (y (Fin.last m).castSucc).2)
          fun s' ↦ PMF.map (fun a' ↦ (s', a'))
            (tbsgActionDist (inducedTBSG M) σ π
              ((List.ofFn fun i : Fin m ↦ y i.castSucc.castSucc) ++ [y (Fin.last m).castSucc])
              s'))
          (y (Fin.last (m + 1))) ≠ 0 := right_ne_zero_of_mul hne
    have hvalid_prev : IsValidPrefix M m (fun i ↦ y i.castSucc) := ih _ hprev_ne
    intro j
    by_cases hj : j.1 ≤ m
    · have hj' : j = (⟨j.1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [hj']
      have hvp := hvalid_prev ⟨j.1, by omega⟩
      refine ⟨hvp.1, fun hodd ↦ ?_⟩
      obtain ⟨sa, v, h1, h2⟩ := hvp.2 hodd
      exact ⟨sa, v, h1, h2⟩
    · have hjlast : j = Fin.last (m + 1) := Fin.ext (by simp; omega)
      subst hjlast
      have hlast_prev := hvalid_prev (Fin.last m)
      refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
      · have hodd_m : ¬ Even m := by
          simp only [Fin.val_last] at heven
          intro hm; obtain ⟨k, hk⟩ := hm; obtain ⟨l, hl⟩ := heven; omega
        obtain ⟨sa, v, _, hm_eq⟩ := hlast_prev.2 (by simpa using hodd_m)
        simp only [hm_eq, inducedTBSG_trans_inr] at hstep_ne
        by_contra hbad
        apply hstep_ne
        rw [PMF.bind_apply, tsum_eq_zero_iff]
        intro s'
        cases s' with
        | inr sa' =>
          have h0 : (PMF.map Sum.inl v.1) (Sum.inr sa') = 0 := by simp [PMF.map_apply]
          rw [h0, zero_mul]
        | inl s'' =>
          suffices hmap0 :
              (PMF.map (fun a' ↦ (Sum.inl s'', a'))
                (tbsgActionDist (inducedTBSG M) σ π _ (Sum.inl s'')))
                (y (Fin.last (m + 1))) = 0 by
            rw [hmap0, mul_zero]
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro act
          split_ifs with heq
          · rw [tbsgActionDist_of_isMax (inducedTBSG M) σ π _ (Sum.inl s'')
              (inducedTBSG_isMax_inl M s'')]
            refine (PMF.apply_eq_zero_iff _ _).mpr fun hsupp ↦ ?_
            have hav := σ.support_subset _ (Sum.inl s'') (inducedTBSG_isMax_inl M s'') hsupp
            rw [Finset.mem_coe, inducedTBSG_avail_inl, Finset.mem_map] at hav
            obtain ⟨a, _, ha⟩ := hav
            have hact' : act = Sum.inl a := ha.symm
            exact hbad ⟨s'', a, by rw [heq, hact']⟩
          · rfl
      · have heven_m : Even m := by
          simp only [Fin.val_last] at hodd
          rcases Nat.even_or_odd m with hm | ⟨k, hk⟩
          · exact hm
          · exact False.elim (hodd ⟨k + 1, by omega⟩)
        obtain ⟨s, a, hm_eq⟩ := hlast_prev.1 (by simpa using heven_m)
        simp only [hm_eq, inducedTBSG_trans_inl, PMF.pure_bind] at hstep_ne
        by_contra hbad
        apply hstep_ne
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro act
        split_ifs with heq
        · rw [tbsgActionDist_of_isMin (inducedTBSG M) σ π _ (Sum.inr (s, a))
            (inducedTBSG_isMax_inr M (s, a))]
          refine (PMF.apply_eq_zero_iff _ _).mpr fun hsupp ↦ ?_
          have hav := π.support_subset _ (Sum.inr (s, a)) (inducedTBSG_isMax_inr M (s, a)) hsupp
          rw [Finset.mem_coe, inducedTBSG_avail_inr] at hav
          obtain ⟨v, hv⟩ := hav
          refine hbad ⟨(s, a), v, ?_, by rw [heq, hv]⟩
          have heq_idx : (⟨(Fin.last (m + 1)).1 - 1, by omega⟩ : Fin (m + 2)) =
              (Fin.last m).castSucc := Fin.ext (by simp)
          rw [heq_idx]
          exact hm_eq
        · rfl

/-- Almost every trajectory of `inducedTBSG M` starting from `Sum.inl s₀` alternates between Max
pairs `(Sum.inl s, Sum.inl a)` at even steps and Min pairs `(Sum.inr (s, a), Sum.inr ⟨(s, a), v⟩)`
at odd steps. -/
theorem ae_inducedTBSG_alternating (M : PolytopicRMDP S A) (s₀ : S)
    (σ : MaxPolicy (inducedTBSG M)) (π : MinPolicy (inducedTBSG M)) :
    ∀ᵐ ω ∂(tbsgTrajMeasureFrom (inducedTBSG M) (Sum.inl s₀) σ π),
      ∀ k : ℕ,
        (∃ s a, (ω (2 * k)).val = (Sum.inl s, Sum.inl a)) ∧
        (∃ (sa : S × A) (v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}),
          (ω (2 * k)).val = (Sum.inl sa.1, Sum.inl sa.2) ∧
          (ω (2 * k + 1)).val = (Sum.inr sa, Sum.inr ⟨sa, v⟩)) := by
  classical
  rw [ae_all_iff]
  intro k
  let bad : Set (ℕ → Discrete (InducedState S A × InducedAction M)) :=
    {ω | ¬ ((∃ s a, (ω (2 * k)).val = (Sum.inl s, Sum.inl a)) ∧
      (∃ (sa : S × A) (v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}),
        (ω (2 * k)).val = (Sum.inl sa.1, Sum.inl sa.2) ∧
        (ω (2 * k + 1)).val = (Sum.inr sa, Sum.inr ⟨sa, v⟩)))}
  rw [ae_iff]
  have hsub : bad ⊆ ⋃ y : {y : Fin (2 * k + 2) → InducedState S A × InducedAction M //
      ¬ IsValidPrefix M (2 * k + 1) y},
      {ω | ∀ j : Fin (2 * k + 2), (ω j.1).val = y.1 j} := by
    intro ω hω
    simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun j ↦ (ω j.1).val, ?_, fun _ ↦ rfl⟩
    intro hv
    apply hω
    have h1 := (hv ⟨2 * k, by omega⟩).1 ⟨k, by simp; omega⟩
    have h2 := (hv ⟨2 * k + 1, by omega⟩).2 (by intro ⟨l, hl⟩; simp at hl; omega)
    exact ⟨h1, h2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨y, hy⟩ ↦ ?_)
  rw [tbsgTrajMeasureFrom_eq, trajMeasureOfStep_cylinder_singleton]
  by_contra hne
  exact hy (prefixProb_ne_zero_valid M s₀ σ π (2 * k + 1) y hne)

/-- Exact finite-cylinder pushforward identity: the sum of `prefixProb` over all length-`(2n + 1)`
prefixes of `inducedTBSG M` whose even-step projection is `x : Fin (n + 1) → S × A` equals the
RMDP `prefixProb` of `x`. -/
private theorem sum_prefixProb_inducedTBSG_eq_rmdp [DecidableEq S] [DecidableEq A]
    (M : PolytopicRMDP S A) (s₀ : S)
    (σ : AgentPolicy S A) (π : EnvPolicy M) (n : ℕ) (x : Fin (n + 1) → S × A) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * n + 1) → InducedState S A × InducedAction M ↦
        ∀ i : Fin (n + 1), toRMDPPair M (y ⟨2 * i.1, by omega⟩) = x i),
      prefixProb
        (PMF.map (fun a ↦ (Sum.inl s₀, a))
          (tbsgActionDist (inducedTBSG M) (phiAgentPolicy M σ) (psiEnvPolicy M π) [] (Sum.inl s₀)))
        (fun h sa ↦ PMF.bind ((inducedTBSG M).trans sa.1 sa.2) fun s' ↦
          PMF.map (fun a' ↦ (s', a'))
            (tbsgActionDist (inducedTBSG M) (phiAgentPolicy M σ) (psiEnvPolicy M π) (h ++ [sa]) s'))
        (2 * n) y =
      prefixProb
        (PMF.map (fun a ↦ (s₀, a)) (σ.choose [] s₀))
        (fun h sa ↦ PMF.bind (π.choose h sa.1 sa.2) fun s' ↦
          PMF.map (fun a' ↦ (s', a')) (σ.choose (h ++ [sa]) s'))
        n x := by
  classical
  let G := inducedTBSG M
  let σG := phiAgentPolicy M σ
  let πG := psiEnvPolicy M π
  let initG : PMF (InducedState S A × InducedAction M) :=
    PMF.map (fun a ↦ ((Sum.inl s₀ : InducedState S A), a))
      (tbsgActionDist G σG πG [] (Sum.inl s₀))
  let stepG : List (InducedState S A × InducedAction M) →
      InducedState S A × InducedAction M → PMF (InducedState S A × InducedAction M) :=
    fun h sa ↦ PMF.bind (G.trans sa.1 sa.2) fun s' ↦
      PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σG πG (h ++ [sa]) s')
  let initM := PMF.map (fun a ↦ (s₀, a)) (σ.choose [] s₀)
  let stepM : List (S × A) → S × A → PMF (S × A) :=
    fun h sa ↦ PMF.bind (π.choose h sa.1 sa.2) fun s' ↦
      PMF.map (fun a' ↦ (s', a')) (σ.choose (h ++ [sa]) s')
  change ∑ y ∈ _, prefixProb initG stepG (2 * n) y = prefixProb initM stepM n x
  induction n with
  | zero =>
    let y₀ : Fin 1 → InducedState S A × InducedAction M :=
      fun _ ↦ (Sum.inl (x 0).1, Sum.inl (x 0).2)
    have hsingle :
        ∑ y ∈ Finset.univ.filter (fun y : Fin 1 → InducedState S A × InducedAction M ↦
            ∀ i : Fin 1, toRMDPPair M (y ⟨2 * i.1, by omega⟩) = x i),
          prefixProb initG stepG 0 y = prefixProb initG stepG 0 y₀ := by
      rw [Finset.sum_eq_single y₀]
      · intro y hy hne
        by_contra hp0
        have hv := prefixProb_ne_zero_valid M s₀ σG πG 0 y hp0
        obtain ⟨s, a, hy0⟩ := (hv 0).1 ⟨0, rfl⟩
        have hproj : toRMDPPair M (y 0) = x 0 := (Finset.mem_filter.mp hy).2 0
        rw [hy0, toRMDPPair_inl] at hproj
        apply hne
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [hy0]
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst hproj))
          (congrArg Sum.inl (congrArg Prod.snd hproj))
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
    rw [hsingle, prefixProb_zero, prefixProb_zero]
    dsimp only [initG, initM, y₀]
    rw [tbsgActionDist_of_isMax G σG πG [] (Sum.inl s₀) (inducedTBSG_isMax_inl M s₀),
      phiAgentPolicy_choose_inl, extractEvenPairs_nil]
    by_cases hs : (x 0).1 = s₀
    · rw [PMF.map_apply, tsum_eq_single (Sum.inl (x 0).2)]
      · rw [hs]
        simp only [↓reduceIte]
        rw [PMF.map_apply, tsum_eq_single (x 0).2]
        · simp only [↓reduceIte]
          rw [PMF.map_apply, tsum_eq_single (x 0).2]
          · have hx0 : (s₀, (x 0).2) = x 0 := Prod.ext hs.symm rfl
            simp only [hx0, ↓reduceIte]
          · intro b hb
            split_ifs with heq
            · exact absurd (congrArg Prod.snd heq).symm hb
            · rfl
        · intro b hb; simp [hb.symm]
      · intro act hact
        split_ifs with heq
        · exact absurd (congrArg Prod.snd heq).symm hact
        · rfl
    · have hl : (PMF.map (fun a : InducedAction M ↦ ((Sum.inl s₀ : InducedState S A), a))
          (PMF.map (Sum.inl : A → InducedAction M) (σ.choose [] s₀)))
            (Sum.inl (x 0).1, Sum.inl (x 0).2) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro act
        split_ifs with heq
        · exact absurd (Sum.inl.inj (congrArg Prod.fst heq)) hs
        · rfl
      have hr : (PMF.map (fun a ↦ (s₀, a)) (σ.choose [] s₀)) (x 0) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro b
        split_ifs with heq
        · exact absurd (congrArg Prod.fst heq) hs
        · rfl
      rw [hl, hr]
  | succ m ih =>
    let x' : Fin (m + 1) → S × A := fun i ↦ x i.castSucc
    let sLast : S := (x (Fin.last m).castSucc).1
    let aLast : A := (x (Fin.last m).castSucc).2
    let sNext : S := (x (Fin.last (m + 1))).1
    let aNext : A := (x (Fin.last (m + 1))).2
    let V := {v : PMF S // v ∈ M.vertices sLast aLast}
    let S_prev : Finset (Fin (2 * m + 1) → InducedState S A × InducedAction M) :=
      Finset.univ.filter fun y' ↦ ∀ i : Fin (m + 1), toRMDPPair M (y' ⟨2 * i.1, by omega⟩) = x' i
    let S_cur : Finset (Fin (2 * (m + 1) + 1) → InducedState S A × InducedAction M) :=
      Finset.univ.filter fun y ↦ ∀ i : Fin (m + 2), toRMDPPair M (y ⟨2 * i.1, by omega⟩) = x i
    -- Assemble `(y', v)` into a length-`(2m + 3)` prefix
    let extY : (Fin (2 * m + 1) → InducedState S A × InducedAction M) → V →
        (Fin (2 * (m + 1) + 1) → InducedState S A × InducedAction M) :=
      fun y' v j ↦
        if hj1 : j.1 < 2 * m + 1 then y' ⟨j.1, hj1⟩
        else if hj2 : j.1 = 2 * m + 1 then (Sum.inr (sLast, aLast), Sum.inr ⟨(sLast, aLast), v⟩)
        else (Sum.inl sNext, Sum.inl aNext)
    have hext_mem : ∀ y' ∈ S_prev, ∀ v : V, extY y' v ∈ S_cur := by
      intro y' hy' v
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      by_cases hi : i.1 < m + 1
      · have hlt : 2 * i.1 < 2 * m + 1 := by omega
        simp only [extY, hlt, ↓reduceDIte]
        exact (Finset.mem_filter.mp hy').2 ⟨i.1, hi⟩
      · have hilast : i = Fin.last (m + 1) := Fin.ext (by simp; omega)
        subst hilast
        have h1 : ¬ (2 * (m + 1) < 2 * m + 1) := by omega
        have h2 : ¬ (2 * (m + 1) = 2 * m + 1) := by omega
        simp only [extY, Fin.val_last, h1, h2, ↓reduceDIte, toRMDPPair_inl, sNext, aNext,
          Prod.mk.eta]
    have hext_inj : ∀ y₁ y₂ v₁ v₂, extY y₁ v₁ = extY y₂ v₂ → y₁ = y₂ ∧ v₁ = v₂ := by
      intro y₁ y₂ v₁ v₂ heq
      constructor
      · funext j
        have h := congrFun heq ⟨j.1, by omega⟩
        have hjlt : j.1 < 2 * m + 1 := j.2
        simp only [extY, hjlt, ↓reduceDIte] at h
        exact h
      · have h := congrFun heq ⟨2 * m + 1, by omega⟩
        have h1 : ¬ (2 * m + 1 < 2 * m + 1) := lt_irrefl _
        simp only [extY, h1, ↓reduceDIte] at h
        have h2 := Sum.inr.inj (congrArg Prod.snd h)
        exact eq_of_heq (Sigma.ext_iff.mp h2).2
    -- Every nonzero term in `S_cur` lies in the image of `extY` on `S_prev × V`
    let S_img : Finset (Fin (2 * (m + 1) + 1) → InducedState S A × InducedAction M) :=
      (S_prev ×ˢ (Finset.univ : Finset V)).image fun p ↦ extY p.1 p.2
    have hsub : S_img ⊆ S_cur := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨y', v⟩, hp, rfl⟩
      exact hext_mem y' (Finset.mem_product.mp hp).1 v
    have hsum_eq :
        ∑ y ∈ S_cur, prefixProb initG stepG (2 * (m + 1)) y =
          ∑ y' ∈ S_prev, ∑ v : V, prefixProb initG stepG (2 * (m + 1)) (extY y' v) := by
      have h1 : ∑ y ∈ S_cur, prefixProb initG stepG (2 * (m + 1)) y =
          ∑ y ∈ S_img, prefixProb initG stepG (2 * (m + 1)) y := by
        symm
        refine Finset.sum_subset hsub fun y hy hnot ↦ ?_
        by_contra hne
        have hv := prefixProb_ne_zero_valid M s₀ σG πG (2 * (m + 1)) y hne
        have hy_prev : (fun j : Fin (2 * m + 1) ↦ y ⟨j.1, by omega⟩) ∈ S_prev := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp hy).2 i.castSucc⟩
        obtain ⟨sa, v, hprev_eq, hodd_eq⟩ :=
          (hv ⟨2 * m + 1, by omega⟩).2 (by intro ⟨k, hk⟩; simp at hk; omega)
        have hsa : sa = (sLast, aLast) := by
          have hproj := (Finset.mem_filter.mp hy).2 (Fin.last m).castSucc
          have hidx : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
              ⟨2 * ((Fin.last m).castSucc : Fin (m + 2)).1, by omega⟩ := Fin.ext (by simp)
          rw [hidx] at hprev_eq
          rw [hprev_eq, toRMDPPair_inl] at hproj
          exact hproj
        subst hsa
        obtain ⟨s2, a2, heven_eq⟩ := (hv ⟨2 * (m + 1), by omega⟩).1 ⟨m + 1, by simp; omega⟩
        have hnext : (s2, a2) = (sNext, aNext) := by
          have hproj := (Finset.mem_filter.mp hy).2 (Fin.last (m + 1))
          have hidx : (⟨2 * (m + 1), by omega⟩ : Fin (2 * (m + 1) + 1)) =
              ⟨2 * (Fin.last (m + 1)).1, by omega⟩ := Fin.ext (by simp)
          rw [hidx] at heven_eq
          rw [heven_eq, toRMDPPair_inl] at hproj
          exact hproj
        have hs2 : s2 = sNext := congrArg Prod.fst hnext
        have ha2 : a2 = aNext := congrArg Prod.snd hnext
        subst hs2; subst ha2
        apply hnot
        refine Finset.mem_image.mpr ⟨(fun j ↦ y ⟨j.1, by omega⟩, v),
          Finset.mem_product.mpr ⟨hy_prev, Finset.mem_univ v⟩, ?_⟩
        funext j
        dsimp only [extY]
        split_ifs with hj1 hj2
        · rfl
        · have hj' : j = ⟨2 * m + 1, by omega⟩ := Fin.ext hj2
          rw [hj', hodd_eq]
        · have hj' : j = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by simp at hj1 hj2 ⊢; omega)
          rw [hj', heven_eq]
      rw [h1, Finset.sum_image, Finset.sum_product]
      intro p₁ _ p₂ _ heq
      obtain ⟨h1', h2'⟩ := hext_inj p₁.1 p₂.1 p₁.2 p₂.2 heq
      exact Prod.ext h1' h2'
    -- Evaluate `∑ v, prefixProb (2*(m+1)) (extY y' v)` for each `y' ∈ S_prev`
    have hhist_eq : ∀ y' ∈ S_prev,
        extractEvenPairs M (List.ofFn fun i : Fin (2 * m) ↦ y' i.castSucc) =
          List.ofFn fun i : Fin m ↦ x' i.castSucc := by
      intro y' hy'
      have hgen : ∀ (k : ℕ) (hk : 2 * k ≤ 2 * m),
          extractEvenPairs M (List.ofFn fun i : Fin (2 * k) ↦ y' ⟨i.1, by omega⟩) =
            List.ofFn fun i : Fin k ↦ x' ⟨i.1, by omega⟩ := by
        intro k hk
        induction k with
        | zero => simp [extractEvenPairs]
        | succ r ihr =>
          have hsplit :
              (List.ofFn fun i : Fin (2 * (r + 1)) ↦ y' ⟨i.1, by omega⟩) =
                (List.ofFn fun i : Fin (2 * r) ↦ y' ⟨i.1, by omega⟩) ++
                  [y' ⟨2 * r, by omega⟩, y' ⟨2 * r + 1, by omega⟩] := by
            refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
            rw [List.getElem_ofFn]
            by_cases hlt : j < 2 * r
            · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
            · rw [List.getElem_append_right (by simp; omega)]
              have hd : j - 2 * r = 0 ∨ j - 2 * r = 1 := by simp at hj1; omega
              rcases hd with h0 | h1
              · simp only [List.length_ofFn, h0, List.getElem_cons_zero]
                congr 1; exact Fin.ext (by dsimp; omega)
              · simp only [List.length_ofFn, h1, List.getElem_cons_succ, List.getElem_cons_zero]
                congr 1; exact Fin.ext (by dsimp; omega)
          rw [hsplit, extractEvenPairs_append_pair M _
            (by rw [List.length_ofFn]; exact ⟨r, by omega⟩), ihr (by omega)]
          have hpair : toRMDPPair M (y' ⟨2 * r, by omega⟩) = x' ⟨r, by omega⟩ :=
            (Finset.mem_filter.mp hy').2 ⟨r, by omega⟩
          rw [hpair, List.ofFn_succ', List.concat_eq_append]
          rfl
      exact hgen m le_rfl
    have hstep_sum : ∀ y' ∈ S_prev,
        ∑ v : V, prefixProb initG stepG (2 * (m + 1)) (extY y' v) =
          prefixProb initG stepG (2 * m) y' *
            stepM (List.ofFn fun i : Fin m ↦ x' i.castSucc) (sLast, aLast) (sNext, aNext) := by
      intro y' hy'
      by_cases hp0 : prefixProb initG stepG (2 * m) y' = 0
      · rw [hp0, zero_mul]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hstep1 :
            prefixProb initG stepG (2 * (m + 1)) (extY y' v) =
              prefixProb initG stepG (2 * m + 1) (fun i ↦ extY y' v i.castSucc) *
                stepG (List.ofFn fun i : Fin (2 * m + 1) ↦ extY y' v i.castSucc.castSucc)
                  (extY y' v (Fin.last (2 * m + 1)).castSucc)
                  (extY y' v (Fin.last (2 * (m + 1)))) := prefixProb_succ _ _ (2 * m + 1) _
        have hstep2 :
            prefixProb initG stepG (2 * m + 1) (fun i ↦ extY y' v i.castSucc) =
              prefixProb initG stepG (2 * m) (fun i ↦ extY y' v i.castSucc.castSucc) *
                stepG (List.ofFn fun i : Fin (2 * m) ↦ extY y' v i.castSucc.castSucc.castSucc)
                  (extY y' v (Fin.last (2 * m)).castSucc.castSucc)
                  (extY y' v (Fin.last (2 * m + 1)).castSucc) := prefixProb_succ _ _ (2 * m) _
        have hy'_eq : (fun i : Fin (2 * m + 1) ↦ extY y' v i.castSucc.castSucc) = y' := by
          funext i
          have hi : (i.castSucc.castSucc : Fin (2 * (m + 1) + 1)).1 < 2 * m + 1 := i.2
          simp only [extY, hi, ↓reduceDIte]; rfl
        rw [hstep1, hstep2, hy'_eq, hp0, zero_mul, zero_mul]
      · have hvalid := prefixProb_ne_zero_valid M s₀ σG πG (2 * m) y' hp0
        obtain ⟨sL, aL, hy'_last⟩ := (hvalid (Fin.last (2 * m))).1 ⟨m, by simp; omega⟩
        have hsLaL : (sL, aL) = (sLast, aLast) := by
          have hproj := (Finset.mem_filter.mp hy').2 (Fin.last m)
          have hidx : (⟨2 * (Fin.last m).1, by omega⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) :=
            Fin.ext (by simp)
          rw [hidx, hy'_last, toRMDPPair_inl] at hproj
          exact hproj
        have hsL : sL = sLast := congrArg Prod.fst hsLaL
        have haL : aL = aLast := congrArg Prod.snd hsLaL
        subst hsL; subst haL
        let histM : List (S × A) := List.ofFn fun i : Fin m ↦ x' i.castSucc
        let histG : List (InducedState S A × InducedAction M) :=
          List.ofFn fun i : Fin (2 * m) ↦ y' i.castSucc
        have hhistG_even : Even histG.length := by rw [List.length_ofFn]; exact ⟨m, by omega⟩
        have hhistG_ext : extractEvenPairs M histG = histM := hhist_eq y' hy'
        have hterm : ∀ v : V,
            prefixProb initG stepG (2 * (m + 1)) (extY y' v) =
              prefixProb initG stepG (2 * m) y' *
                ((vertexMixture M sLast aLast (π.mem_uncert histM sLast aLast) v * v.1 sNext) *
                  σ.choose (histM ++ [(sLast, aLast)]) sNext aNext) := by
          intro v
          have hstep1 :
              prefixProb initG stepG (2 * (m + 1)) (extY y' v) =
                prefixProb initG stepG (2 * m + 1) (fun i ↦ extY y' v i.castSucc) *
                  stepG (List.ofFn fun i : Fin (2 * m + 1) ↦ extY y' v i.castSucc.castSucc)
                    (extY y' v (Fin.last (2 * m + 1)).castSucc)
                    (extY y' v (Fin.last (2 * (m + 1)))) := prefixProb_succ _ _ (2 * m + 1) _
          have hstep2 := prefixProb_succ initG stepG (2 * m) (fun i ↦ extY y' v i.castSucc)
          have hy'_eq : (fun i : Fin (2 * m + 1) ↦ extY y' v i.castSucc.castSucc) = y' := by
            funext i
            have hi : (i.castSucc.castSucc : Fin (2 * (m + 1) + 1)).1 < 2 * m + 1 := i.2
            simp only [extY, hi, ↓reduceDIte]; rfl
          have hlast0 : extY y' v (Fin.last (2 * m)).castSucc.castSucc =
              (Sum.inl sLast, Sum.inl aLast) := by
            have h1 : extY y' v (Fin.last (2 * m)).castSucc.castSucc = y' (Fin.last (2 * m)) := by
              simp only [extY, Fin.val_castSucc, Fin.val_last, lt_add_one, ↓reduceDIte]; rfl
            rw [h1, hy'_last]
          have hlast1 : extY y' v (Fin.last (2 * m + 1)).castSucc =
              (Sum.inr (sLast, aLast), Sum.inr ⟨(sLast, aLast), v⟩) := by
            simp only [extY, Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte]
          have hlast2 : extY y' v (Fin.last (2 * (m + 1))) = (Sum.inl sNext, Sum.inl aNext) := by
            have h1 : ¬ (2 * (m + 1) < 2 * m + 1) := by omega
            have h2 : ¬ (2 * (m + 1) = 2 * m + 1) := by omega
            simp only [extY, Fin.val_last, h1, h2, ↓reduceDIte]
          have hlist0 : (List.ofFn fun i : Fin (2 * m) ↦ extY y' v i.castSucc.castSucc.castSucc) =
              histG := by
            congr 1; funext i
            have hi : (i.castSucc.castSucc.castSucc : Fin (2 * (m + 1) + 1)).1 < 2 * m + 1 := by
              simp
            simp only [extY, hi, ↓reduceDIte]; rfl
          have hlist1 : (List.ofFn fun i : Fin (2 * m + 1) ↦ extY y' v i.castSucc.castSucc) =
              histG ++ [(Sum.inl sLast, Sum.inl aLast)] := by
            rw [List.ofFn_succ', List.concat_eq_append, hlast0]
            exact congrArg (· ++ [(Sum.inl sLast, Sum.inl aLast)]) hlist0
          have hs1 :
              stepG histG (Sum.inl sLast, Sum.inl aLast)
                (Sum.inr (sLast, aLast), Sum.inr ⟨(sLast, aLast), v⟩) =
                vertexMixture M sLast aLast (π.mem_uncert histM sLast aLast) v := by
            dsimp only [stepG]
            rw [inducedTBSG_trans_inl, PMF.pure_bind,
              tbsgActionDist_of_isMin G σG πG _ (Sum.inr (sLast, aLast))
                (inducedTBSG_isMax_inr M (sLast, aLast)),
              psiEnvPolicy_choose_inr,
              extractEvenPairs_append_single M histG hhistG_even _, hhistG_ext]
            rw [PMF.map_apply, tsum_eq_single (Sum.inr ⟨(sLast, aLast), v⟩)]
            · simp only [↓reduceIte]
              rw [PMF.map_apply, tsum_eq_single v]
              · simp
              · intro w hw
                split_ifs with heq
                · exact absurd (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj heq)).2).symm hw
                · rfl
            · intro act hact
              split_ifs with heq
              · exact absurd (congrArg Prod.snd heq).symm hact
              · rfl
          have hs2 :
              stepG (histG ++ [(Sum.inl sLast, Sum.inl aLast)])
                (Sum.inr (sLast, aLast), Sum.inr ⟨(sLast, aLast), v⟩)
                (Sum.inl sNext, Sum.inl aNext) =
                v.1 sNext * σ.choose (histM ++ [(sLast, aLast)]) sNext aNext := by
            dsimp only [stepG]
            rw [inducedTBSG_trans_inr, List.append_assoc, List.singleton_append]
            rw [PMF.bind_apply, tsum_eq_single (Sum.inl sNext)]
            · have hv_map : (PMF.map (Sum.inl : S → InducedState S A) v.1) (Sum.inl sNext) =
                  v.1 sNext := by
                rw [PMF.map_apply, tsum_eq_single sNext]
                · simp
                · intro s' hs'; simp [hs'.symm]
              rw [hv_map, tbsgActionDist_of_isMax G σG πG _ (Sum.inl sNext)
                (inducedTBSG_isMax_inl M sNext), phiAgentPolicy_choose_inl,
                extractEvenPairs_append_pair M histG hhistG_even _, hhistG_ext, toRMDPPair_inl]
              congr 1
              rw [PMF.map_apply, tsum_eq_single (Sum.inl aNext)]
              · simp only [↓reduceIte]
                rw [PMF.map_apply, tsum_eq_single aNext]
                · simp
                · intro b hb; simp [hb.symm]
              · intro act hact
                split_ifs with heq
                · exact absurd (congrArg Prod.snd heq).symm hact
                · rfl
            · intro s' hs'
              suffices h0 : (PMF.map (fun a' ↦ (s', a'))
                  (tbsgActionDist G σG πG _ s')) (Sum.inl sNext, Sum.inl aNext) = 0 by
                rw [h0, mul_zero]
              rw [PMF.map_apply, tsum_eq_zero_iff]
              intro act
              split_ifs with heq
              · exact absurd (congrArg Prod.fst heq).symm hs'
              · rfl
          rw [hstep1, hstep2, hlist0, hlist1, hy'_eq, hlast0, hlast1, hlast2, hs1, hs2]
          ring
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        have hmix : ∑ v : V, vertexMixture M sLast aLast (π.mem_uncert histM sLast aLast) v *
            v.1 sNext = π.choose histM sLast aLast sNext := by
          have hb := congrArg (fun p : PMF S ↦ p sNext)
            (vertexMixture_bind M sLast aLast (π.mem_uncert histM sLast aLast))
          rw [PMF.bind_apply, tsum_fintype] at hb
          exact hb
        rw [hmix]
        dsimp only [stepM]
        rw [PMF.bind_apply, tsum_eq_single sNext]
        · congr 1
          rw [PMF.map_apply, tsum_eq_single aNext]
          · simp only [↓reduceIte]; rfl
          · intro b hb
            split_ifs with heq
            · exact absurd (congrArg Prod.snd heq).symm hb
            · rfl
        · intro s' hs'
          suffices h0 : (PMF.map (fun a' ↦ (s', a'))
              (σ.choose (histM ++ [(sLast, aLast)]) s')) (sNext, aNext) = 0 by
            rw [h0, mul_zero]
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro b
          split_ifs with heq
          · exact absurd (congrArg Prod.fst heq).symm hs'
          · rfl
    rw [hsum_eq, Finset.sum_congr rfl hstep_sum, ← Finset.sum_mul, ih x', prefixProb_succ]

/-- **Exact Pushforward Measure Equality** (strengthening Appendix A Step 2 of `arXiv:2312.13912`):
the even-step projection `projEven M` pushes forward `tbsgTrajMeasureFrom (inducedTBSG M)
(Sum.inl s₀) (Φ σ) (Ψ π)` to the EXACT RMDP trajectory measure `rmdpTrajMeasureFrom M s₀ σ π`. -/
theorem map_projEven_inducedTBSG_eq_rmdp (M : PolytopicRMDP S A) (s₀ : S)
    (σ : AgentPolicy S A) (π : EnvPolicy M) :
    (tbsgTrajMeasureFrom (inducedTBSG M) (Sum.inl s₀)
        (phiAgentPolicy M σ) (psiEnvPolicy M π)).map (projEven M) =
      rmdpTrajMeasureFrom M s₀ σ π := by
  classical
  have _ : IsProbabilityMeasure
      ((tbsgTrajMeasureFrom (inducedTBSG M) (Sum.inl s₀)
        (phiAgentPolicy M σ) (psiEnvPolicy M π)).map (projEven M)) :=
    ⟨by rw [Measure.map_apply (measurable_projEven M) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine measure_pi_eq_of_cylinder_singleton fun n x ↦ ?_
  have hmeas_cyl : MeasurableSet
      {τ : ℕ → Discrete (S × A) | ∀ i : Fin (n + 1), (τ i.1).val = x i} := by
    have : {τ : ℕ → Discrete (S × A) | ∀ i : Fin (n + 1), (τ i.1).val = x i} =
        ⋂ i : Fin (n + 1), (fun τ : ℕ → Discrete (S × A) ↦ τ i.1) ⁻¹' {Discrete.mk (x i)} := by
      ext τ; simp [Discrete.ext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ (MeasurableSet.singleton _).preimage (measurable_pi_apply _)
  rw [Measure.map_apply (measurable_projEven M) hmeas_cyl]
  let S_cur : Finset (Fin (2 * n + 1) → InducedState S A × InducedAction M) :=
    Finset.univ.filter fun y ↦ ∀ i : Fin (n + 1), toRMDPPair M (y ⟨2 * i.1, by omega⟩) = x i
  let cyl : (Fin (2 * n + 1) → InducedState S A × InducedAction M) →
      Set (ℕ → Discrete (InducedState S A × InducedAction M)) :=
    fun y ↦ {ω | ∀ j : Fin (2 * n + 1), (ω j.1).val = y j}
  have hpre : projEven M ⁻¹' {τ | ∀ i : Fin (n + 1), (τ i.1).val = x i} =
      ⋃ y ∈ S_cur, cyl y := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, projEven, Set.mem_iUnion, S_cur,
      Finset.mem_filter, Finset.mem_univ, true_and, cyl]
    constructor
    · intro h
      exact ⟨fun j ↦ (ω j.1).val, h, fun _ ↦ rfl⟩
    · rintro ⟨y, hy, hω⟩ i
      rw [hω ⟨2 * i.1, by omega⟩]
      exact hy i
  have hcyl_meas : ∀ y ∈ S_cur, MeasurableSet (cyl y) := fun y _ ↦ by
    have : cyl y = ⋂ j : Fin (2 * n + 1),
        (fun ω : ℕ → Discrete (InducedState S A × InducedAction M) ↦ ω j.1) ⁻¹'
          {Discrete.mk (y j)} := by
      ext ω; simp [cyl, Discrete.ext_iff]
    rw [this]
    exact MeasurableSet.iInter fun j ↦ (MeasurableSet.singleton _).preimage (measurable_pi_apply _)
  have hcyl_disj : Set.PairwiseDisjoint (↑S_cur) cyl := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext j
    exact (h1 j).symm.trans (h2 j)
  rw [hpre, measure_biUnion_finset hcyl_disj hcyl_meas]
  simp_rw [cyl, tbsgTrajMeasureFrom_eq, trajMeasureOfStep_cylinder_singleton]
  rw [rmdpTrajMeasureFrom_eq, trajMeasureOfStep_cylinder_singleton]
  exact sum_prefixProb_inducedTBSG_eq_rmdp M s₀ σ π n x

end TrajectoryCorrespondence

section PayoffAndMainReduction

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Pointwise long-run average payoff equality on any alternating trajectory of `inducedTBSG M`:
the factor-2 rewards on even steps and 0 rewards on odd steps yield the exact same `liminf`
Cesàro average as the even-step RMDP trajectory `projEven M ω`. -/
theorem limAvgPayoff_inducedTBSG_eq (M : PolytopicRMDP S A)
    (ω : ℕ → Discrete (InducedState S A × InducedAction M))
    (halt : ∀ k : ℕ,
      (∃ s a, (ω (2 * k)).val = (Sum.inl s, Sum.inl a)) ∧
      (∃ (sa : S × A) (v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}),
        (ω (2 * k)).val = (Sum.inl sa.1, Sum.inl sa.2) ∧
        (ω (2 * k + 1)).val = (Sum.inr sa, Sum.inr ⟨sa, v⟩))) :
    limAvgPayoff (Function.uncurry (inducedTBSG M).reward) ω =
      limAvgPayoff (Function.uncurry M.reward) (projEven M ω) := by
  have _ : Nonempty (S × A) := ⟨(M.init, Classical.arbitrary A)⟩
  let rG := Function.uncurry (inducedTBSG M).reward
  let rM := Function.uncurry M.reward
  have heven_r : ∀ k : ℕ, rG (ω (2 * k)).val = 2 * rM (projEven M ω k).val := by
    intro k
    obtain ⟨s, a, h⟩ := (halt k).1
    simp only [rG, rM, projEven, h, toRMDPPair_inl, Function.uncurry, inducedTBSG_reward_inl]
  have hodd_r : ∀ k : ℕ, rG (ω (2 * k + 1)).val = 0 := by
    intro k
    obtain ⟨sa, v, _, h⟩ := (halt k).2
    simp only [rG, h, Function.uncurry, inducedTBSG_reward_inr]
  have hsum_even : ∀ K : ℕ,
      ∑ t ∈ Finset.range (2 * K + 1), rG (ω t).val =
        2 * ∑ k ∈ Finset.range (K + 1), rM (projEven M ω k).val := by
    intro K
    induction K with
    | zero => simp [heven_r 0]
    | succ K ih =>
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 from by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd_r K,
        show 2 * K + 1 + 1 = 2 * (K + 1) from by omega, heven_r (K + 1)]
      have hrhs : ∑ k ∈ Finset.range (K + 1 + 1), rM (projEven M ω k).val =
          (∑ k ∈ Finset.range (K + 1), rM (projEven M ω k).val) + rM (projEven M ω (K + 1)).val :=
        Finset.sum_range_succ _ (K + 1)
      rw [hrhs]
      ring
  have hsum_odd : ∀ K : ℕ,
      ∑ t ∈ Finset.range (2 * K + 2), rG (ω t).val =
        2 * ∑ k ∈ Finset.range (K + 1), rM (projEven M ω k).val := by
    intro K
    rw [Finset.sum_range_succ, hsum_even K, hodd_r K, add_zero]
  have hces_odd : ∀ K : ℕ, cesaroAvg rG ω (2 * K + 1) = cesaroAvg rM (projEven M ω) K := by
    intro K
    rw [cesaroAvg_eq, cesaroAvg_eq, show 2 * K + 1 + 1 = 2 * K + 2 from by omega, hsum_odd K]
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    push_cast
    field_simp [hK1.ne']
    ring
  have hces_even : ∀ K : ℕ,
      |cesaroAvg rG ω (2 * K) - cesaroAvg rM (projEven M ω) K| ≤
        rewardBound rM / (2 * (K : ℝ) + 1) := by
    intro K
    rw [cesaroAvg_eq, hsum_even K]
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h2K1 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
    have hdiff :
        1 / (((2 * K : ℕ) : ℝ) + 1) * (2 * ∑ k ∈ Finset.range (K + 1), rM (projEven M ω k).val) -
          cesaroAvg rM (projEven M ω) K =
          (1 / (2 * (K : ℝ) + 1)) * cesaroAvg rM (projEven M ω) K := by
      rw [cesaroAvg_eq]
      push_cast
      field_simp [hK1.ne', h2K1.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr h2K1), one_div_mul_eq_div]
    gcongr
    exact abs_cesaroAvg_le rM (projEven M ω) K
  let R := rewardBound rM
  have hbddG_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun N ↦ cesaroAvg rG ω N) :=
    ⟨-rewardBound rG, Filter.eventually_map.mpr (Eventually.of_forall fun N ↦
      (abs_le.mp (abs_cesaroAvg_le rG ω N)).1)⟩
  have hbddG_hi : Filter.IsBoundedUnder (· ≤ ·) atTop (fun N ↦ cesaroAvg rG ω N) :=
    ⟨rewardBound rG, Filter.eventually_map.mpr (Eventually.of_forall fun N ↦
      (abs_le.mp (abs_cesaroAvg_le rG ω N)).2)⟩
  have hbddM_lo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun K ↦ cesaroAvg rM (projEven M ω) K) :=
    ⟨-R, Filter.eventually_map.mpr (Eventually.of_forall fun K ↦
      (abs_le.mp (abs_cesaroAvg_le rM (projEven M ω) K)).1)⟩
  have hbddM_hi : Filter.IsBoundedUnder (· ≤ ·) atTop (fun K ↦ cesaroAvg rM (projEven M ω) K) :=
    ⟨R, Filter.eventually_map.mpr (Eventually.of_forall fun K ↦
      (abs_le.mp (abs_cesaroAvg_le rM (projEven M ω) K)).2)⟩
  rw [limAvgPayoff_eq, limAvgPayoff_eq]
  change Filter.liminf (fun N ↦ cesaroAvg rG ω N) atTop =
    Filter.liminf (fun K ↦ cesaroAvg rM (projEven M ω) K) atTop
  apply le_antisymm
  · refine le_of_forall_lt fun a ha ↦ ?_
    set ε := (Filter.liminf (fun N ↦ cesaroAvg rG ω N) atTop - a) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have ha' : a + ε < Filter.liminf (fun N ↦ cesaroAvg rG ω N) atTop := by linarith
    have hevG : ∀ᶠ N : ℕ in atTop, a + ε < cesaroAvg rG ω N :=
      Filter.eventually_lt_of_lt_liminf ha' hbddG_lo
    rw [Filter.eventually_atTop] at hevG
    obtain ⟨N₀, hN₀⟩ := hevG
    have hevM : ∀ᶠ K : ℕ in atTop, a + ε ≤ cesaroAvg rM (projEven M ω) K := by
      rw [Filter.eventually_atTop]
      exact ⟨N₀, fun K hK ↦ by rw [← hces_odd K]; exact (hN₀ (2 * K + 1) (by omega)).le⟩
    exact lt_of_lt_of_le (by linarith) (Filter.le_liminf_of_le hbddM_hi.isCoboundedUnder_ge hevM)
  · refine le_of_forall_lt fun a ha ↦ ?_
    set ε := (Filter.liminf (fun K ↦ cesaroAvg rM (projEven M ω) K) atTop - a) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have ha' : a + ε < Filter.liminf (fun K ↦ cesaroAvg rM (projEven M ω) K) atTop := by linarith
    have hevM : ∀ᶠ K : ℕ in atTop, a + ε < cesaroAvg rM (projEven M ω) K :=
      Filter.eventually_lt_of_lt_liminf ha' hbddM_lo
    rw [Filter.eventually_atTop] at hevM
    obtain ⟨K₀, hK₀⟩ := hevM
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * R / ε)
    have hevG : ∀ᶠ N : ℕ in atTop, a + ε / 2 ≤ cesaroAvg rG ω N := by
      rw [Filter.eventually_atTop]
      refine ⟨2 * max K₀ K₁ + 2, fun N hN ↦ ?_⟩
      rcases Nat.even_or_odd N with ⟨K, hK⟩ | ⟨K, hK⟩
      · have hK_eq : N = 2 * K := by omega
        subst hK_eq
        have hK_max : max K₀ K₁ ≤ K := by omega
        have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_max
        have hK_ge1 : K₁ ≤ K := le_trans (le_max_right _ _) hK_max
        have h1 := hK₀ K hK_ge0
        have h2 := (abs_le.mp (hces_even K)).1
        have h3 : R / (2 * (K : ℝ) + 1) ≤ ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hR_lt : 2 * R < (K₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₁
          have hK_le : (K₁ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK_ge1
          nlinarith
        linarith
      · subst hK
        have hK_max : max K₀ K₁ ≤ K := by omega
        have hK_ge0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_max
        rw [hces_odd K]
        linarith [hK₀ K hK_ge0]
    exact lt_of_lt_of_le (by linarith) (Filter.le_liminf_of_le hbddG_hi.isCoboundedUnder_ge hevG)

/-- Pointwise discounted-sum payoff equality on any alternating trajectory of `inducedDiscTBSG M`
with discount factor `√γ` (`arXiv:2312.13912`, Remark 1 & Appendix C, `main.tex:818-823`). -/
theorem discPayoff_inducedDiscTBSG_eq (M : PolytopicRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → Discrete (InducedState S A × InducedAction M))
    (halt : ∀ k : ℕ,
      (∃ s a, (ω (2 * k)).val = (Sum.inl s, Sum.inl a)) ∧
      (∃ (sa : S × A) (v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}),
        (ω (2 * k)).val = (Sum.inl sa.1, Sum.inl sa.2) ∧
        (ω (2 * k + 1)).val = (Sum.inr sa, Sum.inr ⟨sa, v⟩))) :
    discPayoff (Function.uncurry (inducedDiscTBSG M).reward) (Real.sqrt γ) ω =
      discPayoff (Function.uncurry M.reward) γ (projEven M ω) := by
  have _ : Nonempty (S × A) := ⟨(M.init, Classical.arbitrary A)⟩
  have hsq0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsq1 : Real.sqrt γ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hpart : ∀ K : ℕ,
      ∑ t ∈ Finset.range (2 * K),
          Real.sqrt γ ^ t * Function.uncurry (inducedDiscTBSG M).reward (ω t).val =
        ∑ k ∈ Finset.range K, γ ^ k * Function.uncurry M.reward (projEven M ω k).val := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 from by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      obtain ⟨s, a, hev⟩ := (halt K).1
      obtain ⟨sa, v, _, hodd⟩ := (halt K).2
      simp only [projEven, hev, hodd, Function.uncurry,
        inducedDiscTBSG_reward_inl, inducedDiscTBSG_reward_inr, mul_zero, add_zero]
      rw [Finset.sum_range_succ, pow_mul, Real.sq_sqrt hγ0]
      simp only [hev, toRMDPPair_inl]
  have hsub : Filter.Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩
  have hlhs : Filter.Tendsto (fun K : ℕ ↦
      ∑ t ∈ Finset.range (2 * K),
        Real.sqrt γ ^ t * Function.uncurry (inducedDiscTBSG M).reward (ω t).val)
      atTop (𝓝 (discPayoff (Function.uncurry (inducedDiscTBSG M).reward) (Real.sqrt γ) ω)) := by
    rw [discPayoff_eq_tsum]
    exact ((summable_discPayoff (Function.uncurry (inducedDiscTBSG M).reward)
      hsq0 hsq1 ω).hasSum.tendsto_sum_nat).comp hsub
  have hrhs : Filter.Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.range K, γ ^ k * Function.uncurry M.reward (projEven M ω k).val)
      atTop (𝓝 (discPayoff (Function.uncurry M.reward) γ (projEven M ω))) := by
    rw [discPayoff_eq_tsum]
    exact (summable_discPayoff (Function.uncurry M.reward)
      hγ0 hγ1 (projEven M ω)).hasSum.tendsto_sum_nat
  simp_rw [hpart] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Convert a Max policy on `inducedTBSG M` to `inducedDiscTBSG M` (identical state ownership and
available actions). -/
def toDiscMaxPolicy (M : PolytopicRMDP S A) (σ : MaxPolicy (inducedTBSG M)) :
    MaxPolicy (inducedDiscTBSG M) where
  choose h s hs := σ.choose h s (by rwa [← inducedDiscTBSG_isMax M])
  support_subset h s hs a ha := by
    rw [inducedDiscTBSG_avail M]
    exact σ.support_subset h s (by rwa [← inducedDiscTBSG_isMax M]) ha

/-- Convert a Min policy on `inducedTBSG M` to `inducedDiscTBSG M`. -/
def toDiscMinPolicy (M : PolytopicRMDP S A) (π : MinPolicy (inducedTBSG M)) :
    MinPolicy (inducedDiscTBSG M) where
  choose h s hs := π.choose h s (by rwa [← inducedDiscTBSG_isMax M])
  support_subset h s hs a ha := by
    rw [inducedDiscTBSG_avail M]
    exact π.support_subset h s (by rwa [← inducedDiscTBSG_isMax M]) ha

/-- Convert a pure positional Max policy on `inducedDiscTBSG M` to `inducedTBSG M`. -/
def fromDiscPureMax (M : PolytopicRMDP S A) (σ : PurePosMaxPolicy (inducedDiscTBSG M)) :
    PurePosMaxPolicy (inducedTBSG M) where
  act s hs := σ.act s (by rwa [inducedDiscTBSG_isMax M])
  mem_avail s hs := by
    have h := σ.mem_avail s (by rwa [inducedDiscTBSG_isMax M])
    rwa [inducedDiscTBSG_avail M] at h

/-- Converting `fromDiscPureMax M σ` back to a `MaxPolicy` on `inducedDiscTBSG M` recovers
`σ.toMaxPolicy`. -/
theorem toDiscMaxPolicy_fromDiscPureMax (M : PolytopicRMDP S A)
    (σ : PurePosMaxPolicy (inducedDiscTBSG M)) :
    toDiscMaxPolicy M (fromDiscPureMax M σ).toMaxPolicy = σ.toMaxPolicy := by
  ext h s hs a
  simp only [toDiscMaxPolicy, PurePosMaxPolicy.toMaxPolicy_choose, fromDiscPureMax]

/-- Convert a pure positional Min policy on `inducedDiscTBSG M` to `inducedTBSG M`. -/
def fromDiscPureMin (M : PolytopicRMDP S A) (π : PurePosMinPolicy (inducedDiscTBSG M)) :
    PurePosMinPolicy (inducedTBSG M) where
  act s hs := π.act s (by rwa [inducedDiscTBSG_isMax M])
  mem_avail s hs := by
    have h := π.mem_avail s (by rwa [inducedDiscTBSG_isMax M])
    rwa [inducedDiscTBSG_avail M] at h

/-- **Theorem 2 (Value preservation under `Φ` and `Ψ`)**: for every RMDP agent policy `σ` and
environment policy `π`, the long-run average value in `inducedTBSG M` equals the RMDP value. -/
theorem tbsgValLimAvgFrom_inducedTBSG_eq (M : PolytopicRMDP S A) (s₀ : S)
    (σ : AgentPolicy S A) (π : EnvPolicy M) :
    tbsgValLimAvgFrom (inducedTBSG M) (Sum.inl s₀)
        (phiAgentPolicy M σ) (psiEnvPolicy M π) =
      rmdpValLimAvgFrom M s₀ σ π := by
  rw [tbsgValLimAvgFrom_eq_integral, rmdpValLimAvgFrom_eq_integral,
    ← map_projEven_inducedTBSG_eq_rmdp M s₀ σ π,
    integral_map (measurable_projEven M).aemeasurable
      (measurable_limAvgPayoff (Function.uncurry M.reward)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  exact (ae_inducedTBSG_alternating M s₀ (phiAgentPolicy M σ) (psiEnvPolicy M π)).mono
    fun ω halt ↦ limAvgPayoff_inducedTBSG_eq M ω halt

/-- **Appendix C (Discounted value preservation under `Φ` and `Ψ`)**: for every `0 ≤ γ < 1`,
RMDP agent policy `σ`, and environment policy `π`, the `√γ`-discounted value in `inducedDiscTBSG M`
equals the `γ`-discounted RMDP value. -/
theorem tbsgValDiscFrom_inducedDiscTBSG_eq (M : PolytopicRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    tbsgValDiscFrom (inducedDiscTBSG M) (Real.sqrt γ) (Sum.inl s₀)
        (toDiscMaxPolicy M (phiAgentPolicy M σ))
        (toDiscMinPolicy M (psiEnvPolicy M π)) =
      rmdpValDiscFrom M γ s₀ σ π := by
  have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
  let σD := toDiscMaxPolicy M (phiAgentPolicy M σ)
  let πD := toDiscMinPolicy M (psiEnvPolicy M π)
  have hμ : tbsgTrajMeasureFrom (inducedDiscTBSG M) (Sum.inl s₀) σD πD =
      tbsgTrajMeasureFrom (inducedTBSG M) (Sum.inl s₀)
        (phiAgentPolicy M σ) (psiEnvPolicy M π) := by
    rw [tbsgTrajMeasureFrom_eq, tbsgTrajMeasureFrom_eq]
    have hact : ∀ h s,
        tbsgActionDist (inducedDiscTBSG M) σD πD h s =
          tbsgActionDist (inducedTBSG M) (phiAgentPolicy M σ) (psiEnvPolicy M π) h s := by
      intro h s
      cases hs : (inducedTBSG M).isMax s with
      | true =>
        have hsD : (inducedDiscTBSG M).isMax s = true := by rw [inducedDiscTBSG_isMax M, hs]
        rw [tbsgActionDist_of_isMax (inducedDiscTBSG M) σD πD h s hsD,
          tbsgActionDist_of_isMax (inducedTBSG M) _ _ h s hs]
        rfl
      | false =>
        have hsD : (inducedDiscTBSG M).isMax s = false := by rw [inducedDiscTBSG_isMax M, hs]
        rw [tbsgActionDist_of_isMin (inducedDiscTBSG M) σD πD h s hsD,
          tbsgActionDist_of_isMin (inducedTBSG M) _ _ h s hs]
        rfl
    simp_rw [hact, inducedDiscTBSG_trans]
  rw [tbsgValDiscFrom_eq_integral, rmdpValDiscFrom_eq_integral, hμ,
    ← map_projEven_inducedTBSG_eq_rmdp M s₀ σ π,
    integral_map (measurable_projEven M).aemeasurable
      (measurable_discPayoff (Function.uncurry M.reward) hγ0 hγ1).aestronglyMeasurable]
  refine integral_congr_ae ?_
  exact (ae_inducedTBSG_alternating M s₀ (phiAgentPolicy M σ) (psiEnvPolicy M π)).mono
    fun ω halt ↦ discPayoff_inducedDiscTBSG_eq M hγ0 hγ1 ω halt

private theorem ciSup_ciInf_eq_of_saddle {α β : Type*} [Nonempty α] [Nonempty β]
    {f : α → β → ℝ} {V B : ℝ} {a₀ : α} {b₀ : β}
    (hbdd : ∀ a b, |f a b| ≤ B) (hlo : ∀ b, V ≤ f a₀ b) (hhi : ∀ a, f a b₀ ≤ V) :
    (⨆ a, ⨅ b, f a b) = V := by
  have hB : ∀ a, BddBelow (Set.range (f a)) :=
    fun a ↦ ⟨-B, Set.forall_mem_range.mpr fun b ↦ (abs_le.mp (hbdd a b)).1⟩
  apply le_antisymm
  · exact ciSup_le fun a ↦ (ciInf_le (hB a) b₀).trans (hhi a)
  · exact (le_ciInf hlo).trans (le_ciSup ⟨B, Set.forall_mem_range.mpr fun a ↦
      (ciInf_le (hB a) b₀).trans (abs_le.mp (hbdd a b₀)).2⟩ a₀)

private theorem ciInf_ciSup_eq_of_saddle {α β : Type*} [Nonempty α] [Nonempty β]
    {f : α → β → ℝ} {V B : ℝ} {a₀ : α} {b₀ : β}
    (hbdd : ∀ a b, |f a b| ≤ B) (hlo : ∀ b, V ≤ f a₀ b) (hhi : ∀ a, f a b₀ ≤ V) :
    (⨅ b, ⨆ a, f a b) = V := by
  have hB : ∀ b, BddAbove (Set.range (fun a ↦ f a b)) :=
    fun b ↦ ⟨B, Set.forall_mem_range.mpr fun a ↦ (abs_le.mp (hbdd a b)).2⟩
  apply le_antisymm
  · exact (ciInf_le ⟨-B, Set.forall_mem_range.mpr fun b ↦
      (abs_le.mp (hbdd a₀ b)).1.trans (le_ciSup (hB b) a₀)⟩ b₀).trans (ciSup_le hhi)
  · exact le_ciInf fun b ↦ (hlo b).trans (le_ciSup (hB b) a₀)

/-- **Theorem 2 & Corollary 1** (`arXiv:2312.13912`, Section 3.2 & 3.3, `\label{thm:soundness}`
and `\label{cor:rmdp-determinacy}`, lines 311–313, 352–355, 207):
1. `rmdpOptValLimAvg M = tbsgOptValLimAvg (inducedTBSG M)` (Theorem 2).
2. There exist a pure positional agent policy `σ* : S → A` and a vertex-selecting stationary
   environment policy `π* : PosEnvPolicy M` that are optimal against all history-dependent
   opponents from every state `s` (Corollary 1).
3. Minimax values coincide across history-dependent, Markovian, stationary, and pure positional
   policy classes. -/
theorem rmdp_soundness_and_determinacy (M : PolytopicRMDP S A) :
    rmdpOptValLimAvg M = tbsgOptValLimAvg (inducedTBSG M) ∧
    ∃ (σs : S → A) (πs : PosEnvPolicy M),
      πs.toEnvPolicy.IsVertex ∧
      (∀ (s : S) (π : EnvPolicy M),
        tbsgLimAvgValue (inducedTBSG M) (Sum.inl s) ≤
          rmdpValLimAvgFrom M s (purePosAgentPolicy σs) π) ∧
      (∀ (s : S) (σ : AgentPolicy S A),
        rmdpValLimAvgFrom M s σ πs.toEnvPolicy ≤
          tbsgLimAvgValue (inducedTBSG M) (Sum.inl s)) ∧
      rmdpOptValLimAvg M =
        (⨅ π : EnvPolicy M, ⨆ σ : AgentPolicy S A, rmdpValLimAvg M σ π) ∧
      rmdpOptValLimAvg M =
        (⨆ σ : S → A, ⨅ π : PosEnvPolicy M,
          rmdpValLimAvg M (purePosAgentPolicy σ) π.toEnvPolicy) ∧
      rmdpOptValLimAvg M =
        (⨅ π : PosEnvPolicy M, ⨆ σ : S → A,
          rmdpValLimAvg M (purePosAgentPolicy σ) π.toEnvPolicy) ∧
      rmdpOptValLimAvg M =
        (⨆ σ : AgentPolicy S A, ⨅ π : {π : EnvPolicy M // π.IsMarkovian},
          rmdpValLimAvg M σ π.1) ∧
      rmdpOptValLimAvg M =
        (⨆ σ : AgentPolicy S A, ⨅ π : {π : EnvPolicy M // π.IsPositional},
          rmdpValLimAvg M σ π.1) := by
  have _ : Nonempty (S × A) := ⟨(M.init, Classical.arbitrary A)⟩
  obtain ⟨σG, πG, hσG, hπG, _, _, _⟩ := tbsg_limAvg_pure_positional_determinacy (inducedTBSG M)
  let σs : S → A := unphiPureMax M σG
  let πs : PosEnvPolicy M := unpsiPureMin M πG
  have hσ_eq : phiAgentPolicy M (purePosAgentPolicy σs) = σG.toMaxPolicy := by
    rw [phiAgentPolicy_purePosAgentPolicy, phiPureMax_unphiPureMax]
  have hπ_eq : psiEnvPolicy M πs.toEnvPolicy = πG.toMinPolicy :=
    psiEnvPolicy_unpsiPureMin M πG
  have hσs : ∀ (s : S) (π : EnvPolicy M),
      tbsgLimAvgValue (inducedTBSG M) (Sum.inl s) ≤
        rmdpValLimAvgFrom M s (purePosAgentPolicy σs) π := by
    intro s π
    rw [← tbsgValLimAvgFrom_inducedTBSG_eq M s (purePosAgentPolicy σs) π, hσ_eq]
    exact hσG (Sum.inl s) (psiEnvPolicy M π)
  have hπs : ∀ (s : S) (σ : AgentPolicy S A),
      rmdpValLimAvgFrom M s σ πs.toEnvPolicy ≤
        tbsgLimAvgValue (inducedTBSG M) (Sum.inl s) := by
    intro s σ
    rw [← tbsgValLimAvgFrom_inducedTBSG_eq M s σ πs.toEnvPolicy, hπ_eq]
    exact hπG (Sum.inl s) (phiAgentPolicy M σ)
  let V := tbsgOptValLimAvg (inducedTBSG M)
  have hV_init : tbsgLimAvgValue (inducedTBSG M) (Sum.inl M.init) = V := by
    rw [← inducedTBSG_init M, tbsgLimAvgValue_init]
  have hσs0 : ∀ π : EnvPolicy M, V ≤ rmdpValLimAvg M (purePosAgentPolicy σs) π := fun π ↦ by
    rw [rmdpValLimAvg_eq_from, ← hV_init]; exact hσs M.init π
  have hπs0 : ∀ σ : AgentPolicy S A, rmdpValLimAvg M σ πs.toEnvPolicy ≤ V := fun σ ↦ by
    rw [rmdpValLimAvg_eq_from, ← hV_init]; exact hπs M.init σ
  let B := rewardBound (Function.uncurry M.reward)
  have hbdd_val : ∀ σ π, |rmdpValLimAvg M σ π| ≤ B := fun σ π ↦ by
    rw [rmdpValLimAvg_eq_from]; exact abs_rmdpValLimAvgFrom_le M M.init σ π
  have hthm2 : rmdpOptValLimAvg M = V := by
    rw [rmdpOptValLimAvg_eq_iSup]
    exact ciSup_ciInf_eq_of_saddle hbdd_val hσs0 hπs0
  have hinf_sup : (⨅ π : EnvPolicy M, ⨆ σ : AgentPolicy S A, rmdpValLimAvg M σ π) = V :=
    ciInf_ciSup_eq_of_saddle hbdd_val hσs0 hπs0
  have hpos_maxmin :
      (⨆ σ : S → A, ⨅ π : PosEnvPolicy M,
        rmdpValLimAvg M (purePosAgentPolicy σ) π.toEnvPolicy) = V :=
    ciSup_ciInf_eq_of_saddle (fun σ π ↦ hbdd_val _ _) (fun π ↦ hσs0 _) (fun σ ↦ hπs0 _)
  have hpos_minmax :
      (⨅ π : PosEnvPolicy M, ⨆ σ : S → A,
        rmdpValLimAvg M (purePosAgentPolicy σ) π.toEnvPolicy) = V :=
    ciInf_ciSup_eq_of_saddle (fun σ π ↦ hbdd_val _ _) (fun π ↦ hσs0 _) (fun σ ↦ hπs0 _)
  let πsM : {π : EnvPolicy M // π.IsMarkovian} :=
    ⟨πs.toEnvPolicy, πs.toEnvPolicy_isPositional.isMarkovian⟩
  have _ : Nonempty {π : EnvPolicy M // π.IsMarkovian} := ⟨πsM⟩
  have hmarkov :
      (⨆ σ : AgentPolicy S A, ⨅ π : {π : EnvPolicy M // π.IsMarkovian},
        rmdpValLimAvg M σ π.1) = V :=
    ciSup_ciInf_eq_of_saddle (a₀ := purePosAgentPolicy σs) (b₀ := πsM)
      (fun σ π ↦ hbdd_val σ π.1) (fun π ↦ hσs0 π.1) hπs0
  let πsP : {π : EnvPolicy M // π.IsPositional} := ⟨πs.toEnvPolicy, πs.toEnvPolicy_isPositional⟩
  have _ : Nonempty {π : EnvPolicy M // π.IsPositional} := ⟨πsP⟩
  have hstat :
      (⨆ σ : AgentPolicy S A, ⨅ π : {π : EnvPolicy M // π.IsPositional},
        rmdpValLimAvg M σ π.1) = V :=
    ciSup_ciInf_eq_of_saddle (a₀ := purePosAgentPolicy σs) (b₀ := πsP)
      (fun σ π ↦ hbdd_val σ π.1) (fun π ↦ hσs0 π.1) hπs0
  exact ⟨hthm2, σs, πs, unpsiPureMin_isVertex M πG, hσs, hπs,
    hthm2.trans hinf_sup.symm, hthm2.trans hpos_maxmin.symm, hthm2.trans hpos_minmax.symm,
    hthm2.trans hmarkov.symm, hthm2.trans hstat.symm⟩

/-- **Theorem 2** (`arXiv:2312.13912`, Section 3.2, lines 311–313):
the optimal long-run average value of a polytopic RMDP `M` equals the optimal long-run average
value of its induced TBSG `inducedTBSG M`. -/
theorem rmdp_optValLimAvg_eq_inducedTBSG (M : PolytopicRMDP S A) :
    rmdpOptValLimAvg M = tbsgOptValLimAvg (inducedTBSG M) :=
  (rmdp_soundness_and_determinacy M).1

/-- **Remark 1 & Appendix C** (`arXiv:2312.13912`, lines 373–376 & 818–823):
for any `0 ≤ γ < 1`, the `γ`-discounted optimal value of a polytopic RMDP `M` equals the
`√γ`-discounted optimal value of `inducedDiscTBSG M`, and both players admit pure positional
optimal policies (vertex-selecting for the environment). -/
theorem rmdp_disc_soundness_and_determinacy (M : PolytopicRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rmdpOptValDisc M γ = tbsgOptValDisc (inducedDiscTBSG M) (Real.sqrt γ) ∧
    ∃ (σs : S → A) (πs : PosEnvPolicy M),
      πs.toEnvPolicy.IsVertex ∧
      (∀ (s : S) (π : EnvPolicy M),
        tbsgDiscValue (inducedDiscTBSG M) (Real.sqrt_nonneg γ)
          (by rw [Real.sqrt_lt' zero_lt_one]; linarith) (Sum.inl s) ≤
          rmdpValDiscFrom M γ s (purePosAgentPolicy σs) π) ∧
      (∀ (s : S) (σ : AgentPolicy S A),
        rmdpValDiscFrom M γ s σ πs.toEnvPolicy ≤
          tbsgDiscValue (inducedDiscTBSG M) (Real.sqrt_nonneg γ)
            (by rw [Real.sqrt_lt' zero_lt_one]; linarith) (Sum.inl s)) ∧
      rmdpOptValDisc M γ =
        (⨅ π : EnvPolicy M, ⨆ σ : AgentPolicy S A, rmdpValDisc M γ σ π) := by
  have _ : Nonempty (S × A) := ⟨(M.init, Classical.arbitrary A)⟩
  have hsq0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
  have hsq1 : Real.sqrt γ < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨σGD, πGD, hσGD, hπGD, hoptD, _, _, _⟩ :=
    tbsg_disc_pure_positional_determinacy (inducedDiscTBSG M) hsq0 hsq1
  let σG : PurePosMaxPolicy (inducedTBSG M) := fromDiscPureMax M σGD
  let πG : PurePosMinPolicy (inducedTBSG M) := fromDiscPureMin M πGD
  let σs : S → A := unphiPureMax M σG
  let πs : PosEnvPolicy M := unpsiPureMin M πG
  have hσ_eq : toDiscMaxPolicy M (phiAgentPolicy M (purePosAgentPolicy σs)) = σGD.toMaxPolicy := by
    have h1 : phiAgentPolicy M (purePosAgentPolicy σs) = σG.toMaxPolicy := by
      rw [phiAgentPolicy_purePosAgentPolicy, phiPureMax_unphiPureMax]
    ext h s hs a
    have hs' : (inducedTBSG M).isMax s = true := by rwa [← inducedDiscTBSG_isMax M]
    have h2 := congrArg (fun p : MaxPolicy (inducedTBSG M) ↦ p.choose h s hs' a) h1
    simpa only [toDiscMaxPolicy, PurePosMaxPolicy.toMaxPolicy_choose, σG, fromDiscPureMax] using h2
  have hπ_eq : toDiscMinPolicy M (psiEnvPolicy M πs.toEnvPolicy) = πGD.toMinPolicy := by
    have h1 : psiEnvPolicy M πs.toEnvPolicy = πG.toMinPolicy :=
      psiEnvPolicy_unpsiPureMin M πG
    ext h s hs x
    have hs' : (inducedTBSG M).isMax s = false := by rwa [← inducedDiscTBSG_isMax M]
    have h2 := congrArg (fun p : MinPolicy (inducedTBSG M) ↦ p.choose h s hs' x) h1
    simpa only [toDiscMinPolicy, PurePosMinPolicy.toMinPolicy_choose, πG, fromDiscPureMin] using h2
  have hσs : ∀ (s : S) (π : EnvPolicy M),
      tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1 (Sum.inl s) ≤
        rmdpValDiscFrom M γ s (purePosAgentPolicy σs) π := by
    intro s π
    rw [← tbsgValDiscFrom_inducedDiscTBSG_eq M hγ0 hγ1 s (purePosAgentPolicy σs) π, hσ_eq]
    exact hσGD (Sum.inl s) _
  have hπs : ∀ (s : S) (σ : AgentPolicy S A),
      rmdpValDiscFrom M γ s σ πs.toEnvPolicy ≤
        tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1 (Sum.inl s) := by
    intro s σ
    rw [← tbsgValDiscFrom_inducedDiscTBSG_eq M hγ0 hγ1 s σ πs.toEnvPolicy, hπ_eq]
    exact hπGD (Sum.inl s) _
  let V := tbsgOptValDisc (inducedDiscTBSG M) (Real.sqrt γ)
  have hV_eq : tbsgDiscValue (inducedDiscTBSG M) hsq0 hsq1 (Sum.inl M.init) = V := by
    rw [← inducedDiscTBSG_init M]
    exact hoptD.symm
  have hσs0 : ∀ π : EnvPolicy M, V ≤ rmdpValDisc M γ (purePosAgentPolicy σs) π := fun π ↦ by
    rw [rmdpValDisc_eq_from, ← hV_eq]; exact hσs M.init π
  have hπs0 : ∀ σ : AgentPolicy S A, rmdpValDisc M γ σ πs.toEnvPolicy ≤ V := fun σ ↦ by
    rw [rmdpValDisc_eq_from, ← hV_eq]; exact hπs M.init σ
  let B := rewardBound (Function.uncurry M.reward) / (1 - γ)
  have hbdd_val : ∀ σ π, |rmdpValDisc M γ σ π| ≤ B := fun σ π ↦ by
    rw [rmdpValDisc_eq_from]; exact abs_rmdpValDiscFrom_le M hγ0 hγ1 M.init σ π
  have hopt : rmdpOptValDisc M γ = V := by
    rw [rmdpOptValDisc_eq_iSup]
    exact ciSup_ciInf_eq_of_saddle hbdd_val hσs0 hπs0
  have hinf_sup : (⨅ π : EnvPolicy M, ⨆ σ : AgentPolicy S A, rmdpValDisc M γ σ π) = V :=
    ciInf_ciSup_eq_of_saddle hbdd_val hσs0 hπs0
  exact ⟨hopt, σs, πs, unpsiPureMin_isVertex M πG, hσs, hπs, hopt.trans hinf_sup.symm⟩

end PayoffAndMainReduction

end Papers.arxiv_2312_13912
