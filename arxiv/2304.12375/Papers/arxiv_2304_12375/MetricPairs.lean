module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.Defs

/-!
# Metric Projections, Metric Pairs, Kuratowski Limits, and Metric Chains

This module establishes the foundational properties of metric projections, metric pairs,
Kuratowski limits, and metric chains in Section 2.1 of Berdysheva, Dyn, Farkhi, and Mokhov:

- Nonemptiness and compactness of the metric projection $\Pi_B(a)$ onto $B \in \mathrm{K}(E)$.
- Representation of the Hausdorff distance $\mathrm{haus}(A, B)$ as the maximum distance over
  metric pairs $(a, b) \in \Pi(A, B)$.
- Equivalence of Hausdorff convergence and Kuratowski convergence for sequences of nonempty
  compact sets in a proper metric space.
- Subset preservation for metric pairs (`lemma_help`), closedness of metric pairs under
  simultaneous Hausdorff and point limits (`lemma_limit_of_mp_is_mp`), and the Kuratowski upper
  limit inclusion $\limsup_{n \to \infty} \Pi(A_n, B_n) \subseteq \Pi(A, B)$ (`corol_inclusion1`).
- Existence of a metric chain through any prescribed element $a \in A_j$
  (`exists_metricChain_through`) and agreement of binary and $n$-ary metric linear combinations.

## Main declarations

- `Papers.«arxiv-2304.12375».nonempty_metricProj`,
  `Papers.«arxiv-2304.12375».isCompact_metricProj`,
  `Papers.«arxiv-2304.12375».metricProjCompacts`
- `Papers.«arxiv-2304.12375».dist_le_hausdorffDist_of_mem_metricPairs`,
  `Papers.«arxiv-2304.12375».exists_mem_metricPairs_dist_eq_hausdorffDist`,
  `Papers.«arxiv-2304.12375».hausdorffDist_eq_sSup_metricPairs`
- `Papers.«arxiv-2304.12375».seqSetLiminf_eq_of_tendsto_hausdorffDist`,
  `Papers.«arxiv-2304.12375».seqSetLimsup_eq_of_tendsto_hausdorffDist`,
  `Papers.«arxiv-2304.12375».tendsto_hausdorffDist_of_kuratowski`
- `Papers.«arxiv-2304.12375».lemma_help`,
  `Papers.«arxiv-2304.12375».lemma_limit_of_mp_is_mp`,
  `Papers.«arxiv-2304.12375».corol_inclusion1`
- `Papers.«arxiv-2304.12375».exists_metricChain_through`,
  `Papers.«arxiv-2304.12375».mem_metricLinearComb2_iff_mem_metricComb`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Equation `\eqref{haus_MetrPair}`: `dist_le_hausdorffDist_of_mem_metricPairs`,
    `exists_mem_metricPairs_dist_eq_hausdorffDist`, `hausdorffDist_eq_sSup_metricPairs`
  - Section 2.1 (`\label{Sect_Prelim_OnSets}`): `seqSetLiminf_eq_of_tendsto_hausdorffDist`,
    `seqSetLimsup_eq_of_tendsto_hausdorffDist`, `tendsto_hausdorffDist_of_kuratowski`
  - Lemma (`\label{Lemma_Help}`): `lemma_help`
  - Lemma (`\label{Lemma_Limit_of_MP_is_MP}`): `lemma_limit_of_mp_is_mp`
  - Corollary (`\label{Corol_Inclusion1}`): `corol_inclusion1`
  - Remark (`\label{Remar_ThereIsChain}`): `exists_metricChain_through`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Metric Projections and Hausdorff Distance via Metric Pairs -/

section MetricProjAndHausdorff

variable {E : Type*} [NormedAddCommGroup E]

/-- For every nonempty compact set $B$ and point $a$, the metric projection $\Pi_B(a)$ is
nonempty. -/
theorem nonempty_metricProj (B : NonemptyCompacts E) (a : E) :
    (metricProj (B : Set E) a).Nonempty := by
  obtain ⟨b, hbB, hdist⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  exact ⟨b, mem_metricProj_iff.mpr ⟨hbB, hdist.symm⟩⟩

/-- For every nonempty compact set $B$ and point $a$, the metric projection $\Pi_B(a)$ is
compact. -/
theorem isCompact_metricProj (B : NonemptyCompacts E) (a : E) :
    IsCompact (metricProj (B : Set E) a) := by
  have hcl : IsClosed {b : E | dist a b = Metric.infDist a (B : Set E)} :=
    isClosed_eq (continuous_const.dist continuous_id) continuous_const
  exact B.isCompact.inter_right hcl

/-- The metric projection $\Pi_B(a)$ bundled as an element of `NonemptyCompacts E`. -/
@[expose] def metricProjCompacts (B : NonemptyCompacts E) (a : E) : NonemptyCompacts E :=
  ⟨⟨metricProj (B : Set E) a, isCompact_metricProj B a⟩, nonempty_metricProj B a⟩

@[simp]
lemma coe_metricProjCompacts (B : NonemptyCompacts E) (a : E) :
    (metricProjCompacts B a : Set E) = metricProj (B : Set E) a :=
  rfl

/-- Every metric pair $(a, b) \in \Pi(A, B)$ between nonempty compact sets satisfies
$\mathrm{dist}(a, b) \le \mathrm{haus}(A, B)$. -/
theorem dist_le_hausdorffDist_of_mem_metricPairs {A B : NonemptyCompacts E} {p : E × E}
    (hp : p ∈ metricPairs (A : Set E) (B : Set E)) :
    dist p.1 p.2 ≤ Metric.hausdorffDist (A : Set E) (B : Set E) := by
  obtain ⟨hpA, hpB, hproj⟩ := mem_metricPairs_iff.mp hp
  have hfin : Metric.hausdorffEDist (A : Set E) (B : Set E) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  rcases hproj with h1 | h2
  · rw [dist_comm, (mem_metricProj_iff.mp h1).2, Metric.hausdorffDist_comm]
    rw [Metric.hausdorffEDist_comm] at hfin
    exact Metric.infDist_le_hausdorffDist_of_mem hpB hfin
  · rw [(mem_metricProj_iff.mp h2).2]
    exact Metric.infDist_le_hausdorffDist_of_mem hpA hfin

/-- For any two nonempty compact sets $A, B$, there exists a metric pair $(a, b) \in \Pi(A, B)$
realizing the Hausdorff distance $\mathrm{dist}(a, b) = \mathrm{haus}(A, B)$. -/
theorem exists_mem_metricPairs_dist_eq_hausdorffDist (A B : NonemptyCompacts E) :
    ∃ p ∈ metricPairs (A : Set E) (B : Set E),
      dist p.1 p.2 = Metric.hausdorffDist (A : Set E) (B : Set E) := by
  obtain ⟨a0, ha0A, ha0max⟩ := A.isCompact.exists_isMaxOn A.nonempty
    (Metric.continuous_infDist_pt (B : Set E)).continuousOn
  obtain ⟨b0, hb0⟩ := nonempty_metricProj B a0
  obtain ⟨hb0B, hb0d⟩ := mem_metricProj_iff.mp hb0
  obtain ⟨b1, hb1B, hb1max⟩ := B.isCompact.exists_isMaxOn B.nonempty
    (Metric.continuous_infDist_pt (A : Set E)).continuousOn
  obtain ⟨a1, ha1⟩ := nonempty_metricProj A b1
  obtain ⟨ha1A, ha1d⟩ := mem_metricProj_iff.mp ha1
  have hp0 : (a0, b0) ∈ metricPairs (A : Set E) (B : Set E) :=
    mem_metricPairs_iff.mpr ⟨ha0A, hb0B, Or.inr hb0⟩
  have hp1 : (a1, b1) ∈ metricPairs (A : Set E) (B : Set E) :=
    mem_metricPairs_iff.mpr ⟨ha1A, hb1B, Or.inl ha1⟩
  have hle0 : dist a0 b0 ≤ Metric.hausdorffDist (A : Set E) (B : Set E) :=
    dist_le_hausdorffDist_of_mem_metricPairs hp0
  have hle1 : dist a1 b1 ≤ Metric.hausdorffDist (A : Set E) (B : Set E) :=
    dist_le_hausdorffDist_of_mem_metricPairs hp1
  have hbound : Metric.hausdorffDist (A : Set E) (B : Set E) ≤ max (dist a0 b0) (dist a1 b1) := by
    refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left dist_nonneg) ?_ ?_
    · intro x hxA
      calc
        Metric.infDist x (B : Set E) ≤ Metric.infDist a0 (B : Set E) := ha0max hxA
        _ = dist a0 b0 := hb0d.symm
        _ ≤ max (dist a0 b0) (dist a1 b1) := le_max_left _ _
    · intro y hyB
      calc
        Metric.infDist y (A : Set E) ≤ Metric.infDist b1 (A : Set E) := hb1max hyB
        _ = dist b1 a1 := ha1d.symm
        _ = dist a1 b1 := dist_comm _ _
        _ ≤ max (dist a0 b0) (dist a1 b1) := le_max_right _ _
  rcases le_total (dist a0 b0) (dist a1 b1) with h01 | h10
  · rw [max_eq_right h01] at hbound
    exact ⟨(a1, b1), hp1, le_antisymm hle1 hbound⟩
  · rw [max_eq_left h10] at hbound
    exact ⟨(a0, b0), hp0, le_antisymm hle0 hbound⟩

/-- Characterization of Hausdorff distance in terms of metric pairs:
$\mathrm{haus}(A, B) = \sup \{\mathrm{dist}(a, b) : (a, b) \in \Pi(A, B)\}$. -/
theorem hausdorffDist_eq_sSup_metricPairs (A B : NonemptyCompacts E) :
    Metric.hausdorffDist (A : Set E) (B : Set E) =
      sSup ((fun p : E × E ↦ dist p.1 p.2) '' metricPairs (A : Set E) (B : Set E)) := by
  obtain ⟨p, hp, hpeq⟩ := exists_mem_metricPairs_dist_eq_hausdorffDist A B
  refine le_antisymm ?_ ?_
  · rw [← hpeq]
    refine le_csSup ⟨Metric.hausdorffDist (A : Set E) (B : Set E), ?_⟩ ⟨p, hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact dist_le_hausdorffDist_of_mem_metricPairs hq
  · exact csSup_le ⟨dist p.1 p.2, ⟨p, hp, rfl⟩⟩ (by
      rintro _ ⟨q, hq, rfl⟩
      exact dist_le_hausdorffDist_of_mem_metricPairs hq)

end MetricProjAndHausdorff

/-! ### Hausdorff Convergence and Kuratowski Convergence -/

section KuratowskiEquivalence

variable {E : Type*} [NormedAddCommGroup E]

/-- If $A_n \to A$ in Hausdorff distance in `NonemptyCompacts E`, then the Kuratowski sequential
lower limit $\liminf_{n \to \infty} A_n$ equals $(A : \mathrm{Set}\, E)$. -/
theorem seqSetLiminf_eq_of_tendsto_hausdorffDist {A : ℕ → NonemptyCompacts E}
    {L : NonemptyCompacts E} (h : Tendsto A atTop (𝓝 L)) :
    seqSetLiminf (fun n ↦ (A n : Set E)) = (L : Set E) := by
  have hcomp : Tendsto (fun n ↦ (A n).toCompacts) atTop (𝓝 L.toCompacts) :=
    (NonemptyCompacts.isometry_toCompacts.continuous.tendsto L).comp h
  simpa [NonemptyCompacts.toCompacts, Compacts.coe_mk] using
    Compacts.seqSetLiminf_eq_of_tendsto hcomp

/-- If $A_n \to A$ in Hausdorff distance in `NonemptyCompacts E`, then the Kuratowski sequential
upper limit $\limsup_{n \to \infty} A_n$ equals $(A : \mathrm{Set}\, E)$. -/
theorem seqSetLimsup_eq_of_tendsto_hausdorffDist {A : ℕ → NonemptyCompacts E}
    {L : NonemptyCompacts E} (h : Tendsto A atTop (𝓝 L)) :
    seqSetLimsup (fun n ↦ (A n : Set E)) = (L : Set E) := by
  have hcomp : Tendsto (fun n ↦ (A n).toCompacts) atTop (𝓝 L.toCompacts) :=
    (NonemptyCompacts.isometry_toCompacts.continuous.tendsto L).comp h
  simpa [NonemptyCompacts.toCompacts, Compacts.coe_mk] using
    Compacts.seqSetLimsup_eq_of_tendsto hcomp

/-- Conversely, in a normed space, if a sequence $A_n \in \mathrm{K}(E)$ is contained in a
fixed compact set $K$ and satisfies $\liminf_{n \to \infty} A_n = \limsup_{n \to \infty} A_n = L$,
then $A_n \to L$ in the Hausdorff metric. -/
theorem tendsto_hausdorffDist_of_kuratowski
    {A : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E} {K : Set E} (hK : IsCompact K)
    (hsub : ∀ n, (A n : Set E) ⊆ K)
    (hliminf : seqSetLiminf (fun n ↦ (A n : Set E)) = (L : Set E))
    (hlimsup : seqSetLimsup (fun n ↦ (A n : Set E)) = (L : Set E)) :
    Tendsto A atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  choose φ hφ_ge hφ_dist using fun N ↦ hnot N
  let ψ : ℕ → ℕ := Nat.rec (φ 0) fun k prev ↦ φ (prev + 1)
  have hψ_step : ∀ k, ψ k < ψ (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hφ_ge (ψ k + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
  have hψ_dist : ∀ k, ε ≤ dist (A (ψ k)) L := fun k ↦ by
    cases k with
    | zero => exact hφ_dist 0
    | succ m => exact hφ_dist (ψ m + 1)
  have hchoice : ∀ k, (∃ x ∈ (A (ψ k) : Set E), ε ≤ Metric.infDist x (L : Set E)) ∨
      (∃ y ∈ (L : Set E), ε ≤ Metric.infDist y (A (ψ k) : Set E)) := by
    intro k
    by_contra hboth
    push Not at hboth
    have hlt : dist (A (ψ k)) L < ε := by
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      by_contra hge
      push Not at hge
      obtain ⟨x0, hx0, hx0max⟩ := (A (ψ k)).isCompact.exists_isMaxOn (A (ψ k)).nonempty
        (Metric.continuous_infDist_pt (L : Set E)).continuousOn
      obtain ⟨y0, hy0, hy0max⟩ := L.isCompact.exists_isMaxOn L.nonempty
        (Metric.continuous_infDist_pt (A (ψ k) : Set E)).continuousOn
      have h1 := hboth.1 x0 hx0
      have h2 := hboth.2 y0 hy0
      have hbound : Metric.hausdorffDist (A (ψ k) : Set E) (L : Set E) ≤
          max (Metric.infDist x0 (L : Set E)) (Metric.infDist y0 (A (ψ k) : Set E)) :=
        Metric.hausdorffDist_le_of_infDist (le_max_of_le_left Metric.infDist_nonneg)
          (fun x hx ↦ (hx0max hx).trans (le_max_left _ _))
          (fun y hy ↦ (hy0max hy).trans (le_max_right _ _))
      linarith [max_lt h1 h2]
    linarith [hψ_dist k]
  have hfreq : (∃ᶠ k in atTop, ∃ x ∈ (A (ψ k) : Set E), ε ≤ Metric.infDist x (L : Set E)) ∨
      (∃ᶠ k in atTop, ∃ y ∈ (L : Set E), ε ≤ Metric.infDist y (A (ψ k) : Set E)) := by
    rw [← Filter.frequently_or_distrib]
    exact Frequently.of_forall hchoice
  rcases hfreq with hfreqA | hfreqL
  · obtain ⟨φ1, hφ1_mono, hφ1⟩ := Filter.extraction_of_frequently_atTop hfreqA
    choose x hx_mem hx_dist using hφ1
    obtain ⟨x0, -, θ, hθ_mono, hθ_lim⟩ :=
      hK.tendsto_subseq fun m ↦ hsub (ψ (φ1 m)) (hx_mem m)
    have hx0_in_L : x0 ∈ (L : Set E) := by
      rw [← hlimsup]
      exact mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨ψ ∘ φ1 ∘ θ, fun m ↦ x (θ m), hψ_mono.comp (hφ1_mono.comp hθ_mono), hθ_lim,
          fun m ↦ hx_mem (θ m)⟩
    have hinf_ge : ε ≤ Metric.infDist x0 (L : Set E) :=
      ge_of_tendsto ((Metric.continuous_infDist_pt (L : Set E)).continuousAt.tendsto.comp hθ_lim)
        (Eventually.of_forall fun m ↦ hx_dist (θ m))
    linarith [Metric.infDist_zero_of_mem hx0_in_L]
  · obtain ⟨φ1, hφ1_mono, hφ1⟩ := Filter.extraction_of_frequently_atTop hfreqL
    choose y hy_mem hy_dist using hφ1
    obtain ⟨y0, hy0L, θ, hθ_mono, hθ_lim⟩ := L.isCompact.tendsto_subseq hy_mem
    have hy0_in_liminf : y0 ∈ seqSetLiminf (fun n ↦ (A n : Set E)) := by
      rwa [hliminf]
    obtain ⟨u, hu_lim, hu_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hy0_in_liminf
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hu_ev
    obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hu_lim (ε / 3) (by positivity)
    obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp hθ_lim (ε / 3) (by positivity)
    let m := max N0 (max K1 K2)
    have hsub_ge : m ≤ ψ (φ1 (θ m)) :=
      (hψ_mono.comp (hφ1_mono.comp hθ_mono)).id_le m
    have hu_mem : u (ψ (φ1 (θ m))) ∈ (A (ψ (φ1 (θ m))) : Set E) :=
      hN0 _ ((le_max_left _ _).trans hsub_ge)
    have h_u_y0 : dist (u (ψ (φ1 (θ m)))) y0 < ε / 3 :=
      hK1 _ (((le_max_left _ _).trans (le_max_right _ _)).trans hsub_ge)
    have h_y_y0 : dist (y (θ m)) y0 < ε / 3 :=
      hK2 m ((le_max_right _ _).trans (le_max_right _ _))
    have hinf_lt : Metric.infDist (y (θ m)) (A (ψ (φ1 (θ m))) : Set E) < ε := by
      calc
        Metric.infDist (y (θ m)) (A (ψ (φ1 (θ m))) : Set E) ≤
            dist (y (θ m)) (u (ψ (φ1 (θ m)))) := Metric.infDist_le_dist_of_mem hu_mem
        _ ≤ dist (y (θ m)) y0 + dist y0 (u (ψ (φ1 (θ m)))) := dist_triangle _ _ _
        _ = dist (y (θ m)) y0 + dist (u (ψ (φ1 (θ m)))) y0 := by rw [dist_comm y0]
        _ < ε / 3 + ε / 3 := add_lt_add h_y_y0 h_u_y0
        _ < ε := by linarith
    linarith [hy_dist (θ m)]

end KuratowskiEquivalence

/-! ### Stability and Limit Properties of Metric Pairs -/

section MetricPairLimits

variable {E : Type*} [NormedAddCommGroup E]

/-- Subset monotonicity of metric pairs (`Lemma_Help`): if $\hat{A} \subseteq A$,
$(a, b) \in \Pi(A, B)$, and $a \in \hat{A}$, then $(a, b) \in \Pi(\hat{A}, B)$. -/
theorem lemma_help {A Ahat B : Set E} (hsub : Ahat ⊆ A) {a b : E}
    (hp : (a, b) ∈ metricPairs A B) (ha : a ∈ Ahat) :
    (a, b) ∈ metricPairs Ahat B := by
  obtain ⟨-, hbB, hproj⟩ := mem_metricPairs_iff.mp hp
  refine mem_metricPairs_iff.mpr ⟨ha, hbB, ?_⟩
  rcases hproj with hA | hB
  · left
    refine mem_metricProj_iff.mpr ⟨ha, le_antisymm ?_ (Metric.infDist_le_dist_of_mem ha)⟩
    have hAdist : dist b a = Metric.infDist b A := (mem_metricProj_iff.mp hA).2
    rw [hAdist]
    exact Metric.infDist_le_infDist_of_subset hsub ⟨a, ha⟩
  · exact Or.inr hB

/-- Closedness of metric pairs under simultaneous Hausdorff and point limits
(`Lemma_Limit_of_MP_is_MP`): if $A_n \to A$ and $B_n \to B$ in `NonemptyCompacts E`,
$(a_n, b_n) \in \Pi(A_n, B_n)$, $a_n \to a$, and $b_n \to b$, then $(a, b) \in \Pi(A, B)$. -/
theorem lemma_limit_of_mp_is_mp {A B : ℕ → NonemptyCompacts E} {L M : NonemptyCompacts E}
    (hA : Tendsto A atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 M))
    {a b : ℕ → E} {a0 b0 : E}
    (hp : ∀ n, (a n, b n) ∈ metricPairs (A n : Set E) (B n : Set E))
    (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0)) :
    (a0, b0) ∈ metricPairs (L : Set E) (M : Set E) := by
  have ha0L : a0 ∈ (L : Set E) := by
    rw [← seqSetLimsup_eq_of_tendsto_hausdorffDist hA]
    exact mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, a, strictMono_id, ha, fun n ↦ (mem_metricPairs_iff.mp (hp n)).1⟩
  have hb0M : b0 ∈ (M : Set E) := by
    rw [← seqSetLimsup_eq_of_tendsto_hausdorffDist hB]
    exact mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, b, strictMono_id, hb, fun n ↦ (mem_metricPairs_iff.mp (hp n)).2.1⟩
  refine mem_metricPairs_iff.mpr ⟨ha0L, hb0M, ?_⟩
  have hfreq : (∃ᶠ n in atTop, b n ∈ metricProj (B n : Set E) (a n)) ∨
      (∃ᶠ n in atTop, a n ∈ metricProj (A n : Set E) (b n)) := by
    rw [← Filter.frequently_or_distrib]
    exact Frequently.of_forall fun n ↦ Or.symm (mem_metricPairs_iff.mp (hp n)).2.2
  rcases hfreq with hfreqB | hfreqA
  · right
    refine mem_metricProj_iff.mpr ⟨hb0M, ?_⟩
    by_contra hne
    have hgt : Metric.infDist a0 (M : Set E) < dist a0 b0 :=
      lt_of_le_of_ne (Metric.infDist_le_dist_of_mem hb0M) (Ne.symm hne)
    let eps := (dist a0 b0 - Metric.infDist a0 (M : Set E)) / 2
    have heps : 0 < eps := by dsimp [eps]; linarith
    obtain ⟨bstar, hbstarM, hbstar_dist⟩ := M.isCompact.exists_infDist_eq_dist M.nonempty a0
    have hev_B : ∀ᶠ n in atTop, dist (B n) M < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hB (eps / 5) (by positivity))
    have hev_a : ∀ᶠ n in atTop, dist (a n) a0 < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp ha (eps / 5) (by positivity))
    have hev_b : ∀ᶠ n in atTop, dist (b n) b0 < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hb (eps / 5) (by positivity))
    obtain ⟨n, hbn_proj, hBnM, han, hbn⟩ :=
      (hfreqB.and_eventually (hev_B.and (hev_a.and hev_b))).exists
    obtain ⟨bnstar, hbnstar_proj⟩ := nonempty_metricProj (B n) bstar
    have hbnstar_dist : dist bstar bnstar ≤ eps / 5 := by
      rw [(mem_metricProj_iff.mp hbnstar_proj).2]
      have hfin : Metric.hausdorffEDist (M : Set E) (B n : Set E) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          M.nonempty (B n).nonempty M.isCompact.isBounded (B n).isCompact.isBounded
      calc
        Metric.infDist bstar (B n : Set E) ≤ Metric.hausdorffDist (M : Set E) (B n : Set E) :=
          Metric.infDist_le_hausdorffDist_of_mem hbstarM hfin
        _ = dist (B n) M := by
          rw [Metric.hausdorffDist_comm, ← TopologicalSpace.NonemptyCompacts.dist_eq]
        _ ≤ eps / 5 := hBnM.le
    have hcontra : dist (a n) bnstar < dist (a n) (b n) := by
      have t1 : dist (a n) bnstar ≤ dist (a n) a0 + (dist a0 bstar + dist bstar bnstar) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      have t2 : dist a0 b0 ≤ dist a0 (a n) + (dist (a n) (b n) + dist (b n) b0) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      rw [dist_comm a0 (a n)] at t2
      dsimp [eps] at *
      linarith [hbstar_dist]
    have hmin : dist (a n) (b n) ≤ dist (a n) bnstar := by
      rw [(mem_metricProj_iff.mp hbn_proj).2]
      exact Metric.infDist_le_dist_of_mem (mem_metricProj_iff.mp hbnstar_proj).1
    linarith
  · left
    refine mem_metricProj_iff.mpr ⟨ha0L, ?_⟩
    by_contra hne
    have hgt : Metric.infDist b0 (L : Set E) < dist b0 a0 :=
      lt_of_le_of_ne (Metric.infDist_le_dist_of_mem ha0L) (Ne.symm hne)
    let eps := (dist b0 a0 - Metric.infDist b0 (L : Set E)) / 2
    have heps : 0 < eps := by dsimp [eps]; linarith
    obtain ⟨astar, hastarL, hastar_dist⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty b0
    have hev_A : ∀ᶠ n in atTop, dist (A n) L < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hA (eps / 5) (by positivity))
    have hev_a : ∀ᶠ n in atTop, dist (a n) a0 < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp ha (eps / 5) (by positivity))
    have hev_b : ∀ᶠ n in atTop, dist (b n) b0 < eps / 5 :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hb (eps / 5) (by positivity))
    obtain ⟨n, han_proj, hAnL, han, hbn⟩ :=
      (hfreqA.and_eventually (hev_A.and (hev_a.and hev_b))).exists
    obtain ⟨anstar, hanstar_proj⟩ := nonempty_metricProj (A n) astar
    have hanstar_dist : dist astar anstar ≤ eps / 5 := by
      rw [(mem_metricProj_iff.mp hanstar_proj).2]
      have hfin : Metric.hausdorffEDist (L : Set E) (A n : Set E) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          L.nonempty (A n).nonempty L.isCompact.isBounded (A n).isCompact.isBounded
      calc
        Metric.infDist astar (A n : Set E) ≤ Metric.hausdorffDist (L : Set E) (A n : Set E) :=
          Metric.infDist_le_hausdorffDist_of_mem hastarL hfin
        _ = dist (A n) L := by
          rw [Metric.hausdorffDist_comm, ← TopologicalSpace.NonemptyCompacts.dist_eq]
        _ ≤ eps / 5 := hAnL.le
    have hcontra : dist (b n) anstar < dist (b n) (a n) := by
      have t1 : dist (b n) anstar ≤ dist (b n) b0 + (dist b0 astar + dist astar anstar) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      have t2 : dist b0 a0 ≤ dist b0 (b n) + (dist (b n) (a n) + dist (a n) a0) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      rw [dist_comm b0 (b n)] at t2
      dsimp [eps] at *
      linarith [hastar_dist]
    have hmin : dist (b n) (a n) ≤ dist (b n) anstar := by
      rw [(mem_metricProj_iff.mp han_proj).2]
      exact Metric.infDist_le_dist_of_mem (mem_metricProj_iff.mp hanstar_proj).1
    linarith

/-- Kuratowski upper limit inclusion for metric pairs (`Corol_Inclusion1`):
if $A_n \to A$ and $B_n \to B$ in `NonemptyCompacts E`, then
$\limsup_{n \to \infty} \Pi(A_n, B_n) \subseteq \Pi(A, B)$. -/
theorem corol_inclusion1 {A B : ℕ → NonemptyCompacts E} {L M : NonemptyCompacts E}
    (hA : Tendsto A atTop (𝓝 L)) (hB : Tendsto B atTop (𝓝 M)) :
    seqSetLimsup (fun n ↦ metricPairs (A n : Set E) (B n : Set E)) ⊆
      metricPairs (L : Set E) (M : Set E) := by
  intro p hp
  obtain ⟨φ, u, hφ_mono, hu_lim, hu_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hp
  have ha_lim : Tendsto (fun k ↦ (u k).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hu_lim
  have hb_lim : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hu_lim
  exact lemma_limit_of_mp_is_mp (hA.comp hφ_mono.tendsto_atTop) (hB.comp hφ_mono.tendsto_atTop)
    hu_mem ha_lim hb_lim

end MetricPairLimits

/-! ### Existence of Metric Chains and Binary Metric Linear Combinations -/

section MetricChains

variable {E : Type*} [NormedAddCommGroup E]

private def chainFwd {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) :
    ∀ (d : ℕ) (hd : j.1 + d ≤ n), {x : E // x ∈ (A ⟨j.1 + d, by omega⟩ : Set E)}
  | 0, _ => ⟨a0, ha0⟩
  | d + 1, hd =>
      let prev := chainFwd A j ha0 d (by omega)
      let idx : Fin (n + 1) := ⟨j.1 + (d + 1), by omega⟩
      ⟨(nonempty_metricProj (A idx) prev.1).choose,
        (mem_metricProj_iff.mp (nonempty_metricProj (A idx) prev.1).choose_spec).1⟩

private def chainBwd {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) :
    ∀ (d : ℕ) (hd : d ≤ j.1), {x : E // x ∈ (A ⟨j.1 - d, by omega⟩ : Set E)}
  | 0, _ => ⟨a0, ha0⟩
  | d + 1, hd =>
      let prev := chainBwd A j ha0 d (by omega)
      let idx : Fin (n + 1) := ⟨j.1 - (d + 1), by omega⟩
      ⟨(nonempty_metricProj (A idx) prev.1).choose,
        (mem_metricProj_iff.mp (nonempty_metricProj (A idx) prev.1).choose_spec).1⟩

private def chainFwdVal {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) (d : ℕ) : E :=
  if hd : j.1 + d ≤ n then (chainFwd A j ha0 d hd).1 else a0

private lemma chainFwdVal_eq {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) {d : ℕ} (hd : j.1 + d ≤ n) :
    chainFwdVal A j ha0 d = (chainFwd A j ha0 d hd).1 :=
  dite_eq_left hd

private def chainBwdVal {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) (d : ℕ) : E :=
  if hd : d ≤ j.1 then (chainBwd A j ha0 d hd).1 else a0

private lemma chainBwdVal_eq {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E) (j : Fin (n + 1))
    {a0 : E} (ha0 : a0 ∈ (A j : Set E)) {d : ℕ} (hd : d ≤ j.1) :
    chainBwdVal A j ha0 d = (chainBwd A j ha0 d hd).1 :=
  dite_eq_left hd

/-- Existence of a metric chain passing through a prescribed point (`Remar_ThereIsChain`):
for any index $j$ and any point $a_0 \in A_j$, there exists a metric chain $a \in
\mathrm{CH}(A_0, \ldots, A_n)$ such that $a_j = a_0$. -/
theorem exists_metricChain_through {n : ℕ} (A : Fin (n + 1) → NonemptyCompacts E)
    (j : Fin (n + 1)) {a0 : E} (ha0 : a0 ∈ (A j : Set E)) :
    ∃ a : Fin (n + 1) → E, isMetricChain A a ∧ a j = a0 := by
  let a : Fin (n + 1) → E := fun i ↦
    if j.1 ≤ i.1 then chainFwdVal A j ha0 (i.1 - j.1)
    else chainBwdVal A j ha0 (j.1 - i.1)
  have ha_mem : ∀ i, a i ∈ (A i : Set E) := fun i ↦ by
    dsimp only [a]
    split_ifs with h1
    · rw [chainFwdVal_eq A j ha0 (show j.1 + (i.1 - j.1) ≤ n by omega)]
      convert (chainFwd A j ha0 (i.1 - j.1) (by omega)).2 using 3
      ext; exact (Nat.add_sub_of_le h1).symm
    · rw [chainBwdVal_eq A j ha0 (show j.1 - i.1 ≤ j.1 by omega)]
      convert (chainBwd A j ha0 (j.1 - i.1) (by omega)).2 using 3
      ext; exact (Nat.sub_sub_self (Nat.le_of_not_ge h1)).symm
  have ha_chain : ∀ i : Fin n,
      (a i.castSucc, a i.succ) ∈ metricPairs (A i.castSucc : Set E) (A i.succ : Set E) := by
    intro i
    refine mem_metricPairs_iff.mpr ⟨ha_mem i.castSucc, ha_mem i.succ, ?_⟩
    by_cases hij : j.1 ≤ i.1
    · right
      have hij' : j.1 ≤ i.succ.1 := by dsimp; omega
      have hdiff : i.succ.1 - j.1 = (i.1 - j.1) + 1 := by dsimp; omega
      have h_prev : a i.castSucc = (chainFwd A j ha0 (i.1 - j.1) (by omega)).1 := by
        simp only [a, Fin.val_castSucc, ite_eq_left hij]
        exact chainFwdVal_eq A j ha0 (by omega)
      have h_next : a i.succ = (chainFwd A j ha0 ((i.1 - j.1) + 1) (by omega)).1 := by
        simp only [a, ite_eq_left hij']
        rw [congrArg (chainFwdVal A j ha0) hdiff]
        exact chainFwdVal_eq A j ha0 (by omega)
      rw [h_prev, h_next]
      have hy := (nonempty_metricProj (A ⟨j.1 + ((i.1 - j.1) + 1), by omega⟩)
        (chainFwd A j ha0 (i.1 - j.1) (by omega)).1).choose_spec
      have hidx : (⟨j.1 + ((i.1 - j.1) + 1), by omega⟩ : Fin (n + 1)) = i.succ := by
        ext; dsimp; omega
      change (nonempty_metricProj (A ⟨j.1 + ((i.1 - j.1) + 1), by omega⟩)
        (chainFwd A j ha0 (i.1 - j.1) (by omega)).1).choose ∈
        metricProj (A i.succ : Set E) (chainFwd A j ha0 (i.1 - j.1) (by omega)).1
      exact hidx ▸ hy
    · left
      by_cases hij1 : j.1 ≤ i.succ.1
      · have hj_eq : j.1 = i.1 + 1 := by dsimp at hij hij1; omega
        have h_next : a i.succ = a0 := by
          simp only [a, ite_eq_left hij1]
          have h0 : i.succ.1 - j.1 = 0 := by dsimp; omega
          rw [congrArg (chainFwdVal A j ha0) h0, chainFwdVal_eq A j ha0 (by omega)]
          rfl
        have h_prev : a i.castSucc = (chainBwd A j ha0 1 (by omega)).1 := by
          simp only [a, Fin.val_castSucc, ite_eq_right hij]
          have h1 : j.1 - i.1 = 1 := by omega
          rw [congrArg (chainBwdVal A j ha0) h1]
          exact chainBwdVal_eq A j ha0 (by omega)
        rw [h_prev, h_next]
        have hy := (nonempty_metricProj (A ⟨j.1 - 1, by omega⟩) a0).choose_spec
        have hidx : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := by
          ext; dsimp; omega
        change (nonempty_metricProj (A ⟨j.1 - 1, by omega⟩) a0).choose ∈
          metricProj (A i.castSucc : Set E) a0
        exact hidx ▸ hy
      · have hdiff : j.1 - i.castSucc.1 = (j.1 - i.succ.1) + 1 := by
          dsimp at hij hij1 ⊢; omega
        have h_next : a i.succ = (chainBwd A j ha0 (j.1 - i.succ.1) (by omega)).1 := by
          simp only [a, ite_eq_right hij1]
          exact chainBwdVal_eq A j ha0 (by omega)
        have h_prev : a i.castSucc = (chainBwd A j ha0 ((j.1 - i.succ.1) + 1) (by omega)).1 := by
          simp only [a, ite_eq_right (show ¬ j.1 ≤ i.castSucc.1 from hij)]
          rw [congrArg (chainBwdVal A j ha0) hdiff]
          exact chainBwdVal_eq A j ha0 (by omega)
        rw [h_prev, h_next]
        have hy := (nonempty_metricProj (A ⟨j.1 - ((j.1 - i.succ.1) + 1), by omega⟩)
          (chainBwd A j ha0 (j.1 - i.succ.1) (by omega)).1).choose_spec
        have hidx : (⟨j.1 - ((j.1 - i.succ.1) + 1), by omega⟩ : Fin (n + 1)) = i.castSucc := by
          ext; dsimp; omega
        change (nonempty_metricProj (A ⟨j.1 - ((j.1 - i.succ.1) + 1), by omega⟩)
          (chainBwd A j ha0 (j.1 - i.succ.1) (by omega)).1).choose ∈
          metricProj (A i.castSucc : Set E) (chainBwd A j ha0 (j.1 - i.succ.1) (by omega)).1
        exact hidx ▸ hy
  refine ⟨a, isMetricChain_iff.mpr ⟨ha_mem, ha_chain⟩, ?_⟩
  simp only [a, ite_eq_left le_rfl]
  have h0 : j.1 - j.1 = 0 := Nat.sub_self _
  rw [congrArg (chainFwdVal A j ha0) h0, chainFwdVal_eq A j ha0 (by omega)]
  rfl

/-- Agreement of the binary metric linear combination $\lambda_0 A_0 \oplus \lambda_1 A_1$ with
the 2-element metric combination `metricComb ![lam0, lam1] ![A0, A1]`. -/
theorem mem_metricLinearComb2_iff_mem_metricComb [NormedSpace ℝ E]
    (lam0 lam1 : ℝ) (A0 A1 : NonemptyCompacts E) (y : E) :
    y ∈ metricLinearComb2 lam0 lam1 A0 A1 ↔ y ∈ metricComb ![lam0, lam1] ![A0, A1] := by
  rw [mem_metricLinearComb2_iff, mem_metricComb_iff]
  refine ⟨fun ⟨a0, a1, hp, hsum⟩ ↦ ?_, fun ⟨a, ha, hsum⟩ ↦ ?_⟩
  · refine ⟨![a0, a1], isMetricChain_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i
      · exact (mem_metricPairs_iff.mp hp).1
      · exact (mem_metricPairs_iff.mp hp).2.1
    · fin_cases i
      exact hp
    · simpa [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] using hsum
  · obtain ⟨hmem, hchain⟩ := isMetricChain_iff.mp ha
    refine ⟨a 0, a 1, ?_, ?_⟩
    · simpa using hchain 0
    · simpa [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] using hsum

end MetricChains

end Papers.arxiv_2304_12375
