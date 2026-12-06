module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "Best
   proximity point of generalized $\theta-\phi-$proximal non-self contractions",
   arXiv:2309.08606, https://arxiv.org/abs/2309.08606. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08606.Defs

/-!
# Best Proximity Point Theorems for Generalized $\theta$-$\phi$-Proximal Contractions

Existence, uniqueness, and proximal-sequence convergence theorems for generalized
$\theta$-$\phi$-proximal non-self contractions $T : A \to B$ of the first and second kinds on
complete metric spaces, together with the self-map specialization to the Zheng–Cai–Wang fixed-point
theorem.

## Main declarations

- `tendsto_isBestProximityPoint_of_contraction1`, `theorem_3_3`: proximal sequence convergence
  and best proximity point existence and uniqueness for generalized $\theta$-$\phi$-proximal
  contractions of the first kind when $B$ is approximately compact with respect to $A$.
- `tendsto_isBestProximityPoint_of_contraction2`, `theorem_3_4`: proximal sequence convergence,
  best proximity point existence and uniqueness, and image equality for continuous generalized
  $\theta$-$\phi$-proximal contractions of the second kind.
- `tendsto_isBestProximityPoint_of_contraction1_and_2`, `theorem_3_5`: proximal sequence
  convergence and best proximity point existence and uniqueness for mappings that are
  simultaneously generalized $\theta$-$\phi$-proximal contractions of the first and second
  kinds without approximate compactness or continuity hypotheses.
- `IsThetaPhiContraction.isGenThetaPhiProximalContraction1_univ`,
  `IsThetaPhiContraction.isGenThetaPhiProximalContraction2_univ`,
  `zheng_cai_wang_fixedPt_via_theorem_3_5`: specialization of the simultaneous first- and
  second-kind best proximity theorem to self-maps on `Set.univ`, recovering the Zheng–Cai–Wang
  fixed-point theorem.

## Source correspondence

- Source: `main.tex` (`arXiv:2309.08606v1`).
- Section 3, Theorem 3.3 (`main.tex:161–170`):
  `tendsto_isBestProximityPoint_of_contraction1`, `theorem_3_3`.
- Section 3, Theorem 3.4 (`main.tex:357–365`):
  `tendsto_isBestProximityPoint_of_contraction2`, `theorem_3_4`.
- Section 3, Theorem 3.5 (`main.tex:518–526`):
  `tendsto_isBestProximityPoint_of_contraction1_and_2`, `theorem_3_5`.
- Section 2, Definition 2.7 (`main.tex:118–128`):
  `IsThetaPhiContraction.isGenThetaPhiProximalContraction1_univ`,
  `IsThetaPhiContraction.isGenThetaPhiProximalContraction2_univ`,
  `zheng_cai_wang_fixedPt_via_theorem_3_5`.

## Formalization Notes

- See `Papers/arxiv_2309_08606/Defs.lean` for the parameter-sum and distinctness conventions
  in Definitions 3.1 and 3.2 (`main.tex:131–160`) of `arXiv:2309.08606v1`. Nonemptiness of $A$
  and $B$ follows from
  `Metric.HasWeakPProperty A B` (or from `u : ℕ → A` and `T : A → B`), closedness of $B$ is
  already absorbed by `Metric.IsApproximativelyCompactWRT B A` in `theorem_3_3`, and
  approximate compactness of $A$ with respect to $B$ together with closedness of $B$ are
  unneeded in `theorem_3_4` once `T : A → B` and `Metric.HasWeakPProperty A B` force the
  proximal sequence itself to be Cauchy.
-/

public section

open Set Filter PaperLib.FixedPoint
open scoped Topology

namespace Papers.arxiv_2309_08606

section BestProximityTheorems

/-- On a complete metric space, if $A$ is closed, $B$ is approximately compact with respect to $A$,
$T : A \to B$ satisfies $T(A_0) \subseteq B_0$, and $T$ is a generalized $\theta$-$\phi$-proximal
contraction of the first kind, then every proximal iteration sequence in $A$ converges to a best
proximity point of $T$. -/
theorem tendsto_isBestProximityPoint_of_contraction1 {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A)
    (hB_ac : Metric.IsApproximativelyCompactWRT B A) {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    (hT_contr : IsGenThetaPhiProximalContraction1 T)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    ∃ u_star : A, Metric.IsBestProximityPoint A B T u_star ∧ Tendsto u atTop (nhds u_star) := by
  have hcompA : CompleteSpace A := completeSpace_coe_iff_isComplete.mpr hA_closed.isComplete
  obtain ⟨u_star, hu_tend⟩ :=
    cauchySeq_tendsto_of_complete (isProximalSeq_cauchySeq_of_contraction1 hT_contr hu)
  have hB_ne : B.Nonempty := ⟨(T (u 0) : X), (T (u 0)).2⟩
  have hu_prox : (u_star : X) ∈ Metric.proximalSubset A B :=
    hB_ac.exists_mem_proximalSubset_of_tendsto hB_ne
      (w := fun n ↦ (u n : X)) (u := fun n ↦ (T (u n) : X))
      (fun n ↦ (T (u n)).2) (tendsto_subtype_rng.mp hu_tend) u_star.2 hu.dist_succ_eq
  obtain ⟨t_val, ht_prox, ht_dist⟩ :=
    Metric.exists_mem_proximalSubset_of_mem (hT_prox u_star hu_prox)
  have ht : ∃ t : A, dist (t : X) (T u_star : X) = Metric.setInfDist A B :=
    ⟨⟨t_val, Metric.proximalSubset_subset A B ht_prox⟩,
      (dist_comm _ _).trans (ht_dist.trans (Metric.setInfDist_comm B A))⟩
  exact ⟨u_star, isBestProximityPoint_of_tendsto_of_contraction1 hT_contr hu hu_tend ht, hu_tend⟩

/-- On a complete metric space, if $A$ is closed, $B$ is approximately compact with respect to $A$,
$(A, B)$ has the weak $P$-property, $T : A \to B$ maps $A_0$ into $B_0$, and $T$ is a generalized
$\theta$-$\phi$-proximal contraction of the first kind, then $T$ admits a unique best proximity
point in $A$ and every proximal iteration sequence starting in $A_0$ converges to it. -/
theorem theorem_3_3 {X : Type*} [MetricSpace X] [CompleteSpace X] {A B : Set X}
    (hA_closed : IsClosed A) (hB_ac : Metric.IsApproximativelyCompactWRT B A) {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    (hWP : Metric.HasWeakPProperty A B)
    (hT_contr : IsGenThetaPhiProximalContraction1 T) :
    (∃! u : A, Metric.IsBestProximityPoint A B T u) ∧
      ∀ u₀ : A, (u₀ : X) ∈ Metric.proximalSubset A B →
        (∃ u : ℕ → A, u 0 = u₀ ∧ IsProximalSeq T u) ∧
        ∀ u : ℕ → A, u 0 = u₀ → IsProximalSeq T u →
          ∀ u_star : A, Metric.IsBestProximityPoint A B T u_star →
            Tendsto u atTop (nhds u_star) := by
  refine ⟨?_, fun u₀ hu₀ ↦ ⟨exists_isProximalSeq hT_prox hu₀, fun u _ hu u_star hbest ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := hWP.nonempty_proximalSubset
    obtain ⟨u, _, hu⟩ :=
      exists_isProximalSeq hT_prox (u₀ := ⟨x₀, Metric.proximalSubset_subset A B hx₀⟩) hx₀
    obtain ⟨u_star, hbest, _⟩ :=
      tendsto_isBestProximityPoint_of_contraction1 hA_closed hB_ac hT_prox hT_contr hu
    exact ⟨u_star, hbest, fun z hz ↦ eq_of_isBestProximityPoint_of_contraction1 hT_contr hz hbest⟩
  · obtain ⟨u', hu'_best, hu'_tend⟩ :=
      tendsto_isBestProximityPoint_of_contraction1 hA_closed hB_ac hT_prox hT_contr hu
    rw [eq_of_isBestProximityPoint_of_contraction1 hT_contr hbest hu'_best]
    exact hu'_tend

/-- On a complete metric space, if $A$ is closed, $(A, B)$ has the weak $P$-property, and
$T : A \to B$ is a continuous generalized $\theta$-$\phi$-proximal contraction of the second kind,
then every proximal iteration sequence in $A$ converges to a best proximity point of $T$. -/
theorem tendsto_isBestProximityPoint_of_contraction2 {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A) {T : A → B}
    (hWP : Metric.HasWeakPProperty A B) (hT_cont : Continuous T)
    (hT_contr : IsGenThetaPhiProximalContraction2 T)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    ∃ u_star : A, Metric.IsBestProximityPoint A B T u_star ∧ Tendsto u atTop (nhds u_star) := by
  have hcompA : CompleteSpace A := completeSpace_coe_iff_isComplete.mpr hA_closed.isComplete
  obtain ⟨u_star, hu_tend⟩ := cauchySeq_tendsto_of_complete
    (isProximalSeq_cauchySeq_of_contraction2_of_weakPProperty hT_contr hWP hu)
  have hTu_tend : Tendsto (fun n ↦ (T (u n) : X)) atTop (nhds (T u_star : X)) :=
    tendsto_subtype_rng.mp (hT_cont.continuousAt.tendsto.comp hu_tend)
  have hu_succ_tend : Tendsto (fun n ↦ (u (n + 1) : X)) atTop (nhds (u_star : X)) :=
    (tendsto_subtype_rng.mp hu_tend).comp (tendsto_add_atTop_nat 1)
  have hdist_le : dist (u_star : X) (T u_star : X) ≤ Metric.setInfDist A B :=
    le_of_tendsto (hu_succ_tend.dist hTu_tend)
      (Eventually.of_forall fun n ↦ (hu.dist_succ_eq n).le)
  have hle_dist : Metric.setInfDist A B ≤ dist (u_star : X) (T u_star : X) :=
    Metric.setInfDist_le_dist u_star.2 (T u_star).2
  exact ⟨u_star, Metric.isBestProximityPoint_iff.mpr (le_antisymm hdist_le hle_dist), hu_tend⟩

/-- On a complete metric space, if $A$ is closed, $(A, B)$ has the weak $P$-property,
$T : A \to B$ maps $A_0$ into $B_0$, and $T$ is a continuous generalized $\theta$-$\phi$-proximal
contraction of the second kind, then $T$ admits a unique best proximity point in $A$, every
proximal iteration sequence starting in $A_0$ converges to it, and any two best proximity points
have equal images under $T$ (strictly generalizing Theorem 3.4 by omitting redundant closedness
of $B$ and approximate compactness of $A$ with respect to $B$). -/
theorem theorem_3_4 {X : Type*} [MetricSpace X] [CompleteSpace X] {A B : Set X}
    (hA_closed : IsClosed A) {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    (hWP : Metric.HasWeakPProperty A B) (hT_cont : Continuous T)
    (hT_contr : IsGenThetaPhiProximalContraction2 T) :
    (∃! u : A, Metric.IsBestProximityPoint A B T u) ∧
      (∀ u₀ : A, (u₀ : X) ∈ Metric.proximalSubset A B →
        (∃ u : ℕ → A, u 0 = u₀ ∧ IsProximalSeq T u) ∧
        ∀ u : ℕ → A, u 0 = u₀ → IsProximalSeq T u →
          ∀ u_star : A, Metric.IsBestProximityPoint A B T u_star →
            Tendsto u atTop (nhds u_star)) ∧
      ∀ u z : A, Metric.IsBestProximityPoint A B T u →
        Metric.IsBestProximityPoint A B T z → T u = T z := by
  refine ⟨?_, ⟨fun u₀ hu₀ ↦
    ⟨exists_isProximalSeq hT_prox hu₀, fun u _ hu u_star hbest ↦ ?_⟩,
    fun _ _ hu hz ↦ apply_eq_of_isBestProximityPoint_of_contraction2 hT_contr hu hz⟩⟩
  · obtain ⟨x₀, hx₀⟩ := hWP.nonempty_proximalSubset
    obtain ⟨u, _, hu⟩ :=
      exists_isProximalSeq hT_prox (u₀ := ⟨x₀, Metric.proximalSubset_subset A B hx₀⟩) hx₀
    obtain ⟨u_star, hbest, _⟩ :=
      tendsto_isBestProximityPoint_of_contraction2 hA_closed hWP hT_cont hT_contr hu
    exact ⟨u_star, hbest,
      fun z hz ↦ eq_of_isBestProximityPoint_of_contraction2 hT_contr hWP hz hbest⟩
  · obtain ⟨u', hu'_best, hu'_tend⟩ :=
      tendsto_isBestProximityPoint_of_contraction2 hA_closed hWP hT_cont hT_contr hu
    rw [eq_of_isBestProximityPoint_of_contraction2 hT_contr hWP hbest hu'_best]
    exact hu'_tend

/-- On a complete metric space, if $A$ and $B$ are closed, $T : A \to B$ maps $A_0$ into $B_0$,
and $T$ is simultaneously a generalized $\theta$-$\phi$-proximal contraction of the first and
second kinds, then every proximal iteration sequence in $A$ converges to a best proximity point of
$T$. -/
theorem tendsto_isBestProximityPoint_of_contraction1_and_2 {X : Type*} [MetricSpace X]
    [CompleteSpace X] {A B : Set X} (hA_closed : IsClosed A) (hB_closed : IsClosed B)
    {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    (hT_contr1 : IsGenThetaPhiProximalContraction1 T)
    (hT_contr2 : IsGenThetaPhiProximalContraction2 T)
    {u : ℕ → A} (hu : IsProximalSeq T u) :
    ∃ u_star : A, Metric.IsBestProximityPoint A B T u_star ∧ Tendsto u atTop (nhds u_star) := by
  have hcompA : CompleteSpace A := completeSpace_coe_iff_isComplete.mpr hA_closed.isComplete
  have hcompB : CompleteSpace B := completeSpace_coe_iff_isComplete.mpr hB_closed.isComplete
  obtain ⟨u_star, hu_tend⟩ :=
    cauchySeq_tendsto_of_complete (isProximalSeq_cauchySeq_of_contraction1 hT_contr1 hu)
  obtain ⟨v, hv_tend⟩ :=
    cauchySeq_tendsto_of_complete (isProximalSeq_image_cauchySeq_of_contraction2 hT_contr2 hu)
  have hu_succ_tend : Tendsto (fun n ↦ (u (n + 1) : X)) atTop (nhds (u_star : X)) :=
    (tendsto_subtype_rng.mp hu_tend).comp (tendsto_add_atTop_nat 1)
  have hv_coe_tend : Tendsto (fun n ↦ (T (u n) : X)) atTop (nhds (v : X)) :=
    tendsto_subtype_rng.mp hv_tend
  have hdist_le : dist (u_star : X) (v : X) ≤ Metric.setInfDist A B :=
    le_of_tendsto (hu_succ_tend.dist hv_coe_tend)
      (Eventually.of_forall fun n ↦ (hu.dist_succ_eq n).le)
  have hle_dist : Metric.setInfDist A B ≤ dist (u_star : X) (v : X) :=
    Metric.setInfDist_le_dist u_star.2 v.2
  have hu_prox : (u_star : X) ∈ Metric.proximalSubset A B :=
    Metric.mem_proximalSubset_iff.mpr ⟨u_star.2, v.1, v.2, le_antisymm hdist_le hle_dist⟩
  obtain ⟨t_val, ht_prox, ht_dist⟩ :=
    Metric.exists_mem_proximalSubset_of_mem (hT_prox u_star hu_prox)
  have ht : ∃ t : A, dist (t : X) (T u_star : X) = Metric.setInfDist A B :=
    ⟨⟨t_val, Metric.proximalSubset_subset A B ht_prox⟩,
      (dist_comm _ _).trans (ht_dist.trans (Metric.setInfDist_comm B A))⟩
  exact ⟨u_star, isBestProximityPoint_of_tendsto_of_contraction1 hT_contr1 hu hu_tend ht, hu_tend⟩

/-- On a complete metric space, if $A$ and $B$ are closed, $(A, B)$ has the weak $P$-property,
$T : A \to B$ maps $A_0$ into $B_0$, and $T$ is simultaneously a generalized
$\theta$-$\phi$-proximal contraction of the first and second kinds, then $T$ admits a unique best
proximity point in $A$ and every proximal iteration sequence starting in $A_0$ converges to it. -/
theorem theorem_3_5 {X : Type*} [MetricSpace X] [CompleteSpace X] {A B : Set X}
    (hA_closed : IsClosed A) (hB_closed : IsClosed B) {T : A → B}
    (hT_prox : ∀ x : A, (x : X) ∈ Metric.proximalSubset A B →
      (T x : X) ∈ Metric.proximalSubset B A)
    (hWP : Metric.HasWeakPProperty A B)
    (hT_contr1 : IsGenThetaPhiProximalContraction1 T)
    (hT_contr2 : IsGenThetaPhiProximalContraction2 T) :
    (∃! u : A, Metric.IsBestProximityPoint A B T u) ∧
      ∀ u₀ : A, (u₀ : X) ∈ Metric.proximalSubset A B →
        (∃ u : ℕ → A, u 0 = u₀ ∧ IsProximalSeq T u) ∧
        ∀ u : ℕ → A, u 0 = u₀ → IsProximalSeq T u →
          ∀ u_star : A, Metric.IsBestProximityPoint A B T u_star →
            Tendsto u atTop (nhds u_star) := by
  refine ⟨?_, fun u₀ hu₀ ↦ ⟨exists_isProximalSeq hT_prox hu₀, fun u _ hu u_star hbest ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := hWP.nonempty_proximalSubset
    obtain ⟨u, _, hu⟩ :=
      exists_isProximalSeq hT_prox (u₀ := ⟨x₀, Metric.proximalSubset_subset A B hx₀⟩) hx₀
    obtain ⟨u_star, hbest, _⟩ := tendsto_isBestProximityPoint_of_contraction1_and_2
      hA_closed hB_closed hT_prox hT_contr1 hT_contr2 hu
    exact ⟨u_star, hbest, fun z hz ↦ eq_of_isBestProximityPoint_of_contraction1 hT_contr1 hz hbest⟩
  · obtain ⟨u', hu'_best, hu'_tend⟩ := tendsto_isBestProximityPoint_of_contraction1_and_2
      hA_closed hB_closed hT_prox hT_contr1 hT_contr2 hu
    rw [eq_of_isBestProximityPoint_of_contraction1 hT_contr1 hbest hu'_best]
    exact hu'_tend

end BestProximityTheorems

section FixedPointSpecialization

/-- Every $\theta$-$\phi$ contraction $T : X \to X$ on a metric space induces a generalized
$\theta$-$\phi$-proximal contraction of the first kind on $(\mathrm{univ}, \mathrm{univ})$ with
coefficients $a = 1$ and $b = c = h = 0$. -/
theorem IsThetaPhiContraction.isGenThetaPhiProximalContraction1_univ {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsThetaPhiContraction T) :
    IsGenThetaPhiProximalContraction1
      (fun x : (univ : Set X) ↦ (⟨T x.1, trivial⟩ : (univ : Set X))) := by
  rw [isThetaPhiContraction_iff] at hT
  rw [isGenThetaPhiProximalContraction1_iff]
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := hT
  refine ⟨θ, φ, 1, 0, 0, 0, hθ, hφ, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
    fun u₁ u₂ v₁ v₂ hne h₁ h₂ ↦ ?_⟩
  rw [Metric.setInfDist_self univ, dist_eq_zero] at h₁ h₂
  have hu₁ : u₁ = ⟨T v₁.1, trivial⟩ := Subtype.ext h₁
  have hu₂ : u₂ = ⟨T v₂.1, trivial⟩ := Subtype.ext h₂
  subst hu₁ hu₂
  have hv_ne : v₁.1 ≠ v₂.1 := fun heq ↦ hne (Subtype.ext (congrArg T heq))
  have hpos : 0 < dist (T v₁.1) (T v₂.1) := dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)
  have hR : proximalLinearComb 1 0 0 0 (dist v₁.1 v₂.1) (dist (T v₁.1) v₁.1)
      (dist (T v₂.1) v₂.1) (dist v₁.1 (T v₂.1)) (dist v₂.1 (T v₁.1)) = dist v₁.1 v₂.1 := by
    rw [proximalLinearComb_apply]
    ring
  dsimp only
  rw [hR]
  exact ⟨dist_pos.mpr hv_ne, hcontr v₁.1 v₂.1 hpos⟩

/-- Every $\theta$-$\phi$ contraction $T : X \to X$ on a metric space induces a generalized
$\theta$-$\phi$-proximal contraction of the second kind on $(\mathrm{univ}, \mathrm{univ})$
with coefficients $a = 1$ and $b = c = h = 0$. -/
theorem IsThetaPhiContraction.isGenThetaPhiProximalContraction2_univ {X : Type*} [MetricSpace X]
    {T : X → X} (hT : IsThetaPhiContraction T) :
    IsGenThetaPhiProximalContraction2
      (fun x : (univ : Set X) ↦ (⟨T x.1, trivial⟩ : (univ : Set X))) := by
  rw [isThetaPhiContraction_iff] at hT
  rw [isGenThetaPhiProximalContraction2_iff]
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := hT
  refine ⟨θ, φ, 1, 0, 0, 0, hθ, hφ, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
    fun u₁ u₂ v₁ v₂ hne h₁ h₂ ↦ ?_⟩
  rw [Metric.setInfDist_self univ, dist_eq_zero] at h₁ h₂
  have hu₁ : u₁ = ⟨T v₁.1, trivial⟩ := Subtype.ext h₁
  have hu₂ : u₂ = ⟨T v₂.1, trivial⟩ := Subtype.ext h₂
  subst hu₁ hu₂
  have hTv_ne : T v₁.1 ≠ T v₂.1 := fun heq ↦ hne (Subtype.ext (congrArg T heq))
  have hpos : 0 < dist (T (T v₁.1)) (T (T v₂.1)) := dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)
  have hR : proximalLinearComb 1 0 0 0 (dist (T v₁.1) (T v₂.1))
      (dist (T (T v₁.1)) (T v₁.1)) (dist (T (T v₂.1)) (T v₂.1))
      (dist (T v₁.1) (T (T v₂.1))) (dist (T v₂.1) (T (T v₁.1))) =
      dist (T v₁.1) (T v₂.1) := by
    rw [proximalLinearComb_apply]
    ring
  dsimp only
  rw [hR]
  exact ⟨dist_pos.mpr hTv_ne, hcontr (T v₁.1) (T v₂.1) hpos⟩

/-- Recovery of the Zheng–Cai–Wang fixed-point theorem from the simultaneous first- and
second-kind best proximity point theorem applied to $A = B = \mathrm{univ}$. -/
theorem zheng_cai_wang_fixedPt_via_theorem_3_5 {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} (hT : IsThetaPhiContraction T) :
    ∃! u : X, Function.IsFixedPt T u := by
  let S : ↥(univ : Set X) → ↥(univ : Set X) := fun x ↦ ⟨T (x : X), trivial⟩
  have hres := (theorem_3_5 (A := univ) (B := univ) isClosed_univ isClosed_univ (T := S)
    (fun _ _ ↦ by rw [Metric.proximalSubset_self]; trivial)
    (Metric.hasWeakPProperty_self univ_nonempty)
    (IsThetaPhiContraction.isGenThetaPhiProximalContraction1_univ hT)
    (IsThetaPhiContraction.isGenThetaPhiProximalContraction2_univ hT)).1
  obtain ⟨u, hu, huniq⟩ := hres
  refine ⟨(u : X), ?_, fun y hy ↦ ?_⟩
  · have hfix : S u = u := Metric.isBestProximityPoint_self_iff.mp hu
    exact congrArg Subtype.val hfix
  · have hbest : Metric.IsBestProximityPoint univ univ S ⟨y, trivial⟩ :=
      Metric.isBestProximityPoint_self_iff.mpr (Subtype.ext hy)
    exact congrArg Subtype.val (huniq ⟨y, trivial⟩ hbest)

end FixedPointSpecialization

end Papers.arxiv_2309_08606
