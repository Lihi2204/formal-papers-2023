module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahel Torkamani, Javad B. Ebrahimi,
   Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard, "Optimal Binary Differential
   Privacy via Graphs", arXiv:2310.20486 (v1), https://arxiv.org/abs/2310.20486. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20486.BinaryPrivacy

/-!
# Optimal Private Mechanism Extensions from Boundary-Hitting Sets

This module formalizes the main characterization theorems, boundary-homogeneous and balanced
corollaries, and exact extension algorithms from Torkamani, Ebrahimi, Sadeghi, D'Oliveira, and
Médard, *Optimal Binary Differential Privacy via Graphs* (`arXiv:2310.20486v1`).

## Main declarations

- `Papers.arxiv_2310_20486.uniqueness_optimalDPExtension`,
  `Papers.arxiv_2310_20486.optimalDPExtension_notMem_eq_inf'`: necessary and sufficient
  extensibility condition and unique optimal $(\varepsilon, \delta)$-DP extension from any
  nonempty boundary-hitting set, together with the finite minimum formula.
- `Papers.arxiv_2310_20486.exists_closest_boundaryVertex_of_nonempty`,
  `Papers.arxiv_2310_20486.boundaryHomogeneous_isOptimalDPExtension`,
  `Papers.arxiv_2310_20486.boundaryHomogeneous_optimalDPExtension`: reduction of the optimal
  extension at any non-boundary vertex $u$ to the closest same-color boundary vertex
  $w \in \partial_T(G, T(u))$ when the mechanism is homogeneous on $\partial_T(G, V)$.
- `Papers.arxiv_2310_20486.balancedBoundaryProb`,
  `Papers.arxiv_2310_20486.balancedOptimalProb`,
  `Papers.arxiv_2310_20486.dpUpperBound_balancedBoundaryProb`,
  `Papers.arxiv_2310_20486.globalOptimal_balanced_boundary_eq`,
  `Papers.arxiv_2310_20486.existsUnique_globalOptimal_balanced`,
  `Papers.arxiv_2310_20486.balanced_optimalDPExtension`: characterization and closed-form
  distance formula (with $\min(1, \cdot)$ saturation) for globally optimal balanced
  $(\varepsilon, \delta)$-DP mechanisms.
- `Papers.arxiv_2310_20486.exists_isLUPrivate_extension_iff`,
  `Papers.arxiv_2310_20486.optimalLUExtension_notMem_eq_inf'`,
  `Papers.arxiv_2310_20486.optimalExtensionAlg`,
  `Papers.arxiv_2310_20486.optimalExtensionAlg_spec`,
  `Papers.arxiv_2310_20486.singleVertexExtensionAlg`,
  `Papers.arxiv_2310_20486.singleVertexExtensionAlg_spec`: extensibility criterion for general
  suitable pairs $(L, U)$, full-graph optimal extension algorithm, and single-vertex evaluation
  algorithm.

## Source correspondence

Corresponds to `JSAIT_Running_File.tex` (`arXiv:2310.20486v1`):
- Section II.C:
  - `\label{theo: uniqueness}` (`\eqref{eq: unique1}`): `uniqueness_optimalDPExtension`,
    `optimalDPExtension_notMem_eq_inf'`.
  - `\label{theo: boundary homo}`: `exists_closest_boundaryVertex_of_nonempty`,
    `boundaryHomogeneous_isOptimalDPExtension`, `boundaryHomogeneous_optimalDPExtension`.
  - `\label{cor:balanced}`: `balancedBoundaryProb`, `balancedOptimalProb`,
    `dpUpperBound_balancedBoundaryProb`, `globalOptimal_balanced_boundary_eq`,
    `existsUnique_globalOptimal_balanced`, `balanced_optimalDPExtension`.
- Section II.D:
  - `\label{lem: cons}`: `exists_isLUPrivate_extension_iff`.
  - `\label{algo: main}`, `\label{theo: algo 1}`: `optimalLUExtension_notMem_eq_inf'`,
    `optimalExtensionAlg`, `optimalExtensionAlg_spec`.
  - `\label{algo: single}`: `singleVertexExtensionAlg`, `singleVertexExtensionAlg_spec`.

## Formalization Notes

- In Corollary `\ref{cor:balanced}`, the closed-form expression omits the outer $\min(1, \cdot)$
  saturation clamp and the $\varepsilon > 0$ guard (and relies on global optimality on graphs with
  nonempty boundary to force $\alpha_{\texttt{blue}} = \alpha_{\texttt{red}} =
  (e^\varepsilon + \delta) / (e^\varepsilon + 1)$). `balancedOptimalProb` and
  `balanced_optimalDPExtension` incorporate the $\min(1, \cdot)$ clamp and $\varepsilon = 0$
  branch; `ExamplesAndErrata.lean` provides a compiling counterexample to the unclamped formula.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_20486

open InformationTheory ProbabilityTheory SimpleGraph

/-! ### Unique Optimal DP Extensions and Boundary Homogeneity -/

/-- Necessary and sufficient condition for a partial binary mechanism `M' : H → Q → ℝ` on a
nonempty boundary-hitting set `H` of a connected graph `G` to admit an optimal
`(ε, δ)`-differentially private extension, together with its explicit formula outside `H`. -/
theorem uniqueness_optimalDPExtension {V Q : Type*} [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) :
    ((∃! M : V → Q → ℝ, IsOptimalDPExtension G T ε δ H M' M) ↔
        ∀ u v : H, M' u j₀ ≤ dpUpperBound ε δ (G.dist u.1 v.1) (M' v j₀)) ∧
      ((∀ u v : H, M' u j₀ ≤ dpUpperBound ε δ (G.dist u.1 v.1) (M' v j₀)) →
        let M := optimalDPExtension G T ε δ H M'
        IsOptimalDPExtension G T ε δ H M' M ∧
          ∀ u : V, u ∉ H →
            M u (T u) =
              sInf {y : ℝ | ∃ v : H, dpUpperBound ε δ (G.dist u v.1) (M' v (T u)) = y}) := by
  refine ⟨existsUnique_isOptimalDPExtension_iff hQ hconn T hε hδ0 hδ1 hH hHne hM' j₀,
    fun hcond ↦ ?_⟩
  exact ⟨isOptimalDPExtension_optimalDPExtension hQ hconn T hε hδ0 hδ1 hH hHne hM' j₀ hcond,
    fun u hu ↦ optimalDPExtension_apply_of_notMem G T hε hδ0 hδ1 hM' hu⟩

/-- Finite minimum representation of `optimalDPExtension` outside a nonempty finite
boundary-hitting set `H`. -/
theorem optimalDPExtension_notMem_eq_inf' {V Q : Type*} [Fintype Q]
    (G : SimpleGraph V) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} [Fintype H] [Nonempty H]
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') {u : V} (hu : u ∉ H) :
    optimalDPExtension G T ε δ H M' u (T u) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun v : H ↦ dpUpperBound ε δ (G.dist u v.1) (M' v (T u))) := by
  rw [optimalDPExtension_apply_of_notMem G T hε hδ0 hδ1 hM' hu]
  set f : H → ℝ := fun v ↦ dpUpperBound ε δ (G.dist u v.1) (M' v (T u))
  apply le_antisymm
  · obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hv₀]
    refine csInf_le ⟨0, ?_⟩ ⟨v₀, rfl⟩
    rintro y ⟨v, rfl⟩
    exact (dpUpperBound_mem_Icc hε hδ0 hδ1
      ⟨(hM' v).nonneg (T u), (hM' v).le_one (T u)⟩ (G.dist u v.1)).1
  · obtain ⟨v₀⟩ := ‹Nonempty H›
    refine le_csInf ⟨f v₀, ⟨v₀, rfl⟩⟩ ?_
    rintro y ⟨v, rfl⟩
    exact Finset.inf'_le f (Finset.mem_univ v)

/-- On a connected graph `G` with nonempty coloring boundary `G.boundaryVertices T`, every vertex
`u` admits a closest boundary vertex `w ∈ G.boundaryVerticesOf T (T u)` of the same color. -/
theorem exists_closest_boundaryVertex_of_nonempty {V Q : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    (hBne : (G.boundaryVertices T).Nonempty) (u : V) :
    ∃ w ∈ G.boundaryVerticesOf T (T u),
      ∀ w' ∈ G.boundaryVerticesOf T (T u), G.dist u w ≤ G.dist u w' := by
  obtain ⟨x, y, _, hTxy⟩ := hBne
  by_cases hux : T u = T x
  · have huy : T u ≠ T y := hux ▸ hTxy
    exact hconn.exists_closest_boundaryVertex T huy (T u) (Or.inl rfl)
  · exact hconn.exists_closest_boundaryVertex T hux (T u) (Or.inl rfl)

private lemma eq_of_isProbDist_eq_at_two {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P₁ P₂ : Q → ℝ} (h₁ : IsProbDist P₁) (h₂ : IsProbDist P₂)
    {j₀ : Q} (heq : P₁ j₀ = P₂ j₀) : P₁ = P₂ := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  funext j
  by_cases hj : j = j₀
  · rw [hj, heq]
  · have hj₁ : j = j₁ := by
      classical
      have huniv : (Finset.univ : Finset Q) = {j₀, j₁} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hne.symm]
        exact hQ.le
      have hmem : j ∈ ({j₀, j₁} : Finset Q) := huniv ▸ Finset.mem_univ j
      simpa [hj] using hmem
    have hsum₁ := h₁.sum_eq_one
    have hsum₂ := h₂.sum_eq_one
    classical
    have huniv : (Finset.univ : Finset Q) = {j₀, j₁} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hne.symm]
      exact hQ.le
    rw [huniv, Finset.sum_pair hne.symm] at hsum₁ hsum₂
    rw [hj₁]
    linarith

/-- Boundary-homogeneous reduction for optimal `(ε, δ)`-DP extensions on `G.boundaryVertices T`:
if `M` is an optimal `(ε, δ)`-DP extension of `M'` on `G.boundaryVertices T` and satisfies
`M v (T v) = α (T v)` on `G.boundaryVertices T`, then for any non-boundary vertex `u` and any
closest same-color boundary vertex `w ∈ G.boundaryVerticesOf T (T u)`,
`M u (T u) = dpUpperBound ε δ (G.dist u w) (α (T w))`. -/
theorem boundaryHomogeneous_isOptimalDPExtension {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (α : Q → ℝ) {M' : G.boundaryVertices T → Q → ℝ} {M : V → Q → ℝ}
    (hopt : IsOptimalDPExtension G T ε δ (G.boundaryVertices T) M' M)
    (hhomo : ∀ v ∈ G.boundaryVertices T, M v (T v) = α (T v))
    {u : V} (hu : u ∉ G.boundaryVertices T)
    {w : V} (hw : w ∈ G.boundaryVerticesOf T (T u))
    (hmin : ∀ w' ∈ G.boundaryVerticesOf T (T u), G.dist u w ≤ G.dist u w') :
    M u (T u) = dpUpperBound ε δ (G.dist u w) (α (T w)) := by
  have hw_mem : w ∈ G.boundaryVertices T := hw.1
  have hTw : T w = T u := hw.2
  have hH : G.IsBoundaryHittingSet T (G.boundaryVertices T) :=
    G.boundaryVertices_isBoundaryHittingSet T
  have hHne : (G.boundaryVertices T).Nonempty := ⟨w, hw_mem⟩
  have hM' : IsDiscreteMarkovKernel M' := by
    rw [← hopt.2.2.1]
    exact hopt.1.restrict (G.boundaryVertices T)
  have hcond : ∀ a b : G.boundaryVertices T,
      M' a (T u) ≤ dpUpperBound ε δ (G.dist a.1 b.1) (M' b (T u)) := fun a b ↦ by
    have h1 := (isApproxDP_iff_forall_le_dpUpperBound hQ hconn M hopt.1 hε hδ0 hδ1).mp
      hopt.2.1 b.1 a.1 (T u)
    have ha : M' a (T u) = M a.1 (T u) :=
      (congr_fun (congr_fun hopt.2.2.1 a) (T u)).symm
    have hb : M' b (T u) = M b.1 (T u) :=
      (congr_fun (congr_fun hopt.2.2.1 b) (T u)).symm
    rwa [ha, hb, G.dist_comm]
  obtain ⟨M₀, _, huniq₀⟩ :=
    (existsUnique_isOptimalDPExtension_iff hQ hconn T hε hδ0 hδ1 hH hHne hM' (T u)).mpr hcond
  have hopt_canon := isOptimalDPExtension_optimalDPExtension hQ hconn T hε hδ0 hδ1
    hH hHne hM' (T u) hcond
  have hM_eq : M = optimalDPExtension G T ε δ (G.boundaryVertices T) M' :=
    (huniq₀ M hopt).trans (huniq₀ _ hopt_canon).symm
  have hMu : M u (T u) =
      sInf {y : ℝ | ∃ v : G.boundaryVertices T,
        dpUpperBound ε δ (G.dist u v.1) (M' v (T u)) = y} := by
    rw [hM_eq]
    exact optimalDPExtension_apply_of_notMem G T hε hδ0 hδ1 hM' hu
  have hM'_eq : ∀ v : G.boundaryVertices T, M' v (T u) = M v.1 (T u) := fun v ↦
    (congr_fun (congr_fun hopt.2.2.1 v) (T u)).symm
  rw [hMu]
  set S : Set ℝ := {y : ℝ | ∃ v : G.boundaryVertices T,
    dpUpperBound ε δ (G.dist u v.1) (M' v (T u)) = y}
  have hαw_eq : α (T w) = M w (T w) := (hhomo w hw_mem).symm
  have hw_val : M' ⟨w, hw_mem⟩ (T u) = α (T w) := by
    rw [hM'_eq ⟨w, hw_mem⟩, ← hTw, hαw_eq]
  have hmem_w : dpUpperBound ε δ (G.dist u w) (α (T w)) ∈ S :=
    ⟨⟨w, hw_mem⟩, by rw [hw_val]⟩
  have hbdd : BddBelow S := ⟨0, by
    rintro y ⟨v, rfl⟩
    exact (dpUpperBound_mem_Icc hε hδ0 hδ1
      ⟨(hM' v).nonneg (T u), (hM' v).le_one (T u)⟩ (G.dist u v.1)).1⟩
  refine le_antisymm (csInf_le hbdd hmem_w) (le_csInf ⟨_, hmem_w⟩ ?_)
  rintro y ⟨v, rfl⟩
  rw [hM'_eq v]
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  have hαw_mem : α (T w) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hαw_eq]
    exact ⟨(hopt.1 w).nonneg (T w), (hopt.1 w).le_one (T w)⟩
  have hMv_mem : M v.1 (T u) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hopt.1 v.1).nonneg (T u), (hopt.1 v.1).le_one (T u)⟩
  rw [← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hαw_mem (G.dist u w),
    ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hMv_mem (G.dist u v.1)]
  by_cases hTv : T v.1 = T u
  · have hv_mem : v.1 ∈ G.boundaryVerticesOf T (T u) := ⟨v.2, hTv⟩
    have hMv_eq : M v.1 (T u) = α (T w) := by
      rw [← hTv, hhomo v.1 v.2, hTv, ← hTw]
    rw [hMv_eq]
    exact hLU.iterate_mono_steps_right hαw_mem (hmin v.1 hv_mem)
  · obtain ⟨x, hx, hsum, _⟩ := hconn.exists_boundary_on_shortest_path T (Ne.symm hTv)
    have h1 : (dpUpperFn ε δ)^[G.dist u w] (α (T w)) ≤
        (dpUpperFn ε δ)^[G.dist u x] (α (T w)) :=
      hLU.iterate_mono_steps_right hαw_mem (hmin x hx)
    have hMx_eq : M x (T u) = α (T w) := by
      rw [← hx.2, hhomo x hx.1, hx.2, ← hTw]
    have hDP_xv : M x (T u) ≤ (dpUpperFn ε δ)^[G.dist x v.1] (M v.1 (T u)) := by
      rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hMv_mem (G.dist x v.1), G.dist_comm]
      exact (isApproxDP_iff_forall_le_dpUpperBound hQ hconn M hopt.1 hε hδ0 hδ1).mp
        hopt.2.1 v.1 x (T u)
    have h2 : (dpUpperFn ε δ)^[G.dist u x] (α (T w)) ≤
        (dpUpperFn ε δ)^[G.dist u x] ((dpUpperFn ε δ)^[G.dist x v.1] (M v.1 (T u))) := by
      rw [← hMx_eq]
      exact hLU.monoOn_iterate_right (G.dist u x)
        ⟨(hopt.1 x).nonneg (T u), (hopt.1 x).le_one (T u)⟩
        (hLU.iterate_mem_Icc_right (G.dist x v.1) hMv_mem) hDP_xv
    have h3 : (dpUpperFn ε δ)^[G.dist u x] ((dpUpperFn ε δ)^[G.dist x v.1] (M v.1 (T u))) =
        (dpUpperFn ε δ)^[G.dist u v.1] (M v.1 (T u)) := by
      rw [← Function.iterate_add_apply, hsum]
    exact le_trans h1 (le_trans h2 h3.le)

/-- Boundary-homogeneous reduction for globally optimal `(ε, δ)`-DP mechanisms: if `M` is
globally optimal in $\mathfrak{M}_{\varepsilon, \delta}$ and satisfies `M v (T v) = α (T v)`
on `G.boundaryVertices T`, then for any non-boundary vertex `u` and any closest same-color
boundary vertex `w ∈ G.boundaryVerticesOf T (T u)`,
`M u (T u) = dpUpperBound ε δ (G.dist u w) (α (T w))`. -/
theorem boundaryHomogeneous_optimalDPExtension {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (α : Q → ℝ) {M : V → Q → ℝ} (hopt : IsGlobalOptimalMechanism G T ε δ M)
    (hhomo : ∀ v ∈ G.boundaryVertices T, M v (T v) = α (T v))
    {u : V} (hu : u ∉ G.boundaryVertices T)
    {w : V} (hw : w ∈ G.boundaryVerticesOf T (T u))
    (hmin : ∀ w' ∈ G.boundaryVerticesOf T (T u), G.dist u w ≤ G.dist u w') :
    M u (T u) = dpUpperBound ε δ (G.dist u w) (α (T w)) :=
  boundaryHomogeneous_isOptimalDPExtension hQ hconn T hε hδ0 hδ1 α
    (hopt.isOptimalDPExtension hQ hε hδ0 hδ1 (G.boundaryVertices_isBoundaryHittingSet T))
    hhomo hu hw hmin

/-! ### Globally Optimal Balanced Mechanisms -/

/-- Canonical boundary true-output probability $(e^\varepsilon + \delta) / (e^\varepsilon + 1)$
for a globally optimal balanced $(\varepsilon, \delta)$-DP mechanism on a graph with nonempty
coloring boundary. -/
noncomputable def balancedBoundaryProb (ε δ : ℝ) : ℝ :=
  (Real.exp ε + δ) / (Real.exp ε + 1)

/-- Definitional expansion of `balancedBoundaryProb`. -/
lemma balancedBoundaryProb_def (ε δ : ℝ) :
    balancedBoundaryProb ε δ = (Real.exp ε + δ) / (Real.exp ε + 1) := rfl

/-- Closed-form distance probability (with $\min(1, \cdot)$ saturation and $\varepsilon = 0$
branch) at distance `d` from the coloring boundary for a globally optimal balanced
$(\varepsilon, \delta)$-DP mechanism. -/
noncomputable def balancedOptimalProb (ε δ : ℝ) (d : ℕ) : ℝ :=
  if ε = 0 then min ((1 + δ) / 2 + (d : ℝ) * δ) 1
  else min 1 (1 - (Real.exp ε - 1 - δ * (Real.exp (ε * (d + 1)) + Real.exp (d * ε) - 2)) /
    (Real.exp (d * ε) * (Real.exp ε + 1) * (Real.exp ε - 1)))

/-- Definitional expansion of `balancedOptimalProb`. -/
lemma balancedOptimalProb_def (ε δ : ℝ) (d : ℕ) :
    balancedOptimalProb ε δ d =
      if ε = 0 then min ((1 + δ) / 2 + (d : ℝ) * δ) 1
      else min 1 (1 - (Real.exp ε - 1 - δ * (Real.exp (ε * (d + 1)) + Real.exp (d * ε) - 2)) /
        (Real.exp (d * ε) * (Real.exp ε + 1) * (Real.exp ε - 1))) := rfl

private lemma balancedBoundaryProb_mem_Icc {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    balancedBoundaryProb ε δ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [balancedBoundaryProb, Set.mem_Icc]
  have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hden : 0 < Real.exp ε + 1 := by positivity
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma dpSwitchStep_balancedBoundaryProb {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (_hδ1 : δ < 1) :
    dpSwitchStep ε δ (balancedBoundaryProb ε δ) = 0 := by
  rw [dpSwitchStep_apply, balancedBoundaryProb]
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hplus_ne : Real.exp ε + 1 ≠ 0 := by positivity
  have hnum_pos : 0 < Real.exp ε + 2 * δ - 1 := by linarith
  have hden :
      (Real.exp ε + 1) * (Real.exp ε * ((Real.exp ε + δ) / (Real.exp ε + 1)) -
        ((Real.exp ε + δ) / (Real.exp ε + 1)) + δ) =
        Real.exp ε * (Real.exp ε + 2 * δ - 1) := by
    field_simp
    ring
  rw [hden, mul_comm (Real.exp ε), ← div_div, div_self hnum_pos.ne',
    Real.log_div one_ne_zero (Real.exp_ne_zero ε), Real.log_one, zero_sub, Real.log_exp,
    mul_neg, div_mul_cancel₀ 1 hε.ne']
  norm_num

/-- Exact closed-form evaluation of `dpUpperBound ε δ d` at `balancedBoundaryProb ε δ`. -/
theorem dpUpperBound_balancedBoundaryProb {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (d : ℕ) :
    dpUpperBound ε δ d (balancedBoundaryProb ε δ) = balancedOptimalProb ε δ d := by
  by_cases hε0 : ε = 0
  · subst hε0
    simp only [dpUpperBound_apply, balancedBoundaryProb, balancedOptimalProb, ↓reduceIte,
      Real.exp_zero]
    norm_num
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
  have hexp_sub_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
  have hexp_plus_ne : Real.exp ε + 1 ≠ 0 := by positivity
  have hne0 : ¬ (balancedBoundaryProb ε δ = 0 ∧ δ = 0) := by
    rintro ⟨h0, _⟩
    have hpos : 0 < balancedBoundaryProb ε δ := by
      rw [balancedBoundaryProb]
      positivity
    linarith
  rw [dpUpperBound_apply, balancedOptimalProb]
  simp only [hε0, ↓reduceIte, hne0, dpSwitchStep_balancedBoundaryProb hε_pos hδ0 hδ1]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [Nat.le_zero, ↓reduceIte, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul,
      sub_self, mul_zero, zero_div, add_zero, zero_add]
    have hle1 : balancedBoundaryProb ε δ ≤ 1 := (balancedBoundaryProb_mem_Icc hε hδ0 hδ1).2
    have hid : 1 - (Real.exp ε - 1 - δ * (Real.exp (ε * 1) + 1 - 2)) /
        ((Real.exp ε + 1) * (Real.exp ε - 1)) = balancedBoundaryProb ε δ := by
      rw [balancedBoundaryProb]
      simp only [mul_one]
      field_simp
      ring
    rw [hid, min_eq_right hle1]
  · have hnot_le : ¬ d ≤ 0 := Nat.not_le_of_gt hd_pos
    simp only [hnot_le, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, sub_zero,
      zero_sub]
    congr 1
    have hexp_d_ne : Real.exp ((d : ℝ) * ε) ≠ 0 := Real.exp_ne_zero _
    have hexp_neg : Real.exp (-(d : ℝ) * ε) = (Real.exp ((d : ℝ) * ε))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hexp_succ : Real.exp (ε * ((d : ℝ) + 1)) = Real.exp ((d : ℝ) * ε) * Real.exp ε := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [balancedBoundaryProb, hexp_neg, hexp_succ]
    field_simp
    ring

private lemma dpUpperFn_one_sub_balancedBoundaryProb {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    dpUpperFn ε δ (1 - balancedBoundaryProb ε δ) = balancedBoundaryProb ε δ := by
  have hplus_ne : Real.exp ε + 1 ≠ 0 := by positivity
  have hsub_eq : 1 - balancedBoundaryProb ε δ = (1 - δ) / (Real.exp ε + 1) := by
    rw [balancedBoundaryProb]
    field_simp
    ring
  rw [hsub_eq, dpUpperFn_eq_of_le hε hδ0 hδ1 le_rfl, balancedBoundaryProb]
  field_simp
  ring

private noncomputable def balancedBoundaryKernel {V Q : Type*} [DecidableEq Q]
    (T : V → Q) (ε δ : ℝ) (H : Set V) : H → Q → ℝ :=
  fun v j ↦ if j = T v.1 then balancedBoundaryProb ε δ else 1 - balancedBoundaryProb ε δ

private lemma isDiscreteMarkovKernel_balancedBoundaryKernel {V Q : Type*} [Fintype Q]
    [DecidableEq Q] (hQ : Fintype.card Q = 2) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (H : Set V) :
    IsDiscreteMarkovKernel (balancedBoundaryKernel T ε δ H) := by
  have hmem := balancedBoundaryProb_mem_Icc hε hδ0 hδ1
  intro v
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) (T v.1)
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp [balancedBoundaryKernel]
    split_ifs
    · exact hmem.1
    · exact sub_nonneg.mpr hmem.2
  · have huniv : (Finset.univ : Finset Q) = {T v.1, j₁} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hne.symm]
      exact hQ.le
    rw [huniv, Finset.sum_pair hne.symm]
    simp [balancedBoundaryKernel, hne]

private lemma balancedBoundaryKernel_eq_of_eq {V Q : Type*} [DecidableEq Q]
    (T : V → Q) (ε δ : ℝ) (H : Set V) {u : H} {j : Q} (h : j = T u.1) :
    balancedBoundaryKernel T ε δ H u j = balancedBoundaryProb ε δ := by
  rw [balancedBoundaryKernel, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

private lemma balancedBoundaryKernel_eq_of_ne {V Q : Type*} [DecidableEq Q]
    (T : V → Q) (ε δ : ℝ) (H : Set V) {u : H} {j : Q} (h : j ≠ T u.1) :
    balancedBoundaryKernel T ε δ H u j = 1 - balancedBoundaryProb ε δ := by
  rw [balancedBoundaryKernel, ite_eq_right_iff]
  exact fun hp ↦ absurd hp h

private lemma balancedBoundaryKernel_consistent {V Q : Type*} [DecidableEq Q]
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (H : Set V) (j₀ : Q) :
    ∀ u v : H,
      balancedBoundaryKernel T ε δ H u j₀ ≤
        dpUpperBound ε δ (G.dist u.1 v.1) (balancedBoundaryKernel T ε δ H v j₀) := by
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  have hmem := balancedBoundaryProb_mem_Icc hε hδ0 hδ1
  have hsub_mem : 1 - balancedBoundaryProb ε δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hmem.2, sub_le_self 1 hmem.1⟩
  have hsub_le : 1 - balancedBoundaryProb ε δ ≤ balancedBoundaryProb ε δ := by
    rw [balancedBoundaryProb]
    have hexp : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hplus_pos : 0 < Real.exp ε + 1 := by positivity
    rw [one_sub_div (ne_of_gt hplus_pos), div_le_div_iff_of_pos_right hplus_pos]
    linarith
  intro u v
  by_cases huv : u = v
  · subst huv
    rw [G.dist_self]
    have hval_mem : balancedBoundaryKernel T ε δ H u j₀ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [balancedBoundaryKernel]
      split_ifs <;> assumption
    rw [dpUpperBound_zero ε δ hval_mem]
  · have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hpos : 1 ≤ G.dist u.1 v.1 := hconn.pos_dist_of_ne huv_val
    by_cases hu : j₀ = T u.1 <;> by_cases hv : j₀ = T v.1
    · rw [balancedBoundaryKernel_eq_of_eq T ε δ H hu, balancedBoundaryKernel_eq_of_eq T ε δ H hv,
        ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hmem (G.dist u.1 v.1)]
      exact hLU.iterate_mono_steps_right hmem (Nat.zero_le (G.dist u.1 v.1))
    · rw [balancedBoundaryKernel_eq_of_eq T ε δ H hu, balancedBoundaryKernel_eq_of_ne T ε δ H hv,
        ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hsub_mem (G.dist u.1 v.1)]
      have h1 : balancedBoundaryProb ε δ =
          (dpUpperFn ε δ)^[1] (1 - balancedBoundaryProb ε δ) := by
        rw [Function.iterate_one, dpUpperFn_one_sub_balancedBoundaryProb hε hδ0 hδ1]
      nth_rw 1 [h1]
      exact hLU.iterate_mono_steps_right hsub_mem hpos
    · rw [balancedBoundaryKernel_eq_of_ne T ε δ H hu, balancedBoundaryKernel_eq_of_eq T ε δ H hv,
        ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hmem (G.dist u.1 v.1)]
      exact le_trans hsub_le (hLU.iterate_mono_steps_right hmem (Nat.zero_le (G.dist u.1 v.1)))
    · rw [balancedBoundaryKernel_eq_of_ne T ε δ H hu, balancedBoundaryKernel_eq_of_ne T ε δ H hv,
        ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hsub_mem (G.dist u.1 v.1)]
      exact hLU.iterate_mono_steps_right hsub_mem (Nat.zero_le (G.dist u.1 v.1))

/-- On a connected graph with nonempty coloring boundary `G.boundaryVertices T`, any globally
optimal boundary-balanced `(ε, δ)`-DP mechanism must assign probability
`balancedBoundaryProb ε δ = (e^ε + δ) / (e^ε + 1)` to `T v` at every boundary vertex
`v ∈ G.boundaryVertices T`. -/
theorem globalOptimal_balanced_boundary_eq {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {M : V → Q → ℝ} (hopt : IsGlobalOptimalMechanism G T ε δ M)
    (hBne : (G.boundaryVertices T).Nonempty)
    (hbal : ∃ α : ℝ, ∀ v ∈ G.boundaryVertices T, M v (T v) = α) :
    ∀ v ∈ G.boundaryVertices T, M v (T v) = balancedBoundaryProb ε δ := by
  classical
  obtain ⟨α, hM_eq⟩ := hbal
  obtain ⟨x, y, hadj, hTxy⟩ := hBne
  have hx_mem : x ∈ G.boundaryVertices T := ⟨y, hadj, hTxy⟩
  have hy_mem : y ∈ G.boundaryVertices T := ⟨x, hadj.symm, hTxy.symm⟩
  have hMx : M x (T x) = α := hM_eq x hx_mem
  have hMy_comp : M y (T x) = 1 - α := by
    have huniv : (Finset.univ : Finset Q) = {T y, T x} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hTxy.symm]
      exact hQ.le
    have hsum := (hopt.1 y).sum_eq_one
    rw [huniv, Finset.sum_pair hTxy.symm, hM_eq y hy_mem] at hsum
    linarith
  have hDP_yx := (isApproxDP_iff_forall_le_dpUpperBound hQ hconn M hopt.1 hε hδ0 hδ1).mp
    hopt.2.1 y x (T x)
  rw [dist_eq_one_iff_adj.mpr hadj.symm, hMx, hMy_comp] at hDP_yx
  have h1_eq : dpUpperBound ε δ 1 (1 - α) = dpUpperFn ε δ (1 - α) := by
    rw [← Function.iterate_one (f := dpUpperFn ε δ)]
    exact (dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
      ⟨sub_nonneg.mpr ((hopt.1 y).le_one (T y) |> fun h ↦ by linarith [hM_eq y hy_mem]),
       sub_le_self 1 ((hopt.1 y).nonneg (T y) |> fun h ↦ by linarith [hM_eq y hy_mem])⟩ 1).symm
  rw [h1_eq, dpUpperFn_apply] at hDP_yx
  have hle_exp : α ≤ Real.exp ε * (1 - α) + δ := le_trans hDP_yx (min_le_left _ _)
  have hα_le : α ≤ balancedBoundaryProb ε δ := by
    rw [balancedBoundaryProb]
    have hplus_pos : 0 < Real.exp ε + 1 := by positivity
    rw [le_div_iff₀ hplus_pos]
    linarith
  let H : Set V := G.boundaryVertices T
  let M'_star := balancedBoundaryKernel T ε δ H
  have hM'_star : IsDiscreteMarkovKernel M'_star :=
    isDiscreteMarkovKernel_balancedBoundaryKernel hQ T hε hδ0 hδ1 H
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
  have hcond_star := balancedBoundaryKernel_consistent hconn T hε hδ0 hδ1 H j₀
  have hopt_star := isOptimalDPExtension_optimalDPExtension hQ hconn T hε hδ0 hδ1
    (G.boundaryVertices_isBoundaryHittingSet T) ⟨x, hx_mem⟩ hM'_star j₀ hcond_star
  let M_star := optimalDPExtension G T ε δ H M'_star
  have hM_star_on_H : ∀ v ∈ H, M_star v (T v) = balancedBoundaryProb ε δ := fun v hv ↦ by
    have h1 := congr_fun (congr_fun hopt_star.2.2.1 ⟨v, hv⟩) (T v)
    simpa [restrictKernel_apply, M'_star, balancedBoundaryKernel] using h1
  have hdom : UtilityDominates T M_star M := by
    intro u
    by_cases hu : u ∈ H
    · rw [hM_eq u hu, hM_star_on_H u hu]
      exact hα_le
    · obtain ⟨w, hw, hmin⟩ := exists_closest_boundaryVertex_of_nonempty hconn T ⟨x, hx_mem⟩ u
      have hMu := boundaryHomogeneous_optimalDPExtension hQ hconn T hε hδ0 hδ1
        (fun _ ↦ α) hopt (fun v hv ↦ hM_eq v hv) hu hw hmin
      have hMsu := boundaryHomogeneous_isOptimalDPExtension hQ hconn T hε hδ0 hδ1
        (fun _ ↦ balancedBoundaryProb ε δ) hopt_star hM_star_on_H hu hw hmin
      dsimp only [M_star]
      rw [hMu, hMsu]
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hM_eq x hx_mem]
        exact ⟨(hopt.1 x).nonneg (T x), (hopt.1 x).le_one (T x)⟩
      have hαs_mem := balancedBoundaryProb_mem_Icc hε hδ0 hδ1
      rw [← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hα_mem (G.dist u w),
        ← dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hαs_mem (G.dist u w)]
      exact (isSuitablePair_dp hε hδ0 hδ1).monoOn_iterate_right (G.dist u w)
        hα_mem hαs_mem hα_le
  have hdom_rev : UtilityDominates T M M_star :=
    hopt.2.2 hopt_star.1 hopt_star.2.1 hdom
  have hα_ge : balancedBoundaryProb ε δ ≤ α := by
    have hx_rev := hdom_rev x
    rwa [hM_eq x hx_mem, hM_star_on_H x hx_mem] at hx_rev
  intro v hv
  rw [hM_eq v hv]
  exact le_antisymm hα_le hα_ge

/-- Existence and uniqueness of the globally optimal boundary-balanced `(ε, δ)`-DP mechanism on
any connected graph `G` with nonempty coloring boundary `G.boundaryVertices T`. -/
theorem existsUnique_globalOptimal_balanced {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hBne : (G.boundaryVertices T).Nonempty) :
    ∃! M : V → Q → ℝ, IsGlobalOptimalMechanism G T ε δ M ∧
      ∃ α : ℝ, ∀ v ∈ G.boundaryVertices T, M v (T v) = α := by
  classical
  let H : Set V := G.boundaryVertices T
  let M'_star := balancedBoundaryKernel T ε δ H
  have hM'_star : IsDiscreteMarkovKernel M'_star :=
    isDiscreteMarkovKernel_balancedBoundaryKernel hQ T hε hδ0 hδ1 H
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
  have hcond_star := balancedBoundaryKernel_consistent hconn T hε hδ0 hδ1 H j₀
  have hopt_star := isOptimalDPExtension_optimalDPExtension hQ hconn T hε hδ0 hδ1
    (G.boundaryVertices_isBoundaryHittingSet T) hBne hM'_star j₀ hcond_star
  let M_star := optimalDPExtension G T ε δ H M'_star
  have hM_star_on_H : ∀ v ∈ H, M_star v (T v) = balancedBoundaryProb ε δ := fun v hv ↦ by
    have h1 := congr_fun (congr_fun hopt_star.2.2.1 ⟨v, hv⟩) (T v)
    simpa [restrictKernel_apply, M'_star, balancedBoundaryKernel] using h1
  have hglobal : IsGlobalOptimalMechanism G T ε δ M_star := by
    refine ⟨hopt_star.1, hopt_star.2.1, fun M₂ hM₂ hDP₂ hdom₂ ↦ ?_⟩
    have hM₂_on_H : ∀ v ∈ H, M₂ v (T v) = balancedBoundaryProb ε δ := by
      intro v hv
      obtain ⟨v', hadj, hTvv'⟩ := (mem_boundaryVertices_iff T v).mp hv
      have hv' : v' ∈ H := (mem_boundaryVertices_iff T v').mpr ⟨v, hadj.symm, hTvv'.symm⟩
      have hge_v : balancedBoundaryProb ε δ ≤ M₂ v (T v) := by
        have h1 := hdom₂ v
        rwa [hM_star_on_H v hv] at h1
      have hge_v' : balancedBoundaryProb ε δ ≤ M₂ v' (T v') := by
        have h1 := hdom₂ v'
        rwa [hM_star_on_H v' hv'] at h1
      have hcomp_v' : M₂ v' (T v) = 1 - M₂ v' (T v') := by
        have huniv : (Finset.univ : Finset Q) = {T v', T v} := by
          refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
          rw [Finset.card_pair hTvv'.symm]
          exact hQ.le
        have hsum := (hM₂ v').sum_eq_one
        rw [huniv, Finset.sum_pair hTvv'.symm] at hsum
        linarith
      have hDP_step := (isApproxDP_iff_forall_le_dpUpperBound hQ hconn M₂ hM₂ hε hδ0 hδ1).mp
        hDP₂ v' v (T v)
      rw [dist_eq_one_iff_adj.mpr hadj.symm, hcomp_v'] at hDP_step
      have hmem_v' : 1 - M₂ v' (T v') ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr ((hM₂ v').le_one (T v')), sub_le_self 1 ((hM₂ v').nonneg (T v'))⟩
      have hsub_mem : 1 - balancedBoundaryProb ε δ ∈ Set.Icc (0 : ℝ) 1 := by
        have hm := balancedBoundaryProb_mem_Icc hε hδ0 hδ1
        exact ⟨sub_nonneg.mpr hm.2, sub_le_self 1 hm.1⟩
      have hmono := (isSuitablePair_dp hε hδ0 hδ1).mono_right hmem_v' hsub_mem
        (sub_le_sub_left hge_v' 1)
      have h1_eq : dpUpperBound ε δ 1 (1 - M₂ v' (T v')) = dpUpperFn ε δ (1 - M₂ v' (T v')) := by
        rw [← Function.iterate_one (f := dpUpperFn ε δ)]
        exact (dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1 hmem_v' 1).symm
      rw [h1_eq] at hDP_step
      have hle_v : M₂ v (T v) ≤ balancedBoundaryProb ε δ := by
        calc
          M₂ v (T v) ≤ dpUpperFn ε δ (1 - M₂ v' (T v')) := hDP_step
          _ ≤ dpUpperFn ε δ (1 - balancedBoundaryProb ε δ) := hmono
          _ = balancedBoundaryProb ε δ := dpUpperFn_one_sub_balancedBoundaryProb hε hδ0 hδ1
      exact le_antisymm hle_v hge_v
    have hres₂ : restrictKernel M₂ H = M'_star := by
      ext v j
      refine congr_fun
        (eq_of_isProbDist_eq_at_two hQ (hM₂ v.1) (hM'_star v) (j₀ := T v.1) ?_) j
      rw [hM₂_on_H _ v.2]
      exact (balancedBoundaryKernel_eq_of_eq T ε δ H rfl).symm
    exact hopt_star.2.2.2 hM₂ hDP₂ hres₂
  refine ⟨M_star, ⟨hglobal, ⟨balancedBoundaryProb ε δ, hM_star_on_H⟩⟩, fun M₁ ⟨hopt₁, hbal₁⟩ ↦ ?_⟩
  have hM₁_on_H := globalOptimal_balanced_boundary_eq hQ hconn T hε hδ0 hδ1 hopt₁ hBne hbal₁
  have hres₁ : restrictKernel M₁ H = M'_star := by
    ext v j
    refine congr_fun
      (eq_of_isProbDist_eq_at_two hQ (hopt₁.1 v.1) (hM'_star v) (j₀ := T v.1) ?_) j
    rw [hM₁_on_H _ v.2]
    exact (balancedBoundaryKernel_eq_of_eq T ε δ H rfl).symm
  have hext₁ := hopt₁.isOptimalDPExtension hQ hε hδ0 hδ1
    (G.boundaryVertices_isBoundaryHittingSet T)
  rw [hres₁] at hext₁
  obtain ⟨M₀, _, huniq₀⟩ :=
    (existsUnique_isOptimalDPExtension_iff hQ hconn T hε hδ0 hδ1
      (G.boundaryVertices_isBoundaryHittingSet T) hBne hM'_star j₀).mpr hcond_star
  exact (huniq₀ M₁ hext₁).trans (huniq₀ M_star hopt_star).symm

/-- Closed-form distance formula for a globally optimal balanced `(ε, δ)`-DP mechanism at any
non-boundary vertex `u ∉ G.boundaryVertices T`: `M u (T u) = balancedOptimalProb ε δ d`, where
`d = G.setDist {u} (G.boundaryVertices T)` is the shortest-path distance from `u` to the
coloring boundary. -/
theorem balanced_optimalDPExtension {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {M : V → Q → ℝ} (hopt : IsGlobalOptimalMechanism G T ε δ M)
    (hBne : (G.boundaryVertices T).Nonempty)
    (hbal : ∃ α : ℝ, ∀ v ∈ G.boundaryVertices T, M v (T v) = α)
    {u : V} (hu : u ∉ G.boundaryVertices T) :
    M u (T u) = balancedOptimalProb ε δ (G.setDist {u} (G.boundaryVertices T)) := by
  have hM_on_H := globalOptimal_balanced_boundary_eq hQ hconn T hε hδ0 hδ1 hopt hBne hbal
  obtain ⟨w, hw, hmin⟩ := exists_closest_boundaryVertex_of_nonempty hconn T hBne u
  have hdist := hconn.setDist_boundaryVertices_eq_of_mem_boundaryVerticesOf T hw hmin
  have hMu := boundaryHomogeneous_optimalDPExtension hQ hconn T hε hδ0 hδ1
    (fun _ ↦ balancedBoundaryProb ε δ) hopt hM_on_H hu hw hmin
  rw [hdist, hMu, dpUpperBound_balancedBoundaryProb hε hδ0 hδ1 (G.dist u w)]

/-! ### Suitable Pair Extensibility and Extension Algorithms -/

/-- Necessary and sufficient pairwise consistency condition on a nonempty boundary-hitting set
`H` for a partial binary mechanism `M' : H → Q → ℝ` to admit an `(L, U)`-private extension
to the entire graph `G`. -/
theorem exists_isLUPrivate_extension_iff {V Q : Type*} [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) :
    (∃ M : V → Q → ℝ, IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧
        restrictKernel M H = M') ↔
      ∀ u v : H, M' u j₀ ≤ U^[G.dist u.1 v.1] (M' v j₀) ∧
        M' v j₀ ≤ U^[G.dist u.1 v.1] (M' u j₀) := by
  constructor
  · rintro ⟨M, hM, hpriv, rfl⟩ u v
    exact ⟨by simpa [restrictKernel_apply, G.dist_comm] using
        (isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM j₀).mp hpriv v.1 u.1,
      by simpa [restrictKernel_apply] using
        (isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM j₀).mp hpriv u.1 v.1⟩
  · intro hcond
    have hopt := isOptimalLUExtension_optimalLUExtension hQ hconn T hLU hH hHne hM' j₀
      (fun u v ↦ (hcond u v).1)
    exact ⟨optimalLUExtension G T U H M', hopt.1, hopt.2.1, hopt.2.2.1⟩

/-- Finite minimum representation of `optimalLUExtension` outside a nonempty finite
boundary-hitting set `H`. -/
theorem optimalLUExtension_notMem_eq_inf' {V Q : Type*} [Fintype Q]
    (G : SimpleGraph V) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} [Fintype H] [Nonempty H]
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') {w : V} (hw : w ∉ H) :
    optimalLUExtension G T U H M' w (T w) =
      Finset.univ.inf' Finset.univ_nonempty (fun u : H ↦ U^[G.dist w u.1] (M' u (T w))) := by
  rw [optimalLUExtension_self_of_notMem G T U M' hw]
  set f : H → ℝ := fun u ↦ U^[G.dist w u.1] (M' u (T w))
  apply le_antisymm
  · obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hu₀]
    refine csInf_le ⟨0, ?_⟩ ⟨u₀, rfl⟩
    rintro y ⟨u, rfl⟩
    exact (hLU.iterate_mem_Icc_right (G.dist w u.1)
      ⟨(hM' u).nonneg (T w), (hM' u).le_one (T w)⟩).1
  · obtain ⟨u₀⟩ := ‹Nonempty H›
    refine le_csInf ⟨f u₀, ⟨u₀, rfl⟩⟩ ?_
    rintro y ⟨u, rfl⟩
    exact Finset.inf'_le f (Finset.mem_univ u)

/-- Full-graph `(L, U)`-private extension algorithm: checks pairwise `(L, U)`-consistency of `M'`
on `H` at reference color `j₀` and returns `some (optimalLUExtension G T U H M')` if consistent,
or `none` if no `(L, U)`-private extension exists. -/
noncomputable def optimalExtensionAlg {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) : Option (V → Q → ℝ) := by
  classical
  exact if ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
      M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀)
  then some (optimalLUExtension G T U H M')
  else none

/-- Definitional expansion of `optimalExtensionAlg`. -/
lemma optimalExtensionAlg_def {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) :
    optimalExtensionAlg G T U H M' j₀ = by
      classical
      exact if ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
          M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀)
      then some (optimalLUExtension G T U H M')
      else none := rfl

/-- Characterization of `optimalExtensionAlg` returning `some (optimalLUExtension G T U H M')`. -/
lemma optimalExtensionAlg_eq_some_iff {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) :
    optimalExtensionAlg G T U H M' j₀ = some (optimalLUExtension G T U H M') ↔
      ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
        M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀) := by
  classical
  dsimp [optimalExtensionAlg]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hsome ↦ False.elim hsome, fun hc ↦ absurd hc h⟩

/-- Correctness and optimality specification for `optimalExtensionAlg`: if `optimalExtensionAlg`
returns `some M`, then `M` is the unique optimal `(L, U)`-private extension of `M'`; if it returns
`none`, then no `(L, U)`-private extension of `M'` exists. -/
theorem optimalExtensionAlg_spec {V Q : Type*} [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) :
    (∀ M : V → Q → ℝ, optimalExtensionAlg G T U H M' j₀ = some M →
        IsOptimalLUExtension G T L U H M' M ∧
          ∀ M₂ : V → Q → ℝ, IsOptimalLUExtension G T L U H M' M₂ → M₂ = M) ∧
      (optimalExtensionAlg G T U H M' j₀ = none →
        ¬ ∃ M : V → Q → ℝ, IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧
          restrictKernel M H = M') := by
  classical
  refine ⟨fun M hsome ↦ ?_, fun hnone ↦ ?_⟩
  · dsimp [optimalExtensionAlg] at hsome
    split_ifs at hsome with hcond
    injection hsome with hM_eq
    subst hM_eq
    obtain ⟨M₀, _, huniq⟩ :=
      (existsUnique_isOptimalLUExtension_iff hQ hconn T hLU hH hHne hM' j₀).mpr
        (fun u v ↦ (hcond u v).1)
    have hopt := isOptimalLUExtension_optimalLUExtension hQ hconn T hLU hH hHne hM' j₀
      (fun u v ↦ (hcond u v).1)
    exact ⟨hopt, fun M₂ hopt₂ ↦ (huniq M₂ hopt₂).trans (huniq _ hopt).symm⟩
  · dsimp [optimalExtensionAlg] at hnone
    split_ifs at hnone with hcond
    rw [exists_isLUPrivate_extension_iff hQ hconn T hLU hH hHne hM' j₀]
    exact hcond

/-- Single-vertex `(L, U)`-private extension algorithm: checks pairwise `(L, U)`-consistency of
`M'` on `H` at reference color `j₀` and returns the optimal distribution `M(u)` at a single target
vertex `u`, or `none` if no `(L, U)`-private extension exists. -/
noncomputable def singleVertexExtensionAlg {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) (u : V) : Option (Q → ℝ) := by
  classical
  exact if ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
      M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀)
  then some (optimalLUExtension G T U H M' u)
  else none

/-- Definitional expansion of `singleVertexExtensionAlg`. -/
lemma singleVertexExtensionAlg_def {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) (u : V) :
    singleVertexExtensionAlg G T U H M' j₀ u = by
      classical
      exact if ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
          M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀)
      then some (optimalLUExtension G T U H M' u)
      else none := rfl

/-- Characterization of `singleVertexExtensionAlg` returning
`some (optimalLUExtension G T U H M' u)`. -/
lemma singleVertexExtensionAlg_eq_some_iff {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) (u : V) :
    singleVertexExtensionAlg G T U H M' j₀ u = some (optimalLUExtension G T U H M' u) ↔
      ∀ w v : H, M' w j₀ ≤ U^[G.dist w.1 v.1] (M' v j₀) ∧
        M' v j₀ ≤ U^[G.dist w.1 v.1] (M' w j₀) := by
  classical
  dsimp [singleVertexExtensionAlg]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hsome ↦ False.elim hsome, fun hc ↦ absurd hc h⟩

/-- Evaluation formula for `singleVertexExtensionAlg` at `u ∉ H`: when `some P` is returned,
`P (T u) = sInf {y : ℝ | ∃ w : H, U^[G.dist w.1 u] (M' w (T u)) = y}`. -/
theorem singleVertexExtensionAlg_notMem_apply {V Q : Type*} (G : SimpleGraph V) (T : V → Q)
    (U : ℝ → ℝ) (H : Set V) (M' : H → Q → ℝ) (j₀ : Q) {u : V} (hu : u ∉ H) {P : Q → ℝ}
    (hsome : singleVertexExtensionAlg G T U H M' j₀ u = some P) :
    P (T u) = sInf {y : ℝ | ∃ w : H, U^[G.dist w.1 u] (M' w (T u)) = y} := by
  classical
  dsimp [singleVertexExtensionAlg] at hsome
  split_ifs at hsome with hcond
  injection hsome with hP
  rw [← hP, optimalLUExtension_self_of_notMem G T U M' hu]
  congr 1
  ext y
  exact exists_congr fun w ↦ by rw [G.dist_comm]

/-- Finite minimum evaluation formula for `singleVertexExtensionAlg` at `u ∉ H` when `H` is
finite and nonempty. -/
theorem singleVertexExtensionAlg_notMem_eq_inf' {V Q : Type*} [Fintype Q]
    (G : SimpleGraph V) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} [Fintype H] [Nonempty H]
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) {u : V} (hu : u ∉ H)
    {P : Q → ℝ} (hsome : singleVertexExtensionAlg G T U H M' j₀ u = some P) :
    P (T u) =
      Finset.univ.inf' Finset.univ_nonempty (fun w : H ↦ U^[G.dist w.1 u] (M' w (T u))) := by
  classical
  dsimp [singleVertexExtensionAlg] at hsome
  split_ifs at hsome with hcond
  injection hsome with hP
  rw [← hP, optimalLUExtension_notMem_eq_inf' G T hLU hM' hu]
  congr 1
  ext w
  rw [G.dist_comm]

/-- Correctness specification for `singleVertexExtensionAlg`: if `singleVertexExtensionAlg` returns
`some P` at `u`, then `P` equals the distribution at `u` of the unique optimal `(L, U)`-private
extension of `M'`; if it returns `none`, then no `(L, U)`-private extension of `M'` exists. -/
theorem singleVertexExtensionAlg_spec {V Q : Type*} [Fintype Q] (hQ : Fintype.card Q = 2)
    {G : SimpleGraph V} (hconn : G.Connected) (T : V → Q) {L U : ℝ → ℝ} (hLU : IsSuitablePair L U)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H) (hHne : H.Nonempty)
    {M' : H → Q → ℝ} (hM' : IsDiscreteMarkovKernel M') (j₀ : Q) (u : V) :
    (∀ P : Q → ℝ, singleVertexExtensionAlg G T U H M' j₀ u = some P →
        ∃! M : V → Q → ℝ, IsOptimalLUExtension G T L U H M' M ∧ M u = P) ∧
      (singleVertexExtensionAlg G T U H M' j₀ u = none →
        ¬ ∃ M : V → Q → ℝ, IsDiscreteMarkovKernel M ∧ IsLUPrivate G L U M ∧
          restrictKernel M H = M') := by
  classical
  refine ⟨fun P hsome ↦ ?_, fun hnone ↦ ?_⟩
  · dsimp [singleVertexExtensionAlg] at hsome
    split_ifs at hsome with hcond
    injection hsome with hP
    subst hP
    obtain ⟨M₀, _, huniq⟩ :=
      (existsUnique_isOptimalLUExtension_iff hQ hconn T hLU hH hHne hM' j₀).mpr
        (fun a b ↦ (hcond a b).1)
    have hopt := isOptimalLUExtension_optimalLUExtension hQ hconn T hLU hH hHne hM' j₀
      (fun a b ↦ (hcond a b).1)
    exact ⟨optimalLUExtension G T U H M', ⟨hopt, rfl⟩,
      fun M₂ ⟨hopt₂, _⟩ ↦ (huniq M₂ hopt₂).trans (huniq _ hopt).symm⟩
  · dsimp [singleVertexExtensionAlg] at hnone
    split_ifs at hnone with hcond
    rw [exists_isLUPrivate_extension_iff hQ hconn T hLU hH hHne hM' j₀]
    exact hcond

end Papers.arxiv_2310_20486
