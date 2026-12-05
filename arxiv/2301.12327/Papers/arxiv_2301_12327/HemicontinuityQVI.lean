/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Generalized Ordinal Nash Games: Variational Approach", arXiv:2301.12327,
   https://arxiv.org/abs/2301.12327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12327/README.md.
-/
module

public import Papers.arxiv_2301_12327.Defs

import PaperLib.Optimization.GameTheory.Kakutani
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Hemicontinuity, Normal Cone Closedness, and Finite-Dimensional Quasivariational Inequalities

This module establishes the topological and quasivariational inequality results cited in
Subsection 3.2 of Bueno, Cotrina, and García, *Generalized Ordinal Nash Games: Variational
Approach* (`arXiv:2301.12327`), proved unconditionally from `Mathlib`, `TauCeti`, and
`PaperLib`:

1. **Closedness of the normal cone map (Donato & Villanacci 2023, Proposition 25)**: If player
   $\nu$'s strict upper contour correspondence $U_\nu^s$ is lower hemicontinuous, then the graph of
   $N_\nu(x) = \mathscr{N}_{U_\nu^s(x)}(x^\nu)$ is closed in
   $\mathrm{PiLp}\ 2\ E \times E_\nu$ (`isClosed_graph_normalConeMap_of_lowerHemicontinuous`).
2. **Closed Graph Theorem for compactly bounded correspondences**: A correspondence
   $D : \alpha \rightrightarrows \beta$ with closed graph whose values lie in a fixed compact set
   $K \subseteq \beta$ is upper hemicontinuous with compact values
   (`upperHemicontinuous_of_isClosed_graph_subset_isCompact`).
3. **Upper hemicontinuity of convex hulls (Aliprantis & Border 2006, Theorem 17.35)**: In a
   finite-dimensional real normed space, the pointwise convex hull $x \mapsto \mathrm{conv}(F(x))$
   of a compact-valued upper hemicontinuous correspondence is upper hemicontinuous with compact
   convex values (`upperHemicontinuous_convexHull`).
4. **Upper hemicontinuity of finite Cartesian products (Aliprantis & Border 2006, Theorem 17.28)**:
   A finite product correspondence $x \mapsto \prod_{\nu \in \iota} C_\nu(x)$ of compact-valued
   upper hemicontinuous correspondences is upper hemicontinuous with compact values
   (`upperHemicontinuous_piLpStrategySet`).
5. **Finite-dimensional Stampacchia quasivariational inequality existence (Shih & Tan 1985,
   Theorem 4)**: On a nonempty compact convex subset $X$ of a finite-dimensional real inner
   product space $E$, if $T : E \rightrightarrows E$ is upper hemicontinuous with nonempty compact
   convex values contained in a compact convex set $M$ and $K : E \rightrightarrows E$ is
   continuous (both upper and lower hemicontinuous) on $X$ with nonempty closed convex values in
   $X$, then $\mathrm{SVIP}(T, K) \neq \emptyset$
   (`exists_mem_svip_of_upperHemicontinuous_continuous`), proved via Kakutani's fixed-point
   theorem (`GameTheory.kakutani_fixed_point`).

## Main declarations

- `Papers.arxiv_2301_12327.isClosed_graph_normalConeMap_of_lowerHemicontinuous`: closed graph of
  $N_\nu$ under lower hemicontinuity of $U_\nu^s$ (Donato & Villanacci 2023, Prop. 25).
- `Papers.arxiv_2301_12327.upperHemicontinuous_of_isClosed_graph_subset_isCompact`: Closed Graph
  Theorem for correspondences bounded in a compact set.
- `Papers.arxiv_2301_12327.upperHemicontinuous_convexHull`: upper hemicontinuity of
  $x \mapsto \mathrm{conv}(F(x))$ (Aliprantis & Border 2006, Thm. 17.35).
- `Papers.arxiv_2301_12327.upperHemicontinuous_piLpStrategySet`: upper hemicontinuity of finite
  products $x \mapsto \prod_{\nu \in \iota} C_\nu(x)$ (Aliprantis & Border 2006, Thm. 17.28).
- `Papers.arxiv_2301_12327.exists_mem_svip_of_upperHemicontinuous_continuous`: existence of
  solutions to $\mathrm{SVIP}(T, K)$ in finite dimensions (Shih & Tan 1985, Thm. 4).

## Source correspondence

- `main.tex`, Subsection 3.2 (lines 252–256, 300):
  `isClosed_graph_normalConeMap_of_lowerHemicontinuous`,
  `upperHemicontinuous_of_isClosed_graph_subset_isCompact`,
  `upperHemicontinuous_convexHull`, `upperHemicontinuous_piLpStrategySet`, and
  `exists_mem_svip_of_upperHemicontinuous_continuous`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_12327

section NormalConeClosedness

/-- **Donato & Villanacci (2023), Proposition 25**: If player $\nu$'s strict upper contour
correspondence $U_\nu^s$ is lower hemicontinuous, then the normal cone map
$N_\nu(x) = \mathscr{N}_{U_\nu^s(x)}(x^\nu)$ has a closed graph in
$\mathrm{PiLp}\ 2\ E \times E_\nu$. -/
theorem isClosed_graph_normalConeMap_of_lowerHemicontinuous
    {ι : Type*} [Finite ι] [DecidableEq ι] {E : ι → Type*}
    [∀ ν, NormedAddCommGroup (E ν)] [∀ ν, InnerProductSpace ℝ (E ν)]
    {pref : ι → PiLp 2 E → PiLp 2 E → Prop} {ν : ι}
    (h_lhc : LowerHemicontinuous (strictUpperContour pref ν)) :
    IsClosed {p : PiLp 2 E × E ν | p.2 ∈ normalConeMap pref ν p.1} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine isSeqClosed_iff_isClosed.mp fun u p hu hlim ↦ ?_
  intro y hy
  have hx_lim : Tendsto (fun k ↦ (u k).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  have hxStar_lim : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hlim
  obtain ⟨yk, hyk_mem, hyk_lim⟩ :=
    LowerHemicontinuousAt.exists_seq_tendsto (h_lhc p.1) hx_lim hy
  have hev_le : ∀ᶠ k in atTop, inner ℝ (u k).2 (yk k - (u k).1 ν) ≤ 0 := by
    filter_upwards [hyk_mem] with k hmem
    exact hu k (yk k) hmem
  have hinner_lim : Tendsto (fun k ↦ inner ℝ (u k).2 (yk k - (u k).1 ν)) atTop
      (𝓝 (inner ℝ p.2 (y - p.1 ν))) :=
    hxStar_lim.inner (hyk_lim.sub (((PiLp.continuous_apply 2 E ν).tendsto p.1).comp hx_lim))
  exact le_of_tendsto hinner_lim hev_le

end NormalConeClosedness

section ClosedGraphAndConvexHull

/-- **Closed Graph Theorem for compactly bounded correspondences**: If $D : \alpha \rightrightarrows
\beta$ has closed graph in $\alpha \times \beta$ and $D(x) \subseteq K$ for all $x \in \alpha$
where $K \subseteq \beta$ is compact, then $D$ is upper hemicontinuous with compact values. -/
theorem upperHemicontinuous_of_isClosed_graph_subset_isCompact
    {α β : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [TopologicalSpace β] [FirstCountableTopology β]
    {D : α → Set β} {K : Set β} (hK : IsCompact K) (hsub : ∀ x, D x ⊆ K)
    (hclosed : IsClosed {p : α × β | p.2 ∈ D p.1}) :
    UpperHemicontinuous D ∧ ∀ x, IsCompact (D x) := by
  refine ⟨fun x₀ ↦ ?_, fun x ↦ ?_⟩
  · refine UpperHemicontinuousAt.of_sequences hK.isSeqCompact (Eventually.of_forall hsub)
      fun x hx y hy y₀ hy₀ ↦ ?_
    exact hclosed.mem_of_tendsto (hx.prodMk_nhds hy₀) (Eventually.of_forall fun k ↦ hy k)
  · have hDx_closed : IsClosed (D x) :=
      hclosed.preimage (Continuous.prodMk_right x)
    exact hK.of_isClosed_subset hDx_closed (hsub x)

/-- **Aliprantis & Border (2006), Theorem 17.35**: In a finite-dimensional real normed space $V$,
the pointwise convex hull $x \mapsto \mathrm{conv}(F(x))$ of a compact-valued upper
hemicontinuous correspondence $F : \alpha \rightrightarrows V$ is upper hemicontinuous with
compact convex values. -/
theorem upperHemicontinuous_convexHull
    {α V : Type*} [TopologicalSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : α → Set V}
    (hF_uhc : UpperHemicontinuous F) (hF_comp : ∀ x, IsCompact (F x)) :
    UpperHemicontinuous (fun x ↦ convexHull ℝ (F x)) ∧
      ∀ x, IsCompact (convexHull ℝ (F x)) := by
  refine ⟨UpperHemicontinuous.of_forall_isOpen fun x₀ U hU hsub ↦ ?_,
    fun x ↦ (hF_comp x).convexHull⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := convexHull ℝ (F x₀))
    (c := fun _ : Unit ↦ U) (hF_comp x₀).convexHull (fun _ ↦ hU)
    (by simpa [Set.iUnion_const] using hsub)
  let W : Set V := ⋃ y ∈ F x₀, Metric.ball y δ
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hFx₀_W : F x₀ ⊆ W := fun y hy ↦ Set.mem_biUnion hy (Metric.mem_ball_self hδ)
  filter_upwards [hF_uhc.forall_isOpen x₀ W hW_open hFx₀_W] with x hx z hz
  rw [mem_convexHull_iff_exists_fintype] at hz
  rcases hz with ⟨κ, _, w, v, hw_nonneg, hw_sum, hv_mem, rfl⟩
  have hv_W : ∀ i : κ, ∃ y ∈ F x₀, v i ∈ Metric.ball y δ := by
    intro i
    simpa [W] using hx (hv_mem i)
  choose y hy_mem hy_ball using hv_W
  let c : V := ∑ i : κ, w i • y i
  have hc_mem : c ∈ convexHull ℝ (F x₀) :=
    (convex_convexHull ℝ (F x₀)).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum fun i _ ↦
      subset_convexHull ℝ (F x₀) (hy_mem i)
  have hex_pos : ∃ i₀ : κ, 0 < w i₀ := by
    by_contra hall
    push Not at hall
    have hw_zero : ∀ i : κ, w i = 0 := fun i ↦ le_antisymm (hall i) (hw_nonneg i)
    simp [hw_zero] at hw_sum
  obtain ⟨i₀, hi₀_pos⟩ := hex_pos
  have hdist_lt : dist (∑ i : κ, w i • v i) c < δ := by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    have hsum_sub : (∑ i : κ, (w i • v i - w i • y i)) = ∑ i : κ, w i • (v i - y i) :=
      Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hsum_sub]
    calc ‖∑ i : κ, w i • (v i - y i)‖
        ≤ ∑ i : κ, ‖w i • (v i - y i)‖ := norm_sum_le _ _
      _ = ∑ i : κ, w i * dist (v i) (y i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hw_nonneg i), dist_eq_norm]
      _ < ∑ i : κ, w i * δ := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (hy_ball i)).le (hw_nonneg i)
          · exact mul_lt_mul_of_pos_left (Metric.mem_ball.mp (hy_ball i₀)) hi₀_pos
      _ = (∑ i : κ, w i) * δ := (Finset.sum_mul _ _ _).symm
      _ = δ := by rw [hw_sum, one_mul]
  obtain ⟨⟨⟩, hball_sub⟩ := hleb c hc_mem
  exact hball_sub hdist_lt

end ClosedGraphAndConvexHull

section FiniteProductUHC

/-- Tube-lemma neighborhood box around a finite product of compact sets inside an open set of a
dependent product space $\prod_{\nu \in \iota} E_\nu$. -/
private lemma exists_open_pi_box_of_isCompact_subset_isOpen
    {ι : Type*} [Finite ι] {E : ι → Type*} [∀ ν, TopologicalSpace (E ν)]
    {C : ∀ ν, Set (E ν)} (hC : ∀ ν, IsCompact (C ν))
    {U : Set (∀ ν, E ν)} (hU : IsOpen U) (hsub : Set.pi Set.univ C ⊆ U) :
    ∃ V : ∀ ν, Set (E ν), (∀ ν, IsOpen (V ν)) ∧ (∀ ν, C ν ⊆ V ν) ∧ Set.pi Set.univ V ⊆ U := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hne_all : ∀ ν, (C ν).Nonempty
  · choose x₀ hx₀ using hne_all
    let box (s : Finset ι) : Set (∀ ν, E ν) :=
      Set.pi Set.univ fun ν ↦ if ν ∈ s then C ν else {x₀ ν}
    have hbox_comp : ∀ s : Finset ι, IsCompact (box s) := fun s ↦
      isCompact_univ_pi fun ν ↦ by
        split_ifs
        · exact hC ν
        · exact isCompact_singleton
    suffices h : ∀ s : Finset ι, ∀ W : Set (∀ ν, E ν), IsOpen W → box s ⊆ W →
        ∃ V : ∀ ν, Set (E ν),
          (∀ ν, IsOpen (V ν)) ∧ (∀ ν ∈ s, C ν ⊆ V ν) ∧
            Set.pi Set.univ (fun ν ↦ if ν ∈ s then V ν else {x₀ ν}) ⊆ W by
      obtain ⟨V, hV_open, hCV, hVU⟩ := h Finset.univ U hU (by
        have hbox_univ : box Finset.univ = Set.pi Set.univ C := by
          ext x
          simp [box]
        rwa [hbox_univ])
      have hV_univ :
          Set.pi Set.univ (fun ν ↦ if ν ∈ (Finset.univ : Finset ι) then V ν else {x₀ ν}) =
            Set.pi Set.univ V := by
        ext x
        simp
      rw [hV_univ] at hVU
      exact ⟨V, hV_open, fun ν ↦ hCV ν (Finset.mem_univ ν), hVU⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hW hsubW
      refine ⟨fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, fun _ hmem ↦ by simp at hmem, ?_⟩
      intro x hx
      apply hsubW
      intro ν hν
      have hxν := hx ν hν
      simpa [box] using hxν
    | @insert a s ha ih =>
      intro W hW hsubW
      let f : E a × (∀ ν, E ν) → (∀ ν, E ν) := fun p ↦ Function.update p.2 a p.1
      have hf_cont : Continuous f := by
        refine continuous_pi fun ν ↦ ?_
        by_cases hν : ν = a
        · subst hν; simp [f, continuous_fst]
        · simp only [f, Function.update_of_ne hν]
          exact (continuous_apply ν).comp continuous_snd
      have hprod_sub : C a ×ˢ box s ⊆ f ⁻¹' W := by
        rintro ⟨y, x⟩ ⟨hy, hx⟩
        apply hsubW
        intro ν _
        by_cases hν : ν = a
        · subst hν; simp [f, hy]
        · have hxν := hx ν (Set.mem_univ ν)
          simp only [Finset.mem_insert, hν, false_or]
          simpa [f, hν] using hxν
      obtain ⟨Ua, Ws, hUa_open, hWs_open, hCa_Ua, hs_Ws, htube⟩ :=
        generalized_tube_lemma (hC a) (hbox_comp s) (hW.preimage hf_cont) hprod_sub
      obtain ⟨V', hV'_open, hCV', hV'Ws⟩ := ih Ws hWs_open hs_Ws
      let V : ∀ ν, Set (E ν) := Function.update V' a Ua
      refine ⟨V, fun ν ↦ ?_, fun ν hν ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hν : ν = a
        · subst hν; simpa [V] using hUa_open
        · simpa [V, hν] using hV'_open ν
      · rcases Finset.mem_insert.mp hν with rfl | hνs
        · simpa [V] using hCa_Ua
        · have hne : ν ≠ a := fun h ↦ ha (h ▸ hνs)
          simpa [V, hne] using hCV' ν hνs
      · have hxa : x a ∈ Ua := by
          have hxa' := hx a (Set.mem_univ a)
          simpa [V] using hxa'
        let x' : ∀ ν, E ν := Function.update x a (x₀ a)
        have hxs : x' ∈ Set.pi Set.univ (fun ν ↦ if ν ∈ s then V' ν else {x₀ ν}) := by
          intro ν _
          by_cases hνa : ν = a
          · subst hνa; simp [x', ha]
          · have hxν := hx ν (Set.mem_univ ν)
            by_cases hνs : ν ∈ s
            · simpa [x', V, hνs, hνa] using hxν
            · have hjs : ν ∉ insert a s := by simp [hνa, hνs]
              simpa [x', hνs, hjs, hνa] using hxν
        have hupd : f (x a, x') = x := by
          ext ν
          by_cases hν : ν = a
          · subst hν; simp [f]
          · simp [f, x', hν]
        rw [← hupd]
        exact htube ⟨hxa, hV'Ws hxs⟩
  · push Not at hne_all
    obtain ⟨ν₀, hempty⟩ := hne_all
    refine ⟨fun ν ↦ if ν = ν₀ then ∅ else Set.univ, fun ν ↦ ?_, fun ν ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact isOpen_empty
      · exact isOpen_univ
    · dsimp only
      split_ifs with hν
      · subst hν; simp [hempty]
      · exact Set.subset_univ _
    · have h0 := hx ν₀ (Set.mem_univ ν₀)
      simp at h0

/-- **Aliprantis & Border (2006), Theorem 17.28**: A finite product correspondence
$x \mapsto \prod_{\nu \in \iota} C_\nu(x)$ in $\mathrm{PiLp}\ 2\ E$ of compact-valued upper
hemicontinuous correspondences is upper hemicontinuous with compact values. -/
theorem upperHemicontinuous_piLpStrategySet
    {α : Type*} [TopologicalSpace α] {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ ν, NormedAddCommGroup (E ν)]
    {C : ∀ ν, α → Set (E ν)}
    (hC_uhc : ∀ ν, UpperHemicontinuous (C ν))
    (hC_comp : ∀ ν x, IsCompact (C ν x)) :
    UpperHemicontinuous (fun x ↦ GameTheory.piLpStrategySet (fun ν ↦ C ν x)) ∧
      ∀ x, IsCompact (GameTheory.piLpStrategySet (fun ν ↦ C ν x)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_, fun x ↦ GameTheory.isCompact_piLpStrategySet (fun ν ↦ hC_comp ν x)⟩
  let e : PiLp 2 E ≃ₜ (∀ ν, E ν) := PiLp.homeomorph 2 E
  have heq : (fun x ↦ GameTheory.piLpStrategySet (fun ν ↦ C ν x)) =
      fun x ↦ e ⁻¹' Set.pi Set.univ (fun ν ↦ C ν x) := by
    ext x y
    simp [e, PiLp.homeomorph]
  rw [heq]
  refine UpperHemicontinuous.isInducing_comp ?_ e.isInducing (by simp [e.surjective.range_eq])
  refine UpperHemicontinuous.of_forall_isOpen fun x₀ U hU hsub ↦ ?_
  obtain ⟨V, hV_open, hCV, hVU⟩ :=
    exists_open_pi_box_of_isCompact_subset_isOpen (fun ν ↦ hC_comp ν x₀) hU hsub
  have hev_all : ∀ ν : ι, ∀ᶠ x in 𝓝 x₀, C ν x ⊆ V ν :=
    fun ν ↦ (hC_uhc ν).forall_isOpen x₀ (V ν) (hV_open ν) (hCV ν)
  rw [← eventually_all] at hev_all
  filter_upwards [hev_all] with x hx y hy
  exact hVU fun ν _ ↦ hx ν (hy ν (Set.mem_univ ν))

end FiniteProductUHC

section FiniteDimensionalShihTanQVI

/-- **Shih & Tan (1985), Theorem 4 (finite-dimensional case)**: Let $X \subseteq E$ be a nonempty
compact convex subset of a finite-dimensional real inner product space $E$. If
$T : E \rightrightarrows E$ is upper hemicontinuous with nonempty compact convex values contained
in a compact convex set $M \subseteq E$, and $K : E \rightrightarrows E$ is upper and lower
hemicontinuous on $X$ with nonempty closed convex values contained in $X$, then
$\mathrm{SVIP}(T, K)$ is nonempty. -/
theorem exists_mem_svip_of_upperHemicontinuous_continuous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X M : Set E} {T K : E → Set E}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hM_comp : IsCompact M) (hM_conv : Convex ℝ M)
    (hT_sub : ∀ x ∈ X, T x ⊆ M)
    (hT_ne : ∀ x ∈ X, (T x).Nonempty)
    (hT_conv : ∀ x ∈ X, Convex ℝ (T x))
    (hT_closed : ∀ x ∈ X, IsClosed (T x))
    (hT_uhc : UpperHemicontinuous T)
    (hK_sub : ∀ x ∈ X, K x ⊆ X)
    (hK_ne : ∀ x ∈ X, (K x).Nonempty)
    (hK_closed : ∀ x ∈ X, IsClosed (K x))
    (hK_conv : ∀ x ∈ X, Convex ℝ (K x))
    (hK_uhc : UpperHemicontinuousOn K X)
    (hK_lhc : LowerHemicontinuousOn K X) :
    (svipSet T K).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨w₀, hw₀⟩ := hT_ne x₀ hx₀
  let XM : Set (E × E) := X ×ˢ M
  have hXM_ne : XM.Nonempty := ⟨(x₀, w₀), hx₀, hT_sub x₀ hx₀ hw₀⟩
  have hXM_comp : IsCompact XM := hX_comp.prod hM_comp
  have hXM_conv : Convex ℝ XM := hX_conv.prod hM_conv
  let argminK : E × E → Set E :=
    fun p ↦ {y ∈ K p.1 | ∀ z ∈ K p.1, inner ℝ p.2 y ≤ inner ℝ p.2 z}
  let Φ : E × E → Set (E × E) := fun p ↦ argminK p ×ˢ T p.1
  have hΦ_sub : ∀ p ∈ XM, Φ p ⊆ XM := by
    rintro ⟨x, w⟩ ⟨hx, _⟩ ⟨y, t⟩ ⟨hy, ht⟩
    exact ⟨hK_sub x hx hy.1, hT_sub x hx ht⟩
  have hΦ_ne : ∀ p ∈ XM, (Φ p).Nonempty := by
    rintro ⟨x, w⟩ ⟨hx, _⟩
    have hKx_comp : IsCompact (K x) := hX_comp.of_isClosed_subset (hK_closed x hx) (hK_sub x hx)
    have hcont : ContinuousOn (fun y : E ↦ inner ℝ w y) (K x) :=
      (continuous_const.inner continuous_id).continuousOn
    obtain ⟨y, hyK, hy_min⟩ := hKx_comp.exists_isMinOn (hK_ne x hx) hcont
    obtain ⟨t, htT⟩ := hT_ne x hx
    exact ⟨(y, t), ⟨hyK, fun z hz ↦ hy_min hz⟩, htT⟩
  have hΦ_conv : ∀ p ∈ XM, Convex ℝ (Φ p) := by
    rintro ⟨x, w⟩ ⟨hx, _⟩
    refine Convex.prod ?_ (hT_conv x hx)
    rintro y₁ ⟨hy₁K, hy₁_min⟩ y₂ ⟨hy₂K, hy₂_min⟩ a b ha hb hab
    refine ⟨hK_conv x hx hy₁K hy₂K ha hb hab, fun z hz ↦ ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ w y₁ + b * inner ℝ w y₂
        ≤ a * inner ℝ w z + b * inner ℝ w z := by
          gcongr
          · exact hy₁_min z hz
          · exact hy₂_min z hz
      _ = (a + b) * inner ℝ w z := by ring
      _ = inner ℝ w z := by rw [hab, one_mul]
  have hΦ_closed : GameTheory.HasClosedGraphOn XM XM Φ := by
    rw [GameTheory.hasClosedGraphOn_iff_isClosed_correspondenceGraph hXM_comp.isClosed
      hXM_comp.isClosed]
    refine isSeqClosed_iff_isClosed.mp fun u q hu hlim ↦ ?_
    have hu1_XM : ∀ k, (u k).1 ∈ XM := fun k ↦ (hu k).1
    have hu2_XM : ∀ k, (u k).2 ∈ XM := fun k ↦ (hu k).2.1
    have hu2_Φ : ∀ k, (u k).2 ∈ Φ (u k).1 := fun k ↦ (hu k).2.2
    have hq1_XM : q.1 ∈ XM := hXM_comp.isClosed.mem_of_tendsto
      ((continuous_fst.tendsto q).comp hlim) (Eventually.of_forall hu1_XM)
    have hq2_XM : q.2 ∈ XM := hXM_comp.isClosed.mem_of_tendsto
      ((continuous_snd.tendsto q).comp hlim) (Eventually.of_forall hu2_XM)
    refine ⟨hq1_XM, hq2_XM, ?_, ?_⟩
    · have hx_lim : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 q.1.1) :=
        ((continuous_fst.comp continuous_fst).tendsto q).comp hlim
      have hw_lim : Tendsto (fun k ↦ (u k).1.2) atTop (𝓝 q.1.2) :=
        ((continuous_snd.comp continuous_fst).tendsto q).comp hlim
      have hy_lim : Tendsto (fun k ↦ (u k).2.1) atTop (𝓝 q.2.1) :=
        ((continuous_fst.comp continuous_snd).tendsto q).comp hlim
      have hy_mem_K : q.2.1 ∈ K q.1.1 := by
        have hK_uhc_at : UpperHemicontinuousWithinAt K X q.1.1 := hK_uhc q.1.1 hq1_XM.1
        have hx_nhdsWithin : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝[X] q.1.1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
            (Eventually.of_forall fun k ↦ (hu1_XM k).1)
        by_contra hnot
        obtain ⟨U_nhds, hU_nhds, V_nhds, hV_nhds, hUV⟩ :=
          Filter.disjoint_iff.mp (RegularSpace.regular (hK_closed q.1.1 hq1_XM.1) hnot)
        obtain ⟨U, hU_open, hKU, hU_sub⟩ := mem_nhdsSet_iff_exists.mp hU_nhds
        obtain ⟨V, hV_sub, hV_open, hqV⟩ := mem_nhds_iff.mp hV_nhds
        have hUV' : Disjoint U V := hUV.mono hU_sub hV_sub
        have hev_K : ∀ᶠ k in atTop, K (u k).1.1 ⊆ U :=
          hx_nhdsWithin.eventually (hK_uhc_at.forall_isOpen U hU_open hKU)
        have hev_y : ∀ᶠ k in atTop, (u k).2.1 ∈ V := hy_lim (hV_open.mem_nhds hqV)
        obtain ⟨k, hkK, hkyV⟩ := (hev_K.and hev_y).exists
        exact hUV'.notMem_of_mem_left (hkK (hu2_Φ k).1.1) hkyV
      refine ⟨hy_mem_K, fun z hzK ↦ ?_⟩
      have hK_lhc_at : LowerHemicontinuousWithinAt K X q.1.1 := hK_lhc q.1.1 hq1_XM.1
      have hK_sub_lhc : LowerHemicontinuousAt (fun a : ↥X ↦ K a.1) ⟨q.1.1, hq1_XM.1⟩ := by
        rw [lowerHemicontinuousAt_iff]
        intro U hU hneU
        have hev := lowerHemicontinuousWithinAt_iff.mp hK_lhc_at U hU hneU
        rw [nhdsWithin_eq_map_subtype_coe] at hev
        exact hev
      let xSub : ℕ → ↥X := fun k ↦ ⟨(u k).1.1, (hu1_XM k).1⟩
      have hxSub_lim : Tendsto xSub atTop (𝓝 (⟨q.1.1, hq1_XM.1⟩ : ↥X)) :=
        tendsto_subtype_rng.mpr hx_lim
      obtain ⟨zk, hzk_mem, hzk_lim⟩ :=
        LowerHemicontinuousAt.exists_seq_tendsto hK_sub_lhc hxSub_lim hzK
      have hev_le : ∀ᶠ k in atTop,
          inner ℝ (u k).1.2 (u k).2.1 ≤ inner ℝ (u k).1.2 (zk k) := by
        filter_upwards [hzk_mem] with k hzk
        exact (hu2_Φ k).1.2 (zk k) hzk
      have hlim_lhs : Tendsto (fun k ↦ inner ℝ (u k).1.2 (u k).2.1) atTop
          (𝓝 (inner ℝ q.1.2 q.2.1)) := hw_lim.inner hy_lim
      have hlim_rhs : Tendsto (fun k ↦ inner ℝ (u k).1.2 (zk k)) atTop
          (𝓝 (inner ℝ q.1.2 z)) := hw_lim.inner hzk_lim
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le
    · have hx_lim : Tendsto (fun k ↦ (u k).1.1) atTop (𝓝 q.1.1) :=
        ((continuous_fst.comp continuous_fst).tendsto q).comp hlim
      have ht_lim : Tendsto (fun k ↦ (u k).2.2) atTop (𝓝 q.2.2) :=
        ((continuous_snd.comp continuous_snd).tendsto q).comp hlim
      exact UpperHemicontinuousAt.mem_of_tendsto (hT_uhc q.1.1)
        (hT_closed q.1.1 hq1_XM.1) hx_lim
        (Eventually.of_forall fun k ↦ (hu2_Φ k).2).frequently ht_lim
  obtain ⟨pHat, hpHat_XM, hpHat_fix⟩ :=
    GameTheory.kakutani_fixed_point hXM_ne hXM_comp hXM_conv hΦ_sub hΦ_ne hΦ_conv hΦ_closed
  refine ⟨pHat.1, hpHat_fix.1.1, pHat.2, hpHat_fix.2, fun z hzK ↦ ?_⟩
  have hle : inner ℝ pHat.2 pHat.1 ≤ inner ℝ pHat.2 z := hpHat_fix.1.2 z hzK
  rw [inner_sub_right]
  linarith

end FiniteDimensionalShihTanQVI

end Papers.arxiv_2301_12327
