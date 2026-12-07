module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.DirichletLiouville

/-!
# Cofinite Subgraphs and Graph Ends Characterization of the $L^1$-Liouville Property

Formalizes Theorem 5.6 (`main.tex:667-701`) of Andrea Adriani and
Alberto G. Setti, *The $L^1$-Liouville property on graphs* (`arXiv:2305.01300v1`):

- Cofinite subgraph characterization
  (`isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl` and
  `isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl`, Theorem 5.6(1)),
- Graph-ends $\mathcal{D}$-$L^1$-Liouville predicate `IsEndDirichletL1Liouville` and
  characterization `isL1Liouville_iff_exists_isEndDirichletL1Liouville` (Theorem 5.6(2)).
-/

public section

open Filter WeightedGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2305_01300

private lemma tsum_ofReal_ne_top_iff_summable {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑' x : X, ENNReal.ofReal (f x)) ≠ ⊤ ↔ Summable f := by
  constructor
  · intro hne
    exact (ENNReal.summable_toReal hne).congr fun x ↦ ENNReal.toReal_ofReal (hf x)
  · intro hsumm
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsumm]
    exact ENNReal.ofReal_ne_top

private lemma exists_exiting_exhaustion_subset {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {U : Set X}
    (hU : Uᶜ.Nonempty ∨ Infinite X) :
    ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U ∧
      ∀ n, ExitsFinset b hb (S n) := by
  classical
  have hUc : U.Countable := (Set.countable_univ_iff.mpr
    (countable_of_connected_of_isLocallyFiniteWeight hb hfin hconn)).mono (Set.subset_univ U)
  have hEx : ∃ S : ℕ → Finset X, Monotone S ∧ (⋃ n, (S n : Set X)) = U := by
    by_cases hne : U.Nonempty
    · obtain ⟨f, hf⟩ := hUc.exists_eq_range hne
      refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun _ _ hmn ↦
        Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)), ?_⟩
      ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨_, k, _, hk⟩ ↦ hf ▸ hk ▸ Set.mem_range_self k, fun hx ↦ ?_⟩
      rw [hf] at hx; obtain ⟨k, rfl⟩ := hx; exact ⟨k, k, Nat.lt_succ_self k, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.refl _, by simp⟩
  obtain ⟨S, hmono, huniv⟩ := hEx
  refine ⟨S, hmono, huniv, fun n ↦ ?_⟩
  rcases hU with ⟨z, hz⟩ | hinf
  · exact ExitsFinset.of_connected_of_compl_nonempty hconn
      ⟨z, fun hm ↦ hz (huniv ▸ Set.mem_iUnion.mpr ⟨n, hm⟩)⟩
  · exact ExitsFinset.of_connected_of_infinite hconn (S n)

private lemma compl_subgraphInterior_nonempty {X : Type*} {b : X → X → ℝ}
    {W : Set X} (hW : W ≠ Set.univ) : (subgraphInterior b W)ᶜ.Nonempty := by
  obtain ⟨z₀, hz₀⟩ : (Wᶜ).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hW hempty
  exact ⟨z₀, fun h ↦ hz₀ (subgraphInterior_subset b W h)⟩

/-! ### Theorem 5.6: Cofinite Subgraphs and Graph Ends Characterization -/

section Theorem56

variable {X : Type*} {b : X → X → ℝ}

private lemma infinite_of_isNonParabolic (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) : Infinite X := by
  by_contra hF
  have _ : Finite X := not_infinite_iff_finite.mp hF
  obtain ⟨x₀⟩ := hconn.nonempty
  have hlt := (isNonParabolic_iff b m).mp hnp x₀ x₀
  rw [greenKernel_eq_top_of_finite hb hfin hm hconn x₀ x₀] at hlt
  exact lt_irrefl ⊤ hlt

/-- Helper: on an infinite connected locally finite graph, if $G$ is non-parabolic and
$L^1$-Liouville, and $W \subseteq X$ has $W^c$ finite, then there exists
$x \in \mathrm{int}\, W$ with ${}^{\mathcal{D}}\!E_W(x) = \infty$. -/
private lemma exists_subgraphMeanExitTime_eq_top_of_isL1Liouville_of_finite_compl [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) (hliouv : IsL1Liouville b m)
    {W : Set X} (hWfin : Wᶜ.Finite) :
    ∃ x ∈ subgraphInterior b W, subgraphMeanExitTime b m W x = ⊤ := by
  classical
  by_cases hW : W = Set.univ
  · subst hW
    obtain ⟨x₀⟩ := hconn.nonempty
    refine ⟨x₀, by simp, ?_⟩
    rw [subgraphMeanExitTime_def, subgraphInterior_univ,
      ← meanExitTime_eq_dirichletMeanExitTime_univ]
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mp hliouv
  by_contra hlt_all
  push Not at hlt_all
  have hfinE : ∀ x ∈ subgraphInterior b W, subgraphMeanExitTime b m W x < ⊤ :=
    fun x hx ↦ lt_top_iff_ne_top.mpr (hlt_all x hx)
  have hK'fin : (subgraphInterior b W)ᶜ.Finite :=
    finite_compl_subgraphInterior_of_finite_compl hb hfin hWfin
  let K' : Finset X := hK'fin.toFinset
  have hK'_eq : (K' : Set X) = (subgraphInterior b W)ᶜ := hK'fin.coe_toFinset
  have hfinC : Finite ((supportGraph b hb).ComponentCompl (K' : Set X)) :=
    finite_componentCompl hb hfin hconn K'
  have hFintypeC : Fintype ((supportGraph b hb).ComponentCompl (K' : Set X)) :=
    Fintype.ofFinite _
  let rep : (supportGraph b hb).ComponentCompl (K' : Set X) → X :=
    fun C ↦ C.nonempty.some
  have hrep_mem : ∀ C, rep C ∈ C := fun C ↦ C.nonempty.some_mem
  have hrep_int : ∀ C, rep C ∈ subgraphInterior b W := fun C ↦ by
    have hnotK : rep C ∉ (K' : Set X) := SimpleGraph.ComponentCompl.notMem_of_mem (hrep_mem C)
    rw [hK'_eq, Set.mem_compl_iff] at hnotK
    exact not_not.mp hnotK
  let u : X → ℝ := fun y ↦ ∑ C : (supportGraph b hb).ComponentCompl (K' : Set X),
    (subgraphGreenKernel b m W (rep C) y).toReal
  have hu_nn : ∀ y, 0 ≤ u y := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hu_pos_int : ∀ y ∈ subgraphInterior b W, 0 < u y := by
    intro y hy
    have hyK' : y ∉ (K' : Set X) := by rw [hK'_eq]; exact not_not.mpr hy
    let Cy := (supportGraph b hb).componentComplMk hyK'
    have hreach_C : ((supportGraph b hb).induce (subgraphInterior b W)).Reachable
        ⟨rep Cy, hrep_int Cy⟩ ⟨y, hy⟩ := by
      have hcc : SimpleGraph.connectedComponentMk ((supportGraph b hb).induce (K' : Set X)ᶜ)
          ⟨rep Cy, SimpleGraph.ComponentCompl.notMem_of_mem (hrep_mem Cy)⟩ =
          SimpleGraph.connectedComponentMk ((supportGraph b hb).induce (K' : Set X)ᶜ)
            ⟨y, hyK'⟩ := by
        obtain ⟨_, h2⟩ := hrep_mem Cy
        exact h2
      rw [SimpleGraph.ConnectedComponent.eq] at hcc
      obtain ⟨p⟩ := hcc
      let f : ((supportGraph b hb).induce (K' : Set X)ᶜ) →g
          ((supportGraph b hb).induce (subgraphInterior b W)) :=
        { toFun := fun v ↦ ⟨v.1, by
            have hv : v.1 ∉ (K' : Set X) := v.2
            have hmem : v.1 ∈ ((K' : Set X))ᶜ := hv
            have heq : ((K' : Set X))ᶜ = subgraphInterior b W := by rw [hK'_eq, compl_compl]
            exact heq ▸ hmem⟩
          map_rel' := fun h ↦ h }
      exact ⟨p.map f⟩
    have hpos_Cy : 0 < (subgraphGreenKernel b m W (rep Cy) y).toReal :=
      ENNReal.toReal_pos
        (subgraphGreenKernel_pos_of_reachable hb hfin hconn hm hW (hrep_int Cy) hy hreach_C).ne'
        (subgraphGreenKernel_lt_top hb hfin hconn hm hW (rep Cy) y).ne
    have hle_sum : (subgraphGreenKernel b m W (rep Cy) y).toReal ≤ u y :=
      Finset.single_le_sum (f := fun C ↦ (subgraphGreenKernel b m W (rep C) y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ Cy)
    linarith
  have hu_sum : Summable (fun y : X ↦ u y * m y) := by
    have hterm : ∀ C : (supportGraph b hb).ComponentCompl (K' : Set X),
        Summable (fun y : X ↦ (subgraphGreenKernel b m W (rep C) y).toReal * m y) := by
      intro C
      have hlt_rep := hfinE (rep C) (hrep_int C)
      have hsub_sum : Summable
          (fun y : W ↦ (subgraphGreenKernel b m W (rep C) y.1).toReal * m y.1) :=
        (subgraphMeanExitTime_lt_top_iff_summable hb hfin hconn hm hW (rep C)).mp hlt_rep
      have hind_sum := (summable_subtype_iff_indicator (s := W)
        (f := fun y ↦ (subgraphGreenKernel b m W (rep C) y).toReal * m y)).mp hsub_sum
      refine hind_sum.congr fun y ↦ ?_
      by_cases hyW : y ∈ W
      · simp [Set.indicator_of_mem hyW]
      · have hyint : y ∉ subgraphInterior b W := fun h ↦ hyW (subgraphInterior_subset b W h)
        simp [Set.indicator_of_notMem hyW, subgraphGreenKernel_of_notMem_right b m W (rep C) hyint]
    have hfinset : Summable (fun y : X ↦ ∑ C : (supportGraph b hb).ComponentCompl (K' : Set X),
        (subgraphGreenKernel b m W (rep C) y).toReal * m y) :=
      summable_sum fun C _ ↦ hterm C
    refine hfinset.congr fun y ↦ ?_
    simp [u, Finset.sum_mul]
  obtain ⟨x₀⟩ := hconn.nonempty
  let R : ℕ := (K'.image fun z ↦ (supportGraph b hb).dist x₀ z).sup id
  have hK'ball : (K' : Set X) ⊆ graphBall b hb x₀ R := by
    intro z hz
    rw [mem_graphBall_iff]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hz)
  have hS_sub : graphSphere b hb x₀ (R + 1) ⊆ subgraphInterior b W := by
    intro z hz
    by_contra hznot
    have hzK' : z ∈ (K' : Set X) := by rw [hK'_eq]; exact hznot
    have hle := hK'ball hzK'
    rw [mem_graphBall_iff] at hle
    rw [mem_graphSphere_iff] at hz
    omega
  have hSfin : (graphSphere b hb x₀ (R + 1)).Finite :=
    finite_graphSphere hb hfin hconn x₀ (R + 1)
  have hSne : (graphSphere b hb x₀ (R + 1)).Nonempty :=
    nonempty_graphSphere_of_infinite hb hfin hconn x₀ (R + 1)
  obtain ⟨x₁, hx₁S, hx₁_min⟩ := hSfin.toFinset.exists_min_image u
    ⟨hSne.some, hSfin.mem_toFinset.mpr hSne.some_mem⟩
  let c₁ : ℝ := u x₁
  have hc₁_pos : 0 < c₁ := hu_pos_int x₁ (hS_sub (hSfin.mem_toFinset.mp hx₁S))
  have hc₁_le : ∀ z ∈ graphSphere b hb x₀ (R + 1), c₁ ≤ u z :=
    fun z hz ↦ hx₁_min z (hSfin.mem_toFinset.mpr hz)
  obtain ⟨x₂, hx₂S, hx₂_max⟩ := hSfin.toFinset.exists_max_image
    (fun z ↦ (greenKernel b m x₀ z).toReal)
    ⟨hSne.some, hSfin.mem_toFinset.mpr hSne.some_mem⟩
  let c₂ : ℝ := (greenKernel b m x₀ x₂).toReal
  have hc₂_pos : 0 < c₂ := greenKernel_toReal_pos hb hfin hm hconn hnp x₀ x₂
  have hc₂_ge : ∀ z ∈ graphSphere b hb x₀ (R + 1), (greenKernel b m x₀ z).toReal ≤ c₂ :=
    fun z hz ↦ hx₂_max z (hSfin.mem_toFinset.mpr hz)
  let lam : ℝ := c₁ / c₂
  have hlam_pos : 0 < lam := div_pos hc₁_pos hc₂_pos
  have hnp_lt : ∀ a b_v : X, greenKernel b m a b_v < ⊤ := (isNonParabolic_iff b m).mp hnp
  have hcomp_outside : ∀ z : X, z ∉ graphBall b hb x₀ (R + 1) →
      ENNReal.ofReal lam * greenKernel b m x₀ z ≤ ENNReal.ofReal (u z) := by
    intro z hzB
    let B : ℕ → Finset X := fun n ↦ (finite_graphBall hb hfin hconn x₀ n).toFinset
    have hB_mono : Monotone B := fun a c hac w hw ↦
      (finite_graphBall hb hfin hconn x₀ c).mem_toFinset.mpr
        (graphBall_mono hb x₀ hac ((finite_graphBall hb hfin hconn x₀ a).mem_toFinset.mp hw))
    have hB_univ : (⋃ n, (B n : Set X)) = Set.univ := by
      ext w
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      exact ⟨(supportGraph b hb).dist x₀ w,
        (finite_graphBall hb hfin hconn x₀ _).mem_toFinset.mpr
          ((mem_graphBall_iff _ _ _ _ _).mpr le_rfl)⟩
    let M0 := max (R + 2) ((supportGraph b hb).dist x₀ z + 1)
    have hbound : ∀ n, dirichletGreenKernelFin b m (B n) x₀ z ≤ ENNReal.ofReal (u z / lam) := by
      intro n
      let N := max n M0
      have hBnBN : B n ⊆ B N := hB_mono (le_max_left n M0)
      let Ω : Finset X := B N
      let S_ann : Finset X := Ω.filter fun w ↦ R + 2 ≤ (supportGraph b hb).dist x₀ w
      have hexit_ann : ExitsFinset b hb S_ann :=
        ExitsFinset.of_connected_of_infinite hconn S_ann
      have hz_ann : z ∈ S_ann := by
        rw [Finset.mem_filter, (finite_graphBall hb hfin hconn x₀ N).mem_toFinset,
          mem_graphBall_iff]
        rw [mem_graphBall_iff, not_le] at hzB
        exact ⟨by omega, by omega⟩
      have hS_ann_int : (S_ann : Set X) ⊆ subgraphInterior b W := by
        intro w hw
        rw [Finset.mem_coe, Finset.mem_filter] at hw
        by_contra hnot
        have hwK' : w ∈ (K' : Set X) := by rw [hK'_eq]; exact hnot
        have hle := hK'ball hwK'
        rw [mem_graphBall_iff] at hle
        omega
      have hu_lap_ann : ∀ w ∈ S_ann, 0 ≤ weightedFormalLaplacian b m u w := by
        intro w hw
        have hwint : w ∈ subgraphInterior b W := hS_ann_int hw
        rw [weightedFormalLaplacian_sum hb hfin m (Finset.univ :
          Finset ((supportGraph b hb).ComponentCompl (K' : Set X)))]
        refine Finset.sum_nonneg fun C _ ↦ ?_
        rw [laplacian_subgraphGreenKernel_toReal hb hfin hconn hm hW (hrep_int C) hwint]
        split_ifs
        · exact inv_nonneg.mpr (hm (rep C)).le
        · exact le_rfl
      have hg_lap_ann : ∀ w ∈ S_ann,
          weightedFormalLaplacian b m (dirichletGreenKernelFinReal b m Ω x₀) w = 0 := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hexit_Ω : ExitsFinset b hb Ω := ExitsFinset.of_connected_of_infinite hconn Ω
        have hx₀Ω : x₀ ∈ Ω :=
          (finite_graphBall hb hfin hconn x₀ N).mem_toFinset.mpr (mem_graphBall_self hb x₀ N)
        rw [weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm hexit_Ω hx₀Ω hw.1,
          ite_eq_right_iff.mpr fun h ↦ by subst h; simp at hw]
      let diff : X → ℝ := fun w ↦ u w - lam * dirichletGreenKernelFinReal b m Ω x₀ w
      have hdiff_lap : ∀ w ∈ S_ann, 0 ≤ weightedFormalLaplacian b m diff w := by
        intro w hw
        have hdiff_eq : diff = u - lam • dirichletGreenKernelFinReal b m Ω x₀ := rfl
        rw [hdiff_eq,
          weightedFormalLaplacian_sub hb m (hfin.inFormalDomain u) (hfin.inFormalDomain _),
          weightedFormalLaplacian_smul, hg_lap_ann w hw, mul_zero, sub_zero]
        exact hu_lap_ann w hw
      have hdiff_bdry : ∀ w ∈ S_ann, ∀ t ∉ S_ann, b w t ≠ 0 → 0 ≤ diff t := by
        intro w hw t ht hbt
        rw [Finset.mem_filter, (finite_graphBall hb hfin hconn x₀ N).mem_toFinset,
          mem_graphBall_iff] at hw
        have hadj : (supportGraph b hb).Adj w t :=
          lt_of_le_of_ne (hb.nonneg w t) (Ne.symm hbt)
        have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
        by_cases htΩ : t ∈ Ω
        · have ht_lt : (supportGraph b hb).dist x₀ t < R + 2 := by
            by_contra hge
            exact ht (Finset.mem_filter.mpr ⟨htΩ, not_lt.mp hge⟩)
          have ht_eq : (supportGraph b hb).dist x₀ t = R + 1 := by omega
          have htS : t ∈ graphSphere b hb x₀ (R + 1) := (mem_graphSphere_iff _ _ _ _ _).mpr ht_eq
          have hg_le_glob : dirichletGreenKernelFinReal b m Ω x₀ t ≤
              (greenKernel b m x₀ t).toReal := by
            have hle : dirichletGreenKernelFin b m Ω x₀ t ≤ greenKernel b m x₀ t := by
              rw [greenKernel_def]
              exact dirichletGreenKernelFin_le_dirichletGreenKernel hb hm
                (Set.subset_univ (Ω : Set X)) x₀ t
            rw [dirichletGreenKernelFinReal_def]
            exact ENNReal.toReal_mono (hnp_lt x₀ t).ne hle
          have hlam_g : lam * dirichletGreenKernelFinReal b m Ω x₀ t ≤ c₁ := by
            calc lam * dirichletGreenKernelFinReal b m Ω x₀ t
                ≤ lam * (greenKernel b m x₀ t).toReal :=
                  mul_le_mul_of_nonneg_left hg_le_glob hlam_pos.le
              _ ≤ lam * c₂ := mul_le_mul_of_nonneg_left (hc₂_ge t htS) hlam_pos.le
              _ = c₁ := div_mul_cancel₀ _ hc₂_pos.ne'
          have hu_ge : c₁ ≤ u t := hc₁_le t htS
          dsimp [diff]
          linarith
        · dsimp [diff]
          rw [dirichletGreenKernelFinReal_of_notMem_right b m Ω x₀ htΩ, mul_zero, sub_zero]
          exact hu_nn t
      have hdiff_z : 0 ≤ diff z :=
        nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit_ann hdiff_lap hdiff_bdry z
          hz_ann
      have hfin_le : dirichletGreenKernelFinReal b m Ω x₀ z ≤ u z / lam := by
        rw [le_div_iff₀ hlam_pos]
        dsimp [diff] at hdiff_z
        linarith
      refine (dirichletGreenKernelFin_mono hb hm hBnBN x₀ z).trans ?_
      have hexit_Ω : ExitsFinset b hb Ω := ExitsFinset.of_connected_of_infinite hconn Ω
      rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm hexit_Ω x₀ z).ne,
        ← dirichletGreenKernelFinReal_def]
      exact ENNReal.ofReal_le_ofReal hfin_le
    have hsup : greenKernel b m x₀ z ≤ ENNReal.ofReal (u z / lam) := by
      rw [greenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hB_mono hB_univ]
      exact iSup_le hbound
    calc ENNReal.ofReal lam * greenKernel b m x₀ z
        ≤ ENNReal.ofReal lam * ENNReal.ofReal (u z / lam) := by gcongr
      _ = ENNReal.ofReal (lam * (u z / lam)) := (ENNReal.ofReal_mul hlam_pos.le).symm
      _ = ENNReal.ofReal (u z) := by rw [mul_div_cancel₀ _ hlam_pos.ne']
  have hB1_fin : (graphBall b hb x₀ (R + 1)).Finite :=
    finite_graphBall hb hfin hconn x₀ (R + 1)
  have hsum_u_enn : (∑' z : X, ENNReal.ofReal (u z * m z)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    exact (tsum_ofReal_ne_top_iff_summable fun z ↦ mul_nonneg (hu_nn z) (hm z).le).mpr hu_sum
  have htail_lt : (∑' z : {z : X // z ∉ graphBall b hb x₀ (R + 1)},
      greenKernel b m x₀ z.1 * ENNReal.ofReal (m z.1)) < ⊤ := by
    have hmul : ENNReal.ofReal lam * (∑' z : {z : X // z ∉ graphBall b hb x₀ (R + 1)},
        greenKernel b m x₀ z.1 * ENNReal.ofReal (m z.1)) ≤
        ∑' z : X, ENNReal.ofReal (u z * m z) := by
      rw [← ENNReal.tsum_mul_left]
      calc (∑' z : {z : X // z ∉ graphBall b hb x₀ (R + 1)},
            ENNReal.ofReal lam * (greenKernel b m x₀ z.1 * ENNReal.ofReal (m z.1)))
          ≤ ∑' z : {z : X // z ∉ graphBall b hb x₀ (R + 1)},
              ENNReal.ofReal (u z.1 * m z.1) := by
            refine tsum_le_tsum fun z ↦ ?_
            rw [← mul_assoc, ENNReal.ofReal_mul (hu_nn z.1)]
            gcongr
            exact hcomp_outside z.1 z.2
        _ ≤ ∑' z : X, ENNReal.ofReal (u z * m z) :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun z ↦ ENNReal.ofReal (u z * m z))
    have hlt_mul := lt_of_le_of_lt hmul hsum_u_enn
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne'] at hlt_mul
    exact lt_irrefl ⊤ hlt_mul
  have hE_lt : meanExitTime b m x₀ < ⊤ := by
    rw [meanExitTime_def]
    let f_e : X → ℝ≥0∞ := fun z ↦ greenKernel b m x₀ z * ENNReal.ofReal (m z)
    let B₁ : Set X := graphBall b hb x₀ (R + 1)
    have hsplit : (∑' z : X, f_e z) =
        (∑ z ∈ hB1_fin.toFinset, f_e z) + ∑' z : {z : X // z ∉ B₁}, f_e z.1 := by
      have h2 := Summable.tsum_add_tsum_compl (f := f_e) (s := (hB1_fin.toFinset : Set X))
        (by exact CompleteLattice.summable) (by exact CompleteLattice.summable)
      have hsum_fin : (∑' x : (hB1_fin.toFinset : Set X), f_e x.1) =
          ∑ z ∈ hB1_fin.toFinset, f_e z := by
        rw [tsum_fintype]
        exact Finset.sum_bij (fun z _ ↦ z.1) (fun z _ ↦ z.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      have hcompl : (∑' x : (((hB1_fin.toFinset : Set X))ᶜ : Set X), f_e x.1) =
          ∑' z : {z : X // z ∉ B₁}, f_e z.1 := by
        let e : (((hB1_fin.toFinset : Set X))ᶜ : Set X) ≃ {z : X // z ∉ B₁} :=
          { toFun := fun z ↦ ⟨z.1, fun h ↦ z.2 (hB1_fin.mem_toFinset.mpr h)⟩
            invFun := fun z ↦ ⟨z.1, fun h ↦ z.2 (hB1_fin.mem_toFinset.mp h)⟩
            left_inv := fun z ↦ Subtype.ext rfl
            right_inv := fun z ↦ Subtype.ext rfl }
        exact e.tsum_eq (fun z ↦ f_e z.1)
      rw [← h2, hsum_fin, hcompl]
    have hfin_part : (∑ z ∈ hB1_fin.toFinset, f_e z) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun z _ ↦
        ENNReal.mul_lt_top (hnp_lt x₀ z) ENNReal.ofReal_lt_top
    change (∑' z : X, f_e z) < ⊤
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr ⟨hfin_part, htail_lt⟩
  have hE_top : meanExitTime b m x₀ = ⊤ :=
    (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x₀).mp hliouv
  exact hE_lt.ne hE_top

/-- **Theorem 5.6 (Part 1, general cofinite characterization)**: On a non-parabolic connected
locally finite weighted graph, for any cofinite subset $W \subseteq X$ ($W^c$ finite),
$G$ is $L^1$-Liouville if and only if there exists $x \in \mathrm{int}\, W$ with
${}^{\mathcal{D}}\!E_W(x) = \infty$. -/
theorem isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) {W : Set X} (hWfin : Wᶜ.Finite) :
    IsL1Liouville b m ↔ ∃ x ∈ subgraphInterior b W, subgraphMeanExitTime b m W x = ⊤ := by
  have : Infinite X := infinite_of_isNonParabolic hb hfin hconn hm hnp
  constructor
  · intro hliouv
    exact exists_subgraphMeanExitTime_eq_top_of_isL1Liouville_of_finite_compl hb hfin hconn hm
      hnp hliouv hWfin
  · rintro ⟨x, _, hx_top⟩
    have hE_top : meanExitTime b m x = ⊤ :=
      top_le_iff.mp (hx_top ▸ subgraphMeanExitTime_le_meanExitTime hb hm W x)
    exact (isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm x).mpr hE_top

private lemma isDirichletL1Liouville_univ_of_isL1Liouville [Infinite X]
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) (hliouv : IsL1Liouville b m) :
    IsDirichletL1Liouville b m Set.univ := by
  classical
  rw [isDirichletL1Liouville_iff]
  intro u hu_nn hlap _ hsum z _
  have hu_nn' : ∀ w, 0 ≤ u w := fun w ↦ hu_nn w (Set.mem_univ w)
  have hlap' : ∀ w, 0 ≤ weightedFormalLaplacian b m u w := fun w ↦ hlap w (by simp)
  have hsum' : Summable (fun w ↦ u w * m w) := (Equiv.Set.univ X).summable_iff.mp hsum
  have hconst : ∀ a c, u a = u c := (isL1Liouville_iff b m).mp hliouv u hu_nn' hlap' hsum'
  by_contra huz
  have hpos : 0 < u z := lt_of_le_of_ne (hu_nn' z) (Ne.symm huz)
  have hm_sum : Summable m := by
    have hsm := hsum'.div_const (u z)
    refine hsm.congr fun w ↦ ?_
    rw [hconst w z, mul_div_cancel_left₀ _ hpos.ne']
  obtain ⟨S, hmono, huniv, hexit⟩ := exists_exiting_exhaustion_subset hb hfin hconn
    (U := Set.univ) (Or.inr ‹Infinite X›)
  have hle_self : ∀ y : X, greenKernel b m z y ≤ greenKernel b m z z := by
    intro y
    by_cases hzy : z = y
    · subst hzy; exact le_rfl
    rw [greenKernel_def, dirichletGreenKernel_eq_iSup_of_exhaustion hb hm hmono huniv z y]
    refine iSup_le fun n ↦ ?_
    obtain ⟨Nz, hNz⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z)
    obtain ⟨Ny, hNy⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ y)
    let k := max n (max Nz Ny)
    have hSnSk : S n ⊆ S k := hmono (le_max_left n _)
    have hzSk : z ∈ S k := hmono ((le_max_left Nz Ny).trans (le_max_right n _)) hNz
    have hySk : y ∈ S k := hmono ((le_max_right Nz Ny).trans (le_max_right n _)) hNy
    let S' := (S k).erase z
    have hexit' : ExitsFinset b hb S' := ExitsFinset.of_connected_of_infinite hconn S'
    let v : X → ℝ := fun w ↦
      dirichletGreenKernelFinReal b m (S k) z z - dirichletGreenKernelFinReal b m (S k) z w
    have hv_lap : ∀ w ∈ S', 0 ≤ weightedFormalLaplacian b m v w := by
      intro w hw
      have hwSk : w ∈ S k := Finset.mem_of_mem_erase hw
      have hzw : z ≠ w := (Finset.ne_of_mem_erase hw).symm
      have hv_eq : v = (fun _ ↦ dirichletGreenKernelFinReal b m (S k) z z) -
          dirichletGreenKernelFinReal b m (S k) z := rfl
      rw [hv_eq, weightedFormalLaplacian_sub hb m (hfin.inFormalDomain _) (hfin.inFormalDomain _),
        weightedFormalLaplacian_const,
        weightedFormalLaplacian_dirichletGreenKernelFinReal hb hfin hm (hexit k) hzSk hwSk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hzw, sub_zero]
    have hv_out : ∀ w ∈ S', ∀ t ∉ S', b w t ≠ 0 → 0 ≤ v t := by
      intro w _ t ht _
      by_cases htz : t = z
      · subst htz; dsimp [v]; simp
      · have htSk : t ∉ S k := fun h ↦ ht (Finset.mem_erase.mpr ⟨htz, h⟩)
        dsimp [v]
        rw [dirichletGreenKernelFinReal_of_notMem_right b m (S k) z htSk, sub_zero]
        exact dirichletGreenKernelFinReal_nonneg b m (S k) z z
    have hvy : 0 ≤ v y :=
      nonneg_of_weightedFormalLaplacian_nonneg_on hb hfin hm hexit' hv_lap hv_out y
        (Finset.mem_erase.mpr ⟨Ne.symm hzy, hySk⟩)
    have hreal : dirichletGreenKernelFinReal b m (S k) z y ≤
        dirichletGreenKernelFinReal b m (S k) z z := by dsimp [v] at hvy; linarith
    refine (dirichletGreenKernelFin_mono hb hm hSnSk z y).trans ?_
    rw [← ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit k) z y).ne,
      ← dirichletGreenKernelFinReal_def]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [dirichletGreenKernelFinReal_def,
      ENNReal.ofReal_toReal (dirichletGreenKernelFin_lt_top hb hfin hm (hexit k) z z).ne,
      greenKernel_def]
    exact dirichletGreenKernelFin_le_dirichletGreenKernel hb hm (Set.subset_univ _) z z
  have hE_lt : meanExitTime b m z < ⊤ := by
    rw [meanExitTime_def]
    have hle_mul : (∑' y : X, greenKernel b m z y * ENNReal.ofReal (m y)) ≤
        greenKernel b m z z * ∑' y : X, ENNReal.ofReal (m y) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun y ↦ mul_le_mul_left (hle_self y) _
    have hsum_m_lt : (∑' y : X, ENNReal.ofReal (m y)) < ⊤ := by
      rw [lt_top_iff_ne_top]
      exact (tsum_ofReal_ne_top_iff_summable fun w ↦ (hm w).le).mpr hm_sum
    exact lt_of_le_of_lt hle_mul (ENNReal.mul_lt_top ((isNonParabolic_iff b m).mp hnp z z)
      hsum_m_lt)
  exact hE_lt.ne ((isL1Liouville_iff_meanExitTime_eq_top hb hfin hconn hm z).mp hliouv)

/-- **Theorem 5.6 (Part 1, connected-interior form)**: On a non-parabolic connected locally finite
weighted graph, for any cofinite subgraph $W \subseteq X$ whose interior is connected, $G$ is
$L^1$-Liouville if and only if $W$ is $\mathcal{D}$-$L^1$-Liouville. -/
theorem isL1Liouville_iff_isDirichletL1Liouville_of_finite_compl
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected)
    {m : X → ℝ} (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) {W : Set X} (hWfin : Wᶜ.Finite)
    (hWconn : ((supportGraph b hb).induce (subgraphInterior b W)).Connected) :
    IsL1Liouville b m ↔ IsDirichletL1Liouville b m W := by
  have : Infinite X := infinite_of_isNonParabolic hb hfin hconn hm hnp
  obtain ⟨⟨x₀, hx₀int⟩⟩ := hWconn.nonempty
  by_cases hW : W = Set.univ
  · subst hW
    constructor
    · intro hliouv
      exact isDirichletL1Liouville_univ_of_isL1Liouville hb hfin hconn hm hnp hliouv
    · intro hDL
      exact isL1Liouville_of_isDirichletL1Liouville hb hfin hconn hm ⟨x₀, hx₀int⟩ hDL
  rw [isL1Liouville_iff_exists_subgraphMeanExitTime_eq_top_of_finite_compl hb hfin hconn hm hnp
    hWfin]
  have hcompl_ne : (subgraphInterior b W)ᶜ.Nonempty := compl_subgraphInterior_nonempty hW
  constructor
  · rintro ⟨x, hxint, hx_top⟩
    by_contra hnotDL
    obtain ⟨y, hyint, hy_lt⟩ :=
      (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top hb hfin hconn hm hW).mp
        hnotDL
    have hx_lt : subgraphMeanExitTime b m W x < ⊤ :=
      forall_dirichletMeanExitTime_lt_top_of_exists hb hfin hm hconn hWconn (Or.inl hcompl_ne)
        ⟨y, hyint, hy_lt⟩ x hxint
    exact hx_lt.ne hx_top
  · intro hDL
    refine ⟨x₀, hx₀int, ?_⟩
    by_contra hne
    exact (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top
      hb hfin hconn hm hW).mpr ⟨x₀, hx₀int, lt_top_iff_ne_top.mpr hne⟩ hDL

/-- An end $e$ of `supportGraph b hb` is $\mathcal{D}$-$L^1$-Liouville if for every nonempty
finite vertex set $K$, the one-step closure $\overline{e(K)}$ of the component $e(K)$ chosen by
$e$ outside $K$ satisfies the $\mathcal{D}$-$L^1$-Liouville property. Evaluating on the one-step
closure ensures a connected interior `subgraphInterior b (subgraphClosure b (e K).supp)`
containing `(e K).supp`. -/
@[expose] def IsEndDirichletL1Liouville (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (e : (supportGraph b hb).end) : Prop :=
  ∀ K : Finset X, K.Nonempty →
    IsDirichletL1Liouville b m (subgraphClosure b (e.val (Opposite.op K)).supp)

lemma isEndDirichletL1Liouville_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (e : (supportGraph b hb).end) :
    IsEndDirichletL1Liouville b hb m e =
      (∀ K : Finset X, K.Nonempty →
        IsDirichletL1Liouville b m (subgraphClosure b (e.val (Opposite.op K)).supp)) :=
  rfl

@[simp, grind =]
lemma isEndDirichletL1Liouville_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (e : (supportGraph b hb).end) :
    IsEndDirichletL1Liouville b hb m e ↔
      ∀ K : Finset X, K.Nonempty →
        IsDirichletL1Liouville b m (subgraphClosure b (e.val (Opposite.op K)).supp) :=
  Iff.rfl

private lemma connected_induce_componentCompl {G : SimpleGraph X} {K : Set X}
    (C : G.ComponentCompl K) : (G.induce C.supp).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨C.nonempty.some, C.nonempty.some_mem⟩⟩⟩
  obtain ⟨huK, huc⟩ := u.2
  obtain ⟨hvK, hvc⟩ := v.2
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (huc.trans hvc.symm)
  have hwalk : ∀ {a c : (Kᶜ : Set X)} (q : (G.induce Kᶜ).Walk a c)
      (ha : a.1 ∈ C.supp) (hc : c.1 ∈ C.supp),
      (G.induce C.supp).Reachable ⟨a.1, ha⟩ ⟨c.1, hc⟩ := by
    intro a c q
    induction q with
    | nil => intro ha hc; exact SimpleGraph.Reachable.rfl
    | @cons a b c hadj _ ih =>
      intro ha hc
      have hb : b.1 ∈ C.supp :=
        ⟨b.2, (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm).trans
          ha.2⟩
      have hadjC : (G.induce C.supp).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hadj
      exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadjC) (ih hb hc)
  exact hwalk p u.2 v.2

private lemma dirichletHeatKernel_eq_filter_of_closed
    (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ z, 0 < m z) {S : Finset X}
    (C : Set X) [DecidablePred (· ∈ C)]
    (hclosed : ∀ y ∈ C, ∀ z ∈ S, z ∉ C → b y z = 0) {t : ℝ} (ht : 0 ≤ t)
    {x y : X} (hx : x ∈ S) (hxC : x ∈ C) :
    dirichletHeatKernel b m S t x y =
      if y ∈ C then dirichletHeatKernel b m (S.filter (· ∈ C)) t x y else 0 := by
  classical
  let Λ : ℝ := 1 + ∑ z ∈ S, normWeightedDegree b m z
  have hΛ : 0 < Λ := by
    have hs : 0 ≤ ∑ z ∈ S, normWeightedDegree b m z :=
      Finset.sum_nonneg fun z _ ↦ normWeightedDegree_nonneg hb (fun w ↦ (hm w).le) z
    linarith
  let SC : Finset X := S.filter (· ∈ C)
  have hSC_sub : SC ⊆ S := Finset.filter_subset _ _
  have hpow : ∀ n : ℕ, ∀ u : S, ∀ huC : u.1 ∈ C, ∀ v : S,
      (uniformizedMatrix b m S Λ ^ n) u v =
        if hvC : v.1 ∈ C then
          (uniformizedMatrix b m SC Λ ^ n)
            ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huC⟩⟩
            ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvC⟩⟩
        else 0 := by
    intro n
    induction n with
    | zero =>
      intro u huC v
      rw [pow_zero, pow_zero]
      split_ifs with hvC
      · by_cases huv : u = v
        · subst huv; simp
        · have huv' : (⟨u.1, Finset.mem_filter.mpr ⟨u.2, huC⟩⟩ : SC) ≠
              ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvC⟩⟩ := fun h ↦
            huv (Subtype.ext (Subtype.mk.inj h))
          rw [Matrix.one_apply_ne huv, Matrix.one_apply_ne huv']
      · exact Matrix.one_apply_ne fun h ↦ hvC (h ▸ huC)
    | succ k ih =>
      intro u huC v
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      have hsum_split : ∑ w : S, (uniformizedMatrix b m S Λ ^ k) u w *
          uniformizedMatrix b m S Λ w v =
          ∑ w : SC, (uniformizedMatrix b m S Λ ^ k) u ⟨w.1, hSC_sub w.2⟩ *
            uniformizedMatrix b m S Λ ⟨w.1, hSC_sub w.2⟩ v := by
        have h1 : (∑ w : S, (uniformizedMatrix b m S Λ ^ k) u w *
            uniformizedMatrix b m S Λ w v) =
            ∑ w : S, if w.1 ∈ C then (uniformizedMatrix b m S Λ ^ k) u w *
              uniformizedMatrix b m S Λ w v else 0 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [ih u huC w]
          split_ifs with hwC
          · rfl
          · simp
        rw [h1, ← Finset.sum_filter]
        let e : SC ≃ Finset.univ.filter (fun w : S ↦ w.1 ∈ C) :=
          { toFun := fun w ↦ ⟨⟨w.1, hSC_sub w.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp w.2).2⟩⟩
            invFun := fun w ↦ ⟨w.1.1, Finset.mem_filter.mpr ⟨w.1.2, (Finset.mem_filter.mp w.2).2⟩⟩
            left_inv := fun w ↦ Subtype.ext rfl
            right_inv := fun w ↦ Subtype.ext (Subtype.ext rfl) }
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun w : S ↦ w.1 ∈ C))]
        exact (Equiv.sum_comp e (fun w ↦ (uniformizedMatrix b m S Λ ^ k) u w.1 *
          uniformizedMatrix b m S Λ w.1 v)).symm
      split_ifs with hvC
      · rw [hsum_split, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hwC := (Finset.mem_filter.mp w.2).2
        have hih' : (uniformizedMatrix b m S Λ ^ k) u ⟨w.1, hSC_sub w.2⟩ =
            (uniformizedMatrix b m SC Λ ^ k) ⟨u.1, Finset.mem_filter.mpr ⟨u.2, huC⟩⟩ w := by
          rw [ih u huC ⟨w.1, hSC_sub w.2⟩]
          split_ifs with hwC'
          · rfl
          · exact False.elim (hwC' hwC)
        rw [hih', ← uniformizedMatrix_le_of_subset hSC_sub Λ w
          ⟨v.1, Finset.mem_filter.mpr ⟨v.2, hvC⟩⟩]
      · rw [hsum_split]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hwC := (Finset.mem_filter.mp w.2).2
        have hne : (⟨w.1, hSC_sub w.2⟩ : S) ≠ v := fun h ↦ hvC (h ▸ hwC)
        rw [uniformizedMatrix_apply_ne b m S Λ hne, hclosed w.1 hwC v.1 v.2 hvC]
        ring
  split_ifs with hyC
  · by_cases hy : y ∈ S
    · have hySC : y ∈ SC := Finset.mem_filter.mpr ⟨hy, hyC⟩
      have hxSC : x ∈ SC := Finset.mem_filter.mpr ⟨hx, hxC⟩
      have h1 := hasSum_dirichletHeatKernel_uniformized hb hm S hΛ.ne' ht hx hy
      have h2 := hasSum_dirichletHeatKernel_uniformized hb hm SC hΛ.ne' ht hxSC hySC
      refine h1.unique (h2.congr_fun fun n ↦ ?_)
      have hpn' : (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ =
          (uniformizedMatrix b m SC Λ ^ n) ⟨x, hxSC⟩ ⟨y, hySC⟩ := by
        rw [hpow n ⟨x, hx⟩ hxC ⟨y, hy⟩]
        split_ifs with hyC'
        · rfl
        · exact False.elim (hyC' hyC)
      rw [hpn']
    · have hySC : y ∉ SC := fun h ↦ hy (hSC_sub h)
      rw [dirichletHeatKernel_of_notMem_right b m t x hy,
        dirichletHeatKernel_of_notMem_right b m t x hySC]
  · by_cases hy : y ∈ S
    · have h1 := hasSum_dirichletHeatKernel_uniformized hb hm S hΛ.ne' ht hx hy
      refine h1.unique ((hasSum_zero).congr_fun fun n ↦ ?_)
      have hpn' : (uniformizedMatrix b m S Λ ^ n) ⟨x, hx⟩ ⟨y, hy⟩ = 0 := by
        rw [hpow n ⟨x, hx⟩ hxC ⟨y, hy⟩]
        split_ifs with hyC'
        · exact False.elim (hyC hyC')
        · rfl
      rw [hpn', mul_zero, zero_div]
    · exact dirichletHeatKernel_of_notMem_right b m t x hy

private lemma subgraphMeanExitTime_compl_eq_componentCompl [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (K : Finset X) (C : (supportGraph b hb).ComponentCompl (K : Set X))
    {x : X} (hx : x ∈ subgraphInterior b C.supp) :
    subgraphMeanExitTime b m (K : Set X)ᶜ x =
      dirichletMeanExitTime b m (subgraphInterior b C.supp) x := by
  classical
  have hCint_eq : subgraphInterior b C.supp = subgraphInterior b (K : Set X)ᶜ ∩ C.supp := by
    ext y
    constructor
    · intro hy
      have hyW : y ∈ subgraphInterior b (K : Set X)ᶜ := by
        rw [subgraphInterior_compl_eq_iUnion_componentCompl hb K]
        exact Set.mem_iUnion.mpr ⟨C, hy⟩
      exact ⟨hyW, subgraphInterior_subset b C.supp hy⟩
    · rintro ⟨hyW, hyC⟩
      rw [subgraphInterior_compl_eq_iUnion_componentCompl hb K, Set.mem_iUnion] at hyW
      obtain ⟨C', hyC'⟩ := hyW
      have hCC' : C = C' := by
        by_contra hne
        exact Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne) hyC
          (subgraphInterior_subset b C'.supp hyC')
      exact hCC' ▸ hyC'
  have hxW : x ∈ subgraphInterior b (K : Set X)ᶜ := (hCint_eq ▸ hx).1
  have hKint_eq : ∀ S : Finset X, (S : Set X) ⊆ subgraphInterior b (K : Set X)ᶜ →
      x ∈ S → dirichletMeanExitTimeFin b m S x =
        dirichletMeanExitTimeFin b m (S.filter (· ∈ C.supp)) x := by
    intro S hSW hxS
    have hclosed : ∀ a ∈ C.supp, ∀ z ∈ S, z ∉ C.supp → b a z = 0 := by
      intro a haC z hz hznot
      by_cases haS : a ∈ S
      · have ha_int : a ∈ subgraphInterior b C.supp := hCint_eq ▸ ⟨hSW haS, haC⟩
        rw [hb.symm]
        exact ((mem_subgraphInterior_iff b C.supp a).mp ha_int).2 z hznot
      · by_contra hne
        have hadj : (supportGraph b hb).Adj a z := lt_of_le_of_ne (hb.nonneg a z) (Ne.symm hne)
        have hzK : z ∉ (K : Set X) := subgraphInterior_subset b (K : Set X)ᶜ (hSW hz)
        exact hznot (SimpleGraph.ComponentCompl.mem_of_adj a z haC hzK hadj)
    have hker : ∀ y : X, dirichletGreenKernelFin b m S x y =
        if y ∈ C.supp then dirichletGreenKernelFin b m (S.filter (· ∈ C.supp)) x y else 0 := by
      intro y
      have hheat : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (dirichletHeatKernel b m S t x y) =
          if y ∈ C.supp then
            ENNReal.ofReal (dirichletHeatKernel b m (S.filter (· ∈ C.supp)) t x y)
          else 0 := by
        intro t ht
        rw [dirichletHeatKernel_eq_filter_of_closed hb hm C.supp hclosed (le_of_lt ht) hxS
          (subgraphInterior_subset b C.supp hx)]
        split_ifs <;> simp
      split_ifs with hyC
      · rw [dirichletGreenKernelFin_def, dirichletGreenKernelFin_def]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have := hheat t ht; rwa [ite_eq_left_iff.mpr fun h ↦ absurd hyC h] at this
      · rw [dirichletGreenKernelFin_def]
        have hz_fn : ∀ t ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (dirichletHeatKernel b m S t x y) = 0 := fun t ht ↦ by
          have := hheat t ht; rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hyC] at this
        rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hz_fn,
          MeasureTheory.lintegral_zero]
    rw [dirichletMeanExitTimeFin_def, dirichletMeanExitTimeFin_def]
    have hmul : ∀ y : X, dirichletGreenKernelFin b m S x y * ENNReal.ofReal (m y) =
        if y ∈ C.supp then
          dirichletGreenKernelFin b m (S.filter (· ∈ C.supp)) x y * ENNReal.ofReal (m y)
        else 0 := fun y ↦ by
      rw [hker y]
      split_ifs <;> simp
    simp_rw [hmul]
    rw [Finset.sum_filter]
  have hle : subgraphMeanExitTime b m (K : Set X)ᶜ x ≤
      dirichletMeanExitTime b m (subgraphInterior b C.supp) x := by
    obtain ⟨S, hmono, huniv, _⟩ := exists_exiting_exhaustion_subset hb hfin hconn
      (U := subgraphInterior b (K : Set X)ᶜ) (Or.inr ‹Infinite X›)
    rw [subgraphMeanExitTime_eq_iSup_of_exhaustion hb hm hmono huniv x]
    refine iSup_le fun n ↦ ?_
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp (huniv ▸ hxW)
    let k := max n N
    have hSkW : (S k : Set X) ⊆ subgraphInterior b (K : Set X)ᶜ := by
      rw [← huniv]; exact Set.subset_iUnion (fun j ↦ (S j : Set X)) k
    have hSkC : ((S k).filter (· ∈ C.supp) : Set X) ⊆ subgraphInterior b C.supp := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      exact hCint_eq ▸ ⟨hSkW hz.1, hz.2⟩
    calc dirichletMeanExitTimeFin b m (S n) x
        ≤ dirichletMeanExitTimeFin b m (S k) x :=
          dirichletMeanExitTimeFin_mono hb hm (hmono (le_max_left n N)) x
      _ = dirichletMeanExitTimeFin b m ((S k).filter (· ∈ C.supp)) x :=
          hKint_eq (S k) hSkW (hmono (le_max_right n N) hN)
      _ ≤ dirichletMeanExitTime b m (subgraphInterior b C.supp) x :=
          dirichletMeanExitTimeFin_le_dirichletMeanExitTime hb hm hSkC x
  have hge : dirichletMeanExitTime b m (subgraphInterior b C.supp) x ≤
      subgraphMeanExitTime b m (K : Set X)ᶜ x :=
    dirichletMeanExitTime_mono hb hm (hCint_eq ▸ Set.inter_subset_left) x
  exact le_antisymm hle hge

private lemma isDirichletL1Liouville_subgraphClosure_mono [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ z, 0 < m z) (hnp : IsNonParabolic b m) (hliouv : IsL1Liouville b m)
    {K L : Finset X} (hKL : K ⊆ L) {C : (supportGraph b hb).ComponentCompl (L : Set X)}
    (hDL : IsDirichletL1Liouville b m (subgraphClosure b C.supp)) :
    IsDirichletL1Liouville b m (subgraphClosure b (C.hom hKL).supp) := by
  by_cases hW : subgraphClosure b (C.hom hKL).supp = Set.univ
  · rw [hW]
    exact isDirichletL1Liouville_univ_of_isL1Liouville hb hfin hconn hm hnp hliouv
  by_contra hnot
  obtain ⟨y₀, hy₀_int, hy₀_lt⟩ :=
    (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top hb hfin hconn hm hW).mp hnot
  have hC_sub : subgraphClosure b C.supp ⊆ subgraphClosure b (C.hom hKL).supp :=
    subgraphClosure_mono b (C.subset_hom hKL)
  have hDconn : ((supportGraph b hb).induce
      (subgraphInterior b (subgraphClosure b (C.hom hKL).supp))).Connected :=
    connected_induce_subgraphInterior_subgraphClosure hb
      (connected_induce_componentCompl (C.hom hKL))
  have hcompl_ne : (subgraphInterior b (subgraphClosure b (C.hom hKL).supp))ᶜ.Nonempty := by
    obtain ⟨z₀, hz₀⟩ : ((subgraphClosure b (C.hom hKL).supp)ᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      exact hW hempty
    exact ⟨z₀, fun h ↦ hz₀ (subgraphInterior_subset b _ h)⟩
  obtain ⟨v, hv⟩ := C.nonempty
  have hv_int_C : v ∈ subgraphInterior b (subgraphClosure b C.supp) :=
    subset_subgraphInterior_subgraphClosure hb C.supp hv
  have hv_int_D : v ∈ subgraphInterior b (subgraphClosure b (C.hom hKL).supp) :=
    subgraphInterior_mono b hC_sub hv_int_C
  have hv_lt_D : subgraphMeanExitTime b m (subgraphClosure b (C.hom hKL).supp) v < ⊤ :=
    forall_dirichletMeanExitTime_lt_top_of_exists hb hfin hm hconn hDconn (Or.inl hcompl_ne)
      ⟨y₀, hy₀_int, hy₀_lt⟩ v hv_int_D
  have hv_lt_C : subgraphMeanExitTime b m (subgraphClosure b C.supp) v < ⊤ :=
    lt_of_le_of_lt (subgraphMeanExitTime_mono hb hm hC_sub v) hv_lt_D
  have hWC : subgraphClosure b C.supp ≠ Set.univ := fun h ↦
    hW (Set.univ_subset_iff.mp (h ▸ hC_sub))
  exact (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top hb hfin hconn hm hWC).mpr
    ⟨v, hv_int_C, hv_lt_C⟩ hDL

/-- **Theorem 5.6 (Part 2)**: A non-parabolic connected locally finite weighted graph
$G = (V, b, m)$ is $L^1$-Liouville if and only if at least one of its ends is
$\mathcal{D}$-$L^1$-Liouville. -/
theorem isL1Liouville_iff_exists_isEndDirichletL1Liouville
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ z, 0 < m z)
    (hnp : IsNonParabolic b m) :
    IsL1Liouville b m ↔ ∃ e : (supportGraph b hb).end, IsEndDirichletL1Liouville b hb m e := by
  classical
  have : Infinite X := infinite_of_isNonParabolic hb hfin hconn hm hnp
  constructor
  · intro hliouv
    by_contra hno_end
    push Not at hno_end
    obtain ⟨x₀⟩ := hconn.nonempty
    let Kseq : ℕ → Finset X := fun r ↦ (finite_graphBall hb hfin hconn x₀ (r + 1)).toFinset
    have hKseq_mono : Monotone Kseq := fun a c hac z hz ↦
      (finite_graphBall hb hfin hconn x₀ (c + 1)).mem_toFinset.mpr
        (graphBall_mono hb x₀ (Nat.add_le_add_right hac 1)
          ((finite_graphBall hb hfin hconn x₀ (a + 1)).mem_toFinset.mp hz))
    have hKseq_univ : ∀ K : Finset X, ∃ r : ℕ, K ⊆ Kseq r := by
      intro K
      let R : ℕ := (K.image fun z ↦ (supportGraph b hb).dist x₀ z).sup id
      refine ⟨R, fun z hz ↦ (finite_graphBall hb hfin hconn x₀ (R + 1)).mem_toFinset.mpr ?_⟩
      rw [mem_graphBall_iff]
      have hle : (supportGraph b hb).dist x₀ z ≤ R := Finset.le_sup (f := id)
        (Finset.mem_image_of_mem (fun w : X ↦ (supportGraph b hb).dist x₀ w) hz)
      omega
    have hx₀_not_clos : ∀ (r : ℕ) (C : (supportGraph b hb).ComponentCompl (Kseq r : Set X)),
        x₀ ∉ subgraphClosure b C.supp := by
      intro r C hx₀_mem
      have hC_dist : ∀ y ∈ C.supp, r + 2 ≤ (supportGraph b hb).dist x₀ y := fun y hy ↦ by
        have hynot : y ∉ (Kseq r : Set X) := SimpleGraph.ComponentCompl.notMem_of_mem hy
        rw [Finset.mem_coe, (finite_graphBall hb hfin hconn x₀ (r + 1)).mem_toFinset,
          mem_graphBall_iff, not_le] at hynot
        exact hynot
      rcases (mem_subgraphClosure_iff b C.supp x₀).mp hx₀_mem with hx₀C | ⟨y, hyC, hne⟩
      · have := hC_dist x₀ hx₀C
        rw [SimpleGraph.dist_self] at this
        omega
      · have hadj : (supportGraph b hb).Adj y x₀ := lt_of_le_of_ne (hb.nonneg y x₀) (Ne.symm hne)
        have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
        have hy_dist := hC_dist y hyC
        rw [SimpleGraph.dist_self] at htri
        omega
    let GoodComp : ℕ → Type _ := fun r ↦
      {C : (supportGraph b hb).ComponentCompl (Kseq r : Set X) //
        C.supp.Infinite ∧ IsDirichletL1Liouville b m (subgraphClosure b C.supp)}
    have hGood_fin : ∀ r : ℕ, Finite (GoodComp r) := fun r ↦ by
      have : Finite ((supportGraph b hb).ComponentCompl (Kseq r : Set X)) :=
        finite_componentCompl hb hfin hconn (Kseq r)
      exact Subtype.finite
    have hGood_exists : ∃ r : ℕ, IsEmpty (GoodComp r) := by
      by_contra hnonempty_all
      push Not at hnonempty_all
      have hfin_inst : ∀ r : ℕᵒᵖ, Finite (GoodComp r.unop) := fun r ↦ hGood_fin r.unop
      have hne_inst : ∀ r : ℕᵒᵖ, Nonempty (GoodComp r.unop) := fun r ↦ hnonempty_all r.unop
      let F : CategoryTheory.Functor ℕᵒᵖ (Type _) :=
        { obj := fun r ↦ GoodComp r.unop
          map := fun f ↦ TypeCat.ofHom (fun C : GoodComp _ ↦
            ⟨C.1.hom (Finset.coe_subset.mpr (hKseq_mono (CategoryTheory.le_of_op_hom f))),
              C.1.hom_infinite (Finset.coe_subset.mpr (hKseq_mono (CategoryTheory.le_of_op_hom f)))
                C.2.1,
              isDirichletL1Liouville_subgraphClosure_mono hb hfin hconn hm hnp hliouv
                (hKseq_mono (CategoryTheory.le_of_op_hom f)) C.2.2⟩)
          map_id := fun _ ↦
            CategoryTheory.ConcreteCategory.hom_ext _ _ fun C ↦
              Subtype.ext (SimpleGraph.ComponentCompl.hom_refl C.1)
          map_comp := fun f g ↦
            CategoryTheory.ConcreteCategory.hom_ext _ _ fun C ↦
              Subtype.ext (SimpleGraph.ComponentCompl.hom_trans C.1
                (Finset.coe_subset.mpr (hKseq_mono (CategoryTheory.le_of_op_hom f)))
                (Finset.coe_subset.mpr (hKseq_mono (CategoryTheory.le_of_op_hom g)))) }
      obtain ⟨sec, hsec⟩ := nonempty_sections_of_finite_inverse_system F
      let rOf : Finset X → ℕ := fun K ↦ (hKseq_univ K).choose
      have hrOf_spec : ∀ K : Finset X, K ⊆ Kseq (rOf K) := fun K ↦ (hKseq_univ K).choose_spec
      have hsec_eq : ∀ {a c : ℕ} (hac : a ≤ c),
          (sec (Opposite.op c)).1.hom (Finset.coe_subset.mpr (hKseq_mono hac)) =
            (sec (Opposite.op a)).1 := fun {a c} hac ↦
        congrArg Subtype.val (hsec (CategoryTheory.opHomOfLE hac))
      let eval : ∀ K : (Finset X)ᵒᵖ, (supportGraph b hb).componentComplFunctor.obj K :=
        fun K ↦ (sec (Opposite.op (rOf K.unop))).1.hom
          (Finset.coe_subset.mpr (hrOf_spec K.unop))
      have heval_compat : ∀ {K L : (Finset X)ᵒᵖ} (f : K ⟶ L),
          (supportGraph b hb).componentComplFunctor.map f (eval K) = eval L := by
        intro K L f
        have hLK : L.unop ⊆ K.unop := CategoryTheory.le_of_op_hom f
        let M : ℕ := max (rOf K.unop) (rOf L.unop)
        have hKM : rOf K.unop ≤ M := le_max_left _ _
        have hLM : rOf L.unop ≤ M := le_max_right _ _
        have h1 : (sec (Opposite.op M)).1.hom
            (Finset.coe_subset.mpr (hKseq_mono hKM)) = (sec (Opposite.op (rOf K.unop))).1 :=
          hsec_eq hKM
        have h2 : (sec (Opposite.op M)).1.hom
            (Finset.coe_subset.mpr (hKseq_mono hLM)) = (sec (Opposite.op (rOf L.unop))).1 :=
          hsec_eq hLM
        change ((sec (Opposite.op (rOf K.unop))).1.hom
          (Finset.coe_subset.mpr (hrOf_spec K.unop))).hom
          (Finset.coe_subset.mpr hLK) =
          (sec (Opposite.op (rOf L.unop))).1.hom (Finset.coe_subset.mpr (hrOf_spec L.unop))
        rw [← h1, ← h2, ← SimpleGraph.ComponentCompl.hom_trans,
          ← SimpleGraph.ComponentCompl.hom_trans, ← SimpleGraph.ComponentCompl.hom_trans]
      let e : (supportGraph b hb).end := ⟨eval, heval_compat⟩
      have he_not := hno_end e
      rw [isEndDirichletL1Liouville_iff] at he_not
      push Not at he_not
      obtain ⟨K, _, hnotDL⟩ := he_not
      have hC_eq : (e.val (Opposite.op K) :
          (supportGraph b hb).ComponentCompl (K : Set X)) =
          (sec (Opposite.op (rOf K))).1.hom (Finset.coe_subset.mpr (hrOf_spec K)) := rfl
      have hDL_eK :
          IsDirichletL1Liouville b m (subgraphClosure b (e.val (Opposite.op K)).supp) := by
        rw [hC_eq]
        exact isDirichletL1Liouville_subgraphClosure_mono hb hfin hconn hm hnp hliouv
          (hrOf_spec K) (sec (Opposite.op (rOf K))).2.2
      exact hnotDL hDL_eK
    obtain ⟨R, hR_empty⟩ := hGood_exists
    have hW_fin : ((Kseq R : Set X)ᶜ)ᶜ.Finite := by rw [compl_compl]; exact (Kseq R).finite_toSet
    obtain ⟨x, hx_int, hx_top⟩ :=
      exists_subgraphMeanExitTime_eq_top_of_isL1Liouville_of_finite_compl
        hb hfin hconn hm hnp hliouv hW_fin
    rw [subgraphInterior_compl_eq_iUnion_componentCompl hb (Kseq R), Set.mem_iUnion] at hx_int
    obtain ⟨C₀, hxC₀⟩ := hx_int
    have hE_C₀ : dirichletMeanExitTime b m (subgraphInterior b C₀.supp) x = ⊤ := by
      rw [← subgraphMeanExitTime_compl_eq_componentCompl hb hfin hconn hm (Kseq R) C₀ hxC₀]
      exact hx_top
    have hC₀_inf : C₀.supp.Infinite := by
      by_contra hfinC
      rw [Set.not_infinite] at hfinC
      have hCint_fin : (subgraphInterior b C₀.supp).Finite :=
        hfinC.subset (subgraphInterior_subset b C₀.supp)
      have hexit : ExitsFinset b hb hCint_fin.toFinset :=
        ExitsFinset.of_connected_of_infinite hconn hCint_fin.toFinset
      have hlt : dirichletMeanExitTime b m (subgraphInterior b C₀.supp) x < ⊤ := by
        let S : ℕ → Finset X := fun _ ↦ hCint_fin.toFinset
        rw [dirichletMeanExitTime_eq_iSup_of_exhaustion hb hm (S := S) (fun _ _ _ ↦ le_rfl)
          (by ext z; simp [S]) x]
        exact lt_of_le_of_lt (iSup_le fun _ ↦ le_rfl)
          (dirichletMeanExitTimeFin_lt_top hb hfin hm hexit x)
      exact hlt.ne hE_C₀
    have hclos_top : subgraphMeanExitTime b m (subgraphClosure b C₀.supp) x = ⊤ := by
      have hsub : subgraphInterior b C₀.supp ⊆ subgraphInterior b (subgraphClosure b C₀.supp) :=
        subgraphInterior_mono b (subset_subgraphClosure b C₀.supp)
      exact top_le_iff.mp (hE_C₀ ▸ dirichletMeanExitTime_mono hb hm hsub x)
    have hDL_C₀ : IsDirichletL1Liouville b m (subgraphClosure b C₀.supp) := by
      by_contra hnotDL
      have hWne : subgraphClosure b C₀.supp ≠ Set.univ := fun h ↦
        hx₀_not_clos R C₀ (h ▸ Set.mem_univ x₀)
      obtain ⟨y, hy_int, hy_lt⟩ :=
        (not_isDirichletL1Liouville_iff_exists_subgraphMeanExitTime_lt_top hb hfin hconn hm hWne).mp
          hnotDL
      have hDconn : ((supportGraph b hb).induce
          (subgraphInterior b (subgraphClosure b C₀.supp))).Connected :=
        connected_induce_subgraphInterior_subgraphClosure hb (connected_induce_componentCompl C₀)
      have hcompl_ne : (subgraphInterior b (subgraphClosure b C₀.supp))ᶜ.Nonempty :=
        ⟨x₀, fun h ↦ hx₀_not_clos R C₀ (subgraphInterior_subset b _ h)⟩
      have hx_int_clos : x ∈ subgraphInterior b (subgraphClosure b C₀.supp) :=
        subgraphInterior_mono b (subset_subgraphClosure b C₀.supp) hxC₀
      have hlt : subgraphMeanExitTime b m (subgraphClosure b C₀.supp) x < ⊤ :=
        forall_dirichletMeanExitTime_lt_top_of_exists hb hfin hm hconn hDconn (Or.inl hcompl_ne)
          ⟨y, hy_int, hy_lt⟩ x hx_int_clos
      exact hlt.ne hclos_top
    exact hR_empty.false ⟨C₀, hC₀_inf, hDL_C₀⟩
  · rintro ⟨e, he⟩
    obtain ⟨x₀⟩ := hconn.nonempty
    have hKne : ({x₀} : Finset X).Nonempty := Finset.singleton_nonempty x₀
    let C : (supportGraph b hb).ComponentCompl (({x₀} : Finset X) : Set X) :=
      e.val (Opposite.op {x₀})
    have hDL := he {x₀} hKne
    have hne_int : (subgraphInterior b (subgraphClosure b C.supp)).Nonempty := by
      obtain ⟨v, hv⟩ := C.nonempty
      exact ⟨v, subset_subgraphInterior_subgraphClosure hb C.supp hv⟩
    exact isL1Liouville_of_isDirichletL1Liouville hb hfin hconn hm hne_int hDL

end Theorem56

end Papers.arxiv_2305_01300
