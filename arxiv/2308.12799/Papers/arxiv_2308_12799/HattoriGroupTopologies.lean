module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, "On $\pi$-compatible
   topologies and their special cases", arXiv:2308.12799, https://arxiv.org/abs/2308.12799v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12799.AlmostTopologicalGroups

/-!
# Hattori Topologies on Almost Topological Groups (`arXiv:2308.12799`, Section 5.4)

This module formalizes Section 5.4 of Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and
their special cases"* (`arXiv:2308.12799v1`), constructing the Hattori topology $\tau(A)$ and
Hattori space $H(A, G)$ associated to any subset $A \subseteq G$ of an almost topological group
$(G, \tau, \gamma, \beta_e)$ and characterizing topology inclusion and admissible extensions among
these spaces.

## Main declarations

- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.gamma_hasBasis_mul_inv`:
  characterization of $\{U U^{-1} \mid U \in \beta_e\}$ as a local base at $e$ in $(G, \gamma)$
  when $(G, \tau)$ is non-discrete (`main.tex:585`).
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology`,
  `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology_hasBasis_nhds`,
  `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology_empty`,
  `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology_univ`,
  `Papers.arxiv_2308_12799.discrete_almostTopologicalGroup_hattori_univ_counterexample`:
  Theorem 5.16 (`main.tex:591-593`) constructing $H(A, G) = (G, \tau(A))$ and identifying the
  endpoint spaces $H(\emptyset, G) = (G, \tau)$ and $H(G, G) = (G, \gamma)$ (with a discrete
  counterexample showing non-discreteness is required for $H(G, G) = (G, \gamma)$).
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology_le_iff`:
  Proposition 5.17 (`\label{implication}`, `main.tex:596-600`) showing
  $\tau(A) \subseteq \tau(B) \iff B \subseteq A$ when $(G, \tau)$ is not a topological group.
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.hattoriTopology_admissible_iff`:
  Proposition 5.18 (`main.tex:603-608`) showing $\tau(A)$ is an admissible extension of $\tau(B)$
  iff $A \subseteq B$ when $(G, \tau)$ is not a topological group.

## Source correspondence

- Paper: Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and their special cases"*,
  `arXiv:2308.12799v1`, Section 5.4.
- Section 5.4 local base note (`main.tex:585`):
  `AlmostTopologicalGroupStructure.gamma_hasBasis_mul_inv`.
- Theorem 5.16 & endpoint remark (`main.tex:591-593`):
  `AlmostTopologicalGroupStructure.hattoriTopology`,
  `AlmostTopologicalGroupStructure.hattoriTopology_hasBasis_nhds`,
  `AlmostTopologicalGroupStructure.hattoriTopology_empty`,
  `AlmostTopologicalGroupStructure.hattoriTopology_univ`,
  `discrete_almostTopologicalGroup_hattori_univ_counterexample`.
- Proposition 5.17 (`\label{implication}`, `main.tex:596-600`):
  `AlmostTopologicalGroupStructure.hattoriTopology_le_iff`.
- Proposition 5.18 (`main.tex:603-608`):
  `AlmostTopologicalGroupStructure.hattoriTopology_admissible_iff`.

## Formalization Notes

- `main.tex:585` and `main.tex:593` omit the non-discreteness condition on $(G, \tau)$ needed for
  $\{U U^{-1} \mid U \in \beta_e\}$ to be a local base at $e$ in $(G, \gamma)$ and for
  $H(G, G) = (G, \gamma)$ (witnessed by
  `discrete_almostTopologicalGroup_hattori_univ_counterexample` and repaired by
  `AlmostTopologicalGroupStructure.gamma_hasBasis_mul_inv` and
  `AlmostTopologicalGroupStructure.hattoriTopology_univ`; see `README.md#formalization-notes`).
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2308_12799

section Helpers

private lemma cont_mul_g {α M : Type*} (tα : TopologicalSpace α) (tM : TopologicalSpace M)
    [Mul M] (hm : @ContinuousMul M tM _) {f g : α → M} (hf : @Continuous α M tα tM f)
    (hg : @Continuous α M tα tM g) :
    @Continuous α M tα tM (fun x ↦ f x * g x) := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace M := tM
  exact hf.mul hg

private lemma cont_inv_g {α G : Type*} (tα : TopologicalSpace α) (tG : TopologicalSpace G)
    [Group G] (hg : @IsTopologicalGroup G tG _) {f : α → G} (hf : @Continuous α G tα tG f) :
    @Continuous α G tα tG (fun x ↦ (f x)⁻¹) := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace G := tG
  exact hf.inv

private lemma isOpen_mem_nhds_g {α : Type*} (tα : TopologicalSpace α) {s : Set α}
    (hs : @IsOpen α tα s) {a : α} (ha : a ∈ s) :
    s ∈ @nhds α tα a := by
  let _ : TopologicalSpace α := tα
  exact hs.mem_nhds ha

private lemma cont_preimage_mem_nhds_g {α β : Type*} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) {f : α → β} (hf : @Continuous α β tα tβ f) {a : α} {s : Set β}
    (hs : s ∈ @nhds β tβ (f a)) :
    f ⁻¹' s ∈ @nhds α tα a := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace β := tβ
  exact hf.continuousAt.preimage_mem_nhds hs

private lemma sepMul_of_continuousMul_g {G : Type*} [Group G] {τ : TopologicalSpace G}
    (h : @ContinuousMul G τ _) : @SeparatelyContinuousMul G τ _ := by
  let _ : TopologicalSpace G := τ
  infer_instance

end Helpers

section HattoriTopologiesSection54

variable {G : Type*} [Group G]

/-- **Section 5.4** (`main.tex`, line 585): if `(G, τ, γ, β₁)` is a non-discrete almost
topological group, then `{U * U⁻¹ | U ∈ β₁}` is a neighborhood basis at `1` in `(G, γ)`. -/
theorem AlmostTopologicalGroupStructure.gamma_hasBasis_mul_inv
    (s : AlmostTopologicalGroupStructure G) (hnd : ¬@DiscreteTopology G s.tau) :
    (@nhds G s.gamma 1).HasBasis (· ∈ s.betaOne) (fun U ↦ U * U⁻¹) := by
  rw [Filter.hasBasis_iff]
  intro W
  constructor
  · intro hW
    let tprod : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G s.gamma s.gamma
    have hdiv_cont : @Continuous (G × G) G tprod s.gamma (fun p ↦ p.1 * p.2⁻¹) :=
      cont_mul_g tprod s.gamma s.isTopologicalGroup_gamma.toContinuousMul
        (@continuous_fst G G s.gamma s.gamma)
        (cont_inv_g tprod s.gamma s.isTopologicalGroup_gamma (@continuous_snd G G s.gamma s.gamma))
    have hpre :
        (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W ∈ @nhds (G × G) tprod (1, 1) :=
      cont_preimage_mem_nhds_g tprod s.gamma hdiv_cont (by simpa using hW)
    rw [@nhds_prod_eq G G s.gamma s.gamma, Filter.mem_prod_iff] at hpre
    obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hpre
    have hV_tau : V₁ ∩ V₂ ∈ @nhds G s.tau 1 :=
      (@nhds_mono G s.tau s.gamma 1 s.tau_le_gamma) (Filter.inter_mem hV₁ hV₂)
    obtain ⟨U, hU_beta, hU_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hV_tau
    refine ⟨U, hU_beta, ?_⟩
    rintro _ ⟨u, huU, v', hv', rfl⟩
    have hvU : v'⁻¹ ∈ U := by simpa using hv'
    have hmem : (u, v'⁻¹) ∈ (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W :=
      hV_sub (Set.mk_mem_prod (hU_sub huU).1 (hU_sub hvU).2)
    simpa [inv_inv] using hmem
  · rintro ⟨U, hU_beta, hU_sub⟩
    obtain ⟨a, haU, ha1⟩ := s.sdiff_one_nonempty hnd hU_beta
    let N : Set G := (fun u ↦ u * a⁻¹) '' (U \ {1})
    have hN_open : @IsOpen G s.gamma N :=
      @isOpenMap_mul_right G s.gamma _
        (sepMul_of_continuousMul_g s.isTopologicalGroup_gamma.toContinuousMul) a⁻¹
        _ (s.isOpen_gamma_sdiff_one U hU_beta)
    have h1N : (1 : G) ∈ N := ⟨a, ⟨haU, ha1⟩, mul_inv_cancel a⟩
    have hN_sub : N ⊆ U * U⁻¹ := by
      rintro _ ⟨u, ⟨huU, _⟩, rfl⟩
      exact ⟨u, huU, a⁻¹, by simpa using haU, rfl⟩
    exact @Filter.mem_of_superset G (@nhds G s.gamma 1) N W
      (isOpen_mem_nhds_g s.gamma hN_open h1N) (hN_sub.trans hU_sub)

/-- Basic neighborhood of `x ∈ G` indexed by `U ∈ s.betaOne` for the Hattori topology `τ(A)`:
`(U * U⁻¹) * {x}` if `x ∈ A`, and `U * {x}` if `x ∉ A`. -/
noncomputable def AlmostTopologicalGroupStructure.hattoriBasicSet
    (_s : AlmostTopologicalGroupStructure G) (A : Set G) (x : G) (U : Set G) : Set G :=
  by classical exact if x ∈ A then (U * U⁻¹) * {x} else U * {x}

/-- Candidate neighborhood filter at `x ∈ G` for the Hattori topology `τ(A)`. -/
noncomputable def AlmostTopologicalGroupStructure.hattoriNhds
    (s : AlmostTopologicalGroupStructure G) (A : Set G) (x : G) : Filter G :=
  ⨅ U ∈ s.betaOne, 𝓟 (s.hattoriBasicSet A x U)

private lemma AlmostTopologicalGroupStructure.hattoriBasicSet_of_mem
    (_s : AlmostTopologicalGroupStructure G) {A : Set G} {x : G} (hx : x ∈ A) (U : Set G) :
    _s.hattoriBasicSet A x U = (U * U⁻¹) * {x} := by
  classical
  simp only [AlmostTopologicalGroupStructure.hattoriBasicSet,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private lemma AlmostTopologicalGroupStructure.hattoriBasicSet_of_notMem
    (_s : AlmostTopologicalGroupStructure G) {A : Set G} {x : G} (hx : x ∉ A) (U : Set G) :
    _s.hattoriBasicSet A x U = U * {x} := by
  classical
  simp only [AlmostTopologicalGroupStructure.hattoriBasicSet,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

private lemma AlmostTopologicalGroupStructure.betaOne_nonempty
    (s : AlmostTopologicalGroupStructure G) :
    s.betaOne.Nonempty := by
  obtain ⟨U, hU, _⟩ := s.hasBasis_nhds_one.mem_iff.mp Filter.univ_mem
  exact ⟨U, hU⟩

private lemma AlmostTopologicalGroupStructure.one_mem_of_mem_betaOne
    (s : AlmostTopologicalGroupStructure G) {U : Set G} (hU : U ∈ s.betaOne) :
    (1 : G) ∈ U :=
  @mem_of_mem_nhds G s.tau 1 U (s.hasBasis_nhds_one.mem_of_mem hU)

private lemma AlmostTopologicalGroupStructure.hattoriBasicSet_mono
    (s : AlmostTopologicalGroupStructure G) (A : Set G) (x : G) {U₁ U₂ : Set G}
    (hsub : U₁ ⊆ U₂) :
    s.hattoriBasicSet A x U₁ ⊆ s.hattoriBasicSet A x U₂ := by
  by_cases hxA : x ∈ A
  · rw [s.hattoriBasicSet_of_mem hxA, s.hattoriBasicSet_of_mem hxA]
    exact Set.mul_subset_mul_right (Set.mul_subset_mul hsub (Set.inv_subset_inv.mpr hsub))
  · rw [s.hattoriBasicSet_of_notMem hxA, s.hattoriBasicSet_of_notMem hxA]
    exact Set.mul_subset_mul_right hsub

private lemma AlmostTopologicalGroupStructure.hattoriNhds_hasBasis
    (s : AlmostTopologicalGroupStructure G) (A : Set G) (x : G) :
    (s.hattoriNhds A x).HasBasis (· ∈ s.betaOne) (s.hattoriBasicSet A x) := by
  refine Filter.hasBasis_biInf_principal ?_ s.betaOne_nonempty
  intro U₁ hU₁ U₂ hU₂
  have hinter : U₁ ∩ U₂ ∈ @nhds G s.tau 1 :=
    Filter.inter_mem (s.hasBasis_nhds_one.mem_of_mem hU₁) (s.hasBasis_nhds_one.mem_of_mem hU₂)
  obtain ⟨U₃, hU₃, hU₃_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hinter
  exact ⟨U₃, hU₃, s.hattoriBasicSet_mono A x (hU₃_sub.trans Set.inter_subset_left),
    s.hattoriBasicSet_mono A x (hU₃_sub.trans Set.inter_subset_right)⟩

private lemma AlmostTopologicalGroupStructure.exists_mul_subset_betaOne
    (s : AlmostTopologicalGroupStructure G) {U : Set G} (hU : U ∈ s.betaOne) :
    ∃ V ∈ s.betaOne, V * V ⊆ U := by
  let tprod : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G s.tau s.tau
  have hmul_cont : @Continuous (G × G) G tprod s.tau (fun p ↦ p.1 * p.2) :=
    s.continuousMul_tau.continuous_mul
  have hpre : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ @nhds (G × G) tprod (1, 1) :=
    cont_preimage_mem_nhds_g tprod s.tau hmul_cont
      (by simpa using s.hasBasis_nhds_one.mem_of_mem hU)
  rw [@nhds_prod_eq G G s.tau s.tau, Filter.mem_prod_iff] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hpre
  obtain ⟨V, hV_beta, hV_inter⟩ :=
    s.hasBasis_nhds_one.mem_iff.mp (Filter.inter_mem hV₁ hV₂)
  refine ⟨V, hV_beta, ?_⟩
  rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  exact hV_sub (Set.mk_mem_prod (hV_inter hv₁).1 (hV_inter hv₂).2)

private lemma AlmostTopologicalGroupStructure.exists_conj_subset_betaOne
    (s : AlmostTopologicalGroupStructure G) (g : G) {V : Set G} (hV : V ∈ s.betaOne) :
    ∃ W ∈ s.betaOne, ∀ w ∈ W, g * w * g⁻¹ ∈ V := by
  have hconj_cont : @Continuous G G s.tau s.tau (fun w ↦ g * w * g⁻¹) :=
    cont_mul_g s.tau s.tau s.continuousMul_tau
      (cont_mul_g s.tau s.tau s.continuousMul_tau
        (@continuous_const G G s.tau s.tau g) (@continuous_id G s.tau))
      (@continuous_const G G s.tau s.tau g⁻¹)
  have hpre : (fun w ↦ g * w * g⁻¹) ⁻¹' V ∈ @nhds G s.tau 1 :=
    cont_preimage_mem_nhds_g s.tau s.tau hconj_cont
      (by simpa using s.hasBasis_nhds_one.mem_of_mem hV)
  obtain ⟨W, hW_beta, hW_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hpre
  exact ⟨W, hW_beta, fun w hw ↦ hW_sub hw⟩

/-- **Theorem 5.16** (`\cite[Theorem 3.1]{CS}`): for any almost topological group structure `s` on
`G` and any `A : Set G`, `s.hattoriTopology A` is the topology on `G` whose neighborhood system at
each `x ∈ G` is generated by `s.hattoriBasicSet A x U` (`U ∈ s.betaOne`). -/
@[instance_reducible] noncomputable def AlmostTopologicalGroupStructure.hattoriTopology
    (s : AlmostTopologicalGroupStructure G) (A : Set G) : TopologicalSpace G :=
  TopologicalSpace.mkOfNhds (s.hattoriNhds A)

/-- At every `x ∈ G`, `@nhds G (s.hattoriTopology A) x` has basis `s.hattoriBasicSet A x U`
(`U ∈ s.betaOne`). -/
theorem AlmostTopologicalGroupStructure.hattoriTopology_hasBasis_nhds
    (s : AlmostTopologicalGroupStructure G) (A : Set G) (x : G) :
    (@nhds G (s.hattoriTopology A) x).HasBasis (· ∈ s.betaOne) (s.hattoriBasicSet A x) := by
  have hnhds : @nhds G (s.hattoriTopology A) x = s.hattoriNhds A x := by
    refine TopologicalSpace.nhds_mkOfNhds_of_hasBasis
      (s.hattoriNhds_hasBasis A)
      (fun z U hU ↦ ?_)
      (fun z U hU ↦ ?_) x
    · have h1U : (1 : G) ∈ U := s.one_mem_of_mem_betaOne hU
      by_cases hzA : z ∈ A
      · rw [s.hattoriBasicSet_of_mem hzA]
        exact ⟨1, ⟨1, h1U, 1, by simpa using h1U, by simp⟩, z, rfl, one_mul z⟩
      · rw [s.hattoriBasicSet_of_notMem hzA]
        exact ⟨1, h1U, z, rfl, one_mul z⟩
    · obtain ⟨V, hV, hVV⟩ := s.exists_mul_subset_betaOne hU
      rw [(s.hattoriNhds_hasBasis A z).eventually_iff]
      refine ⟨V, hV, fun y hy ↦ ?_⟩
      rw [(s.hattoriNhds_hasBasis A y).mem_iff]
      by_cases hzA : z ∈ A
      · rw [s.hattoriBasicSet_of_mem hzA] at hy ⊢
        obtain ⟨_, ⟨v₁, hv₁, v₂', hv₂', rfl⟩, z', hz', hy_eq⟩ := hy
        rw [Set.mem_singleton_iff.mp hz'] at hy_eq
        have hv₂ : v₂'⁻¹ ∈ V := by simpa using hv₂'
        obtain ⟨W₁, hW₁, hconj⟩ := s.exists_conj_subset_betaOne (v₂'⁻¹ * v₁⁻¹) hV
        obtain ⟨W, hW, hW_sub⟩ :=
          s.hasBasis_nhds_one.mem_iff.mp
            (Filter.inter_mem (s.hasBasis_nhds_one.mem_of_mem hV)
              (s.hasBasis_nhds_one.mem_of_mem hW₁))
        refine ⟨W, hW, ?_⟩
        have hWW_sub : (W * W⁻¹) * {v₁ * v₂' * z} ⊆ (U * U⁻¹) * {z} := by
          rintro _ ⟨_, ⟨w₁, hw₁, w₂', hw₂', rfl⟩, z', hz', rfl⟩
          have hw₂ : w₂'⁻¹ ∈ W := by simpa using hw₂'
          let u₁ : G := w₁ * v₁
          let u₂ : G := ((v₂'⁻¹ * v₁⁻¹) * w₂'⁻¹ * (v₂'⁻¹ * v₁⁻¹)⁻¹) * v₂'⁻¹
          have hu₁ : u₁ ∈ U := hVV ⟨w₁, (hW_sub hw₁).1, v₁, hv₁, rfl⟩
          have hu₂ : u₂ ∈ U := hVV ⟨_, hconj w₂'⁻¹ (hW_sub hw₂).2, v₂'⁻¹, hv₂, rfl⟩
          refine ⟨u₁ * u₂⁻¹, ⟨u₁, hu₁, u₂⁻¹, by simpa using hu₂, rfl⟩, z, rfl, ?_⟩
          rw [Set.mem_singleton_iff.mp hz']
          simp only [u₁, u₂, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
            mul_inv_cancel_left, mul_one]
        have hy_val : y = v₁ * v₂' * z := hy_eq.symm
        by_cases hyA : y ∈ A
        · rw [s.hattoriBasicSet_of_mem hyA, hy_val]
          exact hWW_sub
        · rw [s.hattoriBasicSet_of_notMem hyA, hy_val]
          rintro _ ⟨w, hw, z', hz', rfl⟩
          rw [Set.mem_singleton_iff.mp hz']
          exact hWW_sub ⟨w, ⟨w, hw, 1, by simpa using s.one_mem_of_mem_betaOne hW, by simp⟩,
            v₁ * v₂' * z, rfl, rfl⟩
      · rw [s.hattoriBasicSet_of_notMem hzA] at hy ⊢
        obtain ⟨v, hv, z', hz', hy_eq⟩ := hy
        rw [Set.mem_singleton_iff.mp hz'] at hy_eq
        have hy_val : y = v * z := hy_eq.symm
        by_cases hyA : y ∈ A
        · have hv1 : v ≠ 1 := fun hv1 ↦ hzA (by simpa [hy_val, hv1] using hyA)
          let tprod : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G s.gamma s.gamma
          have hdiv_cont : @Continuous (G × G) G tprod s.gamma (fun p ↦ p.1 * p.2⁻¹ * v) :=
            cont_mul_g tprod s.gamma s.isTopologicalGroup_gamma.toContinuousMul
              (cont_mul_g tprod s.gamma s.isTopologicalGroup_gamma.toContinuousMul
                (@continuous_fst G G s.gamma s.gamma)
                (cont_inv_g tprod s.gamma s.isTopologicalGroup_gamma
                  (@continuous_snd G G s.gamma s.gamma)))
              (@continuous_const (G × G) G tprod s.gamma v)
          have hv_nhds : V \ {1} ∈ @nhds G s.gamma v :=
            isOpen_mem_nhds_g s.gamma (s.isOpen_gamma_sdiff_one V hV) ⟨hv, hv1⟩
          have hpre :
              (fun p : G × G ↦ p.1 * p.2⁻¹ * v) ⁻¹' (V \ {1}) ∈ @nhds (G × G) tprod (1, 1) :=
            cont_preimage_mem_nhds_g tprod s.gamma hdiv_cont (by simpa using hv_nhds)
          rw [@nhds_prod_eq G G s.gamma s.gamma, Filter.mem_prod_iff] at hpre
          obtain ⟨N₁, hN₁, N₂, hN₂, hN_sub⟩ := hpre
          have hN_tau : N₁ ∩ N₂ ∈ @nhds G s.tau 1 :=
            (@nhds_mono G s.tau s.gamma 1 s.tau_le_gamma) (Filter.inter_mem hN₁ hN₂)
          obtain ⟨W, hW, hW_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hN_tau
          refine ⟨W, hW, ?_⟩
          rw [s.hattoriBasicSet_of_mem hyA, hy_val]
          rintro _ ⟨_, ⟨w₁, hw₁, w₂', hw₂', rfl⟩, z', hz', rfl⟩
          rw [Set.mem_singleton_iff.mp hz']
          have hw₂ : w₂'⁻¹ ∈ W := by simpa using hw₂'
          have hwv_V : w₁ * (w₂'⁻¹)⁻¹ * v ∈ V :=
            (hN_sub (Set.mk_mem_prod (hW_sub hw₁).1 (hW_sub hw₂).2)).1
          simp only [inv_inv] at hwv_V
          have hwv_U : w₁ * w₂' * v ∈ U := by
            simpa using hVV ⟨w₁ * w₂' * v, hwv_V, 1, s.one_mem_of_mem_betaOne hV, rfl⟩
          refine ⟨w₁ * w₂' * v, hwv_U, z, rfl, ?_⟩
          simp [mul_assoc]
        · refine ⟨V, hV, ?_⟩
          rw [s.hattoriBasicSet_of_notMem hyA, hy_val]
          rintro _ ⟨w, hw, z', hz', rfl⟩
          rw [Set.mem_singleton_iff.mp hz']
          refine ⟨w * v, hVV ⟨w, hw, v, hv, rfl⟩, z, rfl, ?_⟩
          simp [mul_assoc]
  rw [hnhds]
  exact s.hattoriNhds_hasBasis A x

private lemma AlmostTopologicalGroupStructure.hasBasis_nhds_mulRight
    (s : AlmostTopologicalGroupStructure G) {τ : TopologicalSpace G}
    (hsep : @SeparatelyContinuousMul G τ _) {f : Set G → Set G}
    (hf : (@nhds G τ 1).HasBasis (· ∈ s.betaOne) f) (x : G) :
    (@nhds G τ x).HasBasis (· ∈ s.betaOne) (fun U ↦ f U * {x}) := by
  have hmap : Filter.map (fun u ↦ u * x) (@nhds G τ 1) = @nhds G τ x := by
    have heq := @Homeomorph.map_nhds_eq G G τ τ (@Homeomorph.mulRight G τ _ hsep x) 1
    simpa using heq
  rw [← hmap]
  convert hf.map (fun u ↦ u * x) using 1
  ext U
  simp [Set.mul_singleton]

/-- **Theorem 5.16**: `H(∅, G) = (G, τ)`. -/
theorem AlmostTopologicalGroupStructure.hattoriTopology_empty
    (s : AlmostTopologicalGroupStructure G) :
    s.hattoriTopology ∅ = s.tau := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  refine (s.hattoriTopology_hasBasis_nhds ∅ x).eq_of_same_basis ?_
  convert s.hasBasis_nhds_mulRight (sepMul_of_continuousMul_g s.continuousMul_tau)
    s.hasBasis_nhds_one x using 2 with U
  exact s.hattoriBasicSet_of_notMem (Set.notMem_empty x) U

/-- **Theorem 5.16**: when `(G, τ)` is non-discrete, `H(G, G) = (G, γ)`. -/
theorem AlmostTopologicalGroupStructure.hattoriTopology_univ
    (s : AlmostTopologicalGroupStructure G) (hnd : ¬@DiscreteTopology G s.tau) :
    s.hattoriTopology Set.univ = s.gamma := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  refine (s.hattoriTopology_hasBasis_nhds Set.univ x).eq_of_same_basis ?_
  convert s.hasBasis_nhds_mulRight
    (sepMul_of_continuousMul_g s.isTopologicalGroup_gamma.toContinuousMul)
    (s.gamma_hasBasis_mul_inv hnd) x using 2 with U
  exact s.hattoriBasicSet_of_mem (Set.mem_univ x) U

/-- Counterexample showing non-discreteness is also necessary in `gamma_hasBasis_mul_inv` and
`hattoriTopology_univ` (`main.tex`, lines 585 and 593): for a discrete almost topological group on
`Multiplicative ℝ` with Euclidean `γ`, `{U * U⁻¹ | U ∈ s.betaOne}` is not a basis at `1` in
`(G, γ)` and `s.hattoriTopology Set.univ ≠ s.gamma`. -/
theorem discrete_almostTopologicalGroup_hattori_univ_counterexample :
    ∃ s : AlmostTopologicalGroupStructure (Multiplicative ℝ),
      @DiscreteTopology (Multiplicative ℝ) s.tau ∧
        ¬(@nhds (Multiplicative ℝ) s.gamma 1).HasBasis (· ∈ s.betaOne) (fun U ↦ U * U⁻¹) ∧
        s.hattoriTopology Set.univ ≠ s.gamma := by
  obtain ⟨s, hdisc, hnot_adm⟩ := discrete_almostTopologicalGroup_not_admissible_counterexample
  have h1_nhds_tau : ({1} : Set (Multiplicative ℝ)) ∈ @nhds (Multiplicative ℝ) s.tau 1 :=
    isOpen_mem_nhds_g s.tau (@isOpen_discrete _ s.tau hdisc _) rfl
  obtain ⟨U₀, hU₀_beta, hU₀_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp h1_nhds_tau
  dsimp only [id] at hU₀_sub
  have hmul_sub : (U₀ * U₀⁻¹) * {(1 : Multiplicative ℝ)} ⊆ {1} := by
    rintro _ ⟨_, ⟨u, hu, v', hv', rfl⟩, z, hz, rfl⟩
    dsimp only
    rw [Set.mem_singleton_iff.mp hz, mul_one]
    have hu1 : u = 1 := hU₀_sub hu
    have hvU : v'⁻¹ ∈ U₀ := by simpa using hv'
    have hv1 : v' = 1 := by simpa using congrArg Inv.inv (hU₀_sub hvU)
    simp [hu1, hv1]
  have adm_of_nhds_one :
      ({1} : Set (Multiplicative ℝ)) ∈ @nhds (Multiplicative ℝ) s.gamma 1 →
        TopologicalSpace.IsAdmissibleExtension s.tau s.gamma := by
    intro h1_gamma
    refine ⟨s.tau_le_gamma, fun O hO ⟨x, hxO⟩ ↦ ?_⟩
    have h1_open_gamma : @IsOpen (Multiplicative ℝ) s.gamma ({1} : Set (Multiplicative ℝ)) := by
      rw [@isOpen_iff_mem_nhds _ s.gamma]
      rintro y rfl
      exact h1_gamma
    have h_disc_gamma : @DiscreteTopology (Multiplicative ℝ) s.gamma :=
      @discreteTopology_of_isOpen_singleton_one (Multiplicative ℝ) s.gamma _
        (sepMul_of_continuousMul_g s.isTopologicalGroup_gamma.toContinuousMul) h1_open_gamma
    exact ⟨{x}, @isOpen_discrete _ s.gamma h_disc_gamma _, ⟨x, rfl⟩,
      singleton_subset_iff.mpr hxO⟩
  refine ⟨s, hdisc, fun hbas ↦ hnot_adm (adm_of_nhds_one ?_),
    fun huniv ↦ hnot_adm (adm_of_nhds_one ?_)⟩
  · have hmem : U₀ * U₀⁻¹ ∈ @nhds (Multiplicative ℝ) s.gamma 1 := hbas.mem_of_mem hU₀_beta
    refine @Filter.mem_of_superset _ (@nhds _ s.gamma 1) _ _ hmem ?_
    intro z hz
    exact hmul_sub ⟨z, hz, 1, rfl, mul_one z⟩
  · have hmem :
        s.hattoriBasicSet Set.univ 1 U₀ ∈ @nhds (Multiplicative ℝ) (s.hattoriTopology Set.univ) 1 :=
      (s.hattoriTopology_hasBasis_nhds Set.univ 1).mem_of_mem hU₀_beta
    rw [huniv, s.hattoriBasicSet_of_mem (Set.mem_univ (1 : Multiplicative ℝ))] at hmem
    exact @Filter.mem_of_superset _ (@nhds _ s.gamma 1) _ _ hmem hmul_sub

/-- **Proposition 5.17** (`\label{implication}`, `\cite[Proposition 3.6]{CS}`): if `(G, τ)` is not
a topological group, then `s.hattoriTopology B ≤ s.hattoriTopology A ↔ B ⊆ A`. -/
theorem AlmostTopologicalGroupStructure.hattoriTopology_le_iff
    (s : AlmostTopologicalGroupStructure G) (hntg : ¬@IsTopologicalGroup G s.tau _)
    {A B : Set G} :
    s.hattoriTopology B ≤ s.hattoriTopology A ↔ B ⊆ A := by
  constructor
  · intro hle
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxB, hxA⟩ := hnot
    apply hntg
    have hbasis_sub : ∀ U ∈ s.betaOne, ∃ V ∈ s.betaOne, V * V⁻¹ ⊆ U := by
      intro U hU
      have hU_nhdsA : s.hattoriBasicSet A x U ∈ @nhds G (s.hattoriTopology A) x :=
        (s.hattoriTopology_hasBasis_nhds A x).mem_of_mem hU
      have hU_nhdsB : s.hattoriBasicSet A x U ∈ @nhds G (s.hattoriTopology B) x :=
        (@nhds_mono G (s.hattoriTopology B) (s.hattoriTopology A) x hle) hU_nhdsA
      obtain ⟨V, hV, hV_sub⟩ := (s.hattoriTopology_hasBasis_nhds B x).mem_iff.mp hU_nhdsB
      rw [s.hattoriBasicSet_of_mem hxB, s.hattoriBasicSet_of_notMem hxA] at hV_sub
      refine ⟨V, hV, fun w hw ↦ ?_⟩
      obtain ⟨u, huU, y', hy', heq⟩ := hV_sub ⟨w, hw, x, rfl, rfl⟩
      rw [Set.mem_singleton_iff.mp hy'] at heq
      exact mul_right_cancel heq ▸ huU
    refine @IsTopologicalGroup.mk G s.tau _ s.continuousMul_tau
      (@ContinuousInv.mk G s.tau _ ?_)
    rw [@continuous_iff_continuousAt G G s.tau s.tau]
    intro g O hO
    have hL_cont : @Continuous G G s.tau s.tau (fun z ↦ g⁻¹ * z) :=
      cont_mul_g s.tau s.tau s.continuousMul_tau
        (@continuous_const G G s.tau s.tau g⁻¹) (@continuous_id G s.tau)
    have hpre : (fun z ↦ g⁻¹ * z) ⁻¹' O ∈ @nhds G s.tau 1 :=
      cont_preimage_mem_nhds_g s.tau s.tau hL_cont (by simpa using hO)
    obtain ⟨U, hU, hU_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hpre
    obtain ⟨V, hV, hVV_sub⟩ := hbasis_sub U hU
    have hV_nhds : V ∈ @nhds G s.tau 1 := s.hasBasis_nhds_one.mem_of_mem hV
    rw [@mem_nhds_iff G s.tau] at hV_nhds
    obtain ⟨W, hWV, hW_open, h1W⟩ := hV_nhds
    have hWg_open : @IsOpen G s.tau ((fun z ↦ z * g) '' W) :=
      @isOpenMap_mul_right G s.tau _ (sepMul_of_continuousMul_g s.continuousMul_tau) g W hW_open
    have hg_mem : g ∈ (fun z ↦ z * g) '' W := ⟨1, h1W, one_mul g⟩
    refine @Filter.mem_of_superset G (@nhds G s.tau g) _ _
      (isOpen_mem_nhds_g s.tau hWg_open hg_mem) ?_
    rintro _ ⟨w, hwW, rfl⟩
    have hv_inv : w⁻¹ ∈ U := by
      have hmem : (1 : G) * w⁻¹ ∈ V * V⁻¹ :=
        ⟨1, s.one_mem_of_mem_betaOne hV, w⁻¹, by simpa using hWV hwW, rfl⟩
      simpa using hVV_sub hmem
    have hinv_eq : (w * g)⁻¹ = g⁻¹ * w⁻¹ := mul_inv_rev w g
    change (w * g)⁻¹ ∈ O
    rw [hinv_eq]
    exact hU_sub hv_inv
  · intro hBA O hO
    rw [@isOpen_iff_mem_nhds G (s.hattoriTopology B)]
    intro y hyO
    have hy_nhdsA : O ∈ @nhds G (s.hattoriTopology A) y :=
      isOpen_mem_nhds_g (s.hattoriTopology A) hO hyO
    obtain ⟨U, hU, hU_sub⟩ := (s.hattoriTopology_hasBasis_nhds A y).mem_iff.mp hy_nhdsA
    refine (s.hattoriTopology_hasBasis_nhds B y).mem_iff.mpr ⟨U, hU, (fun z hz ↦ hU_sub ?_)⟩
    by_cases hyB : y ∈ B
    · rw [s.hattoriBasicSet_of_mem hyB] at hz
      rw [s.hattoriBasicSet_of_mem (hBA hyB)]
      exact hz
    · by_cases hyA : y ∈ A
      · rw [s.hattoriBasicSet_of_notMem hyB] at hz
        rw [s.hattoriBasicSet_of_mem hyA]
        rcases hz with ⟨u, huU, y', hy', rfl⟩
        rw [Set.mem_singleton_iff.mp hy']
        exact ⟨u, ⟨u, huU, 1, by simpa using s.one_mem_of_mem_betaOne hU, by simp⟩, y, rfl, rfl⟩
      · rw [s.hattoriBasicSet_of_notMem hyB] at hz
        rw [s.hattoriBasicSet_of_notMem hyA]
        exact hz

/-- **Proposition 5.18**: if `(G, τ)` is not a topological group, then `s.hattoriTopology A` is
an admissible extension of `s.hattoriTopology B` if and only if `A ⊆ B`. -/
theorem AlmostTopologicalGroupStructure.hattoriTopology_admissible_iff
    (s : AlmostTopologicalGroupStructure G) (hntg : ¬@IsTopologicalGroup G s.tau _)
    {A B : Set G} :
    TopologicalSpace.IsAdmissibleExtension (s.hattoriTopology A) (s.hattoriTopology B) ↔ A ⊆ B := by
  constructor
  · intro hadm
    exact (s.hattoriTopology_le_iff hntg).mp hadm.1
  · intro hAB
    have hnd : ¬@DiscreteTopology G s.tau := by
      intro hdisc
      apply hntg
      let _ : TopologicalSpace G := s.tau
      exact @IsTopologicalGroup.mk G s.tau _ s.continuousMul_tau
        (@ContinuousInv.mk G s.tau _ continuous_of_discreteTopology)
    have hadm_all :
        TopologicalSpace.IsAdmissibleExtension
          (s.hattoriTopology ∅) (s.hattoriTopology Set.univ) := by
      rw [s.hattoriTopology_empty, s.hattoriTopology_univ hnd]
      exact s.isAdmissibleExtension_of_not_discrete hnd
    have hle_A : s.hattoriTopology ∅ ≤ s.hattoriTopology A :=
      (s.hattoriTopology_le_iff hntg).mpr (Set.empty_subset A)
    have hle_B : s.hattoriTopology A ≤ s.hattoriTopology B :=
      (s.hattoriTopology_le_iff hntg).mpr hAB
    have hle_univ : s.hattoriTopology B ≤ s.hattoriTopology Set.univ :=
      (s.hattoriTopology_le_iff hntg).mpr (Set.subset_univ B)
    exact (hadm_all.mono_right (hle_A.trans hle_B) hle_univ).of_le hle_B
      (hadm_all.mono_right hle_A (hle_B.trans hle_univ))

end HattoriTopologiesSection54

end Papers.arxiv_2308_12799
