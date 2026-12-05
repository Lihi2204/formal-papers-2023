module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06241.AptCompact
public import Papers.arxiv_2306_06241.Maltcev

import Mathlib.Topology.Separation.Regular

/-!
# $\omega$-Cellularity for Quasitopological and Almost Paratopological Groups

This module formalizes Section 6 (`ccc.tex`) of Evgenii Reznichenko, *Almost paratopological
groups* (`arXiv:2306.06241`):

- Theorem `\ref{t:ccc:1}`: every regular $T_1$ quasitopological group that is a $\Sigma$-space with
  countable extent is $\omega$-cellular (hence ccc);
- Corollary `\ref{c:ccc:1}`: every regular quasitopological group that is closely
  $\sigma$-countably compact, a Lindelöf $\Sigma$-space, or $\sigma$-compact is $\omega$-cellular
  (without requiring $T_1$);
- Theorem `\ref{t:ccc:2}`: every regular $T_1$ almost paratopological group $G$ whose square $G^2$
  is a $\Sigma$-space with countable extent is $\omega$-cellular;
- Theorem `\ref{t:ccc:3}`: every regular Lindelöf $\Sigma$ almost paratopological group is
  $\omega$-cellular (without requiring $T_1$);
- Corollary `\ref{c:ccc:2}`: every regular almost paratopological group $G$ such that $G^2$ is
  closely $\sigma$-countably compact, or $G$ is a Lindelöf $\Sigma$-space or $\sigma$-compact, is
  $\omega$-cellular (without requiring $T_1$).

Note: Question `\ref{q:ccc:1}` (`ccc.tex:54-71`) poses open problems about weakening these
hypotheses and is documented in `Papers/arxiv-2306.06241/README.md`.

## Main declarations

- `IsTopologyPreserving.isOmegaCellular_iff`,
  `IsTopologyPreserving.exists_countable_network`: invariance of $\omega$-cellularity and countable
  networks modulo closed countably compact sets under topology-preserving maps.
- `IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace`: Theorem `\ref{t:ccc:1}`.
- `IsOmegaCellular.of_quasitopologicalGroup_isCloselySigmaCountablyCompact`,
  `IsOmegaCellular.of_quasitopologicalGroup_isLindelofSigma`,
  `IsOmegaCellular.of_quasitopologicalGroup_sigmaCompactSpace`: Corollary `\ref{c:ccc:1}`.
- `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod`: Theorem `\ref{t:ccc:2}`.
- `IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma`: Theorem `\ref{t:ccc:3}`
  (and Corollary `\ref{c:ccc:2}` (2)).
- `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod_isCloselySigmaCountablyCompact`,
  `IsOmegaCellular.of_isAlmostParatopologicalGroup_sigmaCompactSpace`: Corollary `\ref{c:ccc:2}`
  (1) and (3).

## Source correspondence

- `ccc.tex`:
  - Lines 3--6 (`\label{t:ccc:1}`): `IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace`.
  - Lines 8--20 (`\label{c:ccc:1}`):
    `IsOmegaCellular.of_quasitopologicalGroup_isCloselySigmaCountablyCompact`,
    `IsOmegaCellular.of_quasitopologicalGroup_isLindelofSigma`,
    `IsOmegaCellular.of_quasitopologicalGroup_sigmaCompactSpace`.
  - Lines 23--29 (`\label{t:ccc:2}`): `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod`.
  - Lines 34--37 (`\label{t:ccc:3}`):
    `IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma`.
  - Lines 39--51 (`\label{c:ccc:2}`):
    `IsOmegaCellular.of_isAlmostParatopologicalGroup_prod_isCloselySigmaCountablyCompact`,
    `IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma`,
    `IsOmegaCellular.of_isAlmostParatopologicalGroup_sigmaCompactSpace`.

## Formalization notes

- Only Theorems `\ref{t:ccc:1}` and `\ref{t:ccc:2}` (`ccc.tex:3-6, 23-29`) require `[T1Space G]`
  (the Russian-school $T_1$ convention inherited from Statement `\ref{a:maltcev:cel:1}`);
  Corollary `\ref{c:ccc:1}`, Theorem `\ref{t:ccc:3}`, and Corollary `\ref{c:ccc:2}` hold for all
  `RegularSpace` without `[T1Space G]`. See `Papers/arxiv-2306.06241/README.md`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2306_06241

/-- Topology-preserving maps preserve and reflect $\omega$-cellularity. -/
theorem IsTopologyPreserving.isOmegaCellular_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsTopologyPreserving f) :
    IsOmegaCellular X ↔ IsOmegaCellular Y := by
  obtain ⟨hsurj, hcont, hopen, _, hstar⟩ := isTopologyPreserving_iff.1 hf
  refine ⟨fun hX ↦ hX.of_continuous_surjective hcont hsurj, fun hY ↦ ?_⟩
  refine Papers.arxiv_2306_06241.isOmegaCellular_iff.2 fun ℒ hℒ ↦ ?_
  have hsat_gd : ∀ S ∈ ℒ, S = f ⁻¹' (f '' S) ∧ IsGδ (f '' S) := by
    intro S hS
    obtain ⟨U, hUo, rfl⟩ := (isGδ_iff_eq_iInter_nat).1 (hℒ S hS)
    have hUeq : ∀ n, U n = f ⁻¹' (f '' U n) ∧ IsOpen (f '' U n) := fun n ↦
      (hstar (U n)).1 (hUo n)
    have hinter : (⋂ n, U n) = f ⁻¹' (⋂ n, f '' U n) := by
      rw [Set.preimage_iInter]
      exact Set.iInter_congr fun n ↦ (hUeq n).1
    have himg : f '' (⋂ n, U n) = ⋂ n, f '' U n := by
      rw [hinter, Set.image_preimage_eq _ hsurj]
    refine ⟨by rw [himg, hinter], ?_⟩
    rw [himg]
    exact (isGδ_iff_eq_iInter_nat).2 ⟨fun n ↦ f '' U n, fun n ↦ (hUeq n).2, rfl⟩
  let ℒ' : Set (Set Y) := (Set.image f) '' ℒ
  have hℒ' : ∀ T ∈ ℒ', IsGδ T := by
    rintro _ ⟨S, hS, rfl⟩
    exact (hsat_gd S hS).2
  obtain ⟨ℳ', hℳ'sub, hℳ'cnt, hcl'⟩ :=
    (Papers.arxiv_2306_06241.isOmegaCellular_iff.1 hY) ℒ' hℒ'
  have hchoose : ∀ T ∈ ℳ', ∃ S ∈ ℒ, f '' S = T := fun T hT ↦ hℳ'sub hT
  choose φ hφ using hchoose
  have := hℳ'cnt.to_subtype
  let ℳ : Set (Set X) := Set.range fun T : ℳ' ↦ φ T.1 T.2
  refine ⟨ℳ, ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨T, rfl⟩
    exact (hφ T.1 T.2).1
  · have hpre_ℒ : f ⁻¹' (⋃₀ ℒ') = ⋃₀ ℒ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_sUnion, ℒ', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨S, hS, rfl⟩, hx⟩
        refine ⟨S, hS, ?_⟩
        rw [(hsat_gd S hS).1]
        exact hx
      · rintro ⟨S, hS, hxS⟩
        exact ⟨f '' S, ⟨S, hS, rfl⟩, ⟨x, hxS, rfl⟩⟩
    have hpre_ℳ : f ⁻¹' (⋃₀ ℳ') = ⋃₀ ℳ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_sUnion, ℳ, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨T, hT, hxT⟩
        refine ⟨φ T hT, ⟨T, hT, rfl⟩, ?_⟩
        rw [(hsat_gd (φ T hT) (hφ T hT).1).1, (hφ T hT).2]
        exact hxT
      · rintro ⟨_, ⟨T, hT, rfl⟩, hx⟩
        refine ⟨T, hT, ?_⟩
        rw [← (hφ T hT).2]
        exact ⟨x, hx, rfl⟩
    rw [← hpre_ℒ, ← hpre_ℳ, ← hopen.preimage_closure_eq_closure_preimage hcont,
      ← hopen.preimage_closure_eq_closure_preimage hcont, hcl']

/-- Topology-preserving maps push forward a countable network modulo closed countably compact
sets. -/
theorem IsTopologyPreserving.exists_countable_network {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsTopologyPreserving f)
    {𝒞 𝒩 : Set (Set X)} (h𝒞 : ∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C)
    (hcov : ⋃₀ 𝒞 = Set.univ) (h𝒩cnt : 𝒩.Countable)
    (hnet : TopologicalSpace.IsNetworkMod 𝒩 𝒞) :
    ∃ (𝒞' 𝒩' : Set (Set Y)),
      (∀ C' ∈ 𝒞', IsClosed C' ∧ IsCountablyCompact C') ∧
      ⋃₀ 𝒞' = Set.univ ∧
      𝒩'.Countable ∧
      TopologicalSpace.IsNetworkMod 𝒩' 𝒞' := by
  obtain ⟨hsurj, hcont, _, hclosed, _⟩ := isTopologyPreserving_iff.1 hf
  refine ⟨(Set.image f) '' 𝒞, (Set.image f) '' 𝒩, ?_, ?_, h𝒩cnt.image (Set.image f), ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨hclosed C (h𝒞 C hC).1, (h𝒞 C hC).2.image hcont⟩
  · ext y
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : x ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ x
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
    exact ⟨f '' C, ⟨C, hC, rfl⟩, x, hxC, rfl⟩
  · rintro _ ⟨C, hC, rfl⟩ U hUo hCU
    have hpreU : IsOpen (f ⁻¹' U) := hUo.preimage hcont
    have hCpre : C ⊆ f ⁻¹' U := Set.image_subset_iff.1 hCU
    obtain ⟨S, hS, hCS, hSU⟩ := hnet hC hpreU hCpre
    exact ⟨f '' S, ⟨S, hS, rfl⟩, Set.image_mono hCS, Set.image_subset_iff.2 hSU⟩

/-- **Theorem `\ref{t:ccc:1}`**: every regular $T_1$ quasitopological group that is a
$\Sigma$-space with countable extent is $\omega$-cellular (hence ccc). -/
theorem IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G] [T1Space G]
    [SeparatelyContinuousMul G] [ContinuousInv G]
    (hSigma : IsSigmaSpace G) (hExt : HasCountableExtent G) :
    IsOmegaCellular G :=
  (isSeparatelyContinuousMaltsevOp_groupMaltsevOp G).isOmegaCellular_of_isSigmaSpace hSigma hExt

/-- **Corollary `\ref{c:ccc:1}` (1)**: every regular closely $\sigma$-countably compact
quasitopological group is $\omega$-cellular (without requiring $T_1$). -/
theorem IsOmegaCellular.of_quasitopologicalGroup_isCloselySigmaCountablyCompact (G : Type*)
    [Group G] [TopologicalSpace G] [RegularSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G]
    (hX : IsCloselySigmaCountablyCompact G) :
    IsOmegaCellular G :=
  (isSeparatelyContinuousMaltsevOp_groupMaltsevOp
    G).isOmegaCellular_of_isCloselySigmaCountablyCompact hX

/-- **Corollary `\ref{c:ccc:1}` (2)**: every regular Lindelöf $\Sigma$ quasitopological
group is $\omega$-cellular (without requiring $T_1$). -/
theorem IsOmegaCellular.of_quasitopologicalGroup_isLindelofSigma (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G]
    (hLS : TopologicalSpace.IsLindelofSigma G) :
    IsOmegaCellular G := by
  obtain ⟨𝒞, 𝒩₀, h𝒞, hcov, h𝒩₀cnt, hnet₀⟩ :=
    TopologicalSpace.IsLindelofSigma.exists_countable_network_of_regularSpace hLS
  exact (isSeparatelyContinuousMaltsevOp_groupMaltsevOp G).isOmegaCellular_of_hasPropertyUs
    (hasPropertyUs_of_countable_network h𝒞 hcov h𝒩₀cnt hnet₀)

/-- **Corollary `\ref{c:ccc:1}` (3)**: every regular $\sigma$-compact quasitopological
group is $\omega$-cellular (without requiring $T_1$). -/
theorem IsOmegaCellular.of_quasitopologicalGroup_sigmaCompactSpace (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G]
    [SeparatelyContinuousMul G] [ContinuousInv G] [SigmaCompactSpace G] :
    IsOmegaCellular G :=
  IsOmegaCellular.of_quasitopologicalGroup_isLindelofSigma G
    TopologicalSpace.IsLindelofSigma.of_sigmaCompactSpace

/-- **Theorem `\ref{t:ccc:2}`**: every regular $T_1$ almost paratopological group $G$ whose
square $G \times G$ is a $\Sigma$-space with countable extent is $\omega$-cellular. -/
theorem IsOmegaCellular.of_isAlmostParatopologicalGroup_prod (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G] [T1Space G] [SeparatelyContinuousMul G]
    (hapt : IsAlmostParatopologicalGroup G)
    (hSigma : IsSigmaSpace (G × G)) (hExt : HasCountableExtent (G × G)) :
    IsOmegaCellular G := by
  obtain ⟨hsepSym, hinvSym⟩ := symGroup_quasitopological G
  let _ : SeparatelyContinuousMul (SymGroup G) := hsepSym
  let _ : ContinuousInv (SymGroup G) := hinvSym
  obtain ⟨hemb, ht2Sym⟩ := symGroup_closedEmbedding_and_t2Space G hapt
  let _ : T2Space (SymGroup G) := ht2Sym
  let _ : RegularSpace (SymGroup G) := hemb.isInducing.regularSpace
  let S := Set.range (fun x : SymGroup G ↦
    (((symGroupMulEquiv G) x : G), ((symGroupMulEquiv G) x : G)⁻¹))
  have hS_closed : IsClosed S := hemb.isClosed_range
  have hSigma_S : IsSigmaSpace S := hSigma.of_isClosed hS_closed
  have hExt_S : HasCountableExtent S := hExt.of_isClosed hS_closed
  let e : SymGroup G ≃ₜ S := hemb.toHomeomorph
  have hSigma_Sym : IsSigmaSpace (SymGroup G) := by
    rw [isSigmaSpace_iff]
    obtain ⟨𝒮, 𝒞, h𝒮lf, h𝒞, hcov, hnet⟩ := isSigmaSpace_iff.1 hSigma_S
    refine ⟨fun n ↦ (Set.preimage e) '' (𝒮 n), (Set.preimage e) '' 𝒞, ?_, ?_, ?_, ?_⟩
    · intro n x
      obtain ⟨U, hxU, hfinU⟩ := h𝒮lf n (e x)
      refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hxU, ?_⟩
      let inj : {s : ↥((Set.preimage e) '' (𝒮 n)) | ((s : Set (SymGroup G)) ∩ (e ⁻¹' U)).Nonempty} →
          {s : ↥(𝒮 n) | ((s : Set S) ∩ U).Nonempty} := fun s ↦
        ⟨⟨Classical.choose s.1.2, (Classical.choose_spec s.1.2).1⟩, by
          obtain ⟨y, hyS, hyU⟩ := s.2
          refine ⟨e y, ?_, hyU⟩
          rw [← (Classical.choose_spec s.1.2).2] at hyS
          exact hyS⟩
      have := hfinU.to_subtype
      refine Finite.of_injective inj ?_
      intro S₁ S₂ h
      ext1
      apply Subtype.ext
      rw [← (Classical.choose_spec S₁.1.2).2, ← (Classical.choose_spec S₂.1.2).2]
      exact congrArg (fun z : {s : ↥(𝒮 n) | ((s : Set S) ∩ U).Nonempty} ↦
        (e ⁻¹' (z.1 : Set S) : Set (SymGroup G))) h
    · rintro _ ⟨C, hC, rfl⟩
      refine ⟨(h𝒞 C hC).1.preimage e.continuous, ?_⟩
      rw [isCountablyCompact_iff_seq_clusterPt]
      intro seq hseq
      obtain ⟨a, haC, ha_cl⟩ := (h𝒞 C hC).2.seq_clusterPt (fun n ↦ e (seq n))
        (hseq.mono fun n hn ↦ hn)
      refine ⟨e.symm a, by simpa using haC, ?_⟩
      have hmap := ha_cl.clusterPt.map e.symm.continuous.continuousAt le_rfl
      rw [MapClusterPt]
      simpa [Function.comp_def] using hmap
    · ext x
      simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
      have hx : e x ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ _
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
      exact ⟨e ⁻¹' C, ⟨C, hC, rfl⟩, hxC⟩
    · rintro _ ⟨C, hC, rfl⟩ U hUo hCU
      have heUo : IsOpen (e.symm ⁻¹' U) := hUo.preimage e.symm.continuous
      have hCe : C ⊆ e.symm ⁻¹' U := fun y hyC ↦ by
        have hm : e.symm y ∈ e ⁻¹' C := by simpa using hyC
        exact hCU hm
      obtain ⟨T, hT_mem, hCT, hTU⟩ := hnet hC heUo hCe
      obtain ⟨n, hTn⟩ := Set.mem_iUnion.1 hT_mem
      refine ⟨e ⁻¹' T, Set.mem_iUnion.2 ⟨n, T, hTn, rfl⟩, Set.preimage_mono hCT, ?_⟩
      intro x hxT
      have hm := hTU hxT
      simpa using hm
  have hExt_Sym : HasCountableExtent (SymGroup G) :=
    (Homeomorph.hasCountableExtent_iff e).2 hExt_S
  have hOmega_Sym : IsOmegaCellular (SymGroup G) :=
    IsOmegaCellular.of_quasitopologicalGroup_isSigmaSpace (SymGroup G) hSigma_Sym hExt_Sym
  let φ : SymGroup G ≃* G := symGroupMulEquiv G
  have hφ_cont : Continuous φ := continuous_fst.comp hemb.continuous
  exact hOmega_Sym.of_continuous_surjective hφ_cont φ.surjective

/-- **Theorem `\ref{t:ccc:3}`** (and **Corollary `\ref{c:ccc:2}` (2)**): every regular
Lindelöf $\Sigma$ almost paratopological group is $\omega$-cellular (without requiring $T_1$). -/
theorem IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G] [SeparatelyContinuousMul G]
    (hapt : IsAlmostParatopologicalGroup G) (hLS : TopologicalSpace.IsLindelofSigma G) :
    IsOmegaCellular G := by
  let Q := G ⧸ indiscreteKernelSubgroup G
  obtain ⟨hsepQ, _, hpres⟩ := quotient_indiscreteKernel_properties G
  obtain ⟨hsurj, hcont, _, _, _⟩ := isTopologyPreserving_iff.1 hpres
  let _ : SeparatelyContinuousMul Q := hsepQ
  let _ : T1Space Q := t1Space_quotient_indiscreteKernel_of_r0Space G
  let _ : RegularSpace Q := hpres.regularSpace
  have haptQ : IsAlmostParatopologicalGroup Q :=
    (isTopologyPreserving_isAlmostParatopologicalGroup_iff hpres).1 hapt
  have hLSQ : TopologicalSpace.IsLindelofSigma Q := hLS.of_continuous_surjective hcont hsurj
  have hLS2 : TopologicalSpace.IsLindelofSigma (Q × Q) := hLSQ.prod hLSQ
  obtain ⟨hSigma, hExt⟩ :=
    TopologicalSpace.IsLindelofSigma.isSigmaSpace_and_hasCountableExtent_of_regularSpace hLS2
  exact hpres.isOmegaCellular_iff.2
    (IsOmegaCellular.of_isAlmostParatopologicalGroup_prod Q haptQ hSigma hExt)

/-- **Corollary `\ref{c:ccc:2}` (1)**: every regular almost paratopological group $G$ whose
square $G \times G$ is closely $\sigma$-countably compact is $\omega$-cellular (without
requiring $T_1$). -/
theorem IsOmegaCellular.of_isAlmostParatopologicalGroup_prod_isCloselySigmaCountablyCompact
    (G : Type*) [Group G] [TopologicalSpace G] [RegularSpace G]
    [SeparatelyContinuousMul G] (hapt : IsAlmostParatopologicalGroup G)
    (hX : IsCloselySigmaCountablyCompact (G × G)) :
    IsOmegaCellular G := by
  let Q := G ⧸ indiscreteKernelSubgroup G
  obtain ⟨hsepQ, _, hpres⟩ := quotient_indiscreteKernel_properties G
  let _ : SeparatelyContinuousMul Q := hsepQ
  let _ : T1Space Q := t1Space_quotient_indiscreteKernel_of_r0Space G
  let _ : RegularSpace Q := hpres.regularSpace
  have haptQ : IsAlmostParatopologicalGroup Q :=
    (isTopologyPreserving_isAlmostParatopologicalGroup_iff hpres).1 hapt
  obtain ⟨𝒞, 𝒩, h𝒞, hcov, h𝒩cnt, hnet⟩ := hX.exists_countable_network
  obtain ⟨𝒞', 𝒩', h𝒞', hcov', h𝒩'cnt, hnet'⟩ :=
    (hpres.prodMap hpres).exists_countable_network h𝒞 hcov h𝒩cnt hnet
  obtain ⟨hSigma, hExt⟩ :=
    isSigmaSpace_and_hasCountableExtent_of_countable_network h𝒞' hcov' h𝒩'cnt hnet'
  exact hpres.isOmegaCellular_iff.2
    (IsOmegaCellular.of_isAlmostParatopologicalGroup_prod Q haptQ hSigma hExt)

/-- **Corollary `\ref{c:ccc:2}` (3)**: every regular $\sigma$-compact almost paratopological
group is $\omega$-cellular (without requiring $T_1$). -/
theorem IsOmegaCellular.of_isAlmostParatopologicalGroup_sigmaCompactSpace (G : Type*) [Group G]
    [TopologicalSpace G] [RegularSpace G]
    [SeparatelyContinuousMul G] [SigmaCompactSpace G]
    (hapt : IsAlmostParatopologicalGroup G) :
    IsOmegaCellular G :=
  IsOmegaCellular.of_isAlmostParatopologicalGroup_isLindelofSigma G hapt
    TopologicalSpace.IsLindelofSigma.of_sigmaCompactSpace

end Papers.arxiv_2306_06241
