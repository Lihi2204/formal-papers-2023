module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.CycleBridgeDefs
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Minimality

/-!
# Positive Bridge-Minimality for Cycle Edge Ideals and `C_9` Total Betti Numbers

1. `IsBridgeMinimal`, `cycleEdgeIdealLift`, `IsCycleBridgeMinimal`, and
   `isCycleBridgeMinimal_iff_isBridgeMinimal`.
2. `IsCycleCritical`, `isCycleBridgeMinimal_of_distinct_critical_cover`, and fast bitmask /
   `CoverMaskTrie` decision procedures.
3. Minimal Barile--Macchia resolutions for `cycleGraph n` (`n ∈ {3, 4, 5, 6, 7, 8, 10}`).
4. Characteristic-independent total Betti numbers `[1, 9, 27, 39, 27, 9, 2, 0, 0, 0]` of `C_9`.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial SimpleGraph

universe u

/-! ### 1. Bridge-Minimality, Universe Lift, and Variable-Renaming Transport -/

section BridgeMinimalityDefs

/-- Every graph edge ideal `G.edgeIdeal k` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal (k : Type*) [CommSemiring k] {V : Type*} (G : SimpleGraph V) :
    IsMonomialIdeal (G.edgeIdeal k) :=
  (SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k G).symm ▸
    isMonomialIdeal_stanleyReisnerIdeal k G.indepLowerSet

private lemma idealMap_rename_eq_span {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] (e : V ≃ W) {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    Ideal.map (MvPolynomial.rename e).toRingHom I = Ideal.span (Set.range fun
      m : minimalMonomialGenFinset I ↦ monomial (Finsupp.equivMapDomain e (genExp m)) (1 : k)) := by
  conv_lhs => rw [← hI.span_minimalMonomialGenFinset, Ideal.map_span]
  congr 1; ext p; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_range]
  refine ⟨fun ⟨f, hf, hfe⟩ ↦ ⟨⟨f, hf⟩, ?_⟩, fun ⟨m, hme⟩ ↦ ⟨(m : MvPolynomial V k), m.2, ?_⟩⟩
  · rw [← hfe, Finsupp.equivMapDomain_eq_mapDomain, ← MvPolynomial.rename_monomial,
      monomial_genExp]; rfl
  · rw [← hme, ← monomial_genExp m]; change (MvPolynomial.rename e) (monomial (genExp m) 1) = _
    rw [MvPolynomial.rename_monomial, Finsupp.equivMapDomain_eq_mapDomain]

/-- Variable renaming along `e : V ≃ W` preserves `IsMonomialIdeal`. -/
theorem isMonomialIdeal_map_rename {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] (e : V ≃ W) {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    IsMonomialIdeal (Ideal.map (MvPolynomial.rename e).toRingHom I) := by
  rw [idealMap_rename_eq_span e hI, Set.range_comp' (fun β : W →₀ ℕ ↦ monomial β (1 : k))]
  exact isMonomialIdeal_span_monomial_image _

/-- `I` is bridge-minimal if some total order yields a minimal Barile--Macchia resolution. -/
def IsBridgeMinimal {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) : Prop :=
  ∃ ord : LinearOrder (minimalMonomialGenFinset I),
    (barileMacchiaGradedResolution hI ord).IsMinimal

/-- Definitional unfolding of `IsBridgeMinimal`. -/
lemma isBridgeMinimal_def {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) : IsBridgeMinimal hI = ∃ ord : LinearOrder
      (minimalMonomialGenFinset I), (barileMacchiaGradedResolution hI ord).IsMinimal := by
  rw [IsBridgeMinimal]

/-- Characterization of `IsBridgeMinimal`. -/
theorem isBridgeMinimal_iff {V k : Type u} [Field k] [Finite V] {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) : IsBridgeMinimal hI ↔ ∃ ord : LinearOrder
      (minimalMonomialGenFinset I), (barileMacchiaGradedResolution hI ord).IsMinimal := by
  rw [isBridgeMinimal_def]

/-- Variable-lifted edge ideal of `cycleGraph n` in `MvPolynomial (ULift.{u} (Fin n)) k`. -/
noncomputable abbrev cycleEdgeIdealLift (n : ℕ) (k : Type u) [CommSemiring k] :
    Ideal (MvPolynomial (ULift.{u} (Fin n)) k) :=
  Ideal.map (MvPolynomial.rename (Equiv.ulift.{u} (α := Fin n)).symm).toRingHom
    ((cycleGraph n).edgeIdeal k)

/-- Definitional unfolding of `cycleEdgeIdealLift`. -/
lemma cycleEdgeIdealLift_def (n : ℕ) (k : Type u) [CommSemiring k] : cycleEdgeIdealLift n k =
    Ideal.map (MvPolynomial.rename (Equiv.ulift.{u} (α := Fin n)).symm).toRingHom
      ((cycleGraph n).edgeIdeal k) := rfl

/-- `cycleEdgeIdealLift n k` is a monomial ideal. -/
theorem isMonomialIdeal_cycleEdgeIdealLift (n : ℕ) (k : Type u) [CommRing k] [Nontrivial k] :
    IsMonomialIdeal (cycleEdgeIdealLift n k) :=
  isMonomialIdeal_map_rename _ (isMonomialIdeal_edgeIdeal k (cycleGraph n))

/-- Universe-polymorphic bridge-minimality of `cycleGraph n` over any field `k : Type u`. -/
def IsCycleBridgeMinimal (n : ℕ) (k : Type u) [Field k] : Prop :=
  IsBridgeMinimal (isMonomialIdeal_cycleEdgeIdealLift n k)

/-- Definitional unfolding of `IsCycleBridgeMinimal`. -/
lemma isCycleBridgeMinimal_def (n : ℕ) (k : Type u) [Field k] : IsCycleBridgeMinimal n k =
    IsBridgeMinimal (isMonomialIdeal_cycleEdgeIdealLift n k) := by rw [IsCycleBridgeMinimal]

/-- Characterization of `IsCycleBridgeMinimal`. -/
theorem isCycleBridgeMinimal_iff (n : ℕ) (k : Type u) [Field k] : IsCycleBridgeMinimal n k ↔
    IsBridgeMinimal (isMonomialIdeal_cycleEdgeIdealLift n k) := by rw [isCycleBridgeMinimal_def]

end BridgeMinimalityDefs

section RenameTransport

private lemma equivMapDomain_inj {V W : Type*} (e : V ≃ W) :
    Function.Injective (Finsupp.equivMapDomain (M := ℕ) e) := fun _ _ h ↦ by
  ext v; simpa only [Finsupp.equivMapDomain_apply, e.symm_apply_apply] using
    congrFun (congrArg DFunLike.coe h) (e v)

private lemma map_erase_equiv {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ≃ β)
    (S : Finset α) (a : α) : (S.map f.toEmbedding).erase (f a) = (S.erase a).map f.toEmbedding := by
  ext y; simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨hy, x, hx, h⟩ ↦ ⟨x, ⟨fun h' ↦ hy (h'.symm ▸ h.symm), hx⟩, h⟩,
    fun ⟨x, ⟨h, hx⟩, h'⟩ ↦ ⟨fun he ↦ h (f.injective (h'.trans he)), x, hx, h'⟩⟩

private lemma map_symm_map_equiv {α β : Type*} (f : α ≃ β) (σ : Finset β) :
    (σ.map f.symm.toEmbedding).map f.toEmbedding = σ := by ext u; simp
private lemma map_map_symm_equiv {α β : Type*} (f : α ≃ β) (σ : Finset α) :
    (σ.map f.toEmbedding).map f.symm.toEmbedding = σ := by ext u; simp
private lemma smallestBridge_congr {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {J : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset J))
    {σ₁ σ₂ : TaylorCell J} (heq : σ₁ = σ₂) (h₁ : (cellBridges J σ₁).Nonempty)
    (h₂ : (cellBridges J σ₂).Nonempty) : smallestBridge ord σ₁ h₁ = smallestBridge ord σ₂ h₂ := by
  subst heq; rfl

section EquivBridge
variable {α V k : Type*} [CommRing k] [Nontrivial k] [Finite V] {J : Ideal (MvPolynomial V k)}
  (f : α ≃ minimalMonomialGenFinset J) (bridges : Finset α → Finset α)
  (hbr : ∀ S, cellBridges J (S.map f.toEmbedding) = (bridges S).map f.toEmbedding)
  (ord₀ : LinearOrder α) (ord : LinearOrder (minimalMonomialGenFinset J))
  (hord : ∀ a b, @LE.le _ ord₀.toLE a b ↔ @LE.le _ ord.toLE (f a) (f b))
  (sb : ∀ S, (bridges S).Nonempty → α) (hsb : ∀ S h, sb S h = @Finset.min' _ ord₀ (bridges S) h)
include hbr ord₀ hord hsb

private lemma smallestBridge_map_equiv {S : Finset α} (h : (bridges S).Nonempty)
    (h' : (cellBridges J (S.map f.toEmbedding)).Nonempty) :
    smallestBridge ord (S.map f.toEmbedding) h' = f (sb S h) := by
  let _ := ord₀; rw [smallestBridge_eq_iff, hbr, hsb]
  refine ⟨Finset.mem_map.mpr ⟨_, Finset.min'_mem _ h, rfl⟩, fun u hu ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu; exact (hord _ _).mp (Finset.min'_le _ _ hj)

private lemma mem_bmCandidateEdges_map_equiv [DecidableEq α] (S T : Finset α) :
    (S.map f.toEmbedding, T.map f.toEmbedding) ∈ bmCandidateEdges ord Set.univ ↔
      ∃ h : (bridges S).Nonempty, S.erase (sb S h) = T := by
  classical
  have hne : (cellBridges J (S.map f.toEmbedding)).Nonempty ↔
      (bridges S).Nonempty := by rw [hbr, Finset.map_nonempty]
  rw [mem_bmCandidateEdges_pair_iff_erase]; refine ⟨fun ⟨_, _, h', heq⟩ ↦ ?_, fun ⟨h, heq⟩ ↦ ?_⟩
  · have h := hne.mp h'
    rw [smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h h', map_erase_equiv f] at heq
    exact ⟨h, (Finset.map_injective f.toEmbedding heq).symm⟩
  · have h' := hne.mpr h; refine ⟨trivial, trivial, h', ?_⟩
    rw [smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h h', map_erase_equiv f, heq]

private lemma mem_bmStep2Edges_map_equiv [DecidableEq α] (S T : Finset α) :
    (S.map f.toEmbedding, T.map f.toEmbedding) ∈ bmStep2Edges ord Set.univ ↔
      ∃ h : (bridges S).Nonempty, S.erase (sb S h) = T ∧ ∀ ⦃S' : Finset α⦄
        (h' : (bridges S').Nonempty), S'.erase (sb S' h') = T → @LE.le _ ord₀.toLE (sb S h)
        (sb S' h') := by
  classical
  have hne : ∀ U, (cellBridges J (U.map f.toEmbedding)).Nonempty ↔
      (bridges U).Nonempty := fun U ↦ by rw [hbr, Finset.map_nonempty]
  have hcand := mem_bmCandidateEdges_map_equiv f bridges hbr ord₀ ord hord sb hsb
  rw [mem_bmStep2Edges_iff, hcand]; refine ⟨fun ⟨⟨h, hST⟩, hmin⟩ ↦ ⟨h, hST, fun S' h' hS'T ↦ ?_⟩,
    fun ⟨h, hST, hmin⟩ ↦ ⟨⟨h, hST⟩, fun σ' hσ' h1 h2 ↦ ?_⟩⟩
  · have h1 := (hne S).mpr h; have h2 := (hne S').mpr h'
    have hle := hmin ((hcand S' T).mpr ⟨h', hS'T⟩) h1 h2
    rwa [smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h h1,
      smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h' h2, ← hord] at hle
  · let S' := σ'.map f.symm.toEmbedding; have hS' := map_symm_map_equiv f σ'
    obtain ⟨h', hS'T⟩ := (hcand S' T).mp (hS'.symm ▸ hσ'); have h2' := hS'.symm ▸ h2
    have hle := (hord _ _).mp (hmin h' hS'T)
    rwa [← smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h h1,
      ← smallestBridge_map_equiv f bridges hbr ord₀ ord hord sb hsb h' h2',
      smallestBridge_congr ord hS' h2' h2] at hle

private lemma isCriticalCell_barileMacchia_map_equiv [DecidableEq α] (hsub : ∀ U, bridges U ⊆ U)
    (S : Finset α) : IsCriticalCell (barileMacchiaMatching J ord) (S.map f.toEmbedding) ↔
      ((∀ h : (bridges S).Nonempty, let b := sb S h; ∃ b' ∉ S.erase b,
        ∃ h' : (bridges (insert b' (S.erase b))).Nonempty,
          sb (insert b' (S.erase b)) h' = b' ∧ @LT.lt _ ord₀.toLT b' b) ∧
      (∀ i ∉ S, ∀ h : (bridges (insert i S)).Nonempty, sb (insert i S) h ≠ i)) := by
  classical
  have hm := mem_bmStep2Edges_map_equiv f bridges hbr ord₀ ord hord sb hsb
  have hmc := mem_bmCandidateEdges_map_equiv f bridges hbr ord₀ ord hord sb hsb
  have sb_mem : ∀ {U} (h : (bridges U).Nonempty), sb U h ∈ U := fun h ↦ by
    let _ := ord₀; rw [hsb _ h]; exact hsub _ (Finset.min'_mem _ h)
  have sb_congr : ∀ {U₁ U₂} (he : U₁ = U₂) h₁ h₂, sb U₁ h₁ = sb U₂ h₂ := by
    rintro U₁ U₂ rfl _ _; simp only [hsb]
  have hex : ∀ ξ : TaylorCell J, ∃ T : Finset α, T.map f.toEmbedding = ξ :=
    fun ξ ↦ ⟨ξ.map f.symm.toEmbedding, map_symm_map_equiv f ξ⟩
  rw [isCriticalCell_iff, barileMacchiaMatching_eq_bmStep2Edges]
  have hdown : (∀ e' ∈ bmStep2Edges ord Set.univ, S.map f.toEmbedding ≠ e'.1) ↔
      (∀ h : (bridges S).Nonempty, let b := sb S h; ∃ b' ∉ S.erase b,
        ∃ h' : (bridges (insert b' (S.erase b))).Nonempty,
          sb (insert b' (S.erase b)) h' = b' ∧ @LT.lt _ ord₀.toLT b' b) :=
    ⟨fun hd h ↦ by
      have hnot : (S.map f.toEmbedding, (S.erase (sb S h)).map f.toEmbedding) ∉
          bmStep2Edges ord Set.univ := fun he ↦ hd _ he rfl
      rw [hm S _] at hnot; push Not at hnot; obtain ⟨S', hS', hS'er, hlt⟩ := hnot h rfl
      have hS'e : S' = insert (sb S' hS') (S.erase (sb S h)) :=
        by rw [← hS'er, Finset.insert_erase (sb_mem hS')]
      exact ⟨sb S' hS', hS'er ▸ Finset.notMem_erase _ _, hS'e ▸ hS', sb_congr hS'e.symm _ _, hlt⟩,
    fun hd ⟨_, τ⟩ hmem hσ ↦ by
      subst hσ; obtain ⟨T, rfl⟩ := hex τ; obtain ⟨hS, hSτ, hmin⟩ := (hm S T).mp hmem
      obtain ⟨b', hb', h', hsb', hlt'⟩ := hd hS
      exact (@not_le_of_gt _ ord₀.toPreorder _ _ hlt')
        (hsb' ▸ hmin h' (by rw [hsb', Finset.erase_insert hb', hSτ]))⟩
  have hup : (∀ e' ∈ bmStep2Edges ord Set.univ, S.map f.toEmbedding ≠ e'.2) ↔
      (∀ i ∉ S, ∀ h : (bridges (insert i S)).Nonempty, sb (insert i S) h ≠ i) :=
    ⟨fun hu i hi h heq ↦ by
      let key : TaylorCell J → minimalMonomialGenFinset J := fun ξ ↦
        if hξ : (cellBridges J ξ).Nonempty then smallestBridge ord ξ hξ else f i
      obtain ⟨ξm, hξm, hξle⟩ := (Finset.univ.filter fun ξ : TaylorCell J ↦
        (ξ, S.map f.toEmbedding) ∈ bmCandidateEdges ord Set.univ).exists_min_image key
        ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hmc (insert i S) S).mpr ⟨h, by rw [heq, Finset.erase_insert hi]⟩⟩⟩
      refine hu (ξm, S.map f.toEmbedding) ⟨(Finset.mem_filter.mp hξm).2, fun σ' hσ' h1 _ ↦ ?_⟩ rfl
      have hle := hξle σ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ'⟩)
      have _ : (cellBridges J ξm).Nonempty := h1
      dsimp only [key] at hle; split_ifs at hle; exact hle,
    fun hu ⟨τ, _⟩ hmem hσ ↦ by
      subst hσ; obtain ⟨T, rfl⟩ := hex τ; obtain ⟨hT, hTS, _⟩ := (hm T S).mp hmem
      have hTeq : T = insert (sb T hT) S := by rw [← hTS, Finset.insert_erase (sb_mem hT)]
      exact hu (sb T hT) (hTS ▸ Finset.notMem_erase _ _) (hTeq ▸ hT) (sb_congr hTeq.symm _ _)⟩
  exact ⟨fun h ↦ ⟨hdown.mp fun e' he' ↦ (h e' he').1, hup.mp fun e' he' ↦ (h e' he').2⟩,
    fun ⟨hd, hu⟩ e' he' ↦ ⟨hdown.mpr hd e' he', hup.mpr hu e' he'⟩⟩

end EquivBridge

/-- Canonical bijection on minimal monomial generators induced by `e : V ≃ W`. -/
noncomputable def renameGenEquiv {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    minimalMonomialGenFinset I ≃
      minimalMonomialGenFinset (Ideal.map (MvPolynomial.rename e).toRingHom I) :=
  minimalMonomialGenEquivOfAntichain (fun _ _ h ↦ genExp_injective (equivMapDomain_inj e h))
    (fun _ _ hne hle ↦ hne (genExp_le_genExp_iff.mp fun v ↦ by
      simpa only [Finsupp.equivMapDomain_apply, e.symm_apply_apply] using hle (e v)))
    (idealMap_rename_eq_span e hI)

/-- Exponent tuple of `renameGenEquiv e hI m`. -/
theorem genExp_renameGenEquiv {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (m : minimalMonomialGenFinset I) :
    genExp (renameGenEquiv e hI m) = Finsupp.equivMapDomain e (genExp m) :=
  genExp_minimalMonomialGenEquivOfAntichain _ _ _ m

/-- Transport of `cellLcmExp` along `renameGenEquiv e hI`. -/
theorem cellLcmExp_map_renameGenEquiv {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (σ : TaylorCell I) :
    cellLcmExp (σ.map (renameGenEquiv e hI).toEmbedding) =
      Finsupp.equivMapDomain e (cellLcmExp σ) := by
  classical
  induction σ using Finset.induction_on with
  | empty => simp only [Finset.map_empty, cellLcmExp_empty, Finsupp.equivMapDomain_zero]
  | @insert m τ _ ih =>
    rw [Finset.map_insert, Equiv.coe_toEmbedding, cellLcmExp_insert, genExp_renameGenEquiv, ih,
      cellLcmExp_insert]; ext w; simp only [Finsupp.sup_apply, Finsupp.equivMapDomain_apply]

/-- Transport of `cellLcm` equality along `renameGenEquiv e hI`. -/
theorem cellLcm_map_renameGenEquiv_eq_iff {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (σ τ : TaylorCell I) :
    cellLcm (σ.map (renameGenEquiv e hI).toEmbedding) =
        cellLcm (τ.map (renameGenEquiv e hI).toEmbedding) ↔ cellLcm σ = cellLcm τ := by
  simp_rw [cellLcm_eq_cellLcm_iff, cellLcmExp_map_renameGenEquiv]
  exact (equivMapDomain_inj e).eq_iff

private lemma cellBridges_map_renameGenEquiv {V W k : Type*} [CommRing k] [Nontrivial k]
    [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (σ : TaylorCell I) :
    cellBridges (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (σ.map (renameGenEquiv e hI).toEmbedding) =
      (cellBridges I σ).map (renameGenEquiv e hI).toEmbedding := by
  classical
  let f := renameGenEquiv e hI; ext m
  simp only [mem_cellBridges_iff, isCellBridge_iff_erase, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨⟨a, ha, h⟩, hlcm⟩ ↦ ?_, fun ⟨a, ⟨ha, hlcm⟩, h⟩ ↦ ?_⟩
  · rw [← h, map_erase_equiv f] at hlcm
    exact ⟨a, ⟨ha, (cellLcm_map_renameGenEquiv_eq_iff e hI _ _).mp hlcm⟩, h⟩
  · subst h; refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rw [map_erase_equiv f]; exact (cellLcm_map_renameGenEquiv_eq_iff e hI _ _).mpr hlcm

/-- `morseRank` of the Barile--Macchia matching is invariant under variable renaming. -/
theorem morseRank_barileMacchiaMatching_map_renameGenEquiv {V W k : Type*} [CommRing k]
    [Nontrivial k] [Finite V] [Finite W] (e : V ≃ W) {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I)) (i : ℕ) :
    morseRank (Ideal.map (MvPolynomial.rename e).toRingHom I)
        (barileMacchiaMatching (Ideal.map (MvPolynomial.rename e).toRingHom I)
          (@linearOrderOfEquiv _ _ ord (renameGenEquiv e hI))) i =
      morseRank I (barileMacchiaMatching I ord) i := by
  classical
  let f := renameGenEquiv e hI; let ord' := @linearOrderOfEquiv _ _ ord f
  have hcrit (σ : TaylorCell I) : IsCriticalCell (barileMacchiaMatching _ ord')
      (σ.map f.toEmbedding) ↔ IsCriticalCell (barileMacchiaMatching I ord) σ := by
    have h1 := isCriticalCell_barileMacchia_map_equiv f (cellBridges I)
      (cellBridges_map_renameGenEquiv e hI) ord ord'
      (fun a b ↦ (@linearOrderOfEquiv_apply_le_iff _ _ ord f a b).symm)
      (smallestBridge ord) (fun _ _ ↦ smallestBridge_def ord _ _) (cellBridges_subset I) σ
    have h2 := isCriticalCell_barileMacchia_map_equiv (Equiv.refl _) (cellBridges I)
      (fun _ ↦ by simp only [Equiv.refl_toEmbedding, Finset.map_refl]) ord ord (fun _ _ ↦ .rfl)
      (smallestBridge ord) (fun _ _ ↦ smallestBridge_def ord _ _) (cellBridges_subset I) σ
    simp only [Equiv.refl_toEmbedding, Finset.map_refl] at h2; exact h1.trans h2.symm
  rw [morseRank_def, morseRank_def]
  refine Finset.card_nbij' (fun σ ↦ σ.map f.symm.toEmbedding) (fun τ ↦ τ.map f.toEmbedding)
    (fun σ hσ ↦ ?_) (fun τ hτ ↦ ?_) (fun σ _ ↦ map_symm_map_equiv f σ)
    (fun τ _ ↦ map_map_symm_equiv f τ) <;>
    simp only [Finset.mem_coe, mem_criticalCellsOfCard_iff] at *
  · exact ⟨by rw [Finset.card_map, hσ.1], (hcrit _).mp ((map_symm_map_equiv f σ).symm ▸ hσ.2)⟩
  · exact ⟨by rw [Finset.card_map, hτ.1], (hcrit τ).mpr hτ.2⟩

private lemma isBridgeMinimal_congr {V k : Type u} [Field k] [Finite V]
    {I J : Ideal (MvPolynomial V k)} (heq : I = J) (hI : IsMonomialIdeal I)
    (hJ : IsMonomialIdeal J) : IsBridgeMinimal hI → IsBridgeMinimal hJ := by subst heq; exact id

/-- Variable renaming along `e : V ≃ W` preserves `IsBridgeMinimal` within the same universe. -/
theorem isBridgeMinimal_map_rename {V W k : Type u} [Field k] [Finite V] [Finite W]
    (e : V ≃ W) {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    IsBridgeMinimal (isMonomialIdeal_map_rename e hI) ↔ IsBridgeMinimal hI := by
  have fwd : ∀ {A B : Type u} [Finite A] [Finite B] (g : A ≃ B) {K : Ideal (MvPolynomial A k)}
      (hK : IsMonomialIdeal K), IsBridgeMinimal hK →
      IsBridgeMinimal (isMonomialIdeal_map_rename g hK) := by
    intro A B _ _ g K hK hmin; obtain ⟨ord, hord⟩ := (isBridgeMinimal_iff hK).mp hmin
    refine (isBridgeMinimal_iff _).mpr ⟨@linearOrderOfEquiv _ _ ord (renameGenEquiv g hK), ?_⟩
    rw [barileMacchiaGradedResolution_def, ← mvPolyTotalBetti_quotient_eq_morseRank_iff_sameUniv]
    intro i; rw [TauCeti.mvPolyTotalBetti_quotient_renameEquiv g K i,
      morseRank_barileMacchiaMatching_map_renameGenEquiv g hK ord i]
    exact mvPolyTotalBetti_quotient_eq_morseRank_sameUniv hK ord _
      ((barileMacchiaGradedResolution_def hK ord) ▸ hord) i
  refine ⟨fun hJ ↦ ?_, fwd e hI⟩
  have heq : Ideal.map (MvPolynomial.rename e.symm).toRingHom
      (Ideal.map (MvPolynomial.rename e).toRingHom I) = I := by
    rw [Ideal.map_map, show (MvPolynomial.rename e.symm).toRingHom.comp
      (MvPolynomial.rename e).toRingHom = RingHom.id _ from by ext x <;> simp, Ideal.map_id]
  exact isBridgeMinimal_congr heq _ hI (fwd e.symm _ hJ)

/-- Equivalence of `IsCycleBridgeMinimal n k` and `IsBridgeMinimal` on
`(cycleGraph n).edgeIdeal k`. -/
theorem isCycleBridgeMinimal_iff_isBridgeMinimal (n : ℕ) (k : Type) [Field k] :
    IsCycleBridgeMinimal n k ↔ IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph n)) := by
  rw [isCycleBridgeMinimal_iff]
  exact isBridgeMinimal_map_rename (Equiv.ulift.{0} (α := Fin n)).symm
    (isMonomialIdeal_edgeIdeal k (cycleGraph n))

end RenameTransport

/-! ### 2. Combinatorial Bridge-Minimality Criterion on `cycleEdgeIdealLift` -/

section CycleLiftBridge

/-- Canonical bijection `Fin n ≃ minimalMonomialGenFinset (cycleEdgeIdealLift n k)`. -/
noncomputable def cycleGenEquivLift (n : ℕ) (k : Type u) [CommRing k] [Nontrivial k]
    (hn : 3 ≤ n) : Fin n ≃ minimalMonomialGenFinset (cycleEdgeIdealLift n k) :=
  (cycleGenEquiv k hn).trans (renameGenEquiv (Equiv.ulift.{u} (α := Fin n)).symm
    (isMonomialIdeal_edgeIdeal k (cycleGraph n)))

/-- Definitional unfolding of `cycleGenEquivLift`. -/
lemma cycleGenEquivLift_def (n : ℕ) (k : Type u) [CommRing k] [Nontrivial k] (hn : 3 ≤ n) :
    cycleGenEquivLift n k hn = (cycleGenEquiv k hn).trans (renameGenEquiv
      (Equiv.ulift.{u} (α := Fin n)).symm (isMonomialIdeal_edgeIdeal k (cycleGraph n))) := by
  rw [cycleGenEquivLift]

private lemma map_cycleGenEquivLift_eq (n : ℕ) (k : Type u) [CommRing k] [Nontrivial k]
    (hn : 3 ≤ n) (S : Finset (Fin n)) :
    S.map (cycleGenEquivLift n k hn).toEmbedding = (S.map (cycleGenEquiv k hn).toEmbedding).map
      (renameGenEquiv (Equiv.ulift.{u} (α := Fin n)).symm
        (isMonomialIdeal_edgeIdeal k (cycleGraph n))).toEmbedding := by
  rw [cycleGenEquivLift_def, Finset.map_map]; rfl

/-- Coordinate evaluation of `cellLcmExp` on `cycleEdgeIdealLift n k`. -/
theorem cellLcmExp_map_cycleGenEquivLift_apply (n : ℕ) [NeZero n] (k : Type u) [CommRing k]
    [Nontrivial k] (hn : 3 ≤ n) (S : Finset (Fin n)) (v : Fin n) :
    cellLcmExp (S.map (cycleGenEquivLift n k hn).toEmbedding) ⟨v⟩ =
      if v ∈ cycleCover n S then 1 else 0 := by
  rw [map_cycleGenEquivLift_eq, cellLcmExp_map_renameGenEquiv]
  change (Finsupp.equivMapDomain (Equiv.ulift.{u} (α := Fin n)).symm _)
    ((Equiv.ulift.{u} (α := Fin n)).symm v) = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    cellLcmExp_map_cycleGenEquiv_apply]

/-- Equal `cellLcm` on `cycleEdgeIdealLift n k` is equivalent to equal `cycleCover n`. -/
theorem cellLcm_map_cycleGenEquivLift_eq_iff (n : ℕ) [NeZero n] (k : Type u) [CommRing k]
    [Nontrivial k] (hn : 3 ≤ n) (S T : Finset (Fin n)) :
    cellLcm (S.map (cycleGenEquivLift n k hn).toEmbedding) =
        cellLcm (T.map (cycleGenEquivLift n k hn).toEmbedding) ↔
      cycleCover n S = cycleCover n T := by
  rw [map_cycleGenEquivLift_eq, map_cycleGenEquivLift_eq, cellLcm_map_renameGenEquiv_eq_iff,
    cellLcm_map_cycleGenEquiv_eq_iff]

/-- Exact bridge image formula for `cycleEdgeIdealLift n k`. -/
theorem cellBridges_map_cycleGenEquivLift (n : ℕ) [NeZero n] (k : Type u) [CommRing k]
    [Nontrivial k] (hn : 3 ≤ n) (S : Finset (Fin n)) :
    cellBridges (cycleEdgeIdealLift n k) (S.map (cycleGenEquivLift n k hn).toEmbedding) =
      (cycleBridges n S).map (cycleGenEquivLift n k hn).toEmbedding := by
  rw [map_cycleGenEquivLift_eq, cellBridges_map_renameGenEquiv,
    cellBridges_map_cycleGenEquiv, Finset.map_map, cycleGenEquivLift_def]; rfl

/-- Translation of `smallestBridge` along `cycleGenEquivLift n k hn`. -/
theorem smallestBridge_map_cycleGenEquivLift (n : ℕ) [NeZero n] (k : Type u) [CommRing k]
    [Nontrivial k] (hn : 3 ≤ n) (ord₀ : LinearOrder (Fin n))
    (ord : LinearOrder (minimalMonomialGenFinset (cycleEdgeIdealLift n k)))
    (hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquivLift n k hn a) (cycleGenEquivLift n k hn b))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty)
    (h' : (cellBridges (cycleEdgeIdealLift n k)
      (S.map (cycleGenEquivLift n k hn).toEmbedding)).Nonempty) :
    smallestBridge ord (S.map (cycleGenEquivLift n k hn).toEmbedding) h' =
      cycleGenEquivLift n k hn (cycleSmallestBridge n ord₀ S h) :=
  smallestBridge_map_equiv (cycleGenEquivLift n k hn) (cycleBridges n)
    (cellBridges_map_cycleGenEquivLift n k hn) ord₀ ord hord (cycleSmallestBridge n ord₀)
    (cycleSmallestBridge_def n ord₀) h h'

/-- Pure combinatorial predicate capturing Barile--Macchia critical cells of `cycleGraph n`. -/
def IsCycleCritical (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ h : (cycleBridges n S).Nonempty, let b := cycleSmallestBridge n ord₀ S h
    ∃ b' ∉ S.erase b, ∃ h' : (cycleBridges n (insert b' (S.erase b))).Nonempty,
      cycleSmallestBridge n ord₀ (insert b' (S.erase b)) h' = b' ∧ @LT.lt _ ord₀.toLT b' b) ∧
  (∀ i ∉ S, ∀ h : (cycleBridges n (insert i S)).Nonempty,
    cycleSmallestBridge n ord₀ (insert i S) h ≠ i)

/-- Definitional unfolding of `IsCycleCritical`. -/
lemma isCycleCritical_def (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n)) (S : Finset (Fin n)) :
    IsCycleCritical n ord₀ S = ((∀ h : (cycleBridges n S).Nonempty,
      let b := cycleSmallestBridge n ord₀ S h
      ∃ b' ∉ S.erase b, ∃ h' : (cycleBridges n (insert b' (S.erase b))).Nonempty,
        cycleSmallestBridge n ord₀ (insert b' (S.erase b)) h' = b' ∧ @LT.lt _ ord₀.toLT b' b) ∧
      (∀ i ∉ S, ∀ h : (cycleBridges n (insert i S)).Nonempty,
        cycleSmallestBridge n ord₀ (insert i S) h ≠ i)) := by rw [IsCycleCritical]

/-- Characterization of `barileMacchiaMatching` on `cycleEdgeIdealLift n k`. -/
theorem mem_barileMacchiaMatching_cycleLift_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (k : Type u)
    [Field k] (ord₀ : LinearOrder (Fin n)) (ord : LinearOrder (minimalMonomialGenFinset
      (cycleEdgeIdealLift n k))) (hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquivLift n k hn a) (cycleGenEquivLift n k hn b))
    (S T : Finset (Fin n)) : (S.map (cycleGenEquivLift n k hn).toEmbedding,
      T.map (cycleGenEquivLift n k hn).toEmbedding) ∈
        barileMacchiaMatching (cycleEdgeIdealLift n k) ord ↔
      ∃ h : (cycleBridges n S).Nonempty, S.erase (cycleSmallestBridge n ord₀ S h) = T ∧
        ∀ ⦃S' : Finset (Fin n)⦄ (h' : (cycleBridges n S').Nonempty),
          S'.erase (cycleSmallestBridge n ord₀ S' h') = T → @LE.le _ ord₀.toLE
            (cycleSmallestBridge n ord₀ S h) (cycleSmallestBridge n ord₀ S' h') := by
  rw [barileMacchiaMatching_eq_bmStep2Edges]
  exact mem_bmStep2Edges_map_equiv (cycleGenEquivLift n k hn) (cycleBridges n)
    (cellBridges_map_cycleGenEquivLift n k hn) ord₀ ord hord (cycleSmallestBridge n ord₀)
    (cycleSmallestBridge_def n ord₀) S T

/-- Characterization of `IsCriticalCell` on `cycleEdgeIdealLift n k` via `IsCycleCritical`. -/
theorem isCriticalCell_barileMacchia_map_cycleGenEquivLift {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (k : Type u) [Field k] (ord₀ : LinearOrder (Fin n)) (ord : LinearOrder
      (minimalMonomialGenFinset (cycleEdgeIdealLift n k))) (hord : ∀ a b : Fin n,
      @LE.le _ ord₀.toLE a b ↔ @LE.le _ ord.toLE (cycleGenEquivLift n k hn a)
      (cycleGenEquivLift n k hn b)) (S : Finset (Fin n)) : IsCriticalCell (barileMacchiaMatching
      (cycleEdgeIdealLift n k) ord) (S.map (cycleGenEquivLift n k hn).toEmbedding) ↔
      IsCycleCritical n ord₀ S := by
  rw [isCycleCritical_def]
  exact isCriticalCell_barileMacchia_map_equiv (cycleGenEquivLift n k hn) (cycleBridges n)
    (cellBridges_map_cycleGenEquivLift n k hn) ord₀ ord hord (cycleSmallestBridge n ord₀)
    (cycleSmallestBridge_def n ord₀) (cycleBridges_subset n) S

/-- Distinct `cycleCover`s across adjacent `IsCycleCritical` cells imply `IsCycleBridgeMinimal`.
-/
theorem isCycleBridgeMinimal_of_distinct_critical_cover {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (k : Type u) [Field k] (ord₀ : LinearOrder (Fin n))
    (hdist : ∀ S T : Finset (Fin n), IsCycleCritical n ord₀ S → IsCycleCritical n ord₀ T →
      S.card = T.card + 1 → cycleCover n S ≠ cycleCover n T) : IsCycleBridgeMinimal n k := by
  let J := cycleEdgeIdealLift n k; let e := cycleGenEquivLift n k hn
  let ord := @linearOrderOfEquiv _ _ ord₀ e
  refine (isCycleBridgeMinimal_iff n k).mpr ⟨ord, ?_⟩; rw [barileMacchiaGradedResolution_def]
  refine morseGradedResolution_isMinimal_of_cellLcm_ne (isMonomialIdeal_cycleEdgeIdealLift n k)
    ord (isHomogeneousAcyclicMatching_barileMacchiaMatching J ord) fun r σ τ hlcm ↦ ?_
  let S := σ.1.map e.symm.toEmbedding; let T := τ.1.map e.symm.toEmbedding
  have hS := map_symm_map_equiv e σ.1; have hT := map_symm_map_equiv e τ.1
  have hord : ∀ a b, @LE.le _ ord₀.toLE a b ↔ @LE.le _ ord.toLE (e a) (e b) :=
    fun a b ↦ (@linearOrderOfEquiv_apply_le_iff _ _ ord₀ e a b).symm
  rw [← hS, ← hT, cellLcm_map_cycleGenEquivLift_eq_iff] at hlcm
  exact hdist S T
    ((isCriticalCell_barileMacchia_map_cycleGenEquivLift hn k ord₀ ord hord S).mp (hS ▸ σ.2.2))
    ((isCriticalCell_barileMacchia_map_cycleGenEquivLift hn k ord₀ ord hord T).mp (hT ▸ τ.2.2))
    (by rw [Finset.card_map, Finset.card_map, σ.2.1, τ.2.1]) hlcm

/-- Distinct `cycleCover`s across adjacent `IsCycleCritical` cells imply `IsBridgeMinimal`. -/
theorem isBridgeMinimal_of_isCycleBridgeMinimalOrder {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (k : Type) [Field k] (ord₀ : LinearOrder (Fin n))
    (hdist : ∀ S T : Finset (Fin n), IsCycleCritical n ord₀ S → IsCycleCritical n ord₀ T →
      S.card = T.card + 1 → cycleCover n S ≠ cycleCover n T) :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph n)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal n k).mp
    (isCycleBridgeMinimal_of_distinct_critical_cover hn k ord₀ hdist)

end CycleLiftBridge

/-! ### 3. Fast Bitmask & Depth-`n` Trie Decision Engine -/

section BitmaskTrieEngine

@[instance_reducible] private def ordOfList (n : ℕ) (order : List ℕ)
    (hmem : ∀ i : Fin n, i.1 ∈ order) : LinearOrder (Fin n) :=
  LinearOrder.lift' (fun i : Fin n ↦ order.idxOf i.1) fun i j h ↦ Fin.ext <|
    (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem i))).symm.trans
      (by simp_rw [show order.idxOf i.1 = order.idxOf j.1 from h]
          exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem j)))

private def maskToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ m.testBit i.1
private lemma mem_maskToFinset {n m : ℕ} {i : Fin n} :
    i ∈ maskToFinset n m ↔ m.testBit i.1 = true := by simp [maskToFinset]

private lemma maskToFinset_inj {n m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ n) (h₂ : m₂ < 2 ^ n)
    (heq : maskToFinset n m₁ = maskToFinset n m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq; intro k; by_cases hk : k < n
  · simpa only [mem_maskToFinset, Bool.coe_iff_coe] using Finset.ext_iff.mp heq ⟨k, hk⟩
  · have hp : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h₁ hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h₂ hp)]

private lemma maskToFinset_surj (n : ℕ) (S : Finset (Fin n)) :
    ∃ m < 2 ^ n, maskToFinset n m = S := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card (fun m : Fin (2 ^ n) ↦
    maskToFinset n m.1)).mpr ⟨fun a b h ↦ Fin.ext (maskToFinset_inj a.2 b.2 h),
    by simp [Fintype.card_fin]⟩).2 S; exact ⟨m, hm, rfl⟩

private lemma two_pow_shift_lt {n : ℕ} (a : Fin n) : 1 <<< a.1 < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) a.2

private lemma maskToFinset_or_shift (n m : ℕ) (a : Fin n) :
    maskToFinset n (m ||| (1 <<< a.1)) = insert a (maskToFinset n m) := by
  ext x; rw [Finset.mem_insert, mem_maskToFinset, mem_maskToFinset, Nat.testBit_or,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx, show a.1 ≠ x.1 from fun h ↦ hx (Fin.ext h.symm)]

private lemma maskToFinset_xor_shift (n m : ℕ) {a : Fin n} (ha : a ∈ maskToFinset n m) :
    maskToFinset n (m ^^^ (1 <<< a.1)) = (maskToFinset n m).erase a := by
  ext x; rw [Finset.mem_erase, mem_maskToFinset, mem_maskToFinset, Nat.testBit_xor,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hx : x = a
  · subst hx; simp [mem_maskToFinset.mp ha]
  · simp [hx, show a.1 ≠ x.1 from fun h ↦ hx (Fin.ext h.symm)]

private def maskCard : ℕ → ℕ → ℕ
  | 0, _ => 0 | d + 1, m => (m &&& 1) + maskCard d (m >>> 1)
private lemma maskCard_le (d m : ℕ) : maskCard d m ≤ d := by
  induction d generalizing m with
  | zero => exact le_rfl
  | succ d ih => rw [maskCard, Nat.and_one_is_mod]; have := ih (m >>> 1); omega
private lemma maskCard_eq_card (d m : ℕ) : maskCard d m = (maskToFinset d m).card := by
  induction d generalizing m with
  | zero => simp [maskCard, maskToFinset]
  | succ d ih =>
    rw [maskToFinset, Finset.card_filter, Fin.sum_univ_succ, maskCard, ih, maskToFinset,
      Finset.card_filter]; congr 1
    · rw [Fin.val_zero, Nat.testBit_zero, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    · simp [Nat.testBit_shiftRight, Nat.add_comm]

private lemma testBit_prev {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m < 2 ^ n) (i : Fin n) :
    ((m <<< 1) ||| (m >>> (n - 1))).testBit i.1 = m.testBit (i - 1).1 := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have h1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | _
  · obtain rfl : i = 0 := Fin.ext hi0
    have hv : (0 - 1 : Fin n).1 = n - 1 := by rw [zero_sub, Fin.val_neg, h1]; split_ifs <;> omega
    rw [hv, Fin.val_zero, add_zero]; simp
  · have hlt := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) (by omega : n ≤ n - 1 + i.1)))
    have hv : (i - 1).1 = i.1 - 1 := by
      rw [Fin.coe_sub_iff_le.mpr (Fin.le_iff_val_le_val.mpr (by rw [h1]; omega)), h1]
    rw [decide_eq_true (by omega : i.1 ≥ 1), Bool.true_and, hlt, Bool.or_false, hv]

private lemma testBit_next {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m < 2 ^ n) (i : Fin n) :
    ((m >>> 1) ||| ((m &&& 1) <<< (n - 1))).testBit i.1 = m.testBit (i + 1).1 := by
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and]
  have h1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : i.1 + 1 < n
  · rw [decide_eq_false (by omega : ¬ (i.1 ≥ n - 1)), Bool.false_and, Bool.or_false, add_comm 1 i.1,
      show (i + 1).1 = i.1 + 1 by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]]
  · have hi_eq : i.1 = n - 1 := by omega
    have hm_lt := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) (by omega : n ≤ 1 + i.1)))
    have hv : (i + 1).1 = 0 := by
      rw [Fin.val_add, h1, hi_eq, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    rw [hm_lt, Bool.false_or, decide_eq_true (by omega : i.1 ≥ n - 1), Bool.true_and, hi_eq,
      Nat.sub_self, hv, Nat.testBit_zero, show (1 : ℕ).testBit 0 = true from rfl, Bool.and_true]

private def maskCover (n m : ℕ) : ℕ := (m ||| (m <<< 1) ||| (m >>> (n - 1))) % (1 <<< n)
private lemma maskCover_lt (n m : ℕ) : maskCover n m < 2 ^ n := by
  rw [maskCover, Nat.shiftLeft_eq 1 n, one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
private lemma maskCover_spec {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m < 2 ^ n) :
    maskToFinset n (maskCover n m) = cycleCover n (maskToFinset n m) := by
  ext v; simp only [mem_maskToFinset, mem_cycleCover_iff, maskCover, Nat.shiftLeft_eq 1 n,
    one_mul, Nat.testBit_mod_two_pow, decide_eq_true v.2, Bool.true_and, Nat.or_assoc,
    Nat.testBit_or, Bool.or_eq_true, testBit_prev hn hm v]

private def maskBridges (n m : ℕ) : ℕ :=
  m &&& ((m <<< 1) ||| (m >>> (n - 1))) &&& ((m >>> 1) ||| ((m &&& 1) <<< (n - 1)))
private lemma maskBridges_spec {n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hm : m < 2 ^ n) :
    maskToFinset n (maskBridges n m) = cycleBridges n (maskToFinset n m) := by
  ext v; simp only [mem_maskToFinset, mem_cycleBridges_iff, maskBridges, Nat.testBit_and,
    Bool.and_eq_true, testBit_prev hn hm v, testBit_next hn hm v, and_assoc]

private def findFirstSet (mask : ℕ) : List ℕ → Option ℕ
  | [] => none | i :: rest => if mask.testBit i then some i else findFirstSet mask rest

private lemma findFirstSet_spec (mask : ℕ) : ∀ l : List ℕ,
    (findFirstSet mask l = none → ∀ x ∈ l, mask.testBit x = false) ∧
    (∀ b, findFirstSet mask l = some b →
      b ∈ l ∧ mask.testBit b = true ∧ ∀ x ∈ l, mask.testBit x = true → l.idxOf b ≤ l.idxOf x)
  | [] => ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ by simp [findFirstSet] at h⟩
  | a :: t => by
    obtain ⟨ihN, ihS⟩ := findFirstSet_spec mask t
    rw [findFirstSet]; split_ifs with ha
    · exact ⟨fun h ↦ False.elim (by cases h), fun b h ↦ by
        obtain rfl := Option.some.inj h; exact ⟨List.mem_cons_self, ha, fun _ _ _ ↦ by simp⟩⟩
    · refine ⟨fun h x hx ↦ ?_, fun b h ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        exacts [Bool.eq_false_iff.mpr ha, ihN h x hx]
      · obtain ⟨hbm, hbb, hbmin⟩ := ihS b h
        refine ⟨List.mem_cons_of_mem a hbm, hbb, fun x hx hxb ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hxb ha
        · rw [List.idxOf_cons_ne t (fun he : a = b ↦ ha (he ▸ hbb)),
            List.idxOf_cons_ne t (fun he : a = x ↦ ha (he ▸ hxb))]
          exact Nat.succ_le_succ (hbmin x hxt hxb)

private lemma findFirstSet_bridges_some_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (order : List ℕ)
    (hmem : ∀ i : Fin n, i.1 ∈ order) (hbound : ∀ x ∈ order, x < n) {m b : ℕ} (hm : m < 2 ^ n) :
    findFirstSet (maskBridges n m) order = some b ↔
      ∃ (hb : b < n) (hne : (cycleBridges n (maskToFinset n m)).Nonempty),
        cycleSmallestBridge n (ordOfList n order hmem) (maskToFinset n m) hne = ⟨b, hb⟩ := by
  have to_sb : ∀ {c}, findFirstSet (maskBridges n m) order = some c →
      ∃ (hc : c < n) (hne : (cycleBridges n (maskToFinset n m)).Nonempty),
        cycleSmallestBridge n (ordOfList n order hmem) (maskToFinset n m) hne = ⟨c, hc⟩ := by
    intro c hffs; obtain ⟨hcm, hcb, hcmin⟩ := (findFirstSet_spec _ order).2 c hffs
    have hbr : (⟨c, hbound c hcm⟩ : Fin n) ∈ cycleBridges n (maskToFinset n m) := by
      rw [← maskBridges_spec hn hm, mem_maskToFinset]; exact hcb
    refine ⟨hbound c hcm, ⟨_, hbr⟩, (cycleSmallestBridge_eq_iff _ _ _).mpr ⟨hbr, fun x hx ↦
      hcmin x.1 (hmem x) (by rwa [← maskBridges_spec hn hm, mem_maskToFinset] at hx)⟩⟩
  refine ⟨fun h ↦ to_sb h, fun ⟨hb, hne, hsb⟩ ↦ ?_⟩
  cases hc : findFirstSet (maskBridges n m) order with
  | none =>
    obtain ⟨i, hi⟩ := hne; rw [← maskBridges_spec hn hm, mem_maskToFinset] at hi
    have hf := (findFirstSet_spec _ order).1 hc i.1 (hmem i); rw [hi] at hf; cases hf
  | some c =>
    obtain ⟨_, hne', hsb'⟩ := to_sb hc
    exact congrArg (some ∘ Fin.val) (hsb'.symm.trans
      ((cycleSmallestBridge_congr _ rfl hne' hne).trans hsb))

private def isCriticalMask (n : ℕ) (order : List ℕ) (m : ℕ) : Bool :=
  (match findFirstSet (maskBridges n m) order with
  | none => true
  | some b =>
    let m' := m ^^^ (1 <<< b); let idxB := order.idxOf b
    order.any fun i ↦ !(m'.testBit i) && Nat.blt (order.idxOf i) idxB &&
      (findFirstSet (maskBridges n (m' ||| (1 <<< i))) order == some i)) &&
    order.all fun i ↦ m.testBit i ||
      (findFirstSet (maskBridges n (m ||| (1 <<< i))) order != some i)

private lemma isCriticalMask_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (order : List ℕ)
    (hmem : ∀ i : Fin n, i.1 ∈ order) (hbound : ∀ x ∈ order, x < n) {m : ℕ} (hm : m < 2 ^ n) :
    isCriticalMask n order m = true ↔
      IsCycleCritical n (ordOfList n order hmem) (maskToFinset n m) := by
  let ord₀ := ordOfList n order hmem; let S := maskToFinset n m
  have hsb_ins : ∀ {m'} (hm' : m' < 2 ^ n) {j : Fin n},
      findFirstSet (maskBridges n (m' ||| (1 <<< j.1))) order = some j.1 ↔
        ∃ h', cycleSmallestBridge n ord₀ (insert j (maskToFinset n m')) h' = j :=
    fun {m'} hm' {j} ↦ by
    have heq := maskToFinset_or_shift n m' j
    rw [findFirstSet_bridges_some_iff hn order hmem hbound
      (Nat.or_lt_two_pow hm' (two_pow_shift_lt j))]
    exact ⟨fun ⟨_, h', hs⟩ ↦ ⟨heq ▸ h', (cycleSmallestBridge_congr ord₀ heq.symm _ h').trans hs⟩,
      fun ⟨h', hs⟩ ↦ ⟨j.2, heq.symm ▸ h', (cycleSmallestBridge_congr ord₀ heq _ h').trans hs⟩⟩
  rw [isCriticalMask, Bool.and_eq_true, isCycleCritical_def]; refine and_congr ?_ ?_
  · cases hffs : findFirstSet (maskBridges n m) order with
    | none =>
      refine ⟨fun _ ⟨i, hi⟩ ↦ ?_, fun _ ↦ rfl⟩
      rw [← maskBridges_spec hn hm, mem_maskToFinset] at hi
      have hf := (findFirstSet_spec _ order).1 hffs i.1 (hmem i); rw [hi] at hf; cases hf
    | some b =>
      obtain ⟨hb, hS, hsb⟩ := (findFirstSet_bridges_some_iff hn order hmem hbound hm).mp hffs
      have hb_er : maskToFinset n (m ^^^ (1 <<< b)) =
          S.erase (cycleSmallestBridge n ord₀ S hS) :=
        hsb ▸ maskToFinset_xor_shift n m (hsb ▸ cycleSmallestBridge_mem n ord₀ hS)
      have hm_er : m ^^^ (1 <<< b) < 2 ^ n := Nat.xor_lt_two_pow hm (two_pow_shift_lt ⟨b, hb⟩)
      simp only [List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_iff_eq]
      refine ⟨fun ⟨i, him, ⟨⟨hbit, hidx⟩, hffs'⟩⟩ _ ↦ ?_, fun h ↦ ?_⟩
      · let iFin : Fin n := ⟨i, hbound i him⟩; have heq := congrArg (insert iFin) hb_er
        obtain ⟨hne', hsb'⟩ := (hsb_ins hm_er (j := iFin)).mp hffs'
        refine ⟨iFin, (fun hm' ↦ by rw [← hb_er, mem_maskToFinset, hbit] at hm'; cases hm'),
          heq ▸ hne', (cycleSmallestBridge_congr ord₀ heq.symm _ hne').trans hsb', ?_⟩
        change order.idxOf i < order.idxOf (cycleSmallestBridge n ord₀ S hS).1; rw [hsb]; exact hidx
      · obtain ⟨b', hb'_not, h', hsb', hlt⟩ := h hS; have heq := congrArg (insert b') hb_er
        have hffs' := (hsb_ins hm_er (j := b')).mpr
          ⟨heq.symm ▸ h', (cycleSmallestBridge_congr ord₀ heq _ h').trans hsb'⟩
        have hlt' : order.idxOf b'.1 < order.idxOf (cycleSmallestBridge n ord₀ S hS).1 := hlt
        rw [hsb] at hlt'
        exact ⟨b'.1, hmem b', ⟨⟨Bool.eq_false_iff.mpr fun ht ↦
          hb'_not (hb_er ▸ mem_maskToFinset.mpr ht), hlt'⟩, hffs'⟩⟩
  · rw [List.all_eq_true]; refine ⟨fun hno i hiS h hsb ↦ ?_, fun hno i him ↦ ?_⟩
    · have hf := hno i.1 (hmem i)
      have hiF : m.testBit i.1 = false := Bool.eq_false_iff.mpr fun ht ↦
        hiS (mem_maskToFinset.mpr ht)
      rw [hiF, Bool.false_or, bne_iff_ne] at hf; exact hf ((hsb_ins hm (j := i)).mpr ⟨h, hsb⟩)
    · cases hbit : m.testBit i with
      | true => simp
      | false =>
        rw [Bool.false_or, bne_iff_ne]; intro hffs; let iFin : Fin n := ⟨i, hbound i him⟩
        obtain ⟨hne', hsb'⟩ := (hsb_ins hm (j := iFin)).mp hffs
        exact hno iFin (fun hm' ↦ by rw [mem_maskToFinset.mp hm'] at hbit; cases hbit) hne' hsb'

private inductive CoverMaskTrie : ℕ → Type
  | empty {d} : CoverMaskTrie d | leaf (cardMask : ℕ) : CoverMaskTrie 0
  | node {d} (zero one : CoverMaskTrie d) : CoverMaskTrie (d + 1)

private def CoverMaskTrie.singleton : (d : ℕ) → ℕ → ℕ → CoverMaskTrie d
  | 0, _, cm => .leaf cm
  | d + 1, cov, cm => if cov &&& 1 == 0 then .node (singleton d (cov >>> 1) cm) .empty
    else .node .empty (singleton d (cov >>> 1) cm)
private def CoverMaskTrie.merge : ∀ {d}, CoverMaskTrie d → CoverMaskTrie d → CoverMaskTrie d
  | _, .empty, t => t | _, t, .empty => t | 0, .leaf a, .leaf b => .leaf (a ||| b)
  | _ + 1, .node z1 o1, .node z2 o2 => .node (merge z1 z2) (merge o1 o2)
private def CoverMaskTrie.lookup : ∀ {d}, ℕ → CoverMaskTrie d → ℕ
  | _, _, .empty => 0 | 0, _, .leaf c => c
  | _ + 1, cov, .node z o => if cov &&& 1 == 0 then z.lookup (cov >>> 1) else o.lookup (cov >>> 1)
private def CoverMaskTrie.noAdj : ∀ {d}, CoverMaskTrie d → Bool
  | _, .empty => true | 0, .leaf c => (c &&& (c >>> 1)) == 0
  | _ + 1, .node z o => z.noAdj && o.noAdj

private lemma CoverMaskTrie.testBit_lookup_singleton_self {d cov cm r : ℕ}
    (hr : cm.testBit r = true) : ((singleton d cov cm).lookup cov).testBit r = true := by
  induction d generalizing cov with
  | zero => exact hr
  | succ d ih =>
    rw [singleton]; split_ifs with h <;> simp only [lookup, h, ↓reduceIte, Bool.false_eq_true]
    · exact ih
    · exact ih
private lemma CoverMaskTrie.testBit_lookup_merge {d cov r : ℕ} (t₁ t₂ : CoverMaskTrie d) :
    ((merge t₁ t₂).lookup cov).testBit r =
      ((t₁.lookup cov).testBit r || (t₂.lookup cov).testBit r) := by
  induction d generalizing cov with
  | zero => cases t₁ <;> cases t₂ <;> simp [merge, lookup, Nat.testBit_or]
  | succ d ih => cases t₁ <;> cases t₂ <;> simp only [merge, lookup] <;>
      first | (simp; done) | (split_ifs <;> exact ih _ _)
private lemma CoverMaskTrie.noAdj_lookup {d cov r : ℕ} {t : CoverMaskTrie d}
    (hno : t.noAdj = true) (h1 : (t.lookup cov).testBit (r + 1) = true) :
    (t.lookup cov).testBit r = false := by
  induction d generalizing cov with
  | zero => cases t with
    | empty => simp [lookup] at h1
    | leaf c =>
      simp only [noAdj, beq_iff_eq] at hno; simp only [lookup] at h1 ⊢
      simpa [Nat.testBit_and, Nat.testBit_shiftRight, add_comm 1 r, h1] using
        congrArg (fun x : ℕ ↦ x.testBit r) hno
  | succ d ih => cases t with
    | empty => simp [lookup] at h1
    | node z o =>
      simp only [noAdj, Bool.and_eq_true] at hno; simp only [lookup] at h1 ⊢
      split_ifs at h1 ⊢ <;> [exact ih hno.1 h1; exact ih hno.2 h1]

private def buildTrieDC (n : ℕ) (crit : ℕ → Bool) : ℕ → ℕ → CoverMaskTrie n
  | 0, m => if crit m then .singleton n (maskCover n m) (1 <<< maskCard n m) else .empty
  | d + 1, m => .merge (buildTrieDC n crit d m) (buildTrieDC n crit d (m + (1 <<< d)))

private lemma testBit_lookup_buildTrieDC (n : ℕ) (crit : ℕ → Bool) (d base m : ℕ)
    (hlo : base ≤ m) (hhi : m < base + 2 ^ d) (hcrit : crit m = true) :
    ((buildTrieDC n crit d base).lookup (maskCover n m)).testBit (maskCard n m) = true := by
  induction d generalizing base with
  | zero =>
    have hm : m = base := by simp at hhi; omega
    subst hm; rw [buildTrieDC, ite_eq_left_iff.mpr fun h ↦ absurd hcrit h]
    exact CoverMaskTrie.testBit_lookup_singleton_self
      (by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true rfl])
  | succ d ih =>
    rw [buildTrieDC, CoverMaskTrie.testBit_lookup_merge, Bool.or_eq_true]
    by_cases hlt : m < base + 2 ^ d
    · exact Or.inl (ih base hlo hlt)
    · have hp : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact Or.inr (ih (base + (1 <<< d)) (by omega) (by rw [hp]; omega))

private lemma distinct_cover_of_buildTrie {n : ℕ} [NeZero n] (hn : 2 ≤ n) (crit : ℕ → Bool)
    (htrie : (buildTrieDC n crit n 0).noAdj = true) {mS mT : ℕ}
    (hmS : mS < 2 ^ n) (hmT : mT < 2 ^ n) (hS : crit mS = true) (hT : crit mT = true)
    (hcard : (maskToFinset n mS).card = (maskToFinset n mT).card + 1) :
    cycleCover n (maskToFinset n mS) ≠ cycleCover n (maskToFinset n mT) := by
  intro hcov
  have hmc : maskCover n mS = maskCover n mT := maskToFinset_inj (maskCover_lt n mS)
    (maskCover_lt n mT) (by rw [maskCover_spec hn hmS, maskCover_spec hn hmT, hcov])
  have hbS := testBit_lookup_buildTrieDC n crit n 0 mS (Nat.zero_le _) (by simpa using hmS) hS
  have hbT := testBit_lookup_buildTrieDC n crit n 0 mT (Nat.zero_le _) (by simpa using hmT) hT
  rw [maskCard_eq_card, hcard] at hbS; rw [maskCard_eq_card, ← hmc] at hbT
  have hf := CoverMaskTrie.noAdj_lookup htrie hbS; rw [hbT] at hf; cases hf

private def countCritCard (n : ℕ) (crit : ℕ → Bool) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => if (maskCard n m == r) && crit m then 1 else 0
  | d + 1, m => countCritCard n crit r d m + countCritCard n crit r d (m + (1 <<< d))

private lemma countCritCard_spec (n : ℕ) (crit : ℕ → Bool) (r d base : ℕ) :
    countCritCard n crit r d base = ((Finset.Ico base (base + 2 ^ d)).filter
      fun m ↦ maskCard n m = r ∧ crit m = true).card := by
  induction d generalizing base with
  | zero =>
    rw [countCritCard, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases h : maskCard n base = r ∧ crit base = true <;>
      simp [h, Bool.and_eq_true, beq_iff_eq]
  | succ d ih =>
    have hp : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
    have hs : Finset.Ico base (base + 2 ^ (d + 1)) = Finset.Ico base (base + 2 ^ d) ∪
        Finset.Ico (base + 2 ^ d) ((base + 2 ^ d) + 2 ^ d) := by
      rw [show base + 2 ^ (d + 1) = (base + 2 ^ d) + 2 ^ d by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    rw [countCritCard, ih base, ih _, hp, hs, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega)]

private lemma countCritCard_eq_zero_of_lt {n : ℕ} (crit : ℕ → Bool) {r : ℕ} (hr : n < r) :
    countCritCard n crit r n 0 = 0 := by
  rw [countCritCard_spec, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ _; have := maskCard_le n m; omega

private lemma card_criticalCells_eq_count {n : ℕ} {k : Type u} [Field k] (hn : 3 ≤ n)
    {A : Set (TaylorCell (cycleEdgeIdealLift n k) × TaylorCell (cycleEdgeIdealLift n k))}
    (crit : ℕ → Bool) (hcrit : ∀ m < 2 ^ n,
      IsCriticalCell A ((maskToFinset n m).map (cycleGenEquivLift n k hn).toEmbedding) ↔
        crit m = true) (i : ℕ) :
    morseRank (cycleEdgeIdealLift n k) A i = countCritCard n crit i n 0 := by
  let e := cycleGenEquivLift n k hn
  rw [morseRank_def, countCritCard_spec n crit i n 0, Nat.zero_add, ← Finset.range_eq_Ico]
  refine (Finset.card_nbij (fun m ↦ (maskToFinset n m).map e.toEmbedding)
    (fun m hm ↦ ?_) (fun m₁ h₁ m₂ h₂ heq ↦ ?_) (fun σ hσ ↦ ?_)).symm
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_coe, mem_criticalCellsOfCard_iff, Finset.card_map, ← maskCard_eq_card]
    exact ⟨hm.2.1, (hcrit m hm.1).mpr hm.2.2⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h₁ h₂
    exact maskToFinset_inj h₁.1 h₂.1 (Finset.map_injective e.toEmbedding heq)
  · simp only [Finset.mem_coe, mem_criticalCellsOfCard_iff] at hσ
    obtain ⟨m, hm, hmS⟩ := maskToFinset_surj n (σ.map e.symm.toEmbedding)
    have hσeq : (maskToFinset n m).map e.toEmbedding = σ := by rw [hmS, map_symm_map_equiv e σ]
    refine ⟨m, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ?_, ?_⟩), hσeq⟩
    · rw [maskCard_eq_card, hmS, Finset.card_map, hσ.1]
    · exact (hcrit m hm).mp (hσeq.symm ▸ hσ.2)

end BitmaskTrieEngine

/-! ### 4. Positive Bridge-Minimality (`n ∈ {3, 4, 5, 6, 7, 8, 10}`) and `C_9` Betti Numbers -/

section PositiveAndNineBetti

private lemma isCycleBridgeMinimal_of_trie_check (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (order : List ℕ) (hord : (∀ i : Fin n, i.1 ∈ order) ∧ (∀ x ∈ order, x < n))
    (htrie : (buildTrieDC n (isCriticalMask n order) n 0).noAdj = true)
    (k : Type u) [Field k] : IsCycleBridgeMinimal n k := by
  refine isCycleBridgeMinimal_of_distinct_critical_cover hn k (ordOfList n order hord.1)
    fun S T hS hT hcard ↦ ?_
  obtain ⟨mS, hmS, rfl⟩ := maskToFinset_surj n S; obtain ⟨mT, hmT, rfl⟩ := maskToFinset_surj n T
  exact distinct_cover_of_buildTrie (by omega) (isCriticalMask n order) htrie hmS hmT
    ((isCriticalMask_iff (by omega) order hord.1 hord.2 hmS).mpr hS)
    ((isCriticalMask_iff (by omega) order hord.1 hord.2 hmT).mpr hT) hcard

/-- `cycleGraph 3` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_three (k : Type u) [Field k] : IsCycleBridgeMinimal 3 k :=
  isCycleBridgeMinimal_of_trie_check 3 (by decide) [0, 1, 2] (by decide) (by decide) k
/-- `cycleGraph 4` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_four (k : Type u) [Field k] : IsCycleBridgeMinimal 4 k :=
  isCycleBridgeMinimal_of_trie_check 4 (by decide) [0, 1, 2, 3] (by decide) (by decide) k
/-- `cycleGraph 5` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_five (k : Type u) [Field k] : IsCycleBridgeMinimal 5 k :=
  isCycleBridgeMinimal_of_trie_check 5 (by decide) [0, 1, 2, 3, 4] (by decide) (by decide) k
/-- `cycleGraph 6` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_six (k : Type u) [Field k] : IsCycleBridgeMinimal 6 k :=
  isCycleBridgeMinimal_of_trie_check 6 (by decide) [0, 1, 2, 3, 4, 5] (by decide) (by decide) k
/-- `cycleGraph 7` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_seven (k : Type u) [Field k] : IsCycleBridgeMinimal 7 k :=
  isCycleBridgeMinimal_of_trie_check 7 (by decide) [0, 1, 2, 3, 4, 5, 6]
    (by decide) (by decide) k
/-- `cycleGraph 8` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_eight (k : Type u) [Field k] : IsCycleBridgeMinimal 8 k :=
  isCycleBridgeMinimal_of_trie_check 8 (by decide) [0, 2, 4, 6, 1, 3, 5, 7]
    (by decide) (by decide) k
/-- `cycleGraph 10` is bridge-minimal over every field `k : Type u`. -/
theorem isCycleBridgeMinimal_ten (k : Type u) [Field k] : IsCycleBridgeMinimal 10 k :=
  isCycleBridgeMinimal_of_trie_check 10 (by decide) [0, 2, 4, 6, 8, 1, 5, 7, 3, 9]
    (by decide) (by decide) k

/-- `edgeIdeal k (cycleGraph 3)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_three (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 3)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 3 k).mp (isCycleBridgeMinimal_three k)
/-- `edgeIdeal k (cycleGraph 4)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_four (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 4)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 4 k).mp (isCycleBridgeMinimal_four k)
/-- `edgeIdeal k (cycleGraph 5)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_five (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 5)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 5 k).mp (isCycleBridgeMinimal_five k)
/-- `edgeIdeal k (cycleGraph 6)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_six (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 6)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 6 k).mp (isCycleBridgeMinimal_six k)
/-- `edgeIdeal k (cycleGraph 7)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_seven (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 7)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 7 k).mp (isCycleBridgeMinimal_seven k)
/-- `edgeIdeal k (cycleGraph 8)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_eight (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 8)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 8 k).mp (isCycleBridgeMinimal_eight k)
/-- `edgeIdeal k (cycleGraph 10)` is bridge-minimal over every field `k : Type`. -/
theorem isBridgeMinimal_cycleGraph_ten (k : Type) [Field k] :
    IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 10)) :=
  (isCycleBridgeMinimal_iff_isBridgeMinimal 10 k).mp (isCycleBridgeMinimal_ten k)

private def isCrit9 (m : ℕ) : Bool :=
  if maskCover 9 m == 415 then isCriticalMask 9 [7, 8, 0, 1, 2, 3, 4, 5, 6] m
  else isCriticalMask 9 [0, 1, 2, 3, 4, 5, 6, 7, 8] m

/-- **Characteristic-independent total Betti numbers of `C_9`**: for every field `k : Type u`,
the quotient `R / I(C_9)` has total Betti numbers `[1, 9, 27, 39, 27, 9, 2, 0, 0, 0]` (`0` above).
-/
theorem totalBetti_cycleGraph_nine (k : Type u) [Field k] :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 0 = 1 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 1 = 9 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 2 = 27 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 3 = 39 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 4 = 27 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 5 = 9 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 6 = 2 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 7 = 0 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 8 = 0 ∧
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) 9 = 0 ∧
    ∀ i : ℕ, 10 ≤ i → TauCeti.mvPolyTotalBetti
      (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) i = 0 := by
  classical
  let J := cycleEdgeIdealLift 9 k; let e := cycleGenEquivLift 9 k (by decide : 3 ≤ 9)
  let ordC := [0, 1, 2, 3, 4, 5, 6, 7, 8]; let ordR := [7, 8, 0, 1, 2, 3, 4, 5, 6]
  let ordC₀ := ordOfList 9 ordC (by decide); let ordR₀ := ordOfList 9 ordR (by decide)
  let ordCyc := @linearOrderOfEquiv _ _ ordC₀ e; let ordRot := @linearOrderOfEquiv _ _ ordR₀ e
  let p₀ := cellLcm ((maskToFinset 9 399).map e.toEmbedding)
  let A := ⋃ p, barileMacchiaMatchingOn (if p = p₀ then ordRot else ordCyc) {σ | cellLcm σ = p}
  have hA : IsHomogeneousAcyclicMatching J A :=
    isHomogeneousAcyclicMatching_iUnion_cellLcm_fiber _
      (fun _ ↦ isHomogeneousAcyclicMatching_barileMacchiaMatchingOn _ _)
      (fun _ _ he ↦ mem_cells_of_mem_barileMacchiaMatchingOn _ he)
  have hcrit_fiber (σ : TaylorCell J) : IsCriticalCell A σ ↔
      IsCriticalCell (barileMacchiaMatching J (if cellLcm σ = p₀ then ordRot else ordCyc)) σ := by
    have hmem : ∀ o p e', e' ∈ barileMacchiaMatchingOn o {τ | cellLcm τ = p} →
        (σ = e'.1 ∨ σ = e'.2) → p = cellLcm σ := by
      rintro o p e' he' (rfl | rfl)
      · exact (mem_cells_of_mem_barileMacchiaMatchingOn _ he').1.symm
      · exact (mem_cells_of_mem_barileMacchiaMatchingOn _ he').2.symm
    rw [isCriticalCell_iff, isCriticalCell_iff, barileMacchiaMatching_def,
      barileMacchiaMatchingOn_eq_iUnion_cellLcm_fiber]
    simp only [A, Set.univ_inter, Set.mem_iUnion]
    exact ⟨fun h e' ⟨_, he'⟩ ↦ ⟨fun h1 ↦ (h e' ⟨_, (hmem _ _ _ he' (.inl h1)) ▸ he'⟩).1 h1,
        fun h2 ↦ (h e' ⟨_, (hmem _ _ _ he' (.inr h2)) ▸ he'⟩).2 h2⟩,
      fun h e' ⟨_, he'⟩ ↦ ⟨fun h1 ↦ (h e' ⟨_, (hmem _ _ _ he' (.inl h1)) ▸ he'⟩).1 h1,
        fun h2 ↦ (h e' ⟨_, (hmem _ _ _ he' (.inr h2)) ▸ he'⟩).2 h2⟩⟩
  have hp₀_iff {m : ℕ} (hm : m < 2 ^ 9) :
      cellLcm ((maskToFinset 9 m).map e.toEmbedding) = p₀ ↔ maskCover 9 m = 415 := by
    rw [show p₀ = cellLcm ((maskToFinset 9 399).map e.toEmbedding) from rfl,
      cellLcm_map_cycleGenEquivLift_eq_iff, ← maskCover_spec (by decide) hm,
      ← maskCover_spec (by decide) (by decide : 399 < 2 ^ 9),
      show maskCover 9 399 = 415 from by decide]
    exact ⟨fun h ↦ maskToFinset_inj (maskCover_lt 9 m) (by decide : 415 < 2 ^ 9) h,
      congrArg (maskToFinset 9)⟩
  have hcrit_mask (m : ℕ) (hm : m < 2 ^ 9) :
      IsCriticalCell A ((maskToFinset 9 m).map e.toEmbedding) ↔ isCrit9 m = true := by
    rw [hcrit_fiber, isCrit9]
    have hord_of : ∀ (o : List ℕ) (hm' : ∀ i : Fin 9, i.1 ∈ o) a b,
        @LE.le _ (ordOfList 9 o hm').toLE a b ↔
          @LE.le _ (@linearOrderOfEquiv _ _ (ordOfList 9 o hm') e).toLE (e a) (e b) :=
      fun o hm' a b ↦ (@linearOrderOfEquiv_apply_le_iff _ _ (ordOfList 9 o hm') e a b).symm
    by_cases hp : cellLcm ((maskToFinset 9 m).map e.toEmbedding) = p₀
    · simp only [hp, beq_iff_eq.mpr ((hp₀_iff hm).mp hp), ↓reduceIte]
      rw [isCriticalCell_barileMacchia_map_cycleGenEquivLift (by decide) k ordR₀ ordRot
        (hord_of ordR _), isCriticalMask_iff (by decide) ordR _ (by decide) hm]
    · simp only [hp, beq_false_of_ne fun h ↦ hp ((hp₀_iff hm).mpr h), ↓reduceIte,
        Bool.false_eq_true]
      rw [isCriticalCell_barileMacchia_map_cycleGenEquivLift (by decide) k ordC₀ ordCyc
        (hord_of ordC _), isCriticalMask_iff (by decide) ordC _ (by decide) hm]
  have htrie : (buildTrieDC 9 isCrit9 9 0).noAdj = true := by decide
  have hmin :
      (morseGradedResolution (isMonomialIdeal_cycleEdgeIdealLift 9 k) ordCyc hA).IsMinimal := by
    refine morseGradedResolution_isMinimal_of_cellLcm_ne (isMonomialIdeal_cycleEdgeIdealLift 9 k)
      ordCyc hA fun r σ τ hlcm ↦ ?_
    obtain ⟨mS, hmS, hS⟩ := maskToFinset_surj 9 (σ.1.map e.symm.toEmbedding)
    obtain ⟨mT, hmT, hT⟩ := maskToFinset_surj 9 (τ.1.map e.symm.toEmbedding)
    have hσ := hS ▸ map_symm_map_equiv e σ.1; have hτ := hT ▸ map_symm_map_equiv e τ.1
    rw [← hσ, ← hτ, cellLcm_map_cycleGenEquivLift_eq_iff] at hlcm
    exact distinct_cover_of_buildTrie (by decide) isCrit9 htrie hmS hmT
      ((hcrit_mask mS hmS).mp (hσ ▸ σ.2.2)) ((hcrit_mask mT hmT).mp (hτ ▸ τ.2.2))
      (by rw [hS, hT, Finset.card_map, Finset.card_map, σ.2.1, τ.2.1]) hlcm
  have hb (i : ℕ) :
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) i =
        countCritCard 9 isCrit9 i 9 0 := by
    rw [← TauCeti.mvPolyTotalBetti_quotient_renameEquiv
      (Equiv.ulift.{u} (α := Fin 9)).symm ((cycleGraph 9).edgeIdeal k) i,
      mvPolyTotalBetti_quotient_eq_morseRank_sameUniv
        (isMonomialIdeal_cycleEdgeIdealLift 9 k) ordCyc hA hmin i,
      card_criticalCells_eq_count (by decide) isCrit9 hcrit_mask i]
  have hc : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map (fun r ↦ countCritCard 9 isCrit9 r 9 0) =
      [1, 9, 27, 39, 27, 9, 2, 0, 0, 0] := by decide
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hc
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
  exact ⟨(hb 0).trans h0, (hb 1).trans h1, (hb 2).trans h2, (hb 3).trans h3, (hb 4).trans h4,
    (hb 5).trans h5, (hb 6).trans h6, (hb 7).trans h7, (hb 8).trans h8, (hb 9).trans h9,
    fun i hi ↦ (hb i).trans (countCritCard_eq_zero_of_lt isCrit9 hi)⟩

end PositiveAndNineBetti

end Papers.arxiv_2307_03633
