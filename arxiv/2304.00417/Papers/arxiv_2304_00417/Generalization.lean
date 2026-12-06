module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_00417.Theorem41

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# General Theorem 4.1 on $\mathbb{R}^n \times K \times D$

This module completes Section 4 (Theorem 4.1) of Gennadiy Feldman,
`arXiv:2304.00417v1`, under standard Lean axioms by reducing the general product
$X = \mathbb{R}^n \times K \times D$ (where $K$ is a nondiscrete second-countable compact Hausdorff
Abelian group with $K / c_K \simeq \mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$ and $D$ is a
discrete second-countable Abelian group containing no elements of order $2$) to the $D = \{0\}$ case
proved in `Papers.arxiv_2304_00417.Theorem41`.

## Main declarations

* `exists_gaussian_conv_openAddSubgroup_haar_shift_of_charFunFunctionalEq`,
  `exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib`,
  `exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib_prod3`.

## Source correspondence

* `main.tex` (`arXiv:2304.00417v1`), Section 4, Theorem 4.1 (lines 569–577, proof lines 604–663).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

section Helpers

private lemma discreteTopology_dualGroup_of_compact (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [CompactSpace X] : DiscreteTopology (DualGroup X) :=
  (Homeomorph.mk ⟨Additive.toMul, Additive.ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩
    continuous_toMul continuous_ofMul).discreteTopology_iff.mpr inferInstance

private lemma compactSpace_dualGroup_of_discrete (D : Type*) [AddCommGroup D]
    [TopologicalSpace D] [DiscreteTopology D] : CompactSpace (DualGroup D) := by
  have _ : CompactSpace (TopologicalGroup.PointwiseCharacterGroup (Multiplicative D)) :=
    (PontryaginDual.discretePointwiseEquiv (Multiplicative D)).toHomeomorph.compactSpace
  exact (Homeomorph.mk ⟨Additive.toMul, Additive.ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩
    continuous_toMul continuous_ofMul).symm.compactSpace

private lemma connectedComponentOfZero_map_aut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (α : X ≃ₜ+ X) :
    (AddSubgroup.connectedComponentOfZero X).map α.toAddMonoidHom =
      AddSubgroup.connectedComponentOfZero X := by
  ext x; rw [AddSubgroup.mem_map]
  refine ⟨?_, fun hx ↦ ⟨α.symm x, ?_, α.apply_symm_apply x⟩⟩
  · rintro ⟨z, hz, rfl⟩
    have himg := α.continuous.image_connectedComponent_subset (0 : X)
    rw [show α.toHomeomorph 0 = 0 from map_zero α] at himg; exact himg ⟨z, hz, rfl⟩
  · have himg := α.symm.continuous.image_connectedComponent_subset (0 : X)
    rw [show α.symm.toHomeomorph 0 = 0 from map_zero α.symm] at himg; exact himg ⟨x, hx, rfl⟩

private def topProdSubgroupEquiv {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup G] [TopologicalSpace G] (H : AddSubgroup G) :
    (E × H) ≃ₜ+ ↥((⊤ : AddSubgroup E).prod H) where
  toFun p := ⟨(p.1, p.2.1), ⟨trivial, p.2.2⟩⟩
  invFun q := (q.1.1, ⟨q.1.2, q.2.2⟩)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk
      fun p ↦ ⟨trivial, p.2.2⟩
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2)

private def dualMapOfContinuousAddMonoidHom {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (f : A →+ B) (hf : Continuous f) :
    DualGroup B →+ DualGroup A where
  toFun z := Additive.ofMul ((Additive.toMul z).comp
    ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩)
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl

private def dualEquivOfTopAddEquiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) :
    DualGroup B ≃+ DualGroup A where
  toFun := dualMapOfContinuousAddMonoidHom e.toAddMonoidHom e.continuous
  invFun := dualMapOfContinuousAddMonoidHom e.symm.toAddMonoidHom e.symm.continuous
  left_inv z := dualGroup_ext fun b ↦ by
    change charPair (e (e.symm b)) z = charPair b z
    rw [e.apply_symm_apply]
  right_inv y := dualGroup_ext fun a ↦ by
    change charPair (e.symm (e a)) y = charPair a y
    rw [e.symm_apply_apply]
  map_add' _ _ := by ext a; rfl

private lemma lcaCharFun_map_topAddEquiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [AddCommGroup B] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] (e : A ≃ₜ+ B) (μ : Measure A) (z : DualGroup B) :
    lcaCharFun (μ.map e) z = lcaCharFun μ (dualEquivOfTopAddEquiv e z) := by
  rw [show (e : A → B) = e.toAddMonoidHom from rfl]
  exact lcaCharFun_map_continuousAddMonoidHom e.toAddMonoidHom e.continuous μ z

private lemma haarDist_map_equiv {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]
    [T2Space B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (e : A ≃ₜ+ B) : (haarDist A).map e = haarDist B := by
  refine eq_of_lcaCharFun_eq (funext fun ψ ↦ ?_)
  rw [lcaCharFun_map_topAddEquiv e]
  by_cases hψ : ψ = 0
  · subst hψ
    rw [map_zero, (lcaCharFun_haarDist A 0).1 rfl, (lcaCharFun_haarDist B 0).1 rfl]
  · have hadj : dualEquivOfTopAddEquiv e ψ ≠ 0 :=
      fun h0 ↦ hψ ((dualEquivOfTopAddEquiv e).map_eq_zero_iff.mp h0)
    rw [(lcaCharFun_haarDist A _).2 hadj, (lcaCharFun_haarDist B ψ).2 hψ]

private lemma subgroup_map_aut_eq_of_finiteIndex {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    {H E : AddSubgroup Y} (hEH : E ≤ H) (hfin : Finite (H ⧸ E.comap H.subtype))
    (φ : Y ≃ₜ+ Y) (hH_φ : H.map φ.toAddMonoidHom = H) (hE_le : ∀ y ∈ E, φ y ∈ E) :
    E.map φ.toAddMonoidHom = E := by
  let E' := E.comap H.subtype; let φH := restrictAut φ H hH_φ; let K' := E'.map φH.toAddMonoidHom
  have hKE' : K' ≤ E' := by rintro _ ⟨h, hh, rfl⟩; exact hE_le h.1 hh
  let eQ : (H ⧸ E') ≃+ (H ⧸ K') :=
    { toFun := QuotientAddGroup.map E' K' φH.toAddMonoidHom fun h hh ↦ ⟨h, hh, rfl⟩
      invFun := QuotientAddGroup.map K' E' φH.symm.toAddMonoidHom <| by
        rintro _ ⟨h, hh, rfl⟩; change φH.symm (φH h) ∈ E'; rwa [φH.symm_apply_apply]
      left_inv := fun q ↦ by
        obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg QuotientAddGroup.mk (φH.symm_apply_apply h)
      right_inv := fun q ↦ by
        obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg QuotientAddGroup.mk (φH.apply_symm_apply h)
      map_add' := map_add _ }
  let _ : Fintype (H ⧸ E') := Fintype.ofFinite _
  let _ : Fintype (H ⧸ K') := Fintype.ofEquiv _ eQ.toEquiv
  let proj : (H ⧸ K') →+ (H ⧸ E') := QuotientAddGroup.map K' E' (AddMonoidHom.id H) hKE'
  have hproj_surj : Surjective proj := fun q ↦ by
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk h, rfl⟩
  have hproj_bij : Bijective proj := (Fintype.bijective_iff_surjective_and_card proj).mpr
    ⟨hproj_surj, (Fintype.card_congr eQ.toEquiv).symm⟩
  have hKE'_eq : K' = E' := le_antisymm hKE' fun h hh ↦
    (QuotientAddGroup.eq_zero_iff h).mp (hproj_bij.1 ((QuotientAddGroup.eq_zero_iff h).mpr hh))
  ext y; rw [AddSubgroup.mem_map]
  refine ⟨by rintro ⟨w, hw, rfl⟩; exact hE_le w hw, fun hy ↦ ?_⟩
  obtain ⟨h, hh, hh_eq⟩ := hKE'_eq.ge (show (⟨y, hEH hy⟩ : H) ∈ E' from hy)
  exact ⟨h.1, hh, congrArg Subtype.val hh_eq⟩

private lemma isOddPadicProduct_compact_openAddSubgroup_prod_discrete {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (N : OpenAddSubgroup (K × D)) (hN_cpt : IsCompact (N : Set (K × D))) :
    let _ : CompactSpace N.toAddSubgroup := isCompact_iff_compactSpace.mp hN_cpt
    IsOddPadicProduct (N.toAddSubgroup ⧸ AddSubgroup.connectedComponentOfZero N.toAddSubgroup) := by
  let _ : CompactSpace N.toAddSubgroup := isCompact_iff_compactSpace.mp hN_cpt
  let Ns := N.toAddSubgroup; let cK := AddSubgroup.connectedComponentOfZero K
  let cN := AddSubgroup.connectedComponentOfZero Ns
  have hcKD : AddSubgroup.connectedComponentOfZero (K × D) = cK.prod (⊥ : AddSubgroup D) := by
    ext ⟨k, d⟩; rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    change (k, d) ∈ connectedComponent ((0 : K), (0 : D)) ↔ k ∈ connectedComponent (0 : K) ∧ d = 0
    refine ⟨fun h ↦ ⟨continuous_fst.image_connectedComponent_subset ((0 : K), (0 : D))
        ⟨(k, d), h, rfl⟩,
      Set.mem_singleton_iff.mp ((isClopen_discrete {(0 : D)}).connectedComponent_subset
        (Set.mem_singleton 0) (continuous_snd.image_connectedComponent_subset ((0 : K), (0 : D))
        ⟨(k, d), h, rfl⟩))⟩, ?_⟩
    rintro ⟨hk, rfl⟩
    exact (isPreconnected_connectedComponent.prod
      isPreconnected_singleton).subset_connectedComponent
      ⟨mem_connectedComponent, Set.mem_singleton 0⟩ ⟨hk, Set.mem_singleton 0⟩
  have hcKDN : AddSubgroup.connectedComponentOfZero (K × D) ≤ Ns := fun _ hp ↦
    IsClopen.connectedComponent_subset
      (⟨N.isClosed, N.isOpen⟩ : IsClopen (Ns : Set (K × D))) N.zero_mem hp
  have hcN_mem : ∀ z : Ns, z ∈ cN ↔ z.1.1 ∈ cK ∧ z.1.2 = 0 := fun z ↦ by
    change z ∈ connectedComponent (0 : Ns) ↔ z.1.1 ∈ cK ∧ z.1.2 = 0
    rw [← AddSubgroup.mem_bot (x := z.1.2), ← AddSubgroup.mem_prod, ← hcKD]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have himg : ((↑) : Ns → K × D) '' connectedComponent (0 : Ns) ⊆
          connectedComponent (0 : K × D) := by
        simpa using continuous_subtype_val.image_connectedComponent_subset (0 : Ns)
      exact himg ⟨z, hz, rfl⟩
    · let s : Set Ns :=
        ((↑) : Ns → K × D) ⁻¹' (AddSubgroup.connectedComponentOfZero (K × D) : Set _)
      have hs_conn : IsPreconnected s := by
        have himg_eq : ((↑) : Ns → K × D) '' s =
            (AddSubgroup.connectedComponentOfZero (K × D) : Set (K × D)) :=
          Set.ext fun p ↦ ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hp ↦ ⟨⟨p, hcKDN hp⟩, hp, rfl⟩⟩
        rw [← IsInducing.subtypeVal.isPreconnected_image]
        change IsPreconnected (((↑) : Ns → K × D) '' s)
        rw [himg_eq]
        exact isPreconnected_connectedComponent
      exact hs_conn.subset_connectedComponent (show (0 : Ns) ∈ s from mem_connectedComponent) hz
  let QN := Ns ⧸ cN
  have _ : CompactSpace QN := inferInstance
  have _ : T1Space QN := QuotientAddGroup.t1Space_iff.mpr isClosed_connectedComponent
  let πD : QN →+ D := QuotientAddGroup.lift cN ((AddMonoidHom.snd K D).comp Ns.subtype)
    fun z hz ↦ (hcN_mem z).mp hz |>.2
  let K_ker : AddSubgroup QN := πD.ker
  have hKker_open : IsOpen (K_ker : Set QN) := (isOpen_discrete ({(0 : D)} : Set D)).preimage
    ((QuotientAddGroup.isQuotientMap_mk cN).continuous_iff.mpr
      (continuous_snd.comp continuous_subtype_val))
  have hKker_closed : IsClosed (K_ker : Set QN) := K_ker.isClosed_of_isOpen hKker_open
  have _ : CompactSpace K_ker := isCompact_iff_compactSpace.mp hKker_closed.isCompact
  have _ : DiscreteTopology (QN ⧸ K_ker) := QuotientAddGroup.discreteTopology hKker_open
  have _ : Finite (QN ⧸ K_ker) := finite_of_compact_of_discrete
  let MF : ℕ := Nat.card (QN ⧸ K_ker)
  have hMF_pos : 0 < MF := Nat.card_pos
  have hMF_odd : Odd MF := by
    by_contra hnot_odd; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card' (G := QN ⧸ K_ker) 2
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd))
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective u
    have hu2 : 2 • (QuotientAddGroup.mk q : QN ⧸ K_ker) = 0 :=
      hu ▸ addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk q)
    have hq2 : 2 • q ∈ K_ker := (QuotientAddGroup.eq_zero_iff (2 • q)).mp hu2
    have hq0 : q ∈ K_ker := hD (πD q) (by change πD (2 • q) = 0 at hq2; rwa [map_nsmul] at hq2)
    rw [(QuotientAddGroup.eq_zero_iff q).mpr hq0, addOrderOf_zero] at hu; omega
  have hMF_mem : ∀ q : QN, MF • q ∈ K_ker := fun q ↦ by
    rw [← QuotientAddGroup.eq_zero_iff]; change QuotientAddGroup.mk (MF • q) = (0 : QN ⧸ K_ker)
    rw [QuotientAddGroup.mk_nsmul]; exact card_nsmul_eq_zero'
  have _ : T1Space (K ⧸ cK) := QuotientAddGroup.t1Space_iff.mpr isClosed_connectedComponent
  let ψK : K_ker →+ K ⧸ cK :=
    (QuotientAddGroup.lift cN
      ((QuotientAddGroup.mk' cK).comp ((AddMonoidHom.fst K D).comp Ns.subtype))
      fun z hz ↦ (QuotientAddGroup.eq_zero_iff _).mpr ((hcN_mem z).mp hz).1).comp K_ker.subtype
  have hψK_cont : Continuous ψK := by
    have h1 : Continuous (fun z : Ns ↦ (QuotientAddGroup.mk z.1.1 : K ⧸ cK)) :=
      QuotientAddGroup.continuous_mk.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous (QuotientAddGroup.lift cN
        ((QuotientAddGroup.mk' cK).comp ((AddMonoidHom.fst K D).comp Ns.subtype))
        fun z hz ↦ (QuotientAddGroup.eq_zero_iff _).mpr ((hcN_mem z).mp hz).1) :=
      (QuotientAddGroup.isQuotientMap_mk cN).continuous_iff.mpr h1
    exact h2.comp continuous_subtype_val
  have hψK_inj : Injective ψK := (AddMonoidHom.ker_eq_bot_iff ψK).mp <| by
    rw [eq_bot_iff]; rintro ⟨q, hq⟩ hq0; obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [AddSubgroup.mem_bot, Subtype.ext_iff]; change QuotientAddGroup.mk z = (0 : QN)
    rw [QuotientAddGroup.eq_zero_iff, hcN_mem]
    exact ⟨(QuotientAddGroup.eq_zero_iff z.1.1).mp hq0, hq⟩
  have hRng_closed : IsClosed (ψK.range : Set (K ⧸ cK)) := by
    rw [show (ψK.range : Set (K ⧸ cK)) = ψK '' Set.univ by ext x; simp]
    exact (isCompact_univ.image hψK_cont).isClosed
  let eKker : K_ker ≃+ ψK.range :=
    { toFun := fun k ↦ ⟨ψK k, ⟨k, rfl⟩⟩
      invFun := fun y ↦ y.2.choose
      left_inv := fun k ↦ hψK_inj (⟨ψK k, ⟨k, rfl⟩⟩ : ψK.range).2.choose_spec
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψK _ _) }
  let hHomeoKer : K_ker ≃ₜ ψK.range :=
    Continuous.homeoOfEquivCompactToT2 (f := eKker.toEquiv)
      (hψK_cont.subtype_mk _)
  let eKkerTop : K_ker ≃ₜ+ ψK.range :=
    { toFun := fun k ↦ ⟨ψK k, ⟨k, rfl⟩⟩
      invFun := fun y ↦ y.2.choose
      left_inv := fun k ↦ hψK_inj (⟨ψK k, ⟨k, rfl⟩⟩ : ψK.range).2.choose_spec
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψK _ _)
      continuous_toFun := hHomeoKer.continuous
      continuous_invFun := hHomeoKer.symm.continuous }
  obtain ⟨hKker_tors, hKker_soc⟩ := (isOddPadicProduct_iff_pontryaginDual K_ker).mp
    (isOddPadicProduct_of_equiv eKkerTop
      (IsOddPadicProduct.closedSubgroup hK ψK.range hRng_closed))
  let res : DualGroup QN →+ DualGroup K_ker :=
    (subgroupDualEquiv K_ker hKker_closed).symm.toAddMonoidHom.comp
      (QuotientAddGroup.mk' (annihilatorDual K_ker))
  have _ : CompactSpace (DualGroup (QN ⧸ K_ker)) := compactSpace_dualGroup_of_discrete (QN ⧸ K_ker)
  have _ : DiscreteTopology (DualGroup (QN ⧸ K_ker)) :=
    discreteTopology_dualGroup_of_compact (QN ⧸ K_ker)
  have _ : Finite (DualGroup (QN ⧸ K_ker)) := finite_of_compact_of_discrete
  have _ : Finite (annihilatorDual K_ker) :=
    Finite.of_equiv (DualGroup (QN ⧸ K_ker)) (quotientDualEquiv K_ker hKker_closed).toEquiv
  refine (isOddPadicProduct_iff_pontryaginDual QN).mpr ⟨fun ψ ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨m₁, hm₁_pos, hm₁_odd, hm₁_kill⟩ := hKker_tors (res ψ)
    refine ⟨MF * m₁, Nat.mul_pos hMF_pos hm₁_pos, hMF_odd.mul hm₁_odd, dualGroup_ext fun q ↦ ?_⟩
    rw [charPair_zero_right, mul_comm MF m₁, mul_nsmul, charPair_nsmul_right, ← charPair_nsmul_left,
      ← charPair_subgroupDualEquiv_symm_mk hKker_closed (m₁ • ψ) ⟨MF • q, hMF_mem q⟩]
    change charPair (⟨MF • q, hMF_mem q⟩ : K_ker) (res (m₁ • ψ)) = 1
    rw [map_nsmul, hm₁_kill, charPair_zero_right]
  · classical
    let S := AddCommGroup.pSocle (DualGroup QN) p.1
    let T := AddCommGroup.pSocle (DualGroup K_ker) p.1
    let _ : Finite T := hKker_soc p
    let resS : S →+ T :=
      { toFun := fun s ↦ ⟨res s.1, by
          rw [AddCommGroup.mem_pSocle_iff, ← map_nsmul, AddCommGroup.mem_pSocle_iff.mp s.2,
            map_zero]⟩
        map_zero' := Subtype.ext (map_zero res)
        map_add' := fun a b ↦ Subtype.ext (map_add res a.1 b.1) }
    have _ : Finite resS.range := Finite.of_injective Subtype.val Subtype.val_injective
    have _ : Finite (S ⧸ resS.ker) :=
      Finite.of_equiv resS.range (QuotientAddGroup.quotientKerEquivRange resS).symm.toEquiv
    have _ : Finite resS.ker := Finite.of_injective
      (fun x : resS.ker ↦ (⟨x.1.1, by
        have h0 : res x.1.1 = 0 := congrArg Subtype.val x.2; dsimp [res] at h0
        rwa [AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h0⟩ :
        annihilatorDual K_ker))
      fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    refine Nat.finite_of_card_ne_zero ?_
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup resS.ker]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

end Helpers

section ReductionToCompact

private theorem eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact_prod_discrete
    {n : ℕ} {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (α : ((Fin n → ℝ) × (K × D)) ≃ₜ+ ((Fin n → ℝ) × (K × D)))
    (hIadd : IsTopAut (fun x ↦ x + α x)) (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX : Measure ((Fin n → ℝ) × (K × D))} [mX.IsAddHaarMeasure]
    (ν₁ ν₂ : Measure ((Fin n → ℝ) × (K × D))) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hac₁ : HasNonzeroACPart ν₁ mX)
    (hnonneg₁ : ∀ y, 0 ≤ (lcaCharFun ν₁ y).re ∧ (lcaCharFun ν₁ y).im = 0)
    (hnonneg₂ : ∀ y, 0 ≤ (lcaCharFun ν₂ y).re ∧ (lcaCharFun ν₂ y).im = 0)
    (heq : CharFunFunctionalEq α ν₁ ν₂) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G : OpenAddSubgroup (K × D))
      (hG_cpt : IsCompact (G : Set (K × D))),
      let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
      IsSymmetricLCAGaussian γ₁ ∧ IsSymmetricLCAGaussian γ₂ ∧
      ν₁ = γ₁.prod (subgroupHaar G.toAddSubgroup) ∧
      ν₂ = γ₂.prod (subgroupHaar G.toAddSubgroup) ∧
      ((⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup).map α.toAddMonoidHom =
        (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup := by
  classical
  let X := (Fin n → ℝ) × (K × D); let L := DualGroup K; let C := DualGroup D
  have _ : DiscreteTopology L := discreteTopology_dualGroup_of_compact K
  have _ : CompactSpace C := compactSpace_dualGroup_of_discrete D
  let eY := dualProdEquiv (Fin n → ℝ) (K × D); let eKD := dualProdEquiv K D
  let cK := AddSubgroup.connectedComponentOfZero K
  have hcK_closed : IsClosed (cK : Set K) := isClosed_connectedComponent
  have _ : CompactSpace (K ⧸ cK) := inferInstance
  have _ : T1Space (K ⧸ cK) := QuotientAddGroup.t1Space_iff.mpr hcK_closed
  let bL : AddSubgroup L := AddCommGroup.torsion L
  have hbL_eq : annihilatorDual cK = bL := annihilatorDual_connectedComponentOfZero_eq_torsion K
  have hcX : AddSubgroup.connectedComponentOfZero X =
      (⊤ : AddSubgroup (Fin n → ℝ)).prod (cK.prod (⊥ : AddSubgroup D)) := by
    ext ⟨x, k, d⟩; rw [AddSubgroup.mem_prod, AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    change (x, (k, d)) ∈ connectedComponent ((0 : Fin n → ℝ), ((0 : K), (0 : D))) ↔
      True ∧ k ∈ connectedComponent (0 : K) ∧ d = 0
    simp only [true_and]
    refine ⟨fun h ↦ ⟨(continuous_fst.comp continuous_snd).image_connectedComponent_subset
        ((0 : Fin n → ℝ), ((0 : K), (0 : D))) ⟨(x, (k, d)), h, rfl⟩,
        Set.mem_singleton_iff.mp ((isClopen_discrete {(0 : D)}).connectedComponent_subset
        (Set.mem_singleton 0) ((continuous_snd.comp continuous_snd).image_connectedComponent_subset
        ((0 : Fin n → ℝ), ((0 : K), (0 : D))) ⟨(x, (k, d)), h, rfl⟩))⟩, ?_⟩
    rintro ⟨hk, rfl⟩
    exact (isPreconnected_univ.prod
      (isPreconnected_connectedComponent.prod isPreconnected_singleton)).subset_connectedComponent
      ⟨trivial, mem_connectedComponent, Set.mem_singleton 0⟩ ⟨trivial, hk, Set.mem_singleton 0⟩
  let TY : AddSubgroup (DualGroup X) := annihilatorDual (AddSubgroup.connectedComponentOfZero X)
  have hTY_mem : ∀ y : DualGroup X, y ∈ TY ↔ (eY y).1 = 0 ∧ (eKD (eY y).2).1 ∈ bL := fun y ↦ by
    have hy_eq : y = eY.symm ((eY y).1, eKD.symm ((eKD (eY y).2).1, (eKD (eY y).2).2)) :=
      eY.injective (by
        rw [eY.apply_symm_apply]; exact Prod.ext rfl (eKD.injective (by rw [eKD.apply_symm_apply])))
    rw [mem_annihilatorDual]
    refine ⟨fun hy ↦ ⟨dualGroup_ext fun x ↦ ?_, ?_⟩, ?_⟩
    · have h0 := hy (x, (0, 0)) (by rw [hcX]; exact ⟨trivial, cK.zero_mem, rfl⟩)
      rw [hy_eq, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm, charPair_zero_left,
        charPair_zero_left, mul_one, mul_one] at h0
      dsimp only at h0
      rw [charPair_zero_right]; exact h0
    · rw [← hbL_eq]; intro k hk
      have h0 := hy (0, (k, 0)) (by rw [hcX]; exact ⟨trivial, hk, rfl⟩)
      rw [hy_eq, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm, charPair_zero_left,
        charPair_zero_left, one_mul, mul_one] at h0; exact h0
    · rintro ⟨hs0, hl⟩ ⟨x, k, d⟩ hxk
      rw [hcX] at hxk; rcases hxk with ⟨_, hk, hd0⟩; have hd : d = 0 := hd0; subst hd
      rw [hy_eq, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm, hs0,
        charPair_zero_right, charPair_zero_left, one_mul, mul_one]; exact (hbL_eq.symm ▸ hl) k hk
  let ιLC : bL × C →+ DualGroup X :=
    { toFun := fun p ↦ eY.symm (0, eKD.symm (p.1.1, p.2))
      map_zero' := by simp
      map_add' := fun a b ↦ by
        change eY.symm (0, eKD.symm (a.1.1 + b.1.1, a.2 + b.2)) =
          eY.symm (0, eKD.symm (a.1.1, a.2)) + eY.symm (0, eKD.symm (b.1.1, b.2))
        rw [← map_add, Prod.mk_add_mk, ← map_add, Prod.mk_add_mk, add_zero] }
  have hιLC_cont : Continuous ιLC := eY.symm.continuous.comp (continuous_const.prodMk
    (eKD.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hιLC_mem : ∀ p : bL × C, ιLC p ∈ TY := fun p ↦ by
    rw [hTY_mem]; dsimp [ιLC]; rw [eY.apply_symm_apply, eKD.apply_symm_apply]; exact ⟨rfl, p.1.2⟩
  have hιLC_of_TY : ∀ (y : DualGroup X) (hy : y ∈ TY),
      ιLC (⟨(eKD (eY y).2).1, ((hTY_mem y).mp hy).2⟩, (eKD (eY y).2).2) = y := fun y hy ↦ by
    dsimp [ιLC]; apply eY.injective; rw [eY.apply_symm_apply]
    exact Prod.ext ((hTY_mem y).mp hy).1.symm (eKD.injective (by rw [eKD.apply_symm_apply]))
  obtain ⟨hKc_tors, hKc_soc⟩ := (isOddPadicProduct_iff_pontryaginDual (K ⧸ cK)).mp hK
  let eQuotL : DualGroup (K ⧸ cK) ≃ₜ+ bL := (quotientDualEquiv cK hcK_closed).trans
    { toFun := fun l ↦ ⟨l.1, hbL_eq ▸ l.2⟩, invFun := fun l ↦ ⟨l.1, hbL_eq.symm ▸ l.2⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext rfl,
      continuous_toFun := continuous_subtype_val.subtype_mk _,
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  have hbL_tors : ∀ l : bL, ∃ m : ℕ, 0 < m ∧ Odd m ∧ m • l = 0 := fun l ↦ by
    obtain ⟨m, hm_pos, hm_odd, hm_kill⟩ := hKc_tors (eQuotL.symm l)
    refine ⟨m, hm_pos, hm_odd, ?_⟩
    have h1 := congrArg eQuotL hm_kill; rwa [map_nsmul, map_zero, eQuotL.apply_symm_apply] at h1
  have hTY_aut : ∀ β : X ≃ₜ+ X, TY.map (adjointAut β).toAddMonoidHom = TY := fun β ↦
    annihilatorDual_map_adjointAut_of_map_eq (connectedComponentOfZero_map_aut β)
  let projB : (X ≃ₜ+ X) → C → bL := fun β c ↦
    ⟨(eKD (eY (adjointAut β (ιLC (0, c)))).2).1,
      ((hTY_mem _).mp ((hTY_aut β).le ⟨ιLC (0, c), hιLC_mem (0, c), rfl⟩)).2⟩
  let autList : List (X ≃ₜ+ X) :=
    [α, α.symm, hIadd.equiv, hIadd.equiv.symm, hIsub.equiv, hIsub.equiv.symm]
  let S : Set bL := ⋃ β ∈ autList, Set.range (projB β)
  have hS_fin : S.Finite := autList.finite_toSet.biUnion fun β _ ↦
    (isCompact_range (((continuous_fst.comp (eKD.continuous.comp
      (continuous_snd.comp eY.continuous))).comp ((adjointAut β).continuous.comp
      (hιLC_cont.comp (continuous_const.prodMk continuous_id)))).subtype_mk _)).finite_of_discrete
  choose ordOf hord using hbL_tors
  let N : ℕ := ∏ l ∈ hS_fin.toFinset, ordOf l
  have hN_pos : 0 < N := Finset.prod_pos fun l _ ↦ (hord l).1
  have hN_odd : Odd N := by
    have hprod : ∀ (T : Finset bL), Odd (∏ l ∈ T, ordOf l) := fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hord a).2.1.mul ih
    exact hprod hS_fin.toFinset
  let M : AddSubgroup bL := oddOrderAnnihilator bL N
  have hM_fin : Finite M := by
    have _ : Finite (oddOrderAnnihilator (DualGroup (K ⧸ cK)) N) :=
      finite_annihilated_of_finite_pSocle hN_pos fun p hp hpN ↦ by
        rcases hp.eq_two_or_odd' with rfl | hodd
        · exact absurd (even_iff_two_dvd.mpr hpN) (Nat.not_even_iff_odd.mpr hN_odd)
        · have hp2 : 2 < p :=
            lt_of_le_of_ne hp.two_le (fun h ↦ by subst h; exact absurd hodd (by decide))
          exact hKc_soc ⟨p, hp, hp2⟩
    exact Finite.of_injective (fun l : M ↦ (⟨eQuotL.symm l.1, by
      rw [mem_oddOrderAnnihilator_iff, ← map_nsmul, l.2, map_zero]⟩ :
      oddOrderAnnihilator (DualGroup (K ⧸ cK)) N))
      fun a b h ↦ Subtype.ext (eQuotL.symm.injective (Subtype.mk.inj h))
  let _ : Finite M := hM_fin
  let HY : AddSubgroup (DualGroup X) := (M.prod (⊤ : AddSubgroup C)).map ιLC
  have hHY_cpt : IsCompact (HY : Set (DualGroup X)) := by
    have hprod : IsCompact ((M.prod (⊤ : AddSubgroup C) : AddSubgroup (bL × C)) : Set (bL × C)) :=
      by
        rw [show ((M.prod (⊤ : AddSubgroup C) : AddSubgroup (bL × C)) : Set (bL × C)) =
          (M : Set bL) ×ˢ Set.univ by ext p; simp [AddSubgroup.mem_prod]]
        exact (Set.finite_coe_iff.mp hM_fin).isCompact.prod isCompact_univ
    rw [show (HY : Set (DualGroup X)) =
      ιLC '' ((M.prod (⊤ : AddSubgroup C) : AddSubgroup (bL × C)) : Set (bL × C)) by
        ext y; simp [HY]]
    exact hprod.image hιLC_cont
  have hHY_closed : IsClosed (HY : Set (DualGroup X)) := hHY_cpt.isClosed
  have hHY_le_TY : HY ≤ TY := by rintro _ ⟨p, _, rfl⟩; exact hιLC_mem p
  have hHY_step : ∀ β ∈ autList, ∀ y ∈ HY, adjointAut β y ∈ HY := by
    rintro β hβ _ ⟨⟨l, c⟩, ⟨hlM, _⟩, rfl⟩
    rw [show (l, c) = (l, (0 : C)) + ((0 : bL), c) by simp, map_add, map_add]
    refine HY.add_mem ?_ ?_
    · have hyTY := (hTY_aut β).le ⟨ιLC (l, 0), hιLC_mem (l, 0), rfl⟩
      have hyN : N • adjointAut β (ιLC (l, 0)) = 0 := by
        rw [← map_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, hlM, Prod.mk_zero_zero, map_zero,
          map_zero]
      refine ⟨(⟨(eKD (eY (adjointAut β (ιLC (l, 0)))).2).1, ((hTY_mem _).mp hyTY).2⟩,
        (eKD (eY (adjointAut β (ιLC (l, 0)))).2).2), ⟨?_, trivial⟩, hιLC_of_TY _ hyTY⟩
      change ⟨(eKD (eY (adjointAut β (ιLC (l, 0)))).2).1, ((hTY_mem _).mp hyTY).2⟩ ∈
        oddOrderAnnihilator bL N
      rw [mem_oddOrderAnnihilator_iff]; apply Subtype.ext
      change N • (eKD (eY (adjointAut β (ιLC (l, 0)))).2).1 = 0
      have h1 : eY (N • adjointAut β (ιLC (l, 0))) = 0 := by rw [hyN, map_zero]
      have h2 : N • eY (adjointAut β (ιLC (l, 0))) = 0 := by rwa [map_nsmul] at h1
      have h3 : N • (eY (adjointAut β (ιLC (l, 0)))).2 = 0 := congrArg Prod.snd h2
      have h4 : eKD (N • (eY (adjointAut β (ιLC (l, 0)))).2) = 0 := by rw [h3, map_zero]
      have h5 : N • eKD (eY (adjointAut β (ιLC (l, 0)))).2 = 0 := by rwa [map_nsmul] at h4
      exact congrArg Prod.fst h5
    · have hyTY := (hTY_aut β).le ⟨ιLC (0, c), hιLC_mem (0, c), rfl⟩
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem ordOf
        (hS_fin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨β, hβ, c, rfl⟩))
      refine ⟨(projB β c, (eKD (eY (adjointAut β (ιLC (0, c)))).2).2), ⟨?_, trivial⟩,
        hιLC_of_TY _ hyTY⟩
      change projB β c ∈ oddOrderAnnihilator bL N
      rw [mem_oddOrderAnnihilator_iff]
      change (∏ i ∈ hS_fin.toFinset, ordOf i) • projB β c = 0
      rw [hk, mul_nsmul, (hord (projB β c)).2.2, smul_zero]
  have hHY_inv_of : ∀ φ : X ≃ₜ+ X, φ ∈ autList → φ.symm ∈ autList →
      HY.map (adjointAut φ).toAddMonoidHom = HY := fun φ hφ hφs ↦ by
    ext y; rw [AddSubgroup.mem_map]
    refine ⟨by rintro ⟨w, hw, rfl⟩; exact hHY_step φ hφ w hw, fun hy ↦
      ⟨(adjointAut φ).symm y, ?_, (adjointAut φ).apply_symm_apply y⟩⟩
    rw [adjointAut_symm]; exact hHY_step φ.symm hφs y hy
  have hHY_α := hHY_inv_of α (by simp [autList]) (by simp [autList])
  have hHY_add := hHY_inv_of hIadd.equiv (by simp [autList]) (by simp [autList])
  have hHY_sub := hHY_inv_of hIsub.equiv (by simp [autList]) (by simp [autList])
  let KX : AddSubgroup X := annihilatorPrimal HY
  have hKX_closed : IsClosed (KX : Set X) := isClosed_annihilatorPrimal HY
  have hKX_open : IsOpen (KX : Set X) := isOpen_annihilatorPrimal_of_isCompact hHY_cpt
  have hKX_α := (map_aut_annihilatorPrimal_eq_iff hHY_closed α).mpr hHY_α
  have hKX_add := (map_aut_annihilatorPrimal_eq_iff hHY_closed hIadd.equiv).mpr hHY_add
  have hKX_sub := (map_aut_annihilatorPrimal_eq_iff hHY_closed hIsub.equiv).mpr hHY_sub
  let Q := X ⧸ KX
  have _ : DiscreteTopology Q := QuotientAddGroup.discreteTopology hKX_open
  have _ : BorelSpace Q := borelSpace_quotient_of_isOpen hKX_open
  have _ : SecondCountableTopology Q := Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨QuotientAddGroup.mk_surjective, QuotientAddGroup.continuous_mk, QuotientAddGroup.isOpenMap_coe⟩
  have hNoTwoQ : ∀ q : Q, 2 • q = 0 → q = 0 := fun q hq2 ↦ by
    obtain ⟨⟨x, k, d⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem_annihilatorPrimal] at hq2
    rw [QuotientAddGroup.eq_zero_iff, mem_annihilatorPrimal]
    have hd0 : d = 0 := hD d (by_contra fun hd2 ↦ by
      obtain ⟨c, hc⟩ := exists_charPair_ne_one_of_ne_zero hd2
      have h1 := hq2 (ιLC (0, c)) ⟨(0, c), ⟨M.zero_mem, trivial⟩, rfl⟩; dsimp [ιLC] at h1
      rw [Prod.smul_mk, Prod.smul_mk, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm,
        charPair_zero_right, charPair_zero_right, one_mul, one_mul] at h1; exact hc h1)
    subst hd0
    rintro _ ⟨⟨l, c⟩, ⟨hlM, _⟩, rfl⟩; dsimp [ιLC]
    rw [charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm, charPair_zero_right,
      charPair_zero_left, one_mul, mul_one]
    have h2 : (charPair k l.1) ^ 2 = 1 := by
      have h1 := hq2 (ιLC (l, 0)) ⟨(l, 0), ⟨hlM, trivial⟩, rfl⟩; dsimp [ιLC] at h1
      rw [Prod.smul_mk, Prod.smul_mk, charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm,
        charPair_zero_right, charPair_zero_right, one_mul, mul_one, charPair_nsmul_left] at h1
      exact h1
    have hNpow : (charPair k l.1) ^ N = 1 := by
      rw [← charPair_nsmul_right, show N • l.1 = 0 from congrArg Subtype.val hlM,
        charPair_zero_right]
    rcases hN_odd with ⟨m, hmN⟩
    rw [hmN, pow_add, pow_mul, h2, one_pow, one_mul, pow_one] at hNpow; exact hNpow
  let αQ : Q ≃ₜ+ Q := quotientAut α KX hKX_α
  have hαQ_add := isTopAut_id_add_quotientAut hKX_α hIadd hKX_add
  have hαQ_sub := isTopAut_id_sub_quotientAut hKX_α hIsub hKX_sub
  let ν₁Q : Measure Q := ν₁.map (QuotientAddGroup.mk' KX)
  let ν₂Q : Measure Q := ν₂.map (QuotientAddGroup.mk' KX)
  have hνQ_nn : ∀ (μ : Measure X) (hnn : ∀ y, 0 ≤ (lcaCharFun μ y).re ∧ (lcaCharFun μ y).im = 0)
      (ψ : DualGroup Q), 0 ≤ (lcaCharFun (μ.map (QuotientAddGroup.mk' KX)) ψ).re ∧
        (lcaCharFun (μ.map (QuotientAddGroup.mk' KX)) ψ).im = 0 := fun μ hnn ψ ↦ by
    dsimp only [Q, KX] at ψ ⊢
    let y := primalQuotientDualEquiv HY hHY_closed ψ
    have hy_eq := lcaCharFun_map_primalQuotientMk hHY_closed μ y
    rw [(primalQuotientDualEquiv HY hHY_closed).symm_apply_apply] at hy_eq
    rw [← hy_eq]; exact hnn y.1
  have hadj_disc : adjointAut (discreteContinuousAddEquiv αQ.toAddEquiv) = adjointAut αQ := by
    ext ψ q; rfl
  obtain ⟨hQ_eq, hQ_01, hQ_img, _, _⟩ :=
    charFun_eq_and_zero_or_one_of_discrete_no_two_torsion (X := Q) hNoTwoQ αQ.toAddEquiv
      (by have hf : (fun q : Q ↦ q + αQ.toAddEquiv q) = hαQ_add.equiv :=
            funext fun q ↦ (hαQ_add.equiv_apply q).symm; rw [hf]; exact hαQ_add.equiv.bijective)
      (by have hf : (fun q : Q ↦ q - αQ.toAddEquiv q) = hαQ_sub.equiv :=
            funext fun q ↦ (hαQ_sub.equiv_apply q).symm; rw [hf]; exact hαQ_sub.equiv.bijective)
      ν₁Q ν₂Q (hνQ_nn ν₁ hnonneg₁) (hνQ_nn ν₂ hnonneg₂)
      fun u v ↦ by rw [hadj_disc]; exact (heq.map_quotientMk hKX_closed hKX_α) u v
  have hHY_cf_eq : ∀ y ∈ HY, lcaCharFun ν₁ y = lcaCharFun ν₂ y := fun y hy ↦ by
    rw [lcaCharFun_map_primalQuotientMk hHY_closed ν₁ ⟨y, hy⟩,
      lcaCharFun_map_primalQuotientMk hHY_closed ν₂ ⟨y, hy⟩]; exact hQ_eq _
  have hHY_cf_01 : ∀ y ∈ HY, lcaCharFun ν₁ y = 0 ∨ lcaCharFun ν₁ y = 1 := fun y hy ↦ by
    rw [lcaCharFun_map_primalQuotientMk hHY_closed ν₁ ⟨y, hy⟩]; exact hQ_01 _
  let EY : AddSubgroup (DualGroup X) := HY ⊓ charFunOneSubgroup ν₁
  have hEY_closed : IsClosed (EY : Set (DualGroup X)) :=
    hHY_closed.inter (isClosed_charFunOneSubgroup ν₁)
  have hEY_cpt : IsCompact (EY : Set (DualGroup X)) :=
    IsCompact.of_isClosed_subset hHY_cpt hEY_closed Set.inter_subset_left
  have hEY_le_E₂ : EY ≤ charFunOneSubgroup ν₂ := fun y ⟨hyH, hy1⟩ ↦ by
    rw [mem_charFunOneSubgroup, ← hHY_cf_eq y hyH]; exact hy1
  have hEY_α_mem : ∀ y ∈ EY, adjointAut α y ∈ EY := fun y ⟨hyH, hy1⟩ ↦ by
    have hadj_mem : adjointAut α y ∈ HY := hHY_α.le ⟨y, hyH, rfl⟩
    let ψ₀ := (primalQuotientDualEquiv HY hHY_closed).symm ⟨y, hyH⟩
    have hadj_ψ₀ : adjointAut αQ ψ₀ ∈
        {w : DualGroup Q | lcaCharFun ν₁Q w = 1 ∧ lcaCharFun ν₂Q w = 1} := by
      rw [← hQ_img, ← hadj_disc]
      exact ⟨ψ₀, ⟨(lcaCharFun_map_primalQuotientMk hHY_closed ν₁ ⟨y, hyH⟩).symm.trans hy1,
        (lcaCharFun_map_primalQuotientMk hHY_closed ν₂ ⟨y, hyH⟩).symm.trans
          (hEY_le_E₂ ⟨hyH, hy1⟩)⟩, rfl⟩
    have hψ₁_eq : adjointAut αQ ψ₀ =
        (primalQuotientDualEquiv HY hHY_closed).symm ⟨adjointAut α y, hadj_mem⟩ := by
      apply (primalQuotientDualEquiv HY hHY_closed).injective
      rw [primalQuotientDualEquiv_adjointAut_quotientAut α HY hHY_closed hHY_α ψ₀,
        (primalQuotientDualEquiv HY hHY_closed).apply_symm_apply,
        (primalQuotientDualEquiv HY hHY_closed).apply_symm_apply]; rfl
    refine ⟨hadj_mem, ?_⟩
    change adjointAut α y ∈ charFunOneSubgroup ν₁
    rw [mem_charFunOneSubgroup,
      lcaCharFun_map_primalQuotientMk hHY_closed ν₁ ⟨adjointAut α y, hadj_mem⟩,
      ← hψ₁_eq]; exact hadj_ψ₀.1
  have _ : CompactSpace HY := isCompact_iff_compactSpace.mp hHY_cpt
  have hEY'_open : IsOpen ((EY.comap HY.subtype : AddSubgroup HY) : Set HY) := by
    rw [show ((EY.comap HY.subtype : AddSubgroup HY) : Set HY) =
        HY.subtype ⁻¹' {y : DualGroup X | lcaCharFun ν₁ y ≠ 0} by
      ext ⟨y, hyH⟩; simp only [SetLike.mem_coe, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
        Set.mem_preimage, Set.mem_ofPred_eq, EY, AddSubgroup.mem_inf, mem_charFunOneSubgroup,
        hyH, true_and]
      exact ⟨fun h1 ↦ h1 ▸ one_ne_zero, (hHY_cf_01 y hyH).resolve_left⟩]
    exact (isOpen_compl_singleton.preimage
      (continuous_lcaCharFun ν₁)).preimage continuous_subtype_val
  have _ : DiscreteTopology (HY ⧸ EY.comap HY.subtype) :=
    QuotientAddGroup.discreteTopology hEY'_open
  have hHY_EY_fin : Finite (HY ⧸ EY.comap HY.subtype) := finite_of_compact_of_discrete
  have hEY_α :=
    subgroup_map_aut_eq_of_finiteIndex inf_le_left hHY_EY_fin (adjointAut α) hHY_α hEY_α_mem
  have hEY_add := subgroup_map_aut_eq_of_finiteIndex inf_le_left hHY_EY_fin
    (adjointAut hIadd.equiv) hHY_add fun y hy ↦ by
      change adjointAut hIadd.equiv y ∈ EY
      have heq_adj : adjointAut hIadd.equiv y = y + adjointAut α y := dualGroup_ext fun x ↦ by
        rw [charPair_adjointAut, hIadd.equiv_apply,
          charPair_add_left, charPair_add_right, charPair_adjointAut]
      rw [heq_adj]
      exact EY.add_mem hy (hEY_α_mem y hy)
  have hEY_sub := subgroup_map_aut_eq_of_finiteIndex inf_le_left hHY_EY_fin
    (adjointAut hIsub.equiv) hHY_sub fun y hy ↦ by
      change adjointAut hIsub.equiv y ∈ EY
      have heq_adj : adjointAut hIsub.equiv y = y - adjointAut α y := dualGroup_ext fun x ↦ by
        rw [charPair_adjointAut, hIsub.equiv_apply,
          charPair_sub_left, charPair_sub_right, charPair_adjointAut]
      rw [heq_adj]
      exact EY.sub_mem hy (hEY_α_mem y hy)
  let EKD : AddSubgroup (DualGroup (K × D)) :=
    EY.map ((AddMonoidHom.snd _ _).comp eY.toAddMonoidHom)
  let HKD : AddSubgroup (DualGroup (K × D)) :=
    HY.map ((AddMonoidHom.snd _ _).comp eY.toAddMonoidHom)
  have hy_fst0 : ∀ y ∈ HY, eY.symm (0, (eY y).2) = y := fun y hyH ↦ eY.injective
    (by rw [eY.apply_symm_apply]; exact Prod.ext ((hTY_mem y).mp (hHY_le_TY hyH)).1.symm rfl)
  have hHKD_open : IsOpen (HKD : Set (DualGroup (K × D))) := by
    rw [show (HKD : Set (DualGroup (K × D))) =
        eKD.symm '' (((M.map bL.subtype : AddSubgroup L) : Set L) ×ˢ Set.univ) by
      ext w; simp only [HKD, SetLike.mem_coe, AddSubgroup.mem_map, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_snd, comp_apply, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        HY, ιLC]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨⟨l, c⟩, ⟨hlM, _⟩, rfl⟩, rfl⟩
        refine ⟨(l.1, c), ⟨l, hlM, rfl⟩, ?_⟩
        change eKD.symm (l.1, c) = (eY (eY.symm (0, eKD.symm (l.1, c)))).2
        rw [eY.apply_symm_apply]
      · rintro ⟨⟨_, c⟩, ⟨l, hlM, rfl⟩, rfl⟩
        refine ⟨eY.symm (0, eKD.symm (l.1, c)), ⟨(l, c), ⟨hlM, trivial⟩, rfl⟩, ?_⟩
        change (eY (eY.symm (0, eKD.symm (l.1, c)))).2 = eKD.symm (l.1, c)
        rw [eY.apply_symm_apply]]
    exact eKD.symm.toHomeomorph.isOpenMap _ ((isOpen_discrete _).prod isOpen_univ)
  have hEKD_open : IsOpen (EKD : Set (DualGroup (K × D))) := by
    rw [show (EKD : Set (DualGroup (K × D))) =
        (HKD : Set (DualGroup (K × D))) ∩ {w | lcaCharFun ν₁ (eY.symm (0, w)) ≠ 0} by
      ext w; simp only [EKD, HKD, SetLike.mem_coe, AddSubgroup.mem_map, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_snd, comp_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hyH, hy1⟩, rfl⟩
        refine ⟨⟨y, hyH, rfl⟩, ?_⟩
        change lcaCharFun ν₁ (eY.symm (0, (eY y).2)) ≠ 0
        rw [hy_fst0 y hyH, hy1]; exact one_ne_zero
      · rintro ⟨⟨y, hyH, rfl⟩, hne0⟩
        change lcaCharFun ν₁ (eY.symm (0, (eY y).2)) ≠ 0 at hne0
        rw [hy_fst0 y hyH] at hne0
        exact ⟨y, ⟨hyH, (hHY_cf_01 y hyH).resolve_left hne0⟩, rfl⟩]
    exact hHKD_open.inter (isOpen_compl_singleton.preimage ((continuous_lcaCharFun ν₁).comp
      (eY.symm.continuous.comp (continuous_const.prodMk continuous_id))))
  let N : OpenAddSubgroup (K × D) := ⟨annihilatorPrimal EKD,
    isOpen_annihilatorPrimal_of_isCompact (by
      rw [show (EKD : Set (DualGroup (K × D))) = (Prod.snd ∘ eY) '' (EY : Set (DualGroup X)) by
        ext w; rfl]
      exact hEY_cpt.image (continuous_snd.comp eY.continuous))⟩
  have hN_cpt : IsCompact (N : Set (K × D)) := isCompact_annihilatorPrimal_of_isOpen hEKD_open
  have hann_EY : annihilatorPrimal EY = (⊤ : AddSubgroup (Fin n → ℝ)).prod N.toAddSubgroup := by
    ext ⟨x, p⟩; rw [mem_annihilatorPrimal, AddSubgroup.mem_prod]
    refine ⟨fun h ↦ ⟨trivial, fun w hw ↦ ?_⟩, fun ⟨_, hp⟩ y hy ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hw; have hp := h y hy
      rwa [← hy_fst0 y hy.1, charPair_dualProdEquiv_symm, charPair_zero_right, one_mul] at hp
    · rw [← hy_fst0 y hy.1, charPair_dualProdEquiv_symm, charPair_zero_right, one_mul]
      exact hp (eY y).2 ⟨y, hy, rfl⟩
  let H_sub : AddSubgroup X := (⊤ : AddSubgroup (Fin n → ℝ)).prod N.toAddSubgroup
  let H_open : OpenAddSubgroup X := ⟨H_sub, isOpen_univ.prod N.isOpen⟩
  have hH_closed : IsClosed (H_sub : Set X) := by
    rw [show H_sub = annihilatorPrimal EY from hann_EY.symm]
    exact isClosed_annihilatorPrimal EY
  have hH_α := hann_EY ▸ (map_aut_annihilatorPrimal_eq_iff hEY_closed α).mpr hEY_α
  have hH_add := hann_EY ▸ (map_aut_annihilatorPrimal_eq_iff hEY_closed hIadd.equiv).mpr hEY_add
  have hH_sub := hann_EY ▸ (map_aut_annihilatorPrimal_eq_iff hEY_closed hIsub.equiv).mpr hEY_sub
  have hsupp₁ : ν₁ (H_sub : Set X)ᶜ = 0 := by
    have hsub : (annihilatorPrimal (charFunOneSubgroup ν₁) : Set X) ⊆ (H_sub : Set X) := by
      rw [show H_sub = annihilatorPrimal EY from hann_EY.symm]
      exact annihilatorPrimal_antitone inf_le_right
    exact measure_mono_null (compl_subset_compl.mpr hsub)
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₁)
  have hsupp₂ : ν₂ (H_sub : Set X)ᶜ = 0 := by
    have hsub : (annihilatorPrimal (charFunOneSubgroup ν₂) : Set X) ⊆ (H_sub : Set X) := by
      rw [show H_sub = annihilatorPrimal EY from hann_EY.symm]
      exact annihilatorPrimal_antitone hEY_le_E₂
    exact measure_mono_null (compl_subset_compl.mpr hsub)
      (measure_compl_annihilatorPrimal_charFunOneSubgroup ν₂)
  let αH : H_sub ≃ₜ+ H_sub := restrictAut α H_sub hH_α
  have _ : IsProbabilityMeasure (ν₁.comap ((↑) : H_sub → X)) :=
    isProbabilityMeasure_comap_subtype hH_closed hsupp₁
  have _ : IsProbabilityMeasure (ν₂.comap ((↑) : H_sub → X)) :=
    isProbabilityMeasure_comap_subtype hH_closed hsupp₂
  have _ : (mX.comap ((↑) : H_sub → X)).IsAddHaarMeasure :=
    OpenAddSubgroup.instIsAddHaarMeasureComap mX H_open
  let eSub := topProdSubgroupEquiv (E := Fin n → ℝ) N.toAddSubgroup
  let X' := (Fin n → ℝ) × N.toAddSubgroup
  let α' : X' ≃ₜ+ X' := (eSub.trans αH).trans eSub.symm
  let ν₁' : Measure X' := (ν₁.comap ((↑) : H_sub → X)).map eSub.symm
  let ν₂' : Measure X' := (ν₂.comap ((↑) : H_sub → X)).map eSub.symm
  have _ : IsProbabilityMeasure ν₁' :=
    (Measure.isProbabilityMeasure_map_iff eSub.symm.continuous.measurable.aemeasurable).mpr
      inferInstance
  have _ : IsProbabilityMeasure ν₂' :=
    (Measure.isProbabilityMeasure_map_iff eSub.symm.continuous.measurable.aemeasurable).mpr
      inferInstance
  let m' : Measure X' := (mX.comap ((↑) : H_sub → X)).map eSub.symm
  have _ : m'.IsAddHaarMeasure := inferInstance
  have hcf' : ∀ (ν : Measure X) (hsupp : ν (H_sub : Set X)ᶜ = 0) (ψ : DualGroup X'),
      ∃ y : DualGroup X,
        lcaCharFun ((ν.comap ((↑) : H_sub → X)).map eSub.symm) ψ = lcaCharFun ν y :=
    fun ν hsupp ψ ↦ by
      let eMul : Multiplicative H_sub →ₜ* Multiplicative X' :=
        { toFun := fun b ↦ Multiplicative.ofAdd (eSub.symm (Multiplicative.toAdd b))
          map_one' := congrArg Multiplicative.ofAdd (map_zero eSub.symm)
          map_mul' := fun b₁ b₂ ↦ congrArg Multiplicative.ofAdd (map_add eSub.symm _ _)
          continuous_toFun :=
            continuous_ofAdd.comp (eSub.symm.continuous.comp continuous_toAdd) }
      let ψH : DualGroup H_sub := Additive.ofMul ((Additive.toMul ψ).comp eMul)
      obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hH_closed ψH
      refine ⟨y, ?_⟩
      rw [lcaCharFun_def,
        integral_map (φ := eSub.symm) (f := fun x : X' ↦ ((charPair x ψ : Circle) : ℂ))
          eSub.symm.continuous.measurable.aemeasurable
          (continuous_subtype_val.comp (continuous_charPair_left ψ)).aestronglyMeasurable]
      exact lcaCharFun_comap_of_extension hH_closed hsupp hy
  let _ : CompactSpace N.toAddSubgroup := isCompact_iff_compactSpace.mp hN_cpt
  obtain ⟨γ₁, γ₂, G_N, hγ₁, hγ₂, hν₁'_eq, hν₂'_eq, hGN_α⟩ :=
    eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact
      (isOddPadicProduct_compact_openAddSubgroup_prod_discrete hK hD N hN_cpt) α'
      ⟨(eSub.trans (isTopAut_id_add_restrictAut hH_α hIadd hH_add).equiv).trans eSub.symm,
        funext fun a ↦ by
          change eSub.symm ((isTopAut_id_add_restrictAut hH_α hIadd hH_add).equiv (eSub a)) =
            a + eSub.symm (αH (eSub a))
          rw [IsTopAut.equiv_apply, map_add, eSub.symm_apply_apply]⟩
      ⟨(eSub.trans (isTopAut_id_sub_restrictAut hH_α hIsub hH_sub).equiv).trans eSub.symm,
        funext fun a ↦ by
          change eSub.symm ((isTopAut_id_sub_restrictAut hH_α hIsub hH_sub).equiv (eSub a)) =
            a - eSub.symm (αH (eSub a))
          rw [IsTopAut.equiv_apply, map_sub, eSub.symm_apply_apply]⟩
      ν₁' ν₂'
      (fun hsing ↦ (HasNonzeroACPart.comap_openAddSubgroup H_open hsupp₁ hac₁) <| by
        obtain ⟨s, hs, hμs, hms⟩ := hsing
        refine ⟨eSub.symm ⁻¹' s, hs.preimage eSub.symm.continuous.measurable, ?_, ?_⟩
        · rwa [Measure.map_apply (f := eSub.symm) eSub.symm.continuous.measurable hs] at hμs
        · have hpre : eSub.symm ⁻¹' sᶜ = (eSub.symm ⁻¹' s)ᶜ := rfl
          rw [← hpre]
          rwa [Measure.map_apply (f := eSub.symm)
            eSub.symm.continuous.measurable hs.compl] at hms)
      (fun ψ ↦ by obtain ⟨y, hy⟩ := hcf' ν₁ hsupp₁ ψ; rw [hy]; exact hnonneg₁ y)
      (fun ψ ↦ by obtain ⟨y, hy⟩ := hcf' ν₂ hsupp₂ ψ; rw [hy]; exact hnonneg₂ y)
      (fun ψ ↦ by
        obtain ⟨y, hy⟩ := hcf' ν₁ hsupp₁ ψ
        have hconj : lcaCharFun ν₁' (-ψ) = starRingEnd ℂ (lcaCharFun ν₁' ψ) := by
          rw [lcaCharFun_def, lcaCharFun_def, ← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          change ((charPair x (-ψ) : Circle) : ℂ) = starRingEnd ℂ ((charPair x ψ : Circle) : ℂ)
          rw [charPair_neg_right, Circle.coe_inv]
          have hz : ((charPair x ψ : Circle) : ℂ) *
              starRingEnd ℂ ((charPair x ψ : Circle) : ℂ) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
          exact inv_eq_of_mul_eq_one_right hz
        rw [hconj, hy]; exact Complex.ext rfl (by rw [Complex.conj_im, (hnonneg₁ y).2, neg_zero]))
      (fun u v ↦ by
        let eMul : Multiplicative H_sub →ₜ* Multiplicative X' :=
          { toFun := fun b ↦ Multiplicative.ofAdd (eSub.symm (Multiplicative.toAdd b))
            map_one' := congrArg Multiplicative.ofAdd (map_zero eSub.symm)
            map_mul' := fun b₁ b₂ ↦ congrArg Multiplicative.ofAdd (map_add eSub.symm _ _)
            continuous_toFun :=
              continuous_ofAdd.comp (eSub.symm.continuous.comp continuous_toAdd) }
        let pull : DualGroup X' →+ DualGroup H_sub :=
          { toFun := fun w ↦ Additive.ofMul ((Additive.toMul w).comp eMul)
            map_zero' := dualGroup_ext fun _ ↦ rfl
            map_add' := fun _ _ ↦ dualGroup_ext fun _ ↦ rfl }
        have hpull_cf : ∀ (μ : Measure H_sub) (w : DualGroup X'),
            lcaCharFun (μ.map eSub.symm) w = lcaCharFun μ (pull w) := fun μ w ↦ by
          rw [lcaCharFun_def, lcaCharFun_def]
          exact integral_map (φ := eSub.symm)
            eSub.symm.continuous.measurable.aemeasurable
            (continuous_subtype_val.comp (continuous_charPair_left w)).aestronglyMeasurable
        have hadj : pull (adjointAut α' v) = adjointAut αH (pull v) := dualGroup_ext fun b ↦ by
          change charPair (α' (eSub.symm b)) v = charPair (eSub.symm (αH b)) v
          dsimp only [α', ContinuousAddEquiv.trans_apply]
          rw [eSub.apply_symm_apply]
        dsimp only [ν₁', ν₂']
        rw [hpull_cf, hpull_cf, hpull_cf, hpull_cf, map_add, map_sub, map_add, map_sub, hadj]
        exact (heq.comap_of_isClosed hH_closed hH_α hsupp₁ hsupp₂) (pull u) (pull v))
  have _ : IsProbabilityMeasure γ₁ := hγ₁.1; have _ : IsProbabilityMeasure γ₂ := hγ₂.1
  let G_sub : AddSubgroup (K × D) := G_N.toAddSubgroup.map N.toAddSubgroup.subtype
  have hG_img : (G_sub : Set (K × D)) =
      ((↑) : N.toAddSubgroup → K × D) '' (G_N : Set N.toAddSubgroup) := by ext p; simp [G_sub]
  have hG_open : IsOpen (G_sub : Set (K × D)) := by
    rw [hG_img]; exact N.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ G_N.isOpen
  let G : OpenAddSubgroup (K × D) := ⟨G_sub, hG_open⟩
  have hG_cpt : IsCompact (G : Set (K × D)) :=
    hG_img ▸ G_N.isClosed.isCompact.image continuous_subtype_val
  let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
  let eG : G_N.toAddSubgroup ≃ₜ+ G.toAddSubgroup :=
    { toFun := fun g ↦ ⟨g.1.1, ⟨g, g.2, rfl⟩⟩
      invFun := fun g ↦ ⟨g.2.choose, g.2.choose_spec.1⟩
      left_inv := fun g ↦ Subtype.ext (Subtype.ext (⟨g, g.2, rfl⟩ : g.1.1 ∈ G).choose_spec.2)
      right_inv := fun g ↦ Subtype.ext g.2.choose_spec.2
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have hval : (fun g : G.toAddSubgroup ↦ ((g.2.choose : N.toAddSubgroup) : K × D)) =
            (Subtype.val : G.toAddSubgroup → K × D) := funext fun g ↦ g.2.choose_spec.2
        have hcK : Continuous
            (fun g : G.toAddSubgroup ↦ ((g.2.choose : N.toAddSubgroup) : K × D)) := by
          rw [hval]; exact continuous_subtype_val
        exact (hcK.subtype_mk _).subtype_mk _ }
  have hHaar_G : subgroupHaar G.toAddSubgroup =
      (subgroupHaar G_N.toAddSubgroup).map N.toAddSubgroup.subtype := by
    rw [subgroupHaar_def, subgroupHaar_def, ← haarDist_map_equiv eG]
    have h1 := Measure.map_map (μ := haarDist G_N.toAddSubgroup)
      (g := G.toAddSubgroup.subtype) continuous_subtype_val.measurable eG.continuous.measurable
    have h2 := Measure.map_map (μ := haarDist G_N.toAddSubgroup)
      (g := N.toAddSubgroup.subtype) continuous_subtype_val.measurable
      continuous_subtype_val.measurable
    exact h1.trans h2.symm
  have hback : ∀ (ν : Measure X) (hsupp : ν (H_sub : Set X)ᶜ = 0)
      (γ : Measure (Fin n → ℝ)) [IsProbabilityMeasure γ],
      (ν.comap ((↑) : H_sub → X)).map eSub.symm = γ.prod (subgroupHaar G_N.toAddSubgroup) →
      ν = γ.prod (subgroupHaar G.toAddSubgroup) := fun ν hsupp γ _ hmap_eq ↦ by
    have hmap_comp : ((ν.comap ((↑) : H_sub → X)).map eSub.symm).map eSub =
        (ν.comap ((↑) : H_sub → X)).map (eSub ∘ eSub.symm) :=
      Measure.map_map eSub.continuous.measurable eSub.symm.continuous.measurable
    have h1 : ν.comap ((↑) : H_sub → X) = (γ.prod (subgroupHaar G_N.toAddSubgroup)).map eSub := by
      rw [← hmap_eq, hmap_comp,
        show (eSub ∘ eSub.symm : H_sub → H_sub) = id from funext eSub.apply_symm_apply,
        Measure.map_id]
    calc ν = (ν.comap ((↑) : H_sub → X)).map ((↑) : H_sub → X) :=
            (map_subtype_comap_of_isClosed hH_closed hsupp).symm
      _ = (γ.prod (subgroupHaar G_N.toAddSubgroup)).map (((↑) : H_sub → X) ∘ eSub) := by
            rw [h1]
            exact Measure.map_map continuous_subtype_val.measurable eSub.continuous.measurable
      _ = (γ.map id).prod ((subgroupHaar G_N.toAddSubgroup).map N.toAddSubgroup.subtype) := by
            rw [show (((↑) : H_sub → X) ∘ eSub) = Prod.map id N.toAddSubgroup.subtype from rfl]
            exact (Measure.map_prod_map γ (subgroupHaar G_N.toAddSubgroup)
              measurable_id continuous_subtype_val.measurable).symm
      _ = γ.prod (subgroupHaar G.toAddSubgroup) := by rw [Measure.map_id, hHaar_G]
  let emb : X' →+ X := H_sub.subtype.comp eSub.toAddMonoidHom
  have hemb_map : ((⊤ : AddSubgroup (Fin n → ℝ)).prod G_N.toAddSubgroup).map emb =
      (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup := by
    ext ⟨x, p⟩
    simp only [AddSubgroup.mem_map, emb, G, G_sub, AddMonoidHom.coe_comp, comp_apply,
      AddSubgroup.coe_subtype]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x', q⟩, ⟨_, hq⟩, hxp⟩
      rcases Prod.mk.inj hxp with ⟨rfl, rfl⟩
      exact ⟨trivial, ⟨q, hq, rfl⟩⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩⟩
      exact ⟨(x, q), ⟨trivial, hq⟩, rfl⟩
  have hemb_α : α.toAddMonoidHom.comp emb = emb.comp α'.toAddMonoidHom :=
    AddMonoidHom.ext fun a ↦ by
      change α (eSub a : X) = (eSub (eSub.symm (αH (eSub a))) : X)
      rw [eSub.apply_symm_apply]; rfl
  exact ⟨γ₁, γ₂, G, hG_cpt, hγ₁, hγ₂, hback ν₁ hsupp₁ γ₁ hν₁'_eq, hback ν₂ hsupp₂ γ₂ hν₂'_eq,
    by rw [← hemb_map, AddSubgroup.map_map, hemb_α, ← AddSubgroup.map_map, hGN_α]⟩

end ReductionToCompact

section Theorem41General

/-- **Theorem 4.1 (measure-level characteristic-function form)**: on
$X = \mathbb{R}^n \times (K \times D)$, if `CharFunFunctionalEq α μ₁ μ₂` holds with
$I \pm \alpha \in \mathrm{Aut}(X)$ and at least one $\mu_j$ has a non-zero absolutely continuous
component with respect to $m_X$, then $\mu_j = (\gamma_j \times m_G) * E_{(0, x_j)}$ ($j = 1, 2$)
for Gaussian distributions $\gamma_j$ on $\mathbb{R}^n$, an $\alpha$-invariant compact open
subgroup $G \le K \times D$, and shifts $x_1, x_2 \in K \times D$. -/
theorem exists_gaussian_conv_openAddSubgroup_haar_shift_of_charFunFunctionalEq
    {n : ℕ} {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (α : ((Fin n → ℝ) × (K × D)) ≃ₜ+ ((Fin n → ℝ) × (K × D)))
    (hIadd : IsTopAut (fun x ↦ x + α x)) (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX : Measure ((Fin n → ℝ) × (K × D))} [mX.IsAddHaarMeasure]
    (μ₁ μ₂ : Measure ((Fin n → ℝ) × (K × D))) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hac : HasNonzeroACPart μ₁ mX ∨ HasNonzeroACPart μ₂ mX)
    (heq : CharFunFunctionalEq α μ₁ μ₂) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G : OpenAddSubgroup (K × D))
      (hG_cpt : IsCompact (G : Set (K × D))) (x₁ x₂ : K × D),
      let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
      IsProbabilityMeasure γ₁ ∧ IsProbabilityMeasure γ₂ ∧
      IsLCAGaussian γ₁ ∧ IsLCAGaussian γ₂ ∧
      ProbabilityTheory.IsGaussian γ₁ ∧ ProbabilityTheory.IsGaussian γ₂ ∧
      μ₁ = (γ₁.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₁) ∧
      μ₂ = (γ₂.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₂) ∧
      ((⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup).map α.toAddMonoidHom =
        (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup := by
  have hleft : ∀ (β : ((Fin n → ℝ) × (K × D)) ≃ₜ+ ((Fin n → ℝ) × (K × D))),
      IsTopAut (fun x ↦ x + β x) → IsTopAut (fun x ↦ x - β x) →
      ∀ (ρ₁ ρ₂ : Measure ((Fin n → ℝ) × (K × D)))
        [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      HasNonzeroACPart ρ₁ mX → CharFunFunctionalEq β ρ₁ ρ₂ →
      ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G : OpenAddSubgroup (K × D))
        (hG_cpt : IsCompact (G : Set (K × D))) (x₁ x₂ : K × D),
        let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
        IsProbabilityMeasure γ₁ ∧ IsProbabilityMeasure γ₂ ∧
        IsLCAGaussian γ₁ ∧ IsLCAGaussian γ₂ ∧
        ProbabilityTheory.IsGaussian γ₁ ∧ ProbabilityTheory.IsGaussian γ₂ ∧
        ρ₁ = (γ₁.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₁) ∧
        ρ₂ = (γ₂.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₂) ∧
        ((⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup).map β.toAddMonoidHom =
          (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup := by
    intro β hβadd hβsub ρ₁ ρ₂ _ _ hac₁ hβeq
    have hnn : ∀ (μ : Measure ((Fin n → ℝ) × (K × D))) [IsFiniteMeasure μ] y,
        0 ≤ (lcaCharFun (symmetrizeMeasure μ) y).re ∧ (lcaCharFun (symmetrizeMeasure μ) y).im = 0 :=
      fun μ _ y ↦ by rw [lcaCharFun_symmetrizeMeasure]; exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
    obtain ⟨lam₁, lam₂, G, hG_cpt, hlam₁, hlam₂, hν₁, hν₂, hG_β⟩ :=
      eq_gaussian_prod_openAddSubgroup_haar_of_piReal_prod_compact_prod_discrete
        hK hD β hβadd hβsub (symmetrizeMeasure ρ₁) (symmetrizeMeasure ρ₂)
        hac₁.symmetrizeMeasure (hnn ρ₁) (hnn ρ₂) hβeq.symmetrizeMeasure
    let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
    obtain ⟨γ₁, x₁, hp₁, hlca₁, hg₁, hρ₁⟩ :=
      exists_gaussian_prod_subgroupHaar_conv_dirac_of_symmetrizeMeasure G.toAddSubgroup ρ₁ hlam₁ hν₁
    obtain ⟨γ₂, x₂, hp₂, hlca₂, hg₂, hρ₂⟩ :=
      exists_gaussian_prod_subgroupHaar_conv_dirac_of_symmetrizeMeasure G.toAddSubgroup ρ₂ hlam₂ hν₂
    exact ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, hρ₁, hρ₂, hG_β⟩
  rcases hac with hac₁ | hac₂
  · exact hleft α hIadd hIsub μ₁ μ₂ hac₁ heq
  · let negEquiv : ((Fin n → ℝ) × (K × D)) ≃ₜ+ ((Fin n → ℝ) × (K × D)) :=
      { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
        map_add' := neg_add, continuous_toFun := continuous_neg,
        continuous_invFun := continuous_neg }
    obtain ⟨γ₂, γ₁, G, hG_cpt, x₂, x₁, hp₂, hp₁, hlca₂, hlca₁, hg₂, hg₁, hμ₂, hμ₁, hG_symm⟩ :=
      hleft α.symm
        ⟨α.symm.trans hIadd.equiv, funext fun x ↦ by
          change hIadd.equiv (α.symm x) = x + α.symm x
          rw [hIadd.equiv_apply, α.apply_symm_apply, add_comm]⟩
        ⟨(α.symm.trans hIsub.equiv).trans negEquiv, funext fun x ↦ by
          change -(hIsub.equiv (α.symm x)) = x - α.symm x
          rw [hIsub.equiv_apply, α.apply_symm_apply, neg_sub]⟩
        μ₂ μ₁ hac₂
        (fun u v ↦ by
          have h := heq u ((adjointAut α).symm v)
          rw [(adjointAut α).apply_symm_apply v, adjointAut_symm] at h
          simpa only [mul_comm] using h)
    exact ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, hμ₁, hμ₂,
      by simpa using map_symm_eq_of_map_eq hG_symm⟩

private lemma not_discreteTopology_prod_of_left {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup D] [TopologicalSpace D]
    (hK_nd : ¬ DiscreteTopology K) : ¬ DiscreteTopology (K × D) := by
  intro hdisc
  apply hK_nd
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have h0_open : IsOpen ({((0 : K), (0 : D))} : Set (K × D)) := isOpen_discrete _
  have himg : (fun k : K ↦ (k, (0 : D))) ⁻¹' ({((0 : K), (0 : D))} : Set (K × D)) =
      ({(0 : K)} : Set K) := by
    ext k; simp
  rw [← himg]
  exact h0_open.preimage (continuous_id.prodMk continuous_const)

/-- **Theorem 4.1 (random-variable form on $\mathbb{R}^n \times (K \times D)$)**:
for a nondiscrete second-countable compact Hausdorff Abelian group $K$ with
$K / c_K \simeq \mathbf{P}_{p > 2}(\Delta_p^{n_p} \times F_p)$ and discrete second-countable
Abelian group $D$ without elements of order $2$, if $\xi_1, \xi_2$ are independent $X$-valued
random variables, at least one of $P \circ \xi_j^{-1}$ has a non-zero absolutely continuous
component with respect to $m_X$, and the conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$
given $L_1 = \xi_1 + \xi_2$ is symmetric, then
$P \circ \xi_j^{-1} = (\gamma_j \times m_G) * E_{(0, x_j)}$ ($j = 1, 2$). -/
theorem exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib
    {n : ℕ} {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (hK_nd : ¬ DiscreteTopology K)
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (α : ((Fin n → ℝ) × (K × D)) ≃ₜ+ ((Fin n → ℝ) × (K × D)))
    (hIadd : IsTopAut (fun x ↦ x + α x)) (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX : Measure ((Fin n → ℝ) × (K × D))} [mX.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → (Fin n → ℝ) × (K × D)} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hac : HasNonzeroACPart (P.map ξ₁) mX ∨ HasNonzeroACPart (P.map ξ₂) mX)
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G : OpenAddSubgroup (K × D))
      (hG_cpt : IsCompact (G : Set (K × D))) (x₁ x₂ : K × D),
      let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
      IsProbabilityMeasure γ₁ ∧ IsProbabilityMeasure γ₂ ∧
      IsLCAGaussian γ₁ ∧ IsLCAGaussian γ₂ ∧
      ProbabilityTheory.IsGaussian γ₁ ∧ ProbabilityTheory.IsGaussian γ₂ ∧
      P.map ξ₁ = (γ₁.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₁) ∧
      P.map ξ₂ = (γ₂.prod (subgroupHaar G.toAddSubgroup)) ∗ Measure.dirac ((0 : Fin n → ℝ), x₂) ∧
      ((⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup).map α.toAddMonoidHom =
        (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup ∧
      ¬ DiscreteTopology G := by
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    (Measure.isProbabilityMeasure_map_iff hξ₂.aemeasurable).mpr inferInstance
  obtain ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, hμ₁, hμ₂, hG_α⟩ :=
    exists_gaussian_conv_openAddSubgroup_haar_shift_of_charFunFunctionalEq
      hK hD α hIadd hIsub (P.map ξ₁) (P.map ξ₂) hac
      ((isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq α P hξ₁ hξ₂ hindep).mp hsym)
  exact ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, hμ₁, hμ₂, hG_α,
    not_discreteTopology_openAddSubgroup (not_discreteTopology_prod_of_left hK_nd) G⟩

/-- **Theorem 4.1 (convolution form on $X = \mathbb{R}^n \times K \times D$)**:
embedded convolution form $P \circ \xi_j^{-1} = (\gamma_j * m_{\{0\} \times G}) * E_{(0, x_j)}$
($j = 1, 2$) on $X = \mathbb{R}^n \times K \times D$ with nondiscrete $K$. -/
theorem exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib_prod3
    {n : ℕ} {K D : Type*}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup D] [TopologicalSpace D] [DiscreteTopology D]
    [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    (hK_nd : ¬ DiscreteTopology K)
    (hK : IsOddPadicProduct (K ⧸ AddSubgroup.connectedComponentOfZero K))
    (hD : ∀ d : D, 2 • d = 0 → d = 0)
    (α : ((Fin n → ℝ) × K × D) ≃ₜ+ ((Fin n → ℝ) × K × D))
    (hIadd : IsTopAut (fun x ↦ x + α x)) (hIsub : IsTopAut (fun x ↦ x - α x))
    {mX : Measure ((Fin n → ℝ) × K × D)} [mX.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → (Fin n → ℝ) × K × D} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hindep : IndepFun ξ₁ ξ₂ P)
    (hac : HasNonzeroACPart (P.map ξ₁) mX ∨ HasNonzeroACPart (P.map ξ₂) mX)
    (hsym : IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P) :
    ∃ (γ₁ γ₂ : Measure (Fin n → ℝ)) (G : OpenAddSubgroup (K × D))
      (hG_cpt : IsCompact (G : Set (K × D))) (x₁ x₂ : K × D),
      let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
      IsProbabilityMeasure γ₁ ∧ IsProbabilityMeasure γ₂ ∧
      IsLCAGaussian γ₁ ∧ IsLCAGaussian γ₂ ∧
      ProbabilityTheory.IsGaussian γ₁ ∧ ProbabilityTheory.IsGaussian γ₂ ∧
      P.map ξ₁ =
        (embedFstMeasure (K × D) γ₁ ∗
          subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup)) ∗
        Measure.dirac ((0 : Fin n → ℝ), x₁) ∧
      P.map ξ₂ =
        (embedFstMeasure (K × D) γ₂ ∗
          subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup)) ∗
        Measure.dirac ((0 : Fin n → ℝ), x₂) ∧
      ((⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup).map α.toAddMonoidHom =
        (⊤ : AddSubgroup (Fin n → ℝ)).prod G.toAddSubgroup ∧
      ¬ DiscreteTopology G := by
  obtain ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, hμ₁, hμ₂, hG_α, hG_nd⟩ :=
    exists_gaussian_conv_openAddSubgroup_haar_shift_of_isSymmetricCondDistrib
      hK_nd hK hD α hIadd hIsub P hξ₁ hξ₂ hindep hac hsym
  let _ : CompactSpace G.toAddSubgroup := isCompact_iff_compactSpace.mp hG_cpt
  refine ⟨γ₁, γ₂, G, hG_cpt, x₁, x₂, hp₁, hp₂, hlca₁, hlca₂, hg₁, hg₂, ?_, ?_, hG_α, hG_nd⟩
  · rwa [embedFstMeasure_conv_subgroupHaar_bot_prod]
  · rwa [embedFstMeasure_conv_subgroupHaar_bot_prod]

end Theorem41General

end Papers.arxiv_2304_00417
