module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.HolomorphicModels

import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Existence of Holomorphic Models (`arXiv:2311.04134`)

This module proves the existence half of `\label{Thm:uniqness}` (`exists_holomorphicModel`) in
Lean with standard axioms for every univalent self-map $\varphi \in \mathcal{U}(\mathbb{D})$.

The base Riemann surface $S$ is constructed as the direct limit
$$S := (\mathbb{N} \times \mathbb{D}) / {\sim}, \qquad
(n, z) \sim (m, w) \iff \varphi^{\circ m}(z) = \varphi^{\circ n}(w),$$
equipped with the quotient topology from $\mathbb{N} \times \mathbb{D}$ and the glued
$1$-dimensional complex-analytic atlas (`TauCeti.chartedSpaceOfIsOpenEmbedding` and
`TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding`) along the open embeddings
$\iota_n(z) := [(n, z)]$. The intertwining map is $h := \iota_0$ and the shift automorphism
$\alpha([(n, z)]) := [(n, \varphi(z))]$ has inverse $\alpha^{-1}([(n, z)]) = [(n + 1, z)]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`):

- `\label{Thm:uniqness}` (existence): `exists_holomorphicModel`

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold

section DirectLimitConstruction

private def directLimitRel (φ : UnivalentSelfMap unitDisc) (a b : ℕ × unitDisc) : Prop :=
  φ^[b.1] a.2 = φ^[a.1] b.2

private lemma directLimitRel_equivalence (φ : UnivalentSelfMap unitDisc) :
    Equivalence (directLimitRel φ) where
  refl _ := rfl
  symm h := h.symm
  trans {a b c} hab hbc := by
    have h1 : φ^[c.1] (φ^[b.1] a.2) = φ^[c.1] (φ^[a.1] b.2) := congrArg (φ^[c.1]) hab
    have h2 : φ^[b.1] (φ^[c.1] a.2) = φ^[a.1] (φ^[c.1] b.2) := by
      rw [← Function.iterate_add_apply, Nat.add_comm b.1 c.1, Function.iterate_add_apply, h1,
        ← Function.iterate_add_apply, Nat.add_comm c.1 a.1, Function.iterate_add_apply]
    have h3 : φ^[b.1] (φ^[a.1] c.2) = φ^[a.1] (φ^[b.1] c.2) := by
      rw [← Function.iterate_add_apply, Nat.add_comm b.1 a.1, Function.iterate_add_apply]
    have h4 : φ^[b.1] (φ^[c.1] a.2) = φ^[b.1] (φ^[a.1] c.2) := by
      rw [h2, hbc, h3]
    exact (φ.injective.iterate b.1) h4

private def directLimitSetoid (φ : UnivalentSelfMap unitDisc) : Setoid (ℕ × unitDisc) where
  r := directLimitRel φ
  iseqv := directLimitRel_equivalence φ

private structure DirectLimitSpace (φ : UnivalentSelfMap unitDisc) : Type where
  toQuot : Quotient (directLimitSetoid φ)

private def dlMk (φ : UnivalentSelfMap unitDisc) (p : ℕ × unitDisc) : DirectLimitSpace φ :=
  ⟨Quotient.mk (directLimitSetoid φ) p⟩

private def dlIota (φ : UnivalentSelfMap unitDisc) (n : ℕ) (z : unitDisc) :
    DirectLimitSpace φ :=
  dlMk φ (n, z)

private lemma dlIota_eq_iff {φ : UnivalentSelfMap unitDisc} {n m : ℕ} {z w : unitDisc} :
    dlIota φ n z = dlIota φ m w ↔ φ^[m] z = φ^[n] w := by
  constructor
  · intro h
    exact Quotient.exact (congrArg DirectLimitSpace.toQuot h)
  · intro h
    exact congrArg DirectLimitSpace.mk (Quotient.sound h)

private lemma dlIota_eq_of_le {φ : UnivalentSelfMap unitDisc} {n m : ℕ} (hnm : n ≤ m)
    (z : unitDisc) : dlIota φ n z = dlIota φ m (φ^[m - n] z) := by
  rw [dlIota_eq_iff, ← Function.iterate_add_apply, Nat.add_sub_cancel' hnm]

private lemma dlIota_injective (φ : UnivalentSelfMap unitDisc) (n : ℕ) :
    Function.Injective (dlIota φ n) := fun z₁ z₂ h ↦ by
  rw [dlIota_eq_iff] at h
  exact (φ.injective.iterate n) h

@[instance_reducible]
private def dlTop (φ : UnivalentSelfMap unitDisc) : TopologicalSpace (DirectLimitSpace φ) :=
  TopologicalSpace.coinduced (dlMk φ) inferInstance

private local instance instTopologicalSpaceDirectLimitSpace (φ : UnivalentSelfMap unitDisc) :
    TopologicalSpace (DirectLimitSpace φ) :=
  dlTop φ

private lemma continuous_dlIota (φ : UnivalentSelfMap unitDisc) (n : ℕ) :
    Continuous (dlIota φ n) :=
  continuous_coinduced_rng.comp (continuous_const.prodMk continuous_id)

private lemma isOpen_image_iterate_unitDisc (φ : UnivalentSelfMap unitDisc) (d : ℕ)
    {U : Set unitDisc} (hUo : IsOpen U) : IsOpen ((⇑φ)^[d] '' U) := by
  let ψ : UnivalentSelfMap unitDisc := φ ^ d
  have hψ_eq : ∀ z : unitDisc, φ^[d] z = ψ z := fun z ↦ (UnivalentSelfMap.pow_apply φ d z).symm
  have hU_sub : IsOpen (Subtype.val '' U) :=
    isOpen_unitDisc.isOpenEmbedding_subtypeVal.isOpenMap U hUo
  have hU_sub_disc : Subtype.val '' U ⊆ unitDisc := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hdiff : DifferentiableOn ℂ ψ.toComplexFun (Subtype.val '' U) :=
    ψ.differentiableOn_toComplexFun.mono hU_sub_disc
  have hinj : Set.InjOn ψ.toComplexFun (Subtype.val '' U) :=
    ψ.injOn_toComplexFun.mono hU_sub_disc
  have hopen_C : IsOpen (ψ.toComplexFun '' (Subtype.val '' U)) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU_sub hdiff hinj
  have him_eq : (⇑φ)^[d] '' U = Subtype.val ⁻¹' (ψ.toComplexFun '' (Subtype.val '' U)) := by
    ext w
    constructor
    · rintro ⟨z, hzU, rfl⟩
      refine ⟨(z : ℂ), ⟨z, hzU, rfl⟩, ?_⟩
      rw [ψ.toComplexFun_apply, ← hψ_eq z]
    · rintro ⟨_, ⟨z, hzU, rfl⟩, hzw⟩
      refine ⟨z, hzU, Subtype.ext ?_⟩
      rw [hψ_eq z, ← ψ.toComplexFun_apply z, hzw]
  rw [him_eq]
  exact hopen_C.preimage continuous_subtype_val

private lemma isOpenMap_dlIota (φ : UnivalentSelfMap unitDisc) (n : ℕ) :
    IsOpenMap (dlIota φ n) := by
  intro U hUo
  change IsOpen (dlMk φ ⁻¹' (dlIota φ n '' U))
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨m, w₀⟩ hw₀
  let S_m : Set unitDisc := Prod.mk m ⁻¹' (dlMk φ ⁻¹' (dlIota φ n '' U))
  have hS_m_open : IsOpen S_m := by
    rcases le_or_gt m n with hmn | hnm
    · let d : ℕ := n - m
      have hS_eq : S_m = (⇑φ)^[d] ⁻¹' U := by
        ext w
        simp only [S_m, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨z, hzU, hz⟩
          have h1 : φ^[n] w = φ^[m] z := dlIota_eq_iff.mp hz.symm
          have h2 : φ^[m] (φ^[d] w) = φ^[m] z := by
            rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn]
          have h3 : φ^[d] w = z := (φ.injective.iterate m) h2
          rwa [h3]
        · intro hw
          refine ⟨φ^[d] w, hw, ?_⟩
          exact (dlIota_eq_of_le hmn w).symm
      rw [hS_eq]
      exact hUo.preimage (φ.toHolMap.toContinuousMap.continuous.iterate d)
    · let d : ℕ := m - n
      have hS_eq : S_m = (⇑φ)^[d] '' U := by
        ext w
        simp only [S_m, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨z, hzU, hz⟩
          have h1 : φ^[n] w = φ^[m] z := dlIota_eq_iff.mp hz.symm
          have h2 : φ^[n] w = φ^[n] (φ^[d] z) := by
            rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hnm.le]
          exact ⟨z, hzU, ((φ.injective.iterate n) h2).symm⟩
        · rintro ⟨z, hzU, rfl⟩
          exact ⟨z, hzU, dlIota_eq_of_le hnm.le z⟩
      rw [hS_eq]
      exact isOpen_image_iterate_unitDisc φ d hUo
  refine ⟨({m} : Set ℕ) ×ˢ S_m, ?_, (isOpen_discrete {m}).prod hS_m_open, ⟨rfl, hw₀⟩⟩
  rintro ⟨m', w'⟩ ⟨rfl, hw'⟩
  exact hw'

private lemma isOpenEmbedding_dlIota (φ : UnivalentSelfMap unitDisc) (n : ℕ) :
    IsOpenEmbedding (dlIota φ n) :=
  .of_continuous_injective_isOpenMap
    (continuous_dlIota φ n) (dlIota_injective φ n) (isOpenMap_dlIota φ n)

private lemma t2Space_dlTop (φ : UnivalentSelfMap unitDisc) :
    T2Space (DirectLimitSpace φ) := by
  refine ⟨fun {x y} hxy ↦ ?_⟩
  rcases x with ⟨qx⟩
  rcases y with ⟨qy⟩
  obtain ⟨⟨n, z⟩, rfl⟩ := Quotient.exists_rep qx
  obtain ⟨⟨m, w⟩, rfl⟩ := Quotient.exists_rep qy
  let k : ℕ := max n m
  let z' : unitDisc := φ^[k - n] z
  let w' : unitDisc := φ^[k - m] w
  have hx' : DirectLimitSpace.mk ⟦(n, z)⟧ = dlIota φ k z' :=
    dlIota_eq_of_le (le_max_left n m) z
  have hy' : DirectLimitSpace.mk ⟦(m, w)⟧ = dlIota φ k w' :=
    dlIota_eq_of_le (le_max_right n m) w
  have hne : z' ≠ w' := fun h ↦ hxy (by rw [hx', hy', h])
  obtain ⟨U, V, hUo, hVo, hzU, hwV, hUV⟩ := t2_separation hne
  refine ⟨dlIota φ k '' U, dlIota φ k '' V,
    isOpenMap_dlIota φ k U hUo, isOpenMap_dlIota φ k V hVo,
    ⟨z', hzU, hx'.symm⟩, ⟨w', hwV, hy'.symm⟩, ?_⟩
  exact Set.disjoint_image_of_injective (dlIota_injective φ k) hUV

private lemma dl_gluing_deck (φ : UnivalentSelfMap unitDisc) (j k : ℕ) (x y : unitDisc)
    (hxy : dlIota φ j x = dlIota φ k y) :
    ∃ T : unitDisc → unitDisc,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧ dlIota φ k ∘ T =ᶠ[𝓝 x] dlIota φ j := by
  have : IsManifold 𝓘(ℂ) 1 unitDisc := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  rcases le_or_gt j k with hjk | hkj
  · let d : ℕ := k - j
    let ψ : UnivalentSelfMap unitDisc := φ ^ d
    refine ⟨ψ, ψ.mdifferentiable_unitDisc.contMDiff x, Eventually.of_forall fun z ↦ ?_⟩
    change dlIota φ k (ψ z) = dlIota φ j z
    rw [UnivalentSelfMap.pow_apply]
    exact (dlIota_eq_of_le hjk z).symm
  · let d : ℕ := j - k
    let ψ : UnivalentSelfMap unitDisc := φ ^ d
    have hy_eq : ψ y = x := by
      have h1 : φ^[k] x = φ^[j] y := dlIota_eq_iff.mp hxy
      have h2 : φ^[k] x = φ^[k] (φ^[d] y) := by
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hkj.le]
      rw [UnivalentSelfMap.pow_apply]
      exact ((φ.injective.iterate k) h2).symm
    have hψ_open : IsOpen (Set.range (⇑ψ)) :=
      (isOpenMap_of_injective_mdifferentiable ψ.mdifferentiable_unitDisc ψ.injective).isOpen_range
    have hx_range : x ∈ Set.range (⇑ψ) := ⟨y, hy_eq⟩
    have : Nonempty unitDisc := nonempty_unitDisc
    let T : unitDisc → unitDisc := Function.invFun (⇑ψ)
    have hT_on : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T (Set.range (⇑ψ)) :=
      mdifferentiableOn_invFun_of_injective ψ.mdifferentiable_unitDisc ψ.injective
    have hT_cont : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x := by
      rw [TauCeti.contMDiffAt_iff_eventually_mdifferentiableAt (n := ω) (by simp)]
      filter_upwards [hψ_open.mem_nhds hx_range] with z hz
      exact hT_on.mdifferentiableAt (hψ_open.mem_nhds hz)
    refine ⟨T, hT_cont, ?_⟩
    filter_upwards [hψ_open.mem_nhds hx_range] with z ⟨w, hzw⟩
    have hTz : T z = w := by
      change Function.invFun (⇑ψ) z = w
      rw [← hzw]
      exact Function.leftInverse_invFun ψ.injective w
    change dlIota φ k (T z) = dlIota φ j z
    rw [hTz, ← hzw, UnivalentSelfMap.pow_apply]
    exact dlIota_eq_of_le hkj.le w

private def dlShift (φ : UnivalentSelfMap unitDisc) :
    DirectLimitSpace φ ≃ DirectLimitSpace φ where
  toFun := fun ⟨q⟩ ↦ ⟨Quotient.liftOn q (fun p ↦ ⟦(p.1, φ p.2)⟧) fun a b h ↦ Quotient.sound (by
    change φ^[b.1] (φ a.2) = φ^[a.1] (φ b.2)
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact congrArg φ h)⟩
  invFun := fun ⟨q⟩ ↦ ⟨Quotient.liftOn q (fun p ↦ ⟦(p.1 + 1, p.2)⟧) fun a b h ↦ Quotient.sound (by
    change φ^[b.1 + 1] a.2 = φ^[a.1 + 1] b.2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg φ h)⟩
  left_inv := fun ⟨q⟩ ↦ by
    obtain ⟨⟨n, z⟩, rfl⟩ := Quotient.exists_rep q
    apply congrArg DirectLimitSpace.mk
    exact Quotient.sound (by
      change φ^[n] (φ z) = φ^[n + 1] z
      exact (Function.iterate_succ_apply (⇑φ) n z).symm)
  right_inv := fun ⟨q⟩ ↦ by
    obtain ⟨⟨n, z⟩, rfl⟩ := Quotient.exists_rep q
    apply congrArg DirectLimitSpace.mk
    exact Quotient.sound (by
      change φ^[n + 1] z = φ^[n] (φ z)
      exact Function.iterate_succ_apply (⇑φ) n z)

/-- Existence part of `\label{Thm:uniqness}`: every $\varphi \in \mathcal{U}(\mathbb{D})$ admits
a holomorphic model $(S, h, \alpha)$ with $S$ in `Type`. -/
public theorem exists_holomorphicModel (φ : UnivalentSelfMap unitDisc) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
      (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
      (h : unitDisc → S) (α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S),
      IsHolomorphicModel φ S h α := by
  have hT2 : T2Space (DirectLimitSpace φ) := t2Space_dlTop φ
  let hφ : ∀ j : ℕ, IsOpenEmbedding (dlIota φ j) := isOpenEmbedding_dlIota φ
  have hcover : ∀ x : DirectLimitSpace φ, ∃ j y, dlIota φ j y = x := fun ⟨q⟩ ↦ by
    obtain ⟨⟨j, y⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨j, y, rfl⟩
  let hdeck := dl_gluing_deck φ
  let instChart : ChartedSpace ℂ (DirectLimitSpace φ) :=
    TauCeti.chartedSpaceOfIsOpenEmbedding hφ hcover
  have instMfd : IsManifold 𝓘(ℂ) ω (DirectLimitSpace φ) :=
    TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck
  have hι_cont : ∀ j : ℕ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (dlIota φ j) := fun j ↦
    TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck j
  have : IsManifold 𝓘(ℂ) 1 unitDisc := IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
  let α : DirectLimitSpace φ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ DirectLimitSpace φ :=
    { toEquiv := dlShift φ
      contMDiff_toFun := by
        rw [TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck]
        intro j
        exact (hι_cont j).comp φ.mdifferentiable_unitDisc.contMDiff
      contMDiff_invFun := by
        rw [TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding hφ hcover hdeck]
        intro j
        exact hι_cont (j + 1) }
  have h_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (dlIota φ 0) :=
    ((hι_cont 0).of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
  have h_absorb : (⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range (dlIota φ 0)) = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨q⟩ ↦ ?_
    obtain ⟨⟨n, z⟩, rfl⟩ := Quotient.exists_rep q
    refine Set.mem_iUnion.mpr ⟨n, dlIota φ 0 z, ⟨z, rfl⟩, ?_⟩
    have hsymm_it : ∀ k : ℕ, (⇑α.symm)^[k] (dlIota φ 0 z) = dlIota φ k z := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    exact hsymm_it n
  refine ⟨DirectLimitSpace φ, dlTop φ, hT2, instChart, instMfd, dlIota φ 0, α, ?_⟩
  exact
    { mdifferentiable_h := h_mdiff
      injective_h := dlIota_injective φ 0
      intertwine := fun z ↦ rfl
      absorb := h_absorb }

end DirectLimitConstruction

end Papers.arxiv_2311_04134

end
