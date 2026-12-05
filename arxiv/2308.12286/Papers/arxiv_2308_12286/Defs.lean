/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Burkhart, "Fixed point
   conditions for non-coprime actions", arXiv:2308.12286, https://arxiv.org/abs/2308.12286, DOI:
   https://doi.org/10.1017/prm.2023.96. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupCohomology.ComplementConjugacy
public import PaperLib.GroupTheory.GroupCohomology.DerivationComplement
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-!
# Definitions and Cohomological Setup (`arxiv-2308.12286`, Section 1)

Shared definitions and fundamental equivalences from Section 1 (`s:intro`) of Michael C. Burkhart,
*Fixed point conditions for non-coprime actions* (`arXiv:2308.12286`, DOI `10.1017/prm.2023.96`):
- `LocallyConjugate`: two subgroups `H` and `H'` of `G` are locally conjugate in `G` if for
  every prime `p`, some Sylow `p`-subgroup of `H` is `G`-conjugate to a Sylow `p`-subgroup of `H'`.
- Cocycle conjugation `cocycleConj` and cohomology conjugation `cohomConj` sending a class in
  `H¹(K, N)` to `H¹(Kʲ, N)` (`Kʲ = j⁻¹ K j`), together with the `J`-invariant subset
  `invJNonabelian`, the `1`-cocycle `J`-invariance predicate `InvJMulCocycle₁` (unfolded by
  `invJMulCocycle₁_def`), and the `J`-invariant subgroup `invJAbelian`.
- Proof that `res^J_K` lands in `inv_J H¹(K, N)` (`res_mem_invJNonabelian`,
  `res_mem_invJAbelian`).
- Correspondence between `NonabelianH1` and `N`-conjugacy classes of complements in `N ⋊ J`.

## Main declarations

- `LocallyConjugate`, `locallyConjugate_def`, `locallyConjugate_iff`, `LocallyConjugate.refl`,
  `LocallyConjugate.symm`, `LocallyConjugate.of_conj`, `LocallyConjugate.trans`,
  `locallyConjugate_iff_forall_sylow`, `LocallyConjugate.exists_mem_conj_of_isComplement'`.
- `mem_conjAct_inv_smul_iff`, `cocycleConj`, `cohomConj`, `resCocycle`, `resTopCocycle`,
  `resInclusion`, `invJNonabelian`, `res_mem_invJNonabelian`.
- `isMulCocycle₁_conj`, `InvJMulCocycle₁`, `invJMulCocycle₁_def`, `invJAbelian`,
  `mem_invJAbelian_iff_cocycle`, `resRepHom`, `res_mem_invJAbelian`.
- `twistedGraphOfCocycle`, `isComplement'_twistedGraphOfCocycle`,
  `exists_twistedGraphOfCocycle_eq_of_isComplement'`,
  `mk_eq_mk_iff_exists_conjAct_inl_smul_twistedGraph`.

## Source correspondence

`cohomol_decomp.tex` (`s:intro`, subsection *Notation and
conventions*, lines 94–96 and 161–196).

## Formalization Notes

See `README.md#formalization-notes` for Case-2 refutations of `prop:nil_split` and `thm:nil`
(all definitions and Section 1 identities in this module hold unconditionally as stated).
-/

public section

namespace Papers.arxiv_2308_12286

open scoped Pointwise
open TauCeti

/-! ### 1. Local Conjugacy of Subgroups -/

section LocalConjugacy

/-- Two subgroups `H` and `H'` of `G` are *locally conjugate* in `G` if for every prime `p`,
some Sylow `p`-subgroup of `H` is `G`-conjugate to a Sylow `p`-subgroup of `H'`. -/
def LocallyConjugate (G : Type*) [Group G] (H H' : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime →
    ∃ (P : Sylow p H) (P' : Sylow p H') (g : G),
      ConjAct.toConjAct g • (P : Subgroup H).map H.subtype =
        (P' : Subgroup H').map H'.subtype

variable {G : Type*} [Group G]

theorem locallyConjugate_def (H H' : Subgroup G) :
    LocallyConjugate G H H' =
      (∀ p : ℕ, p.Prime →
        ∃ (P : Sylow p H) (P' : Sylow p H') (g : G),
          ConjAct.toConjAct g • (P : Subgroup H).map H.subtype =
            (P' : Subgroup H').map H'.subtype) := by
  rw [LocallyConjugate]

theorem locallyConjugate_iff (H H' : Subgroup G) :
    LocallyConjugate G H H' ↔
      ∀ p : ℕ, p.Prime →
        ∃ (P : Sylow p H) (P' : Sylow p H') (g : G),
          MulAut.conj g • (P : Subgroup H).map H.subtype =
            (P' : Subgroup H').map H'.subtype := by
  rw [locallyConjugate_def]
  rfl

private theorem conjAct_smul_map_sylow {p : ℕ} (K : Subgroup G) (k : K) (Q : Sylow p K) :
    ConjAct.toConjAct (k : G) • (Q : Subgroup K).map K.subtype =
      ((k • Q : Sylow p K) : Subgroup K).map K.subtype := by
  rw [Sylow.coe_subgroup_smul]
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map,
    Subgroup.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hxK, hQ⟩
    have hxK' : x ∈ K := by
      simpa [ConjAct.smul_def, mul_assoc] using K.mul_mem (K.mul_mem k.2 hxK) (K.inv_mem k.2)
    refine ⟨hxK', ?_⟩
    convert hQ using 1
    exact Subtype.ext (by simp [MulAut.smul_def, ConjAct.smul_def, mul_assoc])
  · rintro ⟨hxK, hQ⟩
    have hxK' : ConjAct.toConjAct (k : G)⁻¹ • x ∈ K := by
      simpa [ConjAct.smul_def, mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem k.2) hxK) k.2
    refine ⟨hxK', ?_⟩
    convert hQ using 1
    exact Subtype.ext (by simp [MulAut.smul_def, ConjAct.smul_def, mul_assoc])

/-- Local conjugacy of subgroups is reflexive. -/
theorem LocallyConjugate.refl (H : Subgroup G) : LocallyConjugate G H H := by
  intro p _
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
  exact ⟨P, P, 1, by simp⟩

/-- Local conjugacy of subgroups is symmetric. -/
theorem LocallyConjugate.symm {H H' : Subgroup G} (h : LocallyConjugate G H H') :
    LocallyConjugate G H' H := by
  intro p hp
  obtain ⟨P, P', g, hg⟩ := h p hp
  refine ⟨P', P, g⁻¹, ?_⟩
  rw [← hg, map_inv, inv_smul_smul]

/-- Conjugate subgroups are locally conjugate. -/
theorem LocallyConjugate.of_conj {H H' : Subgroup G} (g : G)
    (hg : ConjAct.toConjAct g • H = H') : LocallyConjugate G H H' := by
  intro p _
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
  let e : H ≃* H' :=
    { toFun := fun h ↦ ⟨ConjAct.toConjAct g • (h : G), hg ▸ Subgroup.smul_mem_pointwise_smul
        (h : G) (ConjAct.toConjAct g) H h.2⟩
      invFun := fun h' ↦ ⟨ConjAct.toConjAct g⁻¹ • (h' : G), by
        have h'm : (h' : G) ∈ ConjAct.toConjAct g • H := hg ▸ h'.2
        simpa [map_inv] using Subgroup.smul_mem_pointwise_smul (h' : G)
          (ConjAct.toConjAct g⁻¹) (ConjAct.toConjAct g • H) h'm⟩
      left_inv := fun h ↦ Subtype.ext (by simp [map_inv])
      right_inv := fun h' ↦ Subtype.ext (by simp [map_inv])
      map_mul' := fun a b ↦ Subtype.ext (by simp [smul_mul']) }
  let P' : Sylow p H' := P.comapOfInjective e.symm.toMonoidHom e.symm.injective (by simp)
  refine ⟨P, P', g, ?_⟩
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map,
    Subgroup.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, P',
    Sylow.coe_comapOfInjective, Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, e, MulEquiv.symm_mk, MulEquiv.coe_mk]
  constructor
  · rintro ⟨hmem, hPm⟩
    have hx : x ∈ ConjAct.toConjAct g • H := by
      simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv] using hmem
    exact ⟨hg ▸ hx, hPm⟩
  · rintro ⟨hxH', hxP⟩
    have hx : x ∈ ConjAct.toConjAct g • H := hg ▸ hxH'
    exact ⟨by simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv] using hx, hxP⟩

/-- Local conjugacy in a finite group is transitive. -/
theorem LocallyConjugate.trans [Finite G] {H H' H'' : Subgroup G}
    (h1 : LocallyConjugate G H H') (h2 : LocallyConjugate G H' H'') :
    LocallyConjugate G H H'' := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P1, P1', g1, hg1⟩ := h1 p hp
  obtain ⟨P2', P2'', g2, hg2⟩ := h2 p hp
  obtain ⟨h', hh'⟩ := MulAction.exists_smul_eq (↥H') P1' P2'
  refine ⟨P1, P2'', g2 * (h' : G) * g1, ?_⟩
  calc
    ConjAct.toConjAct (g2 * (h' : G) * g1) • (P1 : Subgroup H).map H.subtype
      = ConjAct.toConjAct g2 • (ConjAct.toConjAct (h' : G) •
          (ConjAct.toConjAct g1 • (P1 : Subgroup H).map H.subtype)) := by
          simp [map_mul, mul_smul]
    _ = ConjAct.toConjAct g2 • (ConjAct.toConjAct (h' : G) •
          (P1' : Subgroup H').map H'.subtype) := by rw [hg1]
    _ = ConjAct.toConjAct g2 • (P2' : Subgroup H').map H'.subtype := by
          rw [conjAct_smul_map_sylow H' h' P1', hh']
    _ = (P2'' : Subgroup H'').map H''.subtype := hg2

theorem locallyConjugate_iff_forall_sylow [Finite G] {H H' : Subgroup G} :
    LocallyConjugate G H H' ↔
      ∀ (p : ℕ) (_hp : p.Prime) (P : Sylow p H) (P' : Sylow p H'),
        ∃ g : G, ConjAct.toConjAct g • (P : Subgroup H).map H.subtype =
          (P' : Subgroup H').map H'.subtype := by
  constructor
  · intro hloc p hp P P'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P0, P0', g0, hg0⟩ := hloc p hp
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (↥H) P P0
    obtain ⟨h', hh'⟩ := MulAction.exists_smul_eq (↥H') P0' P'
    refine ⟨(h' : G) * g0 * (h : G), ?_⟩
    calc
      ConjAct.toConjAct ((h' : G) * g0 * (h : G)) • (P : Subgroup H).map H.subtype
        = ConjAct.toConjAct (h' : G) • (ConjAct.toConjAct g0 •
            (ConjAct.toConjAct (h : G) • (P : Subgroup H).map H.subtype)) := by
            simp [map_mul, mul_smul]
      _ = ConjAct.toConjAct (h' : G) • (ConjAct.toConjAct g0 •
            (P0 : Subgroup H).map H.subtype) := by rw [conjAct_smul_map_sylow H h P, hh]
      _ = ConjAct.toConjAct (h' : G) • (P0' : Subgroup H').map H'.subtype := by rw [hg0]
      _ = (P' : Subgroup H').map H'.subtype := by rw [conjAct_smul_map_sylow H' h' P0', hh']
  · intro h p hp
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
    obtain ⟨P'⟩ := (inferInstance : Nonempty (Sylow p H'))
    exact ⟨P, P', h p hp P P'⟩

/-- In a finite group `G` with normal subgroup `N` and two locally conjugate complements `J` and
`J'`, for any prime `p` and any `P : Sylow p J`, there exist `P' : Sylow p J'` and `n ∈ N`
conjugating `P` onto `P'`. -/
theorem LocallyConjugate.exists_mem_conj_of_isComplement' [Finite G]
    {N J J' : Subgroup G} [N.Normal] (hJ : N.IsComplement' J) (hJ' : N.IsComplement' J')
    (hloc : LocallyConjugate G J J') {p : ℕ} (hp : p.Prime) (P : Sylow p J) :
    ∃ (P' : Sylow p J') (n : N),
      ConjAct.toConjAct (n : G) • (P : Subgroup J).map J.subtype =
        (P' : Subgroup J').map J'.subtype := by
  have : Fact p.Prime := ⟨hp⟩
  let K : Subgroup G := N ⊔ (P : Subgroup J).map J.subtype
  let Q₀ : Subgroup J' := (J' ⊓ K).subgroupOf J'
  have hQ₀_iso : Q₀.map J'.subtype = J' ⊓ K :=
    Subgroup.map_subgroupOf_eq_of_le inf_le_left
  have hK_sup : (N : Set G) * (J' ⊓ K : Subgroup G) = K := by
    ext x
    constructor
    · rintro ⟨n, hn, y, hy, rfl⟩
      exact K.mul_mem (Subgroup.mem_sup_left hn) hy.2
    · intro hxK
      have hxG : x ∈ (N : Set G) * (J' : Set G) := hJ'.mul_eq ▸ Set.mem_univ x
      obtain ⟨n, hn, j', hj', rfl⟩ := Set.mem_mul.mp hxG
      refine ⟨n, hn, j', ⟨hj', ?_⟩, rfl⟩
      have hj'm : j' = n⁻¹ * (n * j') := by group
      rw [hj'm]
      exact K.mul_mem (K.inv_mem (Subgroup.mem_sup_left hn)) hxK
  have hQ₀_card : Nat.card Q₀ = Nat.card P := by
    have h1 : Nat.card ↥(J' ⊓ K : Subgroup G) = Nat.card Q₀ := by
      rw [← hQ₀_iso]
      exact (Nat.card_congr (Q₀.equivMapOfInjective J'.subtype J'.subtype_injective).toEquiv).symm
    have hdisj : Disjoint N ((P : Subgroup J).map J.subtype) := by
      rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x hx
      have hNJ : N ⊓ J = ⊥ := hJ.disjoint.eq_bot
      rw [← hNJ]
      exact ⟨hx.1, Subgroup.map_subtype_le _ hx.2⟩
    have hlocK : N.IsLocalComplement ((P : Subgroup J).map J.subtype) K :=
      ⟨hdisj.eq_bot, rfl⟩
    have hlocQ : N.IsLocalComplement (J' ⊓ K) K := by
      refine ⟨?_, ?_⟩
      · apply le_antisymm _ bot_le
        intro x hx
        have hNJ' : N ⊓ J' = ⊥ := hJ'.disjoint.eq_bot
        rw [← hNJ']
        exact ⟨hx.1, hx.2.1⟩
      · have heq : ((J' ⊓ K : Subgroup G) : Set G) * N = N * (J' ⊓ K : Subgroup G) := by
          ext x
          constructor
          · rintro ⟨y, hy, n, hn, rfl⟩
            exact ⟨y * n * y⁻¹, ‹N.Normal›.conj_mem n hn y, y, hy, by group⟩
          · rintro ⟨n, hn, y, hy, rfl⟩
            exact ⟨y, hy, y⁻¹ * n * y, ‹N.Normal›.conj_mem' n hn y, by group⟩
        apply SetLike.coe_injective
        rw [sup_comm, Subgroup.mul_normal (J' ⊓ K) N, heq, hK_sup]
    have hc1 := hlocK.card_mul_card
    have hc2 := hlocQ.card_mul_card
    have hcardP : Nat.card ((P : Subgroup J).map J.subtype) = Nat.card P :=
      (Nat.card_congr ((P : Subgroup J).equivMapOfInjective
        J.subtype J.subtype_injective).toEquiv).symm
    rw [← h1, ← hcardP]
    exact Nat.mul_left_cancel Nat.card_pos (hc2.trans hc1.symm)
  have hQ₀_pg : IsPGroup p Q₀ := by
    rw [IsPGroup.iff_card]
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp P.isPGroup)
    exact ⟨k, hQ₀_card.trans hk⟩
  have hQ₀_not_dvd : ¬ p ∣ Q₀.index := by
    have hmul : Q₀.index * Nat.card Q₀ = Nat.card J' := Subgroup.index_mul_card Q₀
    have hcardJ : Nat.card J' = Nat.card J :=
      Nat.mul_left_cancel Nat.card_pos (hJ'.card_mul_card.trans hJ.card_mul_card.symm)
    have hmulP : (P : Subgroup J).index * Nat.card P = Nat.card J := Subgroup.index_mul_card _
    have hidx : Q₀.index = (P : Subgroup J).index := by
      have hmul' : Q₀.index * Nat.card P = (P : Subgroup J).index * Nat.card P := by
        calc
          Q₀.index * Nat.card P = Q₀.index * Nat.card Q₀ := by rw [hQ₀_card]
          _ = Nat.card J' := hmul
          _ = Nat.card J := hcardJ
          _ = (P : Subgroup J).index * Nat.card P := hmulP.symm
      exact Nat.mul_right_cancel Nat.card_pos hmul'
    rw [hidx]
    exact P.not_dvd_index
  let P' : Sylow p J' := hQ₀_pg.toSylow hQ₀_not_dvd
  obtain ⟨g, hg⟩ := locallyConjugate_iff_forall_sylow.mp hloc p hp P P'
  have hgmem : g ∈ (N : Set G) * (J : Set G) := hJ.mul_eq ▸ Set.mem_univ g
  obtain ⟨n, hn, j, hj, rfl⟩ := Set.mem_mul.mp hgmem
  let j_sub : J := ⟨j, hj⟩
  have hjP : j_sub • P = P := by
    have hle : ConjAct.toConjAct (n * j) • (P : Subgroup J).map J.subtype ≤ K := by
      rw [hg]
      change Q₀.map J'.subtype ≤ K
      rw [hQ₀_iso]
      exact inf_le_right
    have hsub : ((j_sub • P : Sylow p J) : Subgroup J).map J.subtype ≤ K := by
      rw [← conjAct_smul_map_sylow J j_sub P]
      intro x hx
      have hx' : ConjAct.toConjAct n • x ∈
          ConjAct.toConjAct (n * j) • (P : Subgroup J).map J.subtype := by
        rw [map_mul, mul_smul]
        exact Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct n) _ hx
      have hKnx := hle hx'
      have hconj : x = (n⁻¹ : G) * (ConjAct.toConjAct n • x) * n := by
        simp [ConjAct.smul_def, mul_assoc]
      rw [hconj]
      exact K.mul_mem (K.mul_mem (K.inv_mem (Subgroup.mem_sup_left hn)) hKnx)
        (Subgroup.mem_sup_left hn)
    have hleP : (j_sub • P : Sylow p J) ≤ P := by
      intro x hx
      have hxK : (x : G) ∈ K := hsub (Subgroup.mem_map_of_mem J.subtype hx)
      have hKm : (K : Set G) = (N : Set G) * ((P : Subgroup J).map J.subtype : Set G) := by
        have hKeq : K = (P : Subgroup J).map J.subtype ⊔ N := sup_comm _ _
        rw [hKeq, Subgroup.mul_normal]
        ext z
        constructor
        · rintro ⟨y, hy, m, hm, rfl⟩
          exact ⟨y * m * y⁻¹, ‹N.Normal›.conj_mem m hm y, y, hy, by group⟩
        · rintro ⟨m, hm, y, hy, rfl⟩
          exact ⟨y, hy, y⁻¹ * m * y, ‹N.Normal›.conj_mem' m hm y, by group⟩
      have hxKm : (x : G) ∈ (N : Set G) * ((P : Subgroup J).map J.subtype : Set G) :=
        hKm ▸ hxK
      obtain ⟨m, hm, y, hy, hxy⟩ := Set.mem_mul.mp hxKm
      obtain ⟨py, hpy, rfl⟩ := hy
      change m * (py : G) = x at hxy
      have hNJ : (m : G) ∈ N ⊓ J := ⟨hm, by
        have hm' : m = (x : G) * (py : G)⁻¹ := by rw [← hxy]; group
        rw [hm']
        exact J.mul_mem x.2 (J.inv_mem py.2)⟩
      have hm1 : m = 1 := by
        rw [hJ.disjoint.eq_bot] at hNJ
        exact hNJ
      have heq : x = py := Subtype.ext (by rw [← hxy, hm1, one_mul])
      exact heq ▸ hpy
    have hcard : Nat.card ↥((j_sub • P : Sylow p J) : Subgroup J) = Nat.card P := by
      rw [Sylow.coe_subgroup_smul]
      refine (Nat.card_congr ?_).symm
      exact
        { toFun := fun ⟨x, hx⟩ ↦ ⟨MulAut.conj j_sub x, Subgroup.smul_mem_pointwise_smul x _ _ hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨(MulAut.conj j_sub)⁻¹ x, by
            simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] using hx⟩
          left_inv := fun _ ↦ Subtype.ext (by simp; group)
          right_inv := fun _ ↦ Subtype.ext (by simp; group) }
    have hidx1 : ((j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J)).index = 1 := by
      have hmul := Subgroup.index_mul_card
        ((j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J))
      have hcard_sub : Nat.card
          ((j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J)) = Nat.card P := by
        have hmap : ((j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J)).map
            (P : Subgroup J).subtype = (j_sub • P : Sylow p J).toSubgroup :=
          Subgroup.map_subgroupOf_eq_of_le hleP
        have hcongr := Nat.card_congr (((j_sub • P : Sylow p J).toSubgroup.subgroupOf
          (P : Subgroup J)).equivMapOfInjective (P : Subgroup J).subtype
          (P : Subgroup J).subtype_injective).toEquiv
        rw [hmap] at hcongr
        exact hcongr.trans hcard
      rw [hcard_sub] at hmul
      have hmul' : ((j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J)).index *
          Nat.card P = 1 * Nat.card P := by simpa using hmul
      exact Nat.mul_right_cancel Nat.card_pos hmul'
    have htop := Subgroup.index_eq_one.mp hidx1
    apply Sylow.ext
    refine le_antisymm hleP fun x hx ↦ ?_
    have : (⟨x, hx⟩ : P) ∈ (j_sub • P : Sylow p J).toSubgroup.subgroupOf (P : Subgroup J) := by
      rw [htop]; trivial
    exact this
  refine ⟨P', ⟨n, hn⟩, ?_⟩
  calc
    ConjAct.toConjAct n • (P : Subgroup J).map J.subtype
      = ConjAct.toConjAct n • ((j_sub • P : Sylow p J) : Subgroup J).map J.subtype := by
          rw [hjP]
    _ = ConjAct.toConjAct n • (ConjAct.toConjAct j • (P : Subgroup J).map J.subtype) := by
          rw [conjAct_smul_map_sylow J j_sub P]
    _ = ConjAct.toConjAct (n * j) • (P : Subgroup J).map J.subtype := by
          simp [map_mul, mul_smul]
    _ = (P' : Subgroup J').map J'.subtype := hg

end LocalConjugacy

/-! ### 2. Subgroup Conjugation Membership Lemma -/

theorem mem_conjAct_inv_smul_iff {J : Type*} [Group J] (K : Subgroup J) (j x : J) :
    x ∈ ConjAct.toConjAct j⁻¹ • K ↔ j * x * j⁻¹ ∈ K := by
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, mul_assoc]

/-! ### 3. Cocycle Conjugation and `J`-Invariant Nonabelian Cohomology -/

section NonabelianInvJ

variable {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
  [Group N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]

private def conjByHom (K : Subgroup J) (j : J) :
    ↥(ConjAct.toConjAct j⁻¹ • K) →ₜ* K where
  toFun x := ⟨j * (x : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j x).mp x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  continuous_toFun := continuous_of_discreteTopology

private def invSmulHom (j : J) : N →ₜ* N where
  toMonoidHom := (MulDistribMulAction.toMulAut J N j⁻¹).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

private theorem invSmulHom_conjByHom (K : Subgroup J) (j : J)
    (x : ↥(ConjAct.toConjAct j⁻¹ • K)) (a : N) :
    invSmulHom j (conjByHom K j x • a) = x • invSmulHom j a := by
  change j⁻¹ • ((j * (x : J) * j⁻¹) • a) = (x : J) • (j⁻¹ • a)
  rw [← mul_smul, ← mul_smul]
  have hact : j⁻¹ * (j * (x : J) * j⁻¹) = (x : J) * j⁻¹ := by group
  rw [hact]

/-- Given `φ ∈ Z¹(K, N)` and `j ∈ J`, the conjugated cocycle `φʲ ∈ Z¹(Kʲ, N)` (`Kʲ = j⁻¹ K j`)
defined by `φʲ(x) = j⁻¹ • φ(j x j⁻¹)`. -/
def cocycleConj (K : Subgroup J) (j : J) (φ : NonabelianH1.Cocycle K N) :
    NonabelianH1.Cocycle ↥(ConjAct.toConjAct j⁻¹ • K) N :=
  φ.map (conjByHom K j) (invSmulHom j) (invSmulHom_conjByHom K j)

theorem cocycleConj_apply (K : Subgroup J) (j : J) (φ : NonabelianH1.Cocycle K N)
    (x : ↥(ConjAct.toConjAct j⁻¹ • K)) :
    cocycleConj K j φ x =
      j⁻¹ • φ ⟨j * (x : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j x).mp x.2⟩ := by
  rw [cocycleConj, NonabelianH1.Cocycle.map_apply]
  rfl

@[simp]
theorem cocycleConj_one (K : Subgroup J) (j : J) :
    cocycleConj K j (1 : NonabelianH1.Cocycle K N) = 1 := by
  ext x
  rw [cocycleConj_apply, NonabelianH1.Cocycle.one_apply, smul_one, NonabelianH1.Cocycle.one_apply]

/-- Cohomology conjugation `H¹(K, N) → H¹(Kʲ, N)` induced by `cocycleConj`. -/
def cohomConj (K : Subgroup J) (j : J) :
    NonabelianH1 K N → NonabelianH1 ↥(ConjAct.toConjAct j⁻¹ • K) N :=
  NonabelianH1.map (conjByHom K j) (invSmulHom j) (invSmulHom_conjByHom K j)

@[simp]
theorem cohomConj_mk (K : Subgroup J) (j : J) (φ : NonabelianH1.Cocycle K N) :
    cohomConj K j (NonabelianH1.mk φ) = NonabelianH1.mk (cocycleConj K j φ) := by
  rw [cohomConj, NonabelianH1.map_mk]
  rfl

@[simp]
theorem cohomConj_one (K : Subgroup J) (j : J) :
    cohomConj K j (1 : NonabelianH1 K N) = 1 := by
  rw [cohomConj, NonabelianH1.map_one]

omit [DiscreteTopology N] in
/-- Restriction of a continuous cocycle along a subgroup inclusion `K ≤ L`. -/
def resCocycle (K L : Subgroup J) (hKL : K ≤ L) (φ : NonabelianH1.Cocycle L N) :
    NonabelianH1.Cocycle K N :=
  φ.map ⟨Subgroup.inclusion hKL, continuous_of_discreteTopology⟩
    (ContinuousMonoidHom.id N) (fun _ _ ↦ rfl)

omit [DiscreteTopology N] in
@[simp]
theorem resCocycle_apply (K L : Subgroup J) (hKL : K ≤ L) (φ : NonabelianH1.Cocycle L N)
    (x : K) : resCocycle K L hKL φ x = φ ⟨(x : J), hKL x.2⟩ := by
  rw [resCocycle]
  exact NonabelianH1.Cocycle.map_apply _ _ _ φ x

omit [DiscreteTopology N] in
/-- Restriction of a global continuous cocycle `φ : Z¹(J, N)` to a subgroup `K ≤ J`. -/
def resTopCocycle (K : Subgroup J) (φ : NonabelianH1.Cocycle J N) :
    NonabelianH1.Cocycle K N :=
  φ.map (ContinuousMonoidHom.subgroupSubtype K) (ContinuousMonoidHom.id N)
    (fun s a ↦ by simp [Subgroup.smul_def])

omit [DiscreteTopology J] [DiscreteTopology N] in
@[simp]
theorem resTopCocycle_apply (K : Subgroup J) (φ : NonabelianH1.Cocycle J N) (x : K) :
    resTopCocycle K φ x = φ (x : J) := by
  rw [resTopCocycle]
  exact NonabelianH1.Cocycle.map_apply _ _ _ φ x

omit [DiscreteTopology J] [DiscreteTopology N] in
/-- Restriction in nonabelian cohomology of a cocycle class agrees with restricting the
representing cocycle. -/
theorem res_mk_eq_resTopCocycle (K : Subgroup J) (φ : NonabelianH1.Cocycle J N) :
    NonabelianH1.res K (NonabelianH1.mk φ) = NonabelianH1.mk (resTopCocycle K φ) :=
  NonabelianH1.res_mk K φ

/-- Restriction along a subgroup inclusion `K ≤ L` in nonabelian cohomology. -/
def resInclusion (K L : Subgroup J) (hKL : K ≤ L) : NonabelianH1 L N → NonabelianH1 K N :=
  NonabelianH1.map
    ⟨Subgroup.inclusion hKL, continuous_of_discreteTopology⟩
    (ContinuousMonoidHom.id N)
    (fun _ _ ↦ rfl)

omit [DiscreteTopology N] in
@[simp]
theorem resInclusion_mk (K L : Subgroup J) (hKL : K ≤ L) (φ : NonabelianH1.Cocycle L N) :
    resInclusion K L hKL (NonabelianH1.mk φ) = NonabelianH1.mk (resCocycle K L hKL φ) :=
  NonabelianH1.map_mk _ _ _ φ

omit [DiscreteTopology N] in
@[simp]
theorem resInclusion_one (K L : Subgroup J) (hKL : K ≤ L) :
    resInclusion K L hKL (1 : NonabelianH1 L N) = 1 :=
  NonabelianH1.map_one _ _ _

variable (J N) in
/-- The `J`-invariant subset `inv_J H¹(K, N)` of `NonabelianH1 K N`: classes `[φ]` such that
`res^K_{K ⊓ Kʲ} [φ] = res^{Kʲ}_{K ⊓ Kʲ} [φʲ]` for every `j ∈ J`. -/
def invJNonabelian (K : Subgroup J) : Set (NonabelianH1 K N) :=
  {c | ∀ j : J,
    resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) K inf_le_left c =
      resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) (ConjAct.toConjAct j⁻¹ • K) inf_le_right
        (cohomConj K j c)}

theorem invJNonabelian_def (K : Subgroup J) :
    invJNonabelian J N K =
      {c | ∀ j : J,
        resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) K inf_le_left c =
          resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) (ConjAct.toConjAct j⁻¹ • K) inf_le_right
            (cohomConj K j c)} := by
  rw [invJNonabelian]

theorem mem_invJNonabelian_iff (K : Subgroup J) (c : NonabelianH1 K N) :
    c ∈ invJNonabelian J N K ↔
      ∀ j : J,
        resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) K inf_le_left c =
          resInclusion (K ⊓ ConjAct.toConjAct j⁻¹ • K) (ConjAct.toConjAct j⁻¹ • K) inf_le_right
            (cohomConj K j c) := by
  rw [invJNonabelian_def]
  rfl

/-- The trivial cohomology class belongs to `invJNonabelian J N K`. -/
theorem one_mem_invJNonabelian (K : Subgroup J) :
    (1 : NonabelianH1 K N) ∈ invJNonabelian J N K := by
  rw [mem_invJNonabelian_iff]
  intro j
  rw [cohomConj_one, resInclusion_one, resInclusion_one]

omit [DiscreteTopology J] [DiscreteTopology N] in
/-- For any global cocycle `φ ∈ Z¹(J, N)` and `j ∈ J`, the conjugated cocycle `φʲ` is
cohomologous to `φ` via `n = φ(j⁻¹)`: `φʲ(x) = φ(j⁻¹)⁻¹ * φ(x) * (x • φ(j⁻¹))`. -/
theorem cocycleConj_top_equiv (φ : NonabelianH1.Cocycle J N) (j : J) (x : J) :
    j⁻¹ • φ (j * x * j⁻¹) = (φ j⁻¹)⁻¹ * φ x * x • φ j⁻¹ := by
  have hj1 : φ (j⁻¹ * j) = 1 := by simp [φ.apply_one]
  rw [φ.apply_mul] at hj1
  have hinv_j : j⁻¹ • φ j = (φ j⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right hj1
  calc
    j⁻¹ • φ (j * x * j⁻¹)
      = j⁻¹ • φ (j * (x * j⁻¹)) := by rw [mul_assoc]
    _ = j⁻¹ • (φ j * j • φ (x * j⁻¹)) := by rw [φ.apply_mul]
    _ = (j⁻¹ • φ j) * (j⁻¹ • (j • φ (x * j⁻¹))) := by rw [smul_mul']
    _ = (φ j⁻¹)⁻¹ * φ (x * j⁻¹) := by rw [hinv_j, inv_smul_smul]
    _ = (φ j⁻¹)⁻¹ * (φ x * x • φ j⁻¹) := by rw [φ.apply_mul]
    _ = (φ j⁻¹)⁻¹ * φ x * x • φ j⁻¹ := by rw [mul_assoc]

/-- Consequently, `res^J_K` takes values inside `inv_J H¹(K, N)`. -/
theorem res_mem_invJNonabelian (K : Subgroup J) (c : NonabelianH1 J N) :
    NonabelianH1.res K c ∈ invJNonabelian J N K := by
  induction c using NonabelianH1.induction_on with | mk φ =>
  rw [mem_invJNonabelian_iff]
  intro j
  rw [res_mk_eq_resTopCocycle, cohomConj_mk, resInclusion_mk, resInclusion_mk,
    NonabelianH1.mk_eq_mk_iff]
  refine ⟨φ j⁻¹, fun x ↦ ?_⟩
  simp only [resCocycle_apply, cocycleConj_apply, resTopCocycle_apply]
  exact cocycleConj_top_equiv φ j (x : J)

end NonabelianInvJ

/-! ### 4. Cocycle Conjugation and `J`-Invariant Abelian Cohomology -/

section AbelianInvJ

open groupCohomology

section UnivPoly

variable {J N : Type*} [Group J] [CommGroup N] [MulDistribMulAction J N]

/-- Conjugate of a multiplicative `1`-cocycle `f : K → N` by `j ∈ J` on `Kʲ = j⁻¹ K j`. -/
theorem isMulCocycle₁_conj (K : Subgroup J) (j : J) {f : ↥K → N} (hf : IsMulCocycle₁ f) :
    IsMulCocycle₁ (fun x : ↥(ConjAct.toConjAct j⁻¹ • K) ↦
      j⁻¹ • f ⟨j * (x : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j x).mp x.2⟩) := by
  intro x y
  dsimp only
  have hm : (⟨j * ((x * y : ↥(ConjAct.toConjAct j⁻¹ • K)) : J) * j⁻¹,
      (mem_conjAct_inv_smul_iff K j (x * y)).mp (x * y).2⟩ : K) =
      ⟨j * (x : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j x).mp x.2⟩ *
      ⟨j * (y : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j y).mp y.2⟩ :=
    Subtype.ext (by simp only [Subgroup.coe_mul]; group)
  rw [hm, hf _ _, smul_mul']
  congr 1
  change j⁻¹ • ((j * (x : J) * j⁻¹) • f ⟨j * (y : J) * j⁻¹, _⟩) =
    (x : J) • (j⁻¹ • f ⟨j * (y : J) * j⁻¹, _⟩)
  rw [← mul_smul, ← mul_smul]
  have hact : j⁻¹ * (j * (x : J) * j⁻¹) = (x : J) * j⁻¹ := by group
  rw [hact]

variable (J N) in
/-- A multiplicative `1`-cocycle `f : K → N` is `J`-invariant (`InvJMulCocycle₁`) if for every
`j ∈ J`, the ratio `fʲ / f` restricted to `K ⊓ Kʲ` is a `1`-coboundary on `K ⊓ Kʲ`. -/
def InvJMulCocycle₁ (K : Subgroup J) (f : ↥K → N) : Prop :=
  ∀ j : J,
    IsMulCoboundary₁ (fun x : ↥(K ⊓ ConjAct.toConjAct j⁻¹ • K) ↦
      (j⁻¹ • f ⟨j * (x : J) * j⁻¹,
        (mem_conjAct_inv_smul_iff K j x).mp x.2.2⟩) / f ⟨(x : J), x.2.1⟩)

theorem invJMulCocycle₁_def (K : Subgroup J) (f : ↥K → N) :
    InvJMulCocycle₁ J N K f =
      (∀ j : J,
        IsMulCoboundary₁ (fun x : ↥(K ⊓ ConjAct.toConjAct j⁻¹ • K) ↦
          (j⁻¹ • f ⟨j * (x : J) * j⁻¹,
            (mem_conjAct_inv_smul_iff K j x).mp x.2.2⟩) / f ⟨(x : J), x.2.1⟩)) := by
  rw [InvJMulCocycle₁]

/-- The trivial `1`-cocycle on `K` is `J`-invariant. -/
theorem invJMulCocycle₁_one (K : Subgroup J) : InvJMulCocycle₁ J N K 1 := by
  intro j
  refine ⟨1, fun x ↦ ?_⟩
  dsimp only
  change x • (1 : N) / 1 = j⁻¹ • (1 : N) / 1
  rw [Subgroup.smul_def, smul_one, smul_one]

/-- Every multiplicative `1`-coboundary on `K` is `J`-invariant. -/
theorem invJMulCocycle₁_of_isMulCoboundary₁ (K : Subgroup J) {f : ↥K → N}
    (hf : IsMulCoboundary₁ f) : InvJMulCocycle₁ J N K f := by
  intro j
  obtain ⟨a, ha⟩ := hf
  refine ⟨j⁻¹ • a / a, fun x ↦ ?_⟩
  dsimp only
  have ha1 := ha ⟨j * (x : J) * j⁻¹, (mem_conjAct_inv_smul_iff K j x).mp x.2.2⟩
  have ha2 := ha ⟨(x : J), x.2.1⟩
  have hact1 : j⁻¹ * (j * (x : J) * j⁻¹) = (x : J) * j⁻¹ := by group
  have h1 : x • (j⁻¹ • a) = j⁻¹ • (⟨j * (x : J) * j⁻¹,
      (mem_conjAct_inv_smul_iff K j x).mp x.2.2⟩ : K) • a := by
    change (x : J) • (j⁻¹ • a) = j⁻¹ • ((j * (x : J) * j⁻¹) • a)
    rw [← mul_smul, ← mul_smul, hact1]
  have h2 : x • a = (⟨(x : J), x.2.1⟩ : K) • a := rfl
  rw [smul_div', h1, h2, ← ha1, ← ha2, smul_div', div_div_div_comm, div_eq_mul_inv,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]

/-- Product of two `J`-invariant `1`-cocycles on `K` is `J`-invariant. -/
theorem invJMulCocycle₁_mul (K : Subgroup J) {f₁ f₂ : ↥K → N}
    (h1 : InvJMulCocycle₁ J N K f₁) (h2 : InvJMulCocycle₁ J N K f₂) :
    InvJMulCocycle₁ J N K (f₁ * f₂) := by
  intro j
  obtain ⟨a₁, ha₁⟩ := h1 j
  obtain ⟨a₂, ha₂⟩ := h2 j
  refine ⟨a₁ * a₂, fun x ↦ ?_⟩
  dsimp only
  have hax1 := ha₁ x
  have hax2 := ha₂ x
  dsimp only at hax1 hax2
  calc
    x • (a₁ * a₂) / (a₁ * a₂)
      = (x • a₁ / a₁) * (x • a₂ / a₂) := by
          rw [smul_mul', div_mul_div_comm]
    _ = (j⁻¹ • f₁ ⟨j * (x : J) * j⁻¹, _⟩ / f₁ ⟨(x : J), x.2.1⟩) *
          (j⁻¹ • f₂ ⟨j * (x : J) * j⁻¹, _⟩ / f₂ ⟨(x : J), x.2.1⟩) := by rw [hax1, hax2]
    _ = j⁻¹ • (f₁ * f₂) ⟨j * (x : J) * j⁻¹, _⟩ / (f₁ * f₂) ⟨(x : J), x.2.1⟩ := by
          simp only [Pi.mul_apply, smul_mul', div_mul_div_comm]

/-- Inverse of a `J`-invariant `1`-cocycle on `K` is `J`-invariant. -/
theorem invJMulCocycle₁_inv (K : Subgroup J) {f : ↥K → N}
    (h : InvJMulCocycle₁ J N K f) : InvJMulCocycle₁ J N K f⁻¹ := by
  intro j
  obtain ⟨a, ha⟩ := h j
  refine ⟨a⁻¹, fun x ↦ ?_⟩
  dsimp only
  have hax := ha x
  dsimp only at hax
  simp only [Pi.inv_apply, smul_inv', div_eq_mul_inv, inv_inv]
  rw [div_eq_mul_inv, div_eq_mul_inv] at hax
  have hax' := congrArg (·⁻¹) hax
  simpa [mul_inv_rev, inv_inv, mul_comm] using hax'

/-- Restriction of a global multiplicative `1`-cocycle on `J` to `K` is `J`-invariant. -/
theorem invJMulCocycle₁_restrict (K : Subgroup J) {f : J → N} (hf : IsMulCocycle₁ f) :
    InvJMulCocycle₁ J N K (fun x : K ↦ f x) := by
  intro j
  refine ⟨f j⁻¹, fun x ↦ ?_⟩
  dsimp only
  have h1 : f 1 = 1 := by
    have := hf 1 1
    simpa using this.symm
  have hj1 : f (j⁻¹ * j) = 1 := by simpa using h1
  rw [hf j⁻¹ j] at hj1
  have hinv_j : j⁻¹ • f j = (f j⁻¹)⁻¹ := eq_inv_of_mul_eq_one_left hj1
  have hconj : j⁻¹ • f (j * (x : J) * j⁻¹) = (f j⁻¹)⁻¹ * f x * (x : J) • f j⁻¹ := by
    calc
      j⁻¹ • f (j * (x : J) * j⁻¹)
        = j⁻¹ • f (j * ((x : J) * j⁻¹)) := by rw [mul_assoc]
      _ = j⁻¹ • (j • f ((x : J) * j⁻¹) * f j) := by rw [hf]
      _ = (j⁻¹ • f j) * (j⁻¹ • (j • f ((x : J) * j⁻¹))) := by rw [mul_comm, smul_mul']
      _ = (f j⁻¹)⁻¹ * f ((x : J) * j⁻¹) := by rw [hinv_j, inv_smul_smul]
      _ = (f j⁻¹)⁻¹ * ((x : J) • f j⁻¹ * f x) := by rw [hf]
      _ = (f j⁻¹)⁻¹ * f x * (x : J) • f j⁻¹ := by rw [mul_comm ((x : J) • f j⁻¹) (f x), mul_assoc]
  rw [hconj, div_eq_mul_inv, div_eq_mul_inv]
  change (x : J) • f j⁻¹ * (f j⁻¹)⁻¹ = ((f j⁻¹)⁻¹ * f x * (x : J) • f j⁻¹) * (f x)⁻¹
  rw [mul_assoc ((f j⁻¹)⁻¹) (f x), mul_comm (f x) ((x : J) • f j⁻¹), mul_assoc,
    mul_inv_cancel_right, mul_comm]

end UnivPoly

section AbelianH1Subgroup

variable (J N : Type) [Group J] [CommGroup N] [MulDistribMulAction J N]

private def invJCocycleSubgroup (K : Subgroup J) :
    Subgroup {f : ↥K → N // IsMulCocycle₁ f} where
  carrier := {f | InvJMulCocycle₁ J N K f.1}
  one_mem' := invJMulCocycle₁_one K
  mul_mem' := fun ha hb ↦ invJMulCocycle₁_mul K ha hb
  inv_mem' := fun ha ↦ invJMulCocycle₁_inv K ha

private theorem mulCoboundary₁Subgroup_le_invJCocycleSubgroup (K : Subgroup J) :
    mulCoboundary₁Subgroup ↥K N ≤ invJCocycleSubgroup J N K :=
  fun _ hf ↦ invJMulCocycle₁_of_isMulCoboundary₁ K (mem_mulCoboundary₁Subgroup_iff.mp hf)

private def invJQuotientSubgroup (K : Subgroup J) :
    Subgroup ({f : ↥K → N // IsMulCocycle₁ f} ⧸ mulCoboundary₁Subgroup ↥K N) :=
  (invJCocycleSubgroup J N K).map (QuotientGroup.mk' (mulCoboundary₁Subgroup ↥K N))

private theorem mem_invJQuotientSubgroup_mk (K : Subgroup J)
    (f : {f : ↥K → N // IsMulCocycle₁ f}) :
    QuotientGroup.mk f ∈ invJQuotientSubgroup J N K ↔ InvJMulCocycle₁ J N K f.1 := by
  simp only [invJQuotientSubgroup, Subgroup.mem_map, QuotientGroup.coe_mk']
  constructor
  · rintro ⟨g, hg, hgf⟩
    have hdiv : g⁻¹ * f ∈ mulCoboundary₁Subgroup ↥K N :=
      QuotientGroup.eq.mp hgf
    have hf : f = g * (g⁻¹ * f) := by group
    rw [hf]
    exact invJMulCocycle₁_mul K hg (mulCoboundary₁Subgroup_le_invJCocycleSubgroup J N K hdiv)
  · intro hf
    exact ⟨f, hf, rfl⟩

/-- The `J`-invariant subgroup `inv_J H¹(K, N)` of `H1 (Rep.ofMulDistribMulAction K N)`. -/
noncomputable def invJAbelian (K : Subgroup J) :
    AddSubgroup (H1 (Rep.ofMulDistribMulAction (↥K) N)) :=
  (invJQuotientSubgroup J N K).toAddSubgroup.map
    (quotientMulCoboundary₁AddEquivH1 (↥K) N).toAddMonoidHom

/-- A cohomology class represented by a `1`-cocycle `f` lies in `invJAbelian J N K` if and only
if `InvJMulCocycle₁ J N K f.1`. -/
theorem mem_invJAbelian_iff_cocycle (K : Subgroup J) (f : {f : ↥K → N // IsMulCocycle₁ f}) :
    quotientMulCoboundary₁AddEquivH1 (↥K) N (Additive.ofMul (QuotientGroup.mk f)) ∈
      invJAbelian J N K ↔ InvJMulCocycle₁ J N K f.1 := by
  simp only [invJAbelian, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨x, hx, hxq⟩
    have hq : x = Additive.ofMul (QuotientGroup.mk f) :=
      (quotientMulCoboundary₁AddEquivH1 (↥K) N).injective hxq
    subst hq
    exact (mem_invJQuotientSubgroup_mk J N K f).mp hx
  · intro hf
    exact ⟨Additive.ofMul (QuotientGroup.mk f),
      (mem_invJQuotientSubgroup_mk J N K f).mpr hf, rfl⟩

/-- Canonical morphism `Rep.res K.subtype (Rep.ofMulDistribMulAction J N) ⟶
Rep.ofMulDistribMulAction (↥K) N` identifying the restricted module representation. -/
@[expose]
noncomputable def resRepHom (K : Subgroup J) :
    Rep.res K.subtype (Rep.ofMulDistribMulAction J N) ⟶ Rep.ofMulDistribMulAction (↥K) N :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

/-- Restriction `res^J_K` on abelian `H¹(J, N)` lands in the `J`-invariant subgroup
`invJAbelian J N K`. -/
theorem res_mem_invJAbelian (K : Subgroup J) (c : H1 (Rep.ofMulDistribMulAction J N)) :
    groupCohomology.map K.subtype (resRepHom J N K) 1 c ∈ invJAbelian J N K := by
  obtain ⟨x, rfl⟩ := (quotientMulCoboundary₁AddEquivH1 J N).surjective c
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have hx : x = Additive.ofMul (QuotientGroup.mk f) := congrArg Additive.ofMul hf.symm
  rw [hx]
  have hf_res : IsMulCocycle₁ (fun x : K ↦ f.1 x) := fun a b ↦ f.2 a b
  have heq : groupCohomology.map K.subtype (resRepHom J N K) 1
      (quotientMulCoboundary₁AddEquivH1 J N (Additive.ofMul (QuotientGroup.mk f))) =
      quotientMulCoboundary₁AddEquivH1 (↥K) N
        (Additive.ofMul (QuotientGroup.mk ⟨fun x : K ↦ f.1 x, hf_res⟩)) := by
    simp only [quotientMulCoboundary₁AddEquivH1_apply_mk]
    have hcomp := CategoryTheory.ConcreteCategory.congr_hom
      (H1π_comp_map K.subtype (resRepHom J N K))
      (cocyclesOfIsMulCocycle₁ f.2)
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hcomp
    exact hcomp.trans (congrArg _ (by ext y; rfl))
  rw [heq, mem_invJAbelian_iff_cocycle]
  exact invJMulCocycle₁_restrict K f.2

end AbelianH1Subgroup

end AbelianInvJ

/-! ### 5. Semidirect Product Complements and Nonabelian `H¹` -/

section ComplementDictionary

variable {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]

/-- The complement `F(φ) = { (φ(j), j) | j ∈ J }` in `N ⋊ J` associated to a nonabelian
`1`-cocycle `φ`. -/
def twistedGraphOfCocycle [TopologicalSpace J] [TopologicalSpace N]
    (φ : NonabelianH1.Cocycle J N) :
    Subgroup (N ⋊[MulDistribMulAction.toMulAut J N] J) :=
  SemidirectProduct.twistedGraph (MulDistribMulAction.toMulAut J N) φ fun g h ↦ φ.apply_mul g h

/-- Membership characterization for `twistedGraphOfCocycle φ`. -/
theorem mem_twistedGraphOfCocycle_iff [TopologicalSpace J] [TopologicalSpace N]
    (φ : NonabelianH1.Cocycle J N) (x : N ⋊[MulDistribMulAction.toMulAut J N] J) :
    x ∈ twistedGraphOfCocycle φ ↔ x.left = φ x.right :=
  SemidirectProduct.mem_twistedGraph_iff (MulDistribMulAction.toMulAut J N) φ
    (fun g h ↦ φ.apply_mul g h) x

/-- For any cocycle `φ : Z¹(J, N)`, `twistedGraphOfCocycle φ` is a complement of `N` in
`N ⋊ J`. -/
theorem isComplement'_twistedGraphOfCocycle [TopologicalSpace J] [TopologicalSpace N]
    (φ : NonabelianH1.Cocycle J N) :
    (SemidirectProduct.inl :
      N →* N ⋊[MulDistribMulAction.toMulAut J N] J).range.IsComplement'
      (twistedGraphOfCocycle φ) :=
  SemidirectProduct.isComplement'_inl_range_twistedGraph _ _ _

/-- Every complement `K` of `N` in `N ⋊ J` (with discrete `J`) arises from a unique cocycle
`φ : Z¹(J, N)` as `twistedGraphOfCocycle φ = K`. -/
theorem exists_twistedGraphOfCocycle_eq_of_isComplement' [TopologicalSpace J] [DiscreteTopology J]
    [TopologicalSpace N] {K : Subgroup (N ⋊[MulDistribMulAction.toMulAut J N] J)}
    (hK : (SemidirectProduct.inl :
      N →* N ⋊[MulDistribMulAction.toMulAut J N] J).range.IsComplement' K) :
    ∃! φ : NonabelianH1.Cocycle J N, twistedGraphOfCocycle φ = K := by
  let φ₀ := ((SemidirectProduct.twistedGraphEquivIsComplement'
    (MulDistribMulAction.toMulAut J N)).symm ⟨K, hK⟩)
  refine ⟨⟨φ₀.1, continuous_of_discreteTopology, φ₀.2⟩, ?_, fun ψ hψ ↦ ?_⟩
  · ext x
    rw [mem_twistedGraphOfCocycle_iff]
    have hKeq : SemidirectProduct.twistedGraph _ φ₀.1 φ₀.2 = K := by
      rw [← SemidirectProduct.twistedGraphEquivIsComplement'_apply_coe _ φ₀]
      exact congrArg Subtype.val
        ((SemidirectProduct.twistedGraphEquivIsComplement' _).apply_symm_apply ⟨K, hK⟩)
    rw [← hKeq, SemidirectProduct.mem_twistedGraph_iff]
    rfl
  · ext j
    have hmem : (⟨ψ j, j⟩ : N ⋊[MulDistribMulAction.toMulAut J N] J) ∈ K := by
      rw [← hψ, mem_twistedGraphOfCocycle_iff]
    have hKeq : SemidirectProduct.twistedGraph _ φ₀.1 φ₀.2 = K := by
      rw [← SemidirectProduct.twistedGraphEquivIsComplement'_apply_coe _ φ₀]
      exact congrArg Subtype.val
        ((SemidirectProduct.twistedGraphEquivIsComplement' _).apply_symm_apply ⟨K, hK⟩)
    rw [← hKeq, SemidirectProduct.mem_twistedGraph_iff] at hmem
    exact hmem

theorem mk_eq_mk_iff_exists_conjAct_inl_smul_twistedGraph [TopologicalSpace J] [TopologicalSpace N]
    (φ₁ φ₂ : NonabelianH1.Cocycle J N) :
    NonabelianH1.mk φ₁ = NonabelianH1.mk φ₂ ↔
      ∃ n : N, ConjAct.toConjAct (SemidirectProduct.inl n :
        N ⋊[MulDistribMulAction.toMulAut J N] J) • twistedGraphOfCocycle φ₁ =
        twistedGraphOfCocycle φ₂ := by
  rw [NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    exact (SemidirectProduct.conjAct_inl_smul_twistedGraph_eq_iff
      (MulDistribMulAction.toMulAut J N)
      (fun g h ↦ φ₁.apply_mul g h) (fun g h ↦ φ₂.apply_mul g h) a⁻¹).mpr fun j ↦ by
      simpa [inv_inv] using ha j
  · rintro ⟨n, hn⟩
    refine ⟨n⁻¹, fun j ↦ ?_⟩
    have h := (SemidirectProduct.conjAct_inl_smul_twistedGraph_eq_iff
      (MulDistribMulAction.toMulAut J N)
      (fun g h ↦ φ₁.apply_mul g h) (fun g h ↦ φ₂.apply_mul g h) n).mp hn j
    simpa [inv_inv] using h

end ComplementDictionary

end Papers.arxiv_2308_12286
