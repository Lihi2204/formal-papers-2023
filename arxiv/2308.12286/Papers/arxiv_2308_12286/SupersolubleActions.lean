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

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2308_12286.NilpotentCohomology
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Supersolvable Actions, Corollary `cor:nil`, and Refutations (`arxiv-2308.12286`, Section 3)

Completes Section 3 (`s:nil`) of Michael C. Burkhart,
*Fixed point conditions for non-coprime actions* (`arXiv:2308.12286`,
DOI `10.1017/prm.2023.96`):
- `cor_nil`: Corollary `\ref{cor:nil}` (proved unconditionally under standard Lean axioms directly
  from `lem_nil` and Sylow complement intersection; the paper's proof went through the refuted
  `thm:nil`).
- Explicit `162`-element supersolvable counterexample `HeisenbergGroup (ZMod 3) ⋊ DihedralGroup 3`
  with supplementing subgroup `counterexampleH` of order `18` (`prop_nil_split_counterexample`),
  yielding standard-Lean-axioms refutations `refutes_prop_nil_split` (Proposition `prop:nil_split`)
  and `refutes_thm_nil` (Theorem `thm:nil`).
- Joint non-vacuity witnesses (`refuted_hypotheses_inhabited` and `cor_nil_nonvacuous`) on
  non-abelian nilpotent and supersolvable groups.

## Main declarations

- `cor_nil`
- `heisActionHom`, `heisAction`, `isSupersolvable_counterexampleG`, `counterexampleH`
- `prop_nil_split_counterexample`, `refutes_prop_nil_split`, `refutes_thm_nil`
- `refuted_hypotheses_inhabited`, `cor_nil_nonvacuous`

## Source correspondence

`cohomol_decomp.tex` (`s:nil`, `thm:nil` at lines 142–150 and
408–417, `prop:nil_split` at lines 370–404, `cor:nil` at lines 420–433).

## Formalization Notes

See `README.md#formalization-notes` for Case-2 refutations of `prop:nil_split` and `thm:nil`
and the direct proof of `cor:nil` via `lem:nil`.
-/

public section

namespace Papers.arxiv_2308_12286

open scoped Pointwise

/-! ### 1. Corollary `\ref{cor:nil}` via `lem_nil` -/

section CorNil

private theorem card_conjAct_smul_nil {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card ↥(ConjAct.toConjAct g • H) = Nat.card ↥H := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct g⁻¹ • x, by
        simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] using hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct g • x,
        Subgroup.smul_mem_pointwise_smul x _ _ hx⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }

private theorem card_subgroupOf_le_nil {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥H := by
  have he :=
    Nat.card_congr ((H.subgroupOf K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv
  rw [Subgroup.map_subgroupOf_eq_of_le hle] at he
  exact he

private theorem card_sylow_map_subtype_nil {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {H : Subgroup G} (P : Sylow p ↥H) :
    Nat.card ↥((P : Subgroup ↥H).map H.subtype) = p ^ (Nat.card ↥H).factorization p := by
  have he := (Nat.card_congr
    ((P : Subgroup ↥H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
  exact he.trans P.card_eq_multiplicity

private theorem subgroup_eq_of_le_of_card_eq_nil {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) (hcard : Nat.card ↥H₁ = Nat.card ↥H₂) : H₁ = H₂ := by
  let Q := H₁.subgroupOf H₂
  have hcardQ : Nat.card ↥Q = Nat.card ↥H₂ := (card_subgroupOf_le_nil hle).trans hcard
  have hmul := Subgroup.index_mul_card Q
  rw [hcardQ] at hmul
  have hidx : Q.index = 1 :=
    Nat.mul_right_cancel Nat.card_pos (by simpa using hmul)
  have htop : Q = ⊤ := Subgroup.index_eq_one.mp hidx
  refine le_antisymm hle fun x hx ↦ ?_
  have : (⟨x, hx⟩ : H₂) ∈ Q := by rw [htop]; trivial
  exact this

private theorem isComplement'_of_disjoint_of_card_le_nil {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hdisj : Disjoint A B) (hcard : Nat.card G ≤ Nat.card ↥A * Nat.card ↥B) :
    A.IsComplement' B := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
  let f : ↥A × ↥B → G := fun p ↦ (p.1 : G) * (p.2 : G)
  have hinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    dsimp only [f] at hab
    have hmem : (a₂⁻¹ * a₁ : G) ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a₂.2) a₁.2, ?_⟩
      have heq : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
        calc (a₂ : G)⁻¹ * (a₁ : G)
            = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
          _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [hab]
          _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
      change ((a₂ : G)⁻¹ * (a₁ : G)) ∈ B
      rw [heq]
      exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    rw [hdisj.eq_bot] at hmem
    have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
    subst ha
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel hab))
  let _ := Fintype.ofFinite (↥A × ↥B)
  let _ := Fintype.ofFinite G
  have hle_card : Fintype.card (↥A × ↥B) ≤ Fintype.card G := Fintype.card_le_of_injective f hinj
  have hge_card : Fintype.card G ≤ Fintype.card (↥A × ↥B) := by
    rw [← Nat.card_prod] at hcard
    simpa [Nat.card_eq_fintype_card] using hcard
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm hle_card hge_card⟩).2
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul]
  obtain ⟨⟨a, b⟩, hab⟩ := hsurj g
  exact ⟨a, a.2, b, b.2, hab⟩

private theorem exists_sylow_complement_conj_map_nil {G : Type*} [Group G] [Finite G]
    {N J : Subgroup G} [N.Normal] (hJ : N.IsComplement' J) {p : ℕ} [Fact p.Prime]
    (S : Sylow p G)
    (hNS_card : p ^ (Nat.card ↥N).factorization p ≤ Nat.card ↥(N.subgroupOf (S : Subgroup G))) :
    ∃ (P₀ : Sylow p ↥J) (g₁ : G) (K₁ : Subgroup (S : Subgroup G)),
      (N.subgroupOf (S : Subgroup G)).IsComplement' K₁ ∧
        K₁.map (S : Subgroup G).subtype =
          ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype := by
  let SSub : Subgroup G := (S : Subgroup G)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p ↥J))
  have hP₀_pg : IsPGroup p ((P₀ : Subgroup ↥J).map J.subtype) := P₀.isPGroup.map J.subtype
  obtain ⟨S₁, hS₁⟩ := hP₀_pg.exists_le_sylow
  obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq G S₁ S
  have hP₀S : ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype ≤ SSub := by
    rw [show SSub = (S : Subgroup G) from rfl, ← hg₁, Sylow.coe_subgroup_smul]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hS₁
  have hJ₁ : N.IsComplement' (ConjAct.toConjAct g₁ • J) :=
    PaperLib.Subgroup.IsComplement'.conjAct_smul hJ g₁
  let K₁ : Subgroup SSub := ((ConjAct.toConjAct g₁ • J) ⊓ SSub).subgroupOf SSub
  have hK₁_le :
      (ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub ≤ K₁ := by
    intro x hx
    refine ⟨?_, x.2⟩
    obtain ⟨y, hyP, hyx⟩ := Subgroup.mem_subgroupOf.mp hx
    have hyJ : (y : G) ∈ J := Subgroup.map_subtype_le (P₀ : Subgroup ↥J) hyP
    exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr <| by
      simpa [← hyx, ConjAct.smul_def, mul_assoc] using hyJ
  have hcard_P₀ :
      Nat.card ↥((ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub) =
        p ^ (Nat.card ↥J).factorization p := by
    rw [card_subgroupOf_le_nil hP₀S, card_conjAct_smul_nil, card_sylow_map_subtype_nil P₀]
  have hK₁_ge : p ^ (Nat.card ↥J).factorization p ≤ Nat.card ↥K₁ :=
    hcard_P₀ ▸ Subgroup.card_le_of_le hK₁_le
  have hcard_G : Nat.card G = Nat.card ↥N * Nat.card ↥J := hJ.card_mul_card.symm
  have hS_card : Nat.card ↥SSub =
      p ^ (Nat.card ↥N).factorization p * p ^ (Nat.card ↥J).factorization p := by
    rw [show SSub = (S : Subgroup G) from rfl, S.card_eq_multiplicity, ← pow_add, hcard_G,
      Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply]
  have hdisj₁ : Disjoint (N.subgroupOf SSub) K₁ := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨hxN, hxK₁⟩
    have hx_inf : (x : G) ∈ N ⊓ (ConjAct.toConjAct g₁ • J) :=
      ⟨hxN, (Subgroup.mem_subgroupOf.mp hxK₁).1⟩
    rw [hJ₁.disjoint.eq_bot] at hx_inf
    exact Subtype.ext hx_inf
  have hC₁ : (N.subgroupOf SSub).IsComplement' K₁ :=
    isComplement'_of_disjoint_of_card_le_nil hdisj₁ (hS_card ▸ Nat.mul_le_mul hNS_card hK₁_ge)
  have hcardK₁ : Nat.card ↥K₁ = p ^ (Nat.card ↥J).factorization p := by
    refine le_antisymm ?_ hK₁_ge
    refine Nat.le_of_mul_le_mul_left ?_
      (pow_pos (Fact.out : p.Prime).pos ((Nat.card ↥N).factorization p))
    rw [← hS_card, ← hC₁.card_mul_card]
    exact Nat.mul_le_mul_right _ hNS_card
  have hK₁_eq : (ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype).subgroupOf SSub = K₁ :=
    subgroup_eq_of_le_of_card_eq_nil hK₁_le (hcard_P₀.trans hcardK₁.symm)
  have hK₁_map :
      K₁.map SSub.subtype = ConjAct.toConjAct g₁ • (P₀ : Subgroup ↥J).map J.subtype := by
    rw [← hK₁_eq]
    exact Subgroup.map_subgroupOf_eq_of_le hP₀S
  exact ⟨P₀, g₁, K₁, hC₁, hK₁_map⟩

/-- Let `G` be a finite supersolvable split extension over a normal nilpotent subgroup `N`. If for
every prime `p` there exists a Sylow `p`-subgroup `S` of `G` such that any two complements of
`N ⊓ S` in `S` are `G`-conjugate, then any two complements of `N` in `G` are `G`-conjugate. -/
theorem cor_nil {G : Type*} [Group G] [Finite G] [Group.IsSupersolvable G]
    {N : Subgroup G} [N.Normal] [Group.IsNilpotent N]
    (hS : ∀ p : ℕ, p.Prime →
      ∃ S : Sylow p G, ∀ K₁ K₂ : Subgroup (S : Subgroup G),
        (N.subgroupOf (S : Subgroup G)).IsComplement' K₁ →
        (N.subgroupOf (S : Subgroup G)).IsComplement' K₂ →
        ∃ g : G, ConjAct.toConjAct g • K₁.map (S : Subgroup G).subtype =
          K₂.map (S : Subgroup G).subtype) :
    ∀ J J' : Subgroup G, N.IsComplement' J → N.IsComplement' J' →
      ∃ g : G, ConjAct.toConjAct g • J = J' := by
  intro J J' hJ hJ'
  have hloc : LocallyConjugate G J J' := by
    rw [locallyConjugate_def]
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, hSconj⟩ := hS p hp
    have hNS_card :
        p ^ (Nat.card ↥N).factorization p ≤ Nat.card ↥(N.subgroupOf (S : Subgroup G)) := by
      obtain ⟨QN⟩ := (inferInstance : Nonempty (Sylow p ↥N))
      have hQN_pg : IsPGroup p ((QN : Subgroup ↥N).map N.subtype) := QN.isPGroup.map N.subtype
      obtain ⟨SN, hSN⟩ := hQN_pg.exists_le_sylow
      obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G SN S
      have hQN_le_S : ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype ≤
          (S : Subgroup G) := by
        rw [← hg₀, Sylow.coe_subgroup_smul]
        exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hSN
      have hQN_le_N : ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype ≤ N := by
        intro x hx
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
        have hmem := Subgroup.map_subtype_le (QN : Subgroup ↥N) hx
        simpa [ConjAct.smul_def, mul_assoc] using ‹N.Normal›.conj_mem _ hmem g₀
      have hQN_le_NS :
          (ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype).subgroupOf (S : Subgroup G) ≤
            N.subgroupOf (S : Subgroup G) :=
        fun x hx ↦ hQN_le_N (Subgroup.mem_subgroupOf.mp hx)
      have hcard_QNS :
          Nat.card ↥((ConjAct.toConjAct g₀ • (QN : Subgroup ↥N).map N.subtype).subgroupOf
            (S : Subgroup G)) = p ^ (Nat.card ↥N).factorization p := by
        rw [card_subgroupOf_le_nil hQN_le_S, card_conjAct_smul_nil, card_sylow_map_subtype_nil QN]
      rw [← hcard_QNS]
      exact Subgroup.card_le_of_le hQN_le_NS
    obtain ⟨P₀, g₁, K₁, hC₁, hK₁_map⟩ := exists_sylow_complement_conj_map_nil hJ S hNS_card
    obtain ⟨P'₀, g₂, K₂, hC₂, hK₂_map⟩ := exists_sylow_complement_conj_map_nil hJ' S hNS_card
    obtain ⟨g, hg⟩ := hSconj K₁ K₂ hC₁ hC₂
    rw [hK₁_map, hK₂_map] at hg
    refine ⟨P₀, P'₀, g₂⁻¹ * g * g₁, ?_⟩
    rw [map_mul, map_mul, mul_smul, mul_smul, hg, map_inv, inv_smul_smul]
  exact (lem_nil hJ hJ').mpr hloc

end CorNil

/-! ### 2. `162`-Element Supersolvable Counterexample `Heis₃ ⋊ S₃` -/

section Counterexample

private def heisRotAut (i : ZMod 3) : MulAut (TauCeti.HeisenbergGroup (ZMod 3)) where
  toFun a := ⟨a.x + i * a.y, a.y, a.z - i * a.y ^ 2⟩
  invFun a := ⟨a.x - i * a.y, a.y, a.z + i * a.y ^ 2⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := by
    ext
    · simp; ring
    · simp
    · simp only [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_y]
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination -(i * a.y * b.y) * h3

private def heisReflAut : MulAut (TauCeti.HeisenbergGroup (ZMod 3)) where
  toFun a := ⟨a.x, -a.y, -a.z⟩
  invFun a := ⟨a.x, -a.y, -a.z⟩
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring

/-- `MulDistribMulAction` of `DihedralGroup 3` on `TauCeti.HeisenbergGroup (ZMod 3)`: rotations
`r i` act by `(x, y, z) ↦ (x + i y, y, z - i y²)` and reflections `sr i` compose with
`(x, y, z) ↦ (x, -y, -z)`. -/
@[instance_reducible]
def heisAction : MulDistribMulAction (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3)) :=
  MulDistribMulAction.compHom (TauCeti.HeisenbergGroup (ZMod 3))
    { toFun := fun
        | DihedralGroup.r i => heisRotAut i
        | DihedralGroup.sr i => heisReflAut * heisRotAut i
      map_one' := by
        rw [DihedralGroup.one_def]
        ext a <;> simp [heisRotAut]
      map_mul' := fun g₁ g₂ ↦ by
        rcases g₁ with i | i <;> rcases g₂ with j | j <;>
          ext a <;> simp [heisRotAut, heisReflAut] <;> ring }

/-- Group homomorphism `DihedralGroup 3 →* MulAut (TauCeti.HeisenbergGroup (ZMod 3))` associated
to `heisAction`. -/
def heisActionHom : DihedralGroup 3 →* MulAut (TauCeti.HeisenbergGroup (ZMod 3)) :=
  @MulDistribMulAction.toMulAut _ _ _ _ heisAction

private theorem heisActionHom_r (i : ZMod 3) (a : TauCeti.HeisenbergGroup (ZMod 3)) :
    heisActionHom (DihedralGroup.r i) a = heisRotAut i a := rfl

private theorem heisActionHom_sr (i : ZMod 3) (a : TauCeti.HeisenbergGroup (ZMod 3)) :
    heisActionHom (DihedralGroup.sr i) a = (heisReflAut * heisRotAut i) a := rfl

private def d3ParityHom : DihedralGroup 3 →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · simp
    · simp
    · simp
    · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      simp [← ofAdd_add, h2]

private def d3Mod1Aut : DihedralGroup 3 →* MulAut (Multiplicative (ZMod 3)) where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ =>
        { toFun := fun y ↦ y⁻¹
          invFun := fun y ↦ y⁻¹
          left_inv := inv_inv
          right_inv := inv_inv
          map_mul' := mul_inv }
  map_one' := rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with i | i <;> rcases g₂ with j | j <;>
      · apply MulEquiv.ext
        intro y
        simp

private def d3Mod2Aut : DihedralGroup 3 →* MulAut (Multiplicative (ZMod 3 × ZMod 3)) where
  toFun
    | DihedralGroup.r i =>
        { toFun := fun v ↦ Multiplicative.ofAdd (v.toAdd.1 + i * v.toAdd.2, v.toAdd.2)
          invFun := fun v ↦ Multiplicative.ofAdd (v.toAdd.1 - i * v.toAdd.2, v.toAdd.2)
          left_inv := fun v ↦ by simp
          right_inv := fun v ↦ by simp
          map_mul' := fun u v ↦ by
            apply Multiplicative.toAdd.injective
            ext
            · simp [mul_add]; ring
            · simp }
    | DihedralGroup.sr i =>
        { toFun := fun v ↦ Multiplicative.ofAdd (v.toAdd.1 + i * v.toAdd.2, -v.toAdd.2)
          invFun := fun v ↦ Multiplicative.ofAdd (v.toAdd.1 + i * v.toAdd.2, -v.toAdd.2)
          left_inv := fun v ↦ by
            apply Multiplicative.toAdd.injective
            ext <;> simp
          right_inv := fun v ↦ by
            apply Multiplicative.toAdd.injective
            ext <;> simp
          map_mul' := fun u v ↦ by
            apply Multiplicative.toAdd.injective
            ext <;> simp [mul_add] <;> ring }
  map_one' := by
    rw [DihedralGroup.one_def]
    apply MulEquiv.ext
    intro v
    apply Multiplicative.toAdd.injective
    ext <;> simp
  map_mul' g₁ g₂ := by
    rcases g₁ with i | i <;> rcases g₂ with j | j <;>
      · apply MulEquiv.ext
        intro v
        apply Multiplicative.toAdd.injective
        ext
        · simp; ring
        · simp

private def g2ToG1Hom :
    (Multiplicative (ZMod 3 × ZMod 3) ⋊[d3Mod2Aut] DihedralGroup 3) →*
      (Multiplicative (ZMod 3) ⋊[d3Mod1Aut] DihedralGroup 3) where
  toFun p := ⟨Multiplicative.ofAdd p.left.toAdd.2, p.right⟩
  map_one' := rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      dsimp only
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
      rcases p.right with i | i
      · simp [d3Mod2Aut, d3Mod1Aut]
        rfl
      · change p.left.toAdd.2 + -q.left.toAdd.2 =
          p.left.toAdd.2 + Multiplicative.toAdd (Multiplicative.ofAdd q.left.toAdd.2)⁻¹
        rw [toAdd_inv, toAdd_ofAdd]
    · rfl

private def gToG2Hom :
    (TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3) →*
      (Multiplicative (ZMod 3 × ZMod 3) ⋊[d3Mod2Aut] DihedralGroup 3) where
  toFun p := ⟨Multiplicative.ofAdd (p.left.x, p.left.y), p.right⟩
  map_one' := rfl
  map_mul' p q := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      dsimp only
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
      rcases p.right with i | i <;>
        simp [heisActionHom_r, heisActionHom_sr, heisRotAut, heisReflAut, d3Mod2Aut]
    · rfl

/-- The `162`-element semidirect product `HeisenbergGroup (ZMod 3) ⋊ DihedralGroup 3` is
supersolvable. -/
theorem isSupersolvable_counterexampleG :
    Group.IsSupersolvable
      (TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3) := by
  have _ : IsCyclic (Multiplicative (ZMod 2)) :=
    isCyclic_of_prime_card (p := 2) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card])
  have _ : Group.IsSupersolvable (DihedralGroup 3) := by
    have hcard_ker : Nat.card d3ParityHom.ker = 3 := by
      let e : d3ParityHom.ker ≃ ZMod 3 :=
        { toFun := fun g ↦ match g.1 with
            | DihedralGroup.r i => i
            | DihedralGroup.sr i => i
          invFun := fun i ↦ ⟨DihedralGroup.r i, rfl⟩
          left_inv := fun ⟨g, hg⟩ ↦ by
            rcases g with i | i
            · rfl
            · simp only [MonoidHom.mem_ker, d3ParityHom, MonoidHom.coe_mk] at hg
              have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
              exact absurd hg hne
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    have _ : IsCyclic d3ParityHom.ker := isCyclic_of_prime_card (p := 3) hcard_ker
    exact Group.IsSupersolvable.of_isCyclic_ker (f := d3ParityHom)
  have _ : Group.IsSupersolvable
      (Multiplicative (ZMod 3) ⋊[d3Mod1Aut] DihedralGroup 3) := by
    let f : (Multiplicative (ZMod 3) ⋊[d3Mod1Aut] DihedralGroup 3) →* DihedralGroup 3 :=
      SemidirectProduct.rightHom
    have hcard_ker : Nat.card f.ker = 3 := by
      let e : f.ker ≃ ZMod 3 :=
        { toFun := fun p ↦ p.1.left.toAdd
          invFun := fun y ↦ ⟨SemidirectProduct.inl (Multiplicative.ofAdd y), by simp [f]⟩
          left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by
            have hr1 : r = 1 := hr
            subst hr1
            rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    have _ : IsCyclic f.ker := isCyclic_of_prime_card (p := 3) hcard_ker
    exact Group.IsSupersolvable.of_isCyclic_ker (f := f)
  have _ : Group.IsSupersolvable
      (Multiplicative (ZMod 3 × ZMod 3) ⋊[d3Mod2Aut] DihedralGroup 3) := by
    have hcard_ker : Nat.card g2ToG1Hom.ker = 3 := by
      let e : g2ToG1Hom.ker ≃ ZMod 3 :=
        { toFun := fun p ↦ p.1.left.toAdd.1
          invFun := fun x ↦ ⟨⟨Multiplicative.ofAdd (x, 0), 1⟩, rfl⟩
          left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by
            have hl : g2ToG1Hom ⟨l, r⟩ = 1 := hr
            have hy : l.toAdd.2 = 0 := by
              have hleft := congrArg (fun z ↦ z.left.toAdd) hl
              simpa [g2ToG1Hom] using hleft
            have hr1 : r = 1 := congrArg SemidirectProduct.right hl
            subst hr1
            apply Subtype.ext
            apply SemidirectProduct.ext
            · apply Multiplicative.toAdd.injective
              exact Prod.ext rfl hy.symm
            · rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    have _ : IsCyclic g2ToG1Hom.ker := isCyclic_of_prime_card (p := 3) hcard_ker
    exact Group.IsSupersolvable.of_isCyclic_ker (f := g2ToG1Hom)
  have hcard_ker : Nat.card gToG2Hom.ker = 3 := by
    let e : gToG2Hom.ker ≃ ZMod 3 :=
      { toFun := fun p ↦ p.1.left.z
        invFun := fun z ↦ ⟨⟨⟨0, 0, z⟩, 1⟩, rfl⟩
        left_inv := fun ⟨⟨a, r⟩, hr⟩ ↦ by
          have hl : gToG2Hom ⟨a, r⟩ = 1 := hr
          have hxy : (a.x, a.y) = (0, 0) := by
            have hleft := congrArg (fun z ↦ z.left.toAdd) hl
            simpa [gToG2Hom] using hleft
          have hr1 : r = 1 := congrArg SemidirectProduct.right hl
          subst hr1
          apply Subtype.ext
          apply SemidirectProduct.ext
          · ext
            · exact (Prod.ext_iff.mp hxy).1.symm
            · exact (Prod.ext_iff.mp hxy).2.symm
            · rfl
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
  have _ : IsCyclic gToG2Hom.ker := isCyclic_of_prime_card (p := 3) hcard_ker
  exact Group.IsSupersolvable.of_isCyclic_ker (f := gToG2Hom)

/-- The `18`-element subgroup `H ≤ HeisenbergGroup (ZMod 3) ⋊ DihedralGroup 3` consisting of
`((x, 0, -x), r i)` and `((x, -1, x), sr i)`. -/
def counterexampleH :
    Subgroup (TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3) where
  carrier := {g | match g.right with
    | DihedralGroup.r _ => g.left.y = 0 ∧ g.left.z = -g.left.x
    | DihedralGroup.sr _ => g.left.y = -1 ∧ g.left.z = g.left.x}
  one_mem' := by
    change (1 : TauCeti.HeisenbergGroup (ZMod 3)).y = 0 ∧
      (1 : TauCeti.HeisenbergGroup (ZMod 3)).z = -(1 : TauCeti.HeisenbergGroup (ZMod 3)).x
    simp
  mul_mem' {a b} ha hb := by
    rcases a with ⟨⟨ax, ay, az⟩, ar⟩
    rcases b with ⟨⟨bx, by_, bz⟩, br⟩
    rcases ar with i | i <;> rcases br with j | j
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      rcases hb with ⟨hby, hbz⟩; dsimp only at hby hbz; subst hby hbz
      simp [heisActionHom_r, heisRotAut]
      ring
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      rcases hb with ⟨hby, hbz⟩; dsimp only at hby hbz; subst hby hbz
      have h3 : (3 : ZMod 3) = 0 := rfl
      simp [heisActionHom_r, heisRotAut]
      linear_combination -ax * h3
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      rcases hb with ⟨hby, hbz⟩; dsimp only at hby hbz; subst hby hbz
      simp [heisActionHom_sr, heisRotAut, heisReflAut]
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      rcases hb with ⟨hby, hbz⟩; dsimp only at hby hbz; subst hby hbz
      have h3 : (3 : ZMod 3) = 0 := rfl
      simp [heisActionHom_sr, heisRotAut, heisReflAut]
      linear_combination az * h3
  inv_mem' {a} ha := by
    rcases a with ⟨⟨ax, ay, az⟩, ar⟩
    rcases ar with i | i
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      simp [heisActionHom_r, heisRotAut]
    · rcases ha with ⟨hay, haz⟩; dsimp only at hay haz; subst hay haz
      have h3 : (3 : ZMod 3) = 0 := rfl
      simp [heisActionHom_sr, heisRotAut, heisReflAut]
      linear_combination az * h3

private theorem mem_counterexampleH_r_iff
    (g : TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3) (i : ZMod 3)
    (hg : g.right = DihedralGroup.r i) :
    g ∈ counterexampleH ↔ g.left.y = 0 ∧ g.left.z = -g.left.x := by
  change (match g.right with
    | DihedralGroup.r _ => g.left.y = 0 ∧ g.left.z = -g.left.x
    | DihedralGroup.sr _ => g.left.y = -1 ∧ g.left.z = g.left.x) ↔ _
  rw [hg]

private theorem mem_counterexampleH_sr_iff
    (g : TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3) (i : ZMod 3)
    (hg : g.right = DihedralGroup.sr i) :
    g ∈ counterexampleH ↔ g.left.y = -1 ∧ g.left.z = g.left.x := by
  change (match g.right with
    | DihedralGroup.r _ => g.left.y = 0 ∧ g.left.z = -g.left.x
    | DihedralGroup.sr _ => g.left.y = -1 ∧ g.left.z = g.left.x) ↔ _
  rw [hg]

private theorem inl_normal_and_isComplement'_inr :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
    let N₀ : Subgroup G := (SemidirectProduct.inl : _ →* G).range
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    N₀.Normal ∧ N₀.IsComplement' J₀ := by
  intro G N₀ J₀
  refine ⟨?_, ?_⟩
  · rw [show N₀ = (SemidirectProduct.rightHom : G →* DihedralGroup 3).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro x ⟨⟨n, rfl⟩, ⟨j, hj⟩⟩
      have hn1 : n = 1 := by simpa using congrArg SemidirectProduct.left hj.symm
      subst hn1
      simp
    · ext x
      simp only [Set.mem_univ, iff_true, Set.mem_mul]
      exact ⟨SemidirectProduct.inl x.left, ⟨x.left, rfl⟩,
        SemidirectProduct.inr x.right, ⟨x.right, rfl⟩,
        SemidirectProduct.inl_left_mul_inr_right x⟩

private theorem counterexampleH_supplements_inl :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
    let N₀ : Subgroup G := (SemidirectProduct.inl : _ →* G).range
    (N₀ : Set G) * (counterexampleH : Set G) = Set.univ := by
  intro G N₀
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  rcases x with ⟨a, j⟩
  rcases j with i | i
  · refine ⟨SemidirectProduct.inl a, ⟨a, rfl⟩, SemidirectProduct.inr (DihedralGroup.r i), ?_, ?_⟩
    · exact (mem_counterexampleH_r_iff _ i rfl).mpr ⟨rfl, by simp⟩
    · exact SemidirectProduct.inl_left_mul_inr_right ⟨a, DihedralGroup.r i⟩
  · let h₀ : G := ⟨⟨0, -1, 0⟩, DihedralGroup.sr i⟩
    refine ⟨SemidirectProduct.inl (a * ⟨0, -1, 0⟩⁻¹), ⟨_, rfl⟩, h₀, ?_, ?_⟩
    · exact (mem_counterexampleH_sr_iff h₀ i rfl).mpr ⟨rfl, rfl⟩
    · have hh₀ : h₀ = SemidirectProduct.inl ⟨0, -1, 0⟩ *
          SemidirectProduct.inr (DihedralGroup.sr i) :=
        (SemidirectProduct.inl_left_mul_inr_right h₀).symm
      rw [hh₀, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
      exact SemidirectProduct.inl_left_mul_inr_right ⟨a, DihedralGroup.sr i⟩

private theorem counterexampleH_contains_sylow_conjugates :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    ∀ p : ℕ, p.Prime →
      ∃ (S : Sylow p J₀) (g : G),
        ConjAct.toConjAct g • (S : Subgroup J₀).map J₀.subtype ≤ counterexampleH := by
  intro G J₀ p hp
  have _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p J₀))
  by_cases hp3 : p = 3
  · subst hp3
    refine ⟨S, 1, ?_⟩
    rintro x hx
    rw [map_one, one_smul] at hx
    obtain ⟨⟨y, hy⟩, hyS, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨j, rfl⟩ := hy
    rcases j with i | i
    · exact (mem_counterexampleH_r_iff _ i rfl).mpr ⟨rfl, by simp⟩
    · exfalso
      obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp S.isPGroup) ⟨_, hyS⟩
      have hord2 : orderOf (⟨SemidirectProduct.inr (.sr i), ⟨.sr i, rfl⟩⟩ : J₀) = 2 := by
        have hinj : Function.Injective (fun d : DihedralGroup 3 ↦
            (⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩ : J₀)) := fun d₁ d₂ h ↦
          SemidirectProduct.inr_injective (congrArg Subtype.val h)
        let f : DihedralGroup 3 →* J₀ :=
          { toFun := fun d ↦ ⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun d₁ d₂ ↦ Subtype.ext (map_mul _ _ _) }
        rw [show (⟨SemidirectProduct.inr (.sr i), ⟨.sr i, rfl⟩⟩ : J₀) = f (.sr i) from rfl,
          orderOf_injective f hinj, DihedralGroup.orderOf_sr]
      rw [Subgroup.orderOf_mk, hord2] at hk
      have hdvd : 2 ∣ 3 ^ k := hk ▸ dvd_rfl
      have : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
      omega
  · by_cases hp2 : p = 2
    · subst hp2
      have hcard_J0 : Nat.card J₀ = 6 := by
        have he : DihedralGroup 3 ≃ J₀ :=
          { toFun := fun d ↦ ⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩
            invFun := fun x ↦ x.1.right
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _, hd⟩ ↦ by subst hd; rfl }
        rw [← Nat.card_congr he, DihedralGroup.nat_card]
      have hcard_S : Nat.card S = 2 := by
        have hfac : (6 : ℕ).factorization 2 = 1 := by
          rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.factorization_mul (by omega) (by omega),
            Finsupp.add_apply, Nat.prime_two.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
        rw [S.card_eq_multiplicity, hcard_J0, hfac, pow_one]
      let _ := Fintype.ofFinite S
      have _ : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [← Nat.card_eq_fintype_card, hcard_S]; omega)
      obtain ⟨⟨x, hxS⟩, hx1⟩ := exists_ne (1 : S)
      have hx_ne : x ≠ 1 := fun h ↦ hx1 (Subtype.ext h)
      obtain ⟨j, hjx⟩ := x.2
      have hord_x : orderOf x = 2 := by
        have hdvd : orderOf x ∣ Nat.card S := by
          have h := orderOf_dvd_natCard (⟨x, hxS⟩ : S)
          rwa [Subgroup.orderOf_mk] at h
        rw [hcard_S] at hdvd
        exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left
          (orderOf_eq_one_iff.not.mpr hx_ne)
      have hj_ord : orderOf j = 2 := by
        have hinj : Function.Injective (fun d : DihedralGroup 3 ↦
            (⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩ : J₀)) := fun d₁ d₂ h ↦
          SemidirectProduct.inr_injective (congrArg Subtype.val h)
        let f : DihedralGroup 3 →* J₀ :=
          { toFun := fun d ↦ ⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun d₁ d₂ ↦ Subtype.ext (map_mul _ _ _) }
        have hfx : f j = x := Subtype.ext hjx
        rw [← hfx, orderOf_injective f hinj] at hord_x
        exact hord_x
      obtain ⟨i, rfl⟩ : ∃ i : ZMod 3, j = DihedralGroup.sr i := by
        rcases j with k | k
        · exfalso
          have hpow : (DihedralGroup.r k) ^ 3 = 1 := by
            rw [DihedralGroup.r_pow]
            have : (3 : ZMod 3) = 0 := rfl
            simp [this]
          have hdvd3 : orderOf (DihedralGroup.r k) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow
          rw [hj_ord] at hdvd3
          omega
        · exact ⟨k, rfl⟩
      refine ⟨S, SemidirectProduct.inl ⟨0, 1, -i⟩, ?_⟩
      have hS_sub : (S : Subgroup J₀) = Subgroup.zpowers x := by
        symm
        apply Subgroup.eq_of_le_of_card_ge
        · rw [Subgroup.zpowers_le]
          exact hxS
        · have hcard_z : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
          rw [hcard_z, hord_x, hcard_S]
      rintro z hz
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hz
      obtain ⟨y, hyS, hyz⟩ := Subgroup.mem_map.mp hz
      rw [hS_sub, Subgroup.mem_zpowers_iff] at hyS
      obtain ⟨m, rfl⟩ := hyS
      have hxm : x ^ m = 1 ∨ x ^ m = x := by
        have hsq : x ^ 2 = 1 := by
          rw [← hord_x, pow_orderOf_eq_one]
        have h1 : x ^ m = x ^ (m % 2) := by
          conv_lhs => rw [← Int.mul_ediv_add_emod m 2, zpow_add, zpow_mul,
            show x ^ (2 : ℤ) = 1 from by exact_mod_cast hsq, one_zpow, one_mul]
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hmod with hm0 | hm1
        · left; rw [h1, hm0, zpow_zero]
        · right; rw [h1, hm1, zpow_one]
      rcases hxm with hm1 | hmx
      · have hz1 : z = 1 := by
          have hy1 : (J₀.subtype 1 : G) = 1 := map_one _
          rw [hm1, hy1] at hyz
          have hyz' := hyz.symm
          rw [inv_smul_eq_iff, smul_one] at hyz'
          exact hyz'
        rw [hz1]
        exact counterexampleH.one_mem
      · have hz_eq : z = ConjAct.toConjAct (SemidirectProduct.inl (⟨0, 1, -i⟩ :
            TauCeti.HeisenbergGroup (ZMod 3)) : G) • (x : G) := by
          rw [hmx] at hyz
          have hyz' := hyz.symm
          rw [inv_smul_eq_iff] at hyz'
          exact hyz'
        rw [hz_eq, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← hjx]
        dsimp only [G]
        apply (mem_counterexampleH_sr_iff _ i _).mpr
        · constructor
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
              SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr, MulAut.one_apply,
              mul_one, SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul,
              SemidirectProduct.inv_left, inv_one, heisActionHom_sr, heisReflAut, heisRotAut,
              MulAut.mul_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
              TauCeti.HeisenbergGroup.inv_x, neg_zero, TauCeti.HeisenbergGroup.inv_y, mul_neg,
              zero_add, TauCeti.HeisenbergGroup.inv_z, neg_neg, add_zero, even_two, Even.neg_pow,
              one_pow, sub_self, TauCeti.HeisenbergGroup.mul_y]
            decide
          · simp [heisActionHom_sr, heisReflAut, heisRotAut]
        · simp
    · refine ⟨S, 1, ?_⟩
      rintro x hx
      rw [map_one, one_smul] at hx
      obtain ⟨y, hyS, rfl⟩ := Subgroup.mem_map.mp hx
      have hcard_J0 : Nat.card J₀ = 6 := by
        have he : DihedralGroup 3 ≃ J₀ :=
          { toFun := fun d ↦ ⟨SemidirectProduct.inr d, ⟨d, rfl⟩⟩
            invFun := fun z ↦ z.1.right
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, _, hd⟩ ↦ by subst hd; rfl }
        rw [← Nat.card_congr he, DihedralGroup.nat_card]
      have hcard_S : Nat.card S = 1 := by
        rw [S.card_eq_multiplicity, hcard_J0]
        have hfac : (6 : ℕ).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
            have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hd
            interval_cases p
            · exact absurd hp (by decide)
            · exact absurd hp (by decide)
            · exact hp2 rfl
            · exact hp3 rfl
            · exact absurd hp (by decide)
            · exact absurd hd (by decide)
            · exact absurd hp (by decide)
        rw [hfac, pow_zero]
      have : Subsingleton S := (Nat.card_eq_one_iff_unique.mp hcard_S).1
      have hy1 : y = 1 := congrArg Subtype.val (Subsingleton.elim ⟨y, hyS⟩ 1)
      subst hy1
      simp

private theorem counterexampleH_not_contains_conj_J₀ :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    ¬ ∃ g : G, ConjAct.toConjAct g • J₀ ≤ counterexampleH := by
  intro G J₀ ⟨g, hg⟩
  have hmem_sr : ConjAct.toConjAct (SemidirectProduct.inl g.left : G) •
      (SemidirectProduct.inr (DihedralGroup.sr 0) : G) ∈ counterexampleH := by
    have hin : ConjAct.toConjAct g •
        (SemidirectProduct.inr (g.right⁻¹ * DihedralGroup.sr 0 * g.right) : G) ∈
        counterexampleH :=
      hg (Subgroup.smul_mem_pointwise_smul _ _ _ ⟨_, rfl⟩)
    have heq : ConjAct.toConjAct (SemidirectProduct.inl g.left : G) •
        (SemidirectProduct.inr (DihedralGroup.sr 0) : G) =
        ConjAct.toConjAct g •
          (SemidirectProduct.inr (g.right⁻¹ * DihedralGroup.sr 0 * g.right) : G) := by
      nth_rw 2 [← SemidirectProduct.inl_left_mul_inr_right g]
      rw [map_mul, mul_smul]
      congr 1
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    rwa [heq]
  have hmem_r : ConjAct.toConjAct (SemidirectProduct.inl g.left : G) •
      (SemidirectProduct.inr (DihedralGroup.r 1) : G) ∈ counterexampleH := by
    have hin : ConjAct.toConjAct g •
        (SemidirectProduct.inr (g.right⁻¹ * DihedralGroup.r 1 * g.right) : G) ∈
        counterexampleH :=
      hg (Subgroup.smul_mem_pointwise_smul _ _ _ ⟨_, rfl⟩)
    have heq : ConjAct.toConjAct (SemidirectProduct.inl g.left : G) •
        (SemidirectProduct.inr (DihedralGroup.r 1) : G) =
        ConjAct.toConjAct g •
          (SemidirectProduct.inr (g.right⁻¹ * DihedralGroup.r 1 * g.right) : G) := by
      nth_rw 2 [← SemidirectProduct.inl_left_mul_inr_right g]
      rw [map_mul, mul_smul]
      congr 1
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    rwa [heq]
  rcases g with ⟨⟨x, y, z⟩, j⟩
  dsimp only at hmem_sr hmem_r
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hsr_cond := (mem_counterexampleH_sr_iff _ 0 (by simp [ConjAct.smul_def])).mp hmem_sr
  have hy1 : y = 1 := by
    have h1 := hsr_cond.1
    simp [ConjAct.smul_def, heisActionHom_sr, heisReflAut, heisRotAut] at h1
    linear_combination y * h3 - h1
  have hz0 : z = 0 := by
    have h2 := hsr_cond.2
    simp [ConjAct.smul_def, heisActionHom_sr, heisReflAut, heisRotAut] at h2
    linear_combination z * h3 - h2
  subst hy1 hz0
  have hr_cond := (mem_counterexampleH_r_iff _ 1 (by simp [ConjAct.smul_def])).mp hmem_r
  have hcontr : (-1 : ZMod 3) = 1 := by
    have h := hr_cond.2
    simp [ConjAct.smul_def, heisActionHom_r, heisRotAut] at h
    linear_combination h
  exact (by decide : (-1 : ZMod 3) ≠ 1) hcontr

/-- Explicit witness on the `162`-element supersolvable group
`HeisenbergGroup (ZMod 3) ⋊ DihedralGroup 3` and its `18`-element subgroup `counterexampleH`
refuting the nilpotent-base Sylow splitting and fixed-point claims. -/
theorem prop_nil_split_counterexample :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
    let N₀ : Subgroup G := (SemidirectProduct.inl : _ →* G).range
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    Group.IsSupersolvable G ∧ Nontrivial N₀ ∧ Nontrivial J₀ ∧ ¬ IsMulCommutative N₀ ∧
      N₀.Normal ∧ Group.IsNilpotent N₀ ∧ N₀.IsComplement' J₀ ∧
      (N₀ : Set G) * (counterexampleH : Set G) = Set.univ ∧
      Nat.card G = 162 ∧ Nat.card counterexampleH = 18 ∧
      (∀ p : ℕ, p.Prime →
        ∃ (S : Sylow p J₀) (g : G),
          ConjAct.toConjAct g • (S : Subgroup J₀).map J₀.subtype ≤ counterexampleH) ∧
      ¬ ∃ g : G, ConjAct.toConjAct g • J₀ ≤ counterexampleH := by
  intro G N₀ J₀
  have ⟨hN₀_norm, hNJ₀⟩ := inl_normal_and_isComplement'_inr
  have hN₀_iso : TauCeti.HeisenbergGroup (ZMod 3) ≃* N₀ :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict N₀ fun n ↦ ⟨n, rfl⟩)
      ⟨fun _ _ h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
  have hN₀_nil : Group.IsNilpotent N₀ := by
    have : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) :=
      (TauCeti.HeisenbergGroup.isPGroup_zmod 3).isNilpotent
    exact Group.nilpotent_of_mulEquiv hN₀_iso
  have hN₀_noncomm : ¬ IsMulCommutative N₀ := by
    intro hcomm
    let x₁ : N₀ := ⟨SemidirectProduct.inl ⟨1, 0, 0⟩, ⟨⟨1, 0, 0⟩, rfl⟩⟩
    let x₂ : N₀ := ⟨SemidirectProduct.inl ⟨0, 1, 0⟩, ⟨⟨0, 1, 0⟩, rfl⟩⟩
    have hmul := congrArg (fun a : N₀ ↦ (a : G).left.z) (hcomm.is_comm.comm x₁ x₂)
    dsimp only [x₁, x₂] at hmul
    simp only [Subgroup.coe_mul] at hmul
    exact (by decide : (0 + 0 + 1 * 1 : ZMod 3) ≠ 0 + 0 + 0 * 0) hmul
  have hN₀_nt : Nontrivial N₀ :=
    ⟨⟨⟨SemidirectProduct.inl ⟨1, 0, 0⟩, ⟨⟨1, 0, 0⟩, rfl⟩⟩, 1, fun h ↦ by
      have hx := congrArg (fun a : N₀ ↦ (a : G).left.x) h
      change (1 : ZMod 3) = 0 at hx
      exact (by decide : (1 : ZMod 3) ≠ 0) hx⟩⟩
  have hJ₀_nt : Nontrivial J₀ :=
    ⟨⟨⟨SemidirectProduct.inr (.sr 0), ⟨.sr 0, rfl⟩⟩, 1, fun h ↦ by
      have hsr : DihedralGroup.sr (0 : ZMod 3) = 1 :=
        SemidirectProduct.inr_injective (congrArg Subtype.val h)
      exact (by decide : DihedralGroup.sr (0 : ZMod 3) ≠ 1) hsr⟩⟩
  have hcardG : Nat.card G = 162 := by
    rw [Nat.card_congr (SemidirectProduct.equivProd : G ≃ _), Nat.card_prod,
      TauCeti.HeisenbergGroup.card_eq, Nat.card_eq_fintype_card, ZMod.card,
      DihedralGroup.nat_card]
    norm_num
  have hcardH : Nat.card counterexampleH = 18 := by
    let e : counterexampleH ≃ ZMod 3 × DihedralGroup 3 :=
      { toFun := fun g ↦ (g.1.left.x, g.1.right)
        invFun := fun p ↦ match hj : p.2 with
          | DihedralGroup.r _ =>
              ⟨⟨⟨p.1, 0, -p.1⟩, p.2⟩, (mem_counterexampleH_r_iff _ _ hj).mpr ⟨rfl, rfl⟩⟩
          | DihedralGroup.sr _ =>
              ⟨⟨⟨p.1, -1, p.1⟩, p.2⟩, (mem_counterexampleH_sr_iff _ _ hj).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨⟨⟨x, y, z⟩, j⟩, hj⟩ ↦ by
          rcases j with i | i
          · rcases (mem_counterexampleH_r_iff _ i rfl).mp hj with ⟨hy, hz⟩
            dsimp only at hy hz
            apply Subtype.ext
            dsimp only
            apply SemidirectProduct.ext
            · ext <;> simp [hy, hz]
            · rfl
          · rcases (mem_counterexampleH_sr_iff _ i rfl).mp hj with ⟨hy, hz⟩
            dsimp only at hy hz
            apply Subtype.ext
            dsimp only
            apply SemidirectProduct.ext
            · ext <;> simp [hy, hz]
            · rfl
        right_inv := fun ⟨x, j⟩ ↦ by
          rcases j with i | i <;> rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
      DihedralGroup.nat_card]
  exact ⟨isSupersolvable_counterexampleG, hN₀_nt, hJ₀_nt, hN₀_noncomm, hN₀_norm, hN₀_nil,
    hNJ₀, counterexampleH_supplements_inl, hcardG, hcardH,
    counterexampleH_contains_sylow_conjugates, counterexampleH_not_contains_conj_J₀⟩

/-- Disproof of the supersolvable nilpotent-base Sylow-splitting claim: there exists a finite
supersolvable split extension `G = N ⋊ J` over a normal nilpotent subgroup `N` and a subgroup
`H ≤ G` containing a `G`-conjugate of a Sylow `p`-subgroup of `J` for every prime `p`, yet `H`
contains no `G`-conjugate of `J`. -/
theorem refutes_prop_nil_split :
    ¬ (∀ {G : Type} [Group G] [Finite G] [Group.IsSupersolvable G]
        {N J H : Subgroup G} [N.Normal] [Group.IsNilpotent N],
        N.IsComplement' J →
        (∀ p : ℕ, p.Prime →
          ∃ (S : Sylow p J) (g : G),
            ConjAct.toConjAct g • (S : Subgroup J).map J.subtype ≤ H) →
        (∃ g : G, ConjAct.toConjAct g • J ≤ H) ∧
          ∃ K : Subgroup H, (N.subgroupOf H).IsComplement' K) := by
  intro hclaim
  let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
  have _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hsup, _, _, _, hN₀_norm, hN₀_nil, hNJ₀, _, _, _, hsyl, hno⟩ :=
    prop_nil_split_counterexample
  let _ := hsup
  let _ := hN₀_norm
  let _ := hN₀_nil
  exact hno (hclaim hNJ₀ hsyl).1

/-- Disproof of the supersolvable nilpotent-base fixed-point claim: there exist finite groups `J`
acting on nilpotent `N` with `N ⋊ J` supersolvable and acting on a nonempty set `Ω` with `N`
acting transitively and each Sylow `p`-subgroup of `J` fixing a point of `Ω`, yet `J` fixes no
point of `Ω`. -/
theorem refutes_thm_nil :
    ¬ (∀ {J N Ω : Type} [Group J] [Finite J] [Group N] [Finite N] [Group.IsNilpotent N]
        [MulDistribMulAction J N]
        [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
        [Nonempty Ω] [MulAction (N ⋊[MulDistribMulAction.toMulAut J N] J) Ω],
        (∀ α β : Ω, ∃ n : N,
          (SemidirectProduct.inl n : N ⋊[MulDistribMulAction.toMulAut J N] J) • α = β) →
        (∀ p : ℕ, p.Prime →
          ∃ (P : Sylow p J) (ω : Ω),
            ∀ x : P, (SemidirectProduct.inr (x : J) :
              N ⋊[MulDistribMulAction.toMulAut J N] J) • ω = ω) →
        ∃ ω : Ω, ∀ j : J,
          (SemidirectProduct.inr j : N ⋊[MulDistribMulAction.toMulAut J N] J) • ω = ω) := by
  intro hclaim
  let _ : MulDistribMulAction (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3)) := heisAction
  let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
  let G' := TauCeti.HeisenbergGroup (ZMod 3) ⋊[MulDistribMulAction.toMulAut
    (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3))] DihedralGroup 3
  have _ : Finite G' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have _ : Group.IsSupersolvable G' := isSupersolvable_counterexampleG
  have _ : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) :=
    (TauCeti.HeisenbergGroup.isPGroup_zmod 3).isNilpotent
  let Ω := G ⧸ counterexampleH
  let hactΩ : MulAction G' Ω := (inferInstance : MulAction G Ω)
  let _ := hactΩ
  have htrans : ∀ α β : Ω, ∃ n : TauCeti.HeisenbergGroup (ZMod 3),
      (SemidirectProduct.inl n : G') • α = β := by
    intro α β
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective α
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective β
    have ha : a ∈ ((SemidirectProduct.inl : _ →* G).range : Set G) *
        (counterexampleH : Set G) :=
      counterexampleH_supplements_inl ▸ Set.mem_univ a
    have hb : b ∈ ((SemidirectProduct.inl : _ →* G).range : Set G) *
        (counterexampleH : Set G) :=
      counterexampleH_supplements_inl ▸ Set.mem_univ b
    obtain ⟨_, ⟨n₁, rfl⟩, h₁, hh₁, ha_eq⟩ := Set.mem_mul.mp ha
    obtain ⟨_, ⟨n₂, rfl⟩, h₂, hh₂, hb_eq⟩ := Set.mem_mul.mp hb
    refine ⟨n₂ * n₁⁻¹, ?_⟩
    change QuotientGroup.mk (SemidirectProduct.inl (n₂ * n₁⁻¹) * a) = QuotientGroup.mk b
    rw [QuotientGroup.eq, ← ha_eq, ← hb_eq]
    have hdiff : (SemidirectProduct.inl (n₂ * n₁⁻¹) * (SemidirectProduct.inl n₁ * h₁))⁻¹ *
        (SemidirectProduct.inl n₂ * h₂) = h₁⁻¹ * h₂ := by
      rw [map_mul, map_inv]
      group
    rw [hdiff]
    exact counterexampleH.mul_mem (counterexampleH.inv_mem hh₁) hh₂
  have hsyl : ∀ p : ℕ, p.Prime →
      ∃ (P : Sylow p (DihedralGroup 3)) (ω : Ω),
        ∀ x : P, (SemidirectProduct.inr (x : DihedralGroup 3) : G') • ω = ω := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, g, hg⟩ := counterexampleH_contains_sylow_conjugates p hp
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    let eJ : DihedralGroup 3 ≃* J₀ :=
      MulEquiv.ofBijective (SemidirectProduct.inr.codRestrict J₀ fun d ↦ ⟨d, rfl⟩)
        ⟨fun _ _ h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
          fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
    let P : Sylow p (DihedralGroup 3) :=
      S.comapOfInjective eJ.toMonoidHom eJ.injective (by
        rw [show eJ.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr eJ.surjective]
        exact le_top)
    refine ⟨P, QuotientGroup.mk g⁻¹, fun x ↦ ?_⟩
    change QuotientGroup.mk (SemidirectProduct.inr (x : DihedralGroup 3) * g⁻¹) =
      QuotientGroup.mk g⁻¹
    rw [QuotientGroup.eq]
    have hdiff : (SemidirectProduct.inr (x : DihedralGroup 3) * g⁻¹)⁻¹ * g⁻¹ =
        ConjAct.toConjAct g • (SemidirectProduct.inr (x : DihedralGroup 3)⁻¹ : G) := by
      simp [ConjAct.smul_def, mul_assoc]
    rw [hdiff]
    have hxS : eJ x⁻¹ ∈ (S : Subgroup J₀) := by
      rw [map_inv]
      exact (S : Subgroup J₀).inv_mem x.2
    have hmem_map : (SemidirectProduct.inr (x : DihedralGroup 3)⁻¹ : G) ∈
        (S : Subgroup J₀).map J₀.subtype :=
      ⟨eJ x⁻¹, hxS, rfl⟩
    exact hg (Subgroup.smul_mem_pointwise_smul _ _ _ hmem_map)
  obtain ⟨ω, hω⟩ := @hclaim (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3)) Ω
    _ _ _ _ _ heisAction isSupersolvable_counterexampleG ⟨QuotientGroup.mk 1⟩ hactΩ
    htrans hsyl
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ω
  refine counterexampleH_not_contains_conj_J₀ ⟨g⁻¹, ?_⟩
  rintro y hy
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, map_inv, inv_inv] at hy
  obtain ⟨j, hj⟩ := hy
  have hfix := hω j⁻¹
  change QuotientGroup.mk (SemidirectProduct.inr j⁻¹ * g) = QuotientGroup.mk g at hfix
  rw [QuotientGroup.eq] at hfix
  have hdiff : (SemidirectProduct.inr j⁻¹ * g)⁻¹ * g =
      ConjAct.toConjAct g⁻¹ • (SemidirectProduct.inr j : G) := by
    simp [ConjAct.smul_def, mul_assoc]
  rw [hdiff] at hfix
  simpa [hj, ConjAct.smul_def, mul_assoc] using hfix

end Counterexample

/-! ### 3. Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity witness showing that all standing and local hypotheses of the refuted
supersolvable nilpotent-base claims are simultaneously satisfied on the non-abelian nilpotent group
`HeisenbergGroup (ZMod 3)` (`|N| = 27`), the non-abelian supersolvable group `DihedralGroup 3`
(`|J| = 6`), the supersolvable semidirect product `G = N ⋊ J` (`|G| = 162`), and the nonempty
transitive `N`-set `Ω = G ⧸ counterexampleH` (`|Ω| = 9`). -/
theorem refuted_hypotheses_inhabited :
    ∃ (J N Ω : Type) (_ : Group J) (_ : Finite J) (_ : Group N) (_ : Finite N)
      (_ : Group.IsNilpotent N) (act : MulDistribMulAction J N),
      @Group.IsSupersolvable (N ⋊[@MulDistribMulAction.toMulAut J N _ _ act] J) _ ∧
      Nonempty Ω ∧
      ∃ (_ : MulAction (N ⋊[@MulDistribMulAction.toMulAut J N _ _ act] J) Ω),
        Nontrivial N ∧ Nontrivial J ∧ ¬ IsMulCommutative N ∧
        Nat.card (N ⋊[@MulDistribMulAction.toMulAut J N _ _ act] J) = 162 ∧
        Nat.card Ω = 9 ∧
        (∀ α β : Ω, ∃ n : N,
          (SemidirectProduct.inl n :
            N ⋊[@MulDistribMulAction.toMulAut J N _ _ act] J) • α = β) ∧
        (∀ p : ℕ, p.Prime →
          ∃ (P : Sylow p J) (ω : Ω),
            ∀ x : P, (SemidirectProduct.inr (x : J) :
              N ⋊[@MulDistribMulAction.toMulAut J N _ _ act] J) • ω = ω) := by
  let _ : MulDistribMulAction (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3)) := heisAction
  let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3
  let G' := TauCeti.HeisenbergGroup (ZMod 3) ⋊[@MulDistribMulAction.toMulAut
    (DihedralGroup 3) (TauCeti.HeisenbergGroup (ZMod 3)) _ _ heisAction] DihedralGroup 3
  have _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hN_nil : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) :=
    (TauCeti.HeisenbergGroup.isPGroup_zmod 3).isNilpotent
  have hN_noncomm : ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) := by
    intro hcomm
    have hmul := congrArg TauCeti.HeisenbergGroup.z
      (hcomm.is_comm.comm (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ⟨0, 1, 0⟩)
    change (1 : ZMod 3) = 0 at hmul
    exact (by decide : (1 : ZMod 3) ≠ 0) hmul
  have hN_nt : Nontrivial (TauCeti.HeisenbergGroup (ZMod 3)) :=
    ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ by
      have hx := congrArg TauCeti.HeisenbergGroup.x h
      change (1 : ZMod 3) = 0 at hx
      exact (by decide : (1 : ZMod 3) ≠ 0) hx⟩⟩
  have hcardG : Nat.card G' = 162 := prop_nil_split_counterexample.2.2.2.2.2.2.2.2.1
  have hcardH : Nat.card counterexampleH = 18 :=
    prop_nil_split_counterexample.2.2.2.2.2.2.2.2.2.1
  have hcardΩ : Nat.card (G ⧸ counterexampleH) = 9 := by
    have hmul : counterexampleH.index * Nat.card counterexampleH = Nat.card G :=
      counterexampleH.index_mul_card
    rw [hcardH, show Nat.card G = 162 from hcardG] at hmul
    rw [← Subgroup.index_eq_card]
    omega
  let hactΩ : MulAction G' (G ⧸ counterexampleH) := (inferInstance : MulAction G _)
  let _ := hactΩ
  have htrans : ∀ α β : G ⧸ counterexampleH, ∃ n : TauCeti.HeisenbergGroup (ZMod 3),
      (SemidirectProduct.inl n : G') • α = β := by
    intro α β
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective α
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective β
    have ha : a ∈ ((SemidirectProduct.inl : _ →* G).range : Set G) *
        (counterexampleH : Set G) :=
      counterexampleH_supplements_inl ▸ Set.mem_univ a
    have hb : b ∈ ((SemidirectProduct.inl : _ →* G).range : Set G) *
        (counterexampleH : Set G) :=
      counterexampleH_supplements_inl ▸ Set.mem_univ b
    obtain ⟨_, ⟨n₁, rfl⟩, h₁, hh₁, ha_eq⟩ := Set.mem_mul.mp ha
    obtain ⟨_, ⟨n₂, rfl⟩, h₂, hh₂, hb_eq⟩ := Set.mem_mul.mp hb
    refine ⟨n₂ * n₁⁻¹, ?_⟩
    change QuotientGroup.mk (SemidirectProduct.inl (n₂ * n₁⁻¹) * a) = QuotientGroup.mk b
    rw [QuotientGroup.eq, ← ha_eq, ← hb_eq]
    have hdiff : (SemidirectProduct.inl (n₂ * n₁⁻¹) * (SemidirectProduct.inl n₁ * h₁))⁻¹ *
        (SemidirectProduct.inl n₂ * h₂) = h₁⁻¹ * h₂ := by
      rw [map_mul, map_inv]
      group
    rw [hdiff]
    exact counterexampleH.mul_mem (counterexampleH.inv_mem hh₁) hh₂
  have hsyl : ∀ p : ℕ, p.Prime →
      ∃ (P : Sylow p (DihedralGroup 3)) (ω : G ⧸ counterexampleH),
        ∀ x : P, (SemidirectProduct.inr (x : DihedralGroup 3) : G') • ω = ω := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨S, g, hg⟩ := counterexampleH_contains_sylow_conjugates p hp
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    let eJ : DihedralGroup 3 ≃* J₀ :=
      MulEquiv.ofBijective (SemidirectProduct.inr.codRestrict J₀ fun d ↦ ⟨d, rfl⟩)
        ⟨fun _ _ h ↦ SemidirectProduct.inr_injective (congrArg Subtype.val h),
          fun ⟨_, d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩⟩
    let P : Sylow p (DihedralGroup 3) :=
      S.comapOfInjective eJ.toMonoidHom eJ.injective (by
        rw [show eJ.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr eJ.surjective]
        exact le_top)
    refine ⟨P, QuotientGroup.mk g⁻¹, fun x ↦ ?_⟩
    change QuotientGroup.mk (SemidirectProduct.inr (x : DihedralGroup 3) * g⁻¹) =
      QuotientGroup.mk g⁻¹
    rw [QuotientGroup.eq]
    have hdiff : (SemidirectProduct.inr (x : DihedralGroup 3) * g⁻¹)⁻¹ * g⁻¹ =
        ConjAct.toConjAct g • (SemidirectProduct.inr (x : DihedralGroup 3)⁻¹ : G) := by
      simp [ConjAct.smul_def, mul_assoc]
    rw [hdiff]
    have hxS : eJ x⁻¹ ∈ (S : Subgroup J₀) := by
      rw [map_inv]
      exact (S : Subgroup J₀).inv_mem x.2
    have hmem_map : (SemidirectProduct.inr (x : DihedralGroup 3)⁻¹ : G) ∈
        (S : Subgroup J₀).map J₀.subtype :=
      ⟨eJ x⁻¹, hxS, rfl⟩
    exact hg (Subgroup.smul_mem_pointwise_smul _ _ _ hmem_map)
  exact ⟨DihedralGroup 3, TauCeti.HeisenbergGroup (ZMod 3), G ⧸ counterexampleH,
    inferInstance, inferInstance, inferInstance, inferInstance, hN_nil, heisAction,
    isSupersolvable_counterexampleG, ⟨QuotientGroup.mk 1⟩, hactΩ,
    hN_nt, inferInstance, hN_noncomm, hcardG, hcardΩ, htrans, hsyl⟩

private theorem heisReflAut_mul_self : heisReflAut * heisReflAut = 1 := by
  apply MulEquiv.ext
  intro a
  ext <;> simp [heisReflAut]

/-- Action of `Multiplicative (ZMod 2)` on `TauCeti.HeisenbergGroup (ZMod 3)` by the reflection
automorphism `heisReflAut`, used for `cor_nil_nonvacuous`. -/
def reflTwoHom :
    Multiplicative (ZMod 2) →* MulAut (TauCeti.HeisenbergGroup (ZMod 3)) where
  toFun m := if m.toAdd = 0 then 1 else heisReflAut
  map_one' := by simp
  map_mul' a b := by
    have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [toAdd_mul]
    rcases hz2 a.toAdd with ha | ha <;> rcases hz2 b.toAdd with hb | hb
    · simp [ha, hb]
    · simp [ha, hb, h10]
    · simp [ha, hb, h10]
    · simp [ha, hb, h10, h11, heisReflAut_mul_self]

/-- Joint non-vacuity witness for `cor_nil` and `lem_nil` on the `54`-element supersolvable split
extension `HeisenbergGroup (ZMod 3) ⋊ Multiplicative (ZMod 2)` over a non-abelian nilpotent
normal subgroup `N₀`, with distinct conjugate complements `J₀ ≠ ConjAct.toConjAct x • J₀`. -/
theorem cor_nil_nonvacuous :
    let G := TauCeti.HeisenbergGroup (ZMod 3) ⋊[reflTwoHom] Multiplicative (ZMod 2)
    let N₀ : Subgroup G := (SemidirectProduct.inl : _ →* G).range
    let J₀ : Subgroup G := (SemidirectProduct.inr : _ →* G).range
    let J₁ : Subgroup G :=
      ConjAct.toConjAct (SemidirectProduct.inl (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) : G) •
        J₀
    Group.IsSupersolvable G ∧ N₀.Normal ∧ Group.IsNilpotent N₀ ∧ ¬ IsMulCommutative N₀ ∧
      N₀.IsComplement' J₀ ∧ N₀.IsComplement' J₁ ∧ J₀ ≠ J₁ ∧
      (∀ p : ℕ, p.Prime →
        ∃ S : Sylow p G, ∀ K₁ K₂ : Subgroup (S : Subgroup G),
          (N₀.subgroupOf (S : Subgroup G)).IsComplement' K₁ →
          (N₀.subgroupOf (S : Subgroup G)).IsComplement' K₂ →
          ∃ g : G, ConjAct.toConjAct g • K₁.map (S : Subgroup G).subtype =
            K₂.map (S : Subgroup G).subtype) ∧
      ∃ g : G, ConjAct.toConjAct g • J₀ = J₁ := by
  intro G N₀ J₀ J₁
  have _ : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hrefl_emb : ∀ (m : Multiplicative (ZMod 2)) (a : TauCeti.HeisenbergGroup (ZMod 3)),
      reflTwoHom m a =
        heisActionHom (if m.toAdd = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0) a := by
    intro m a
    change (if m.toAdd = 0 then (1 : MulAut _) else heisReflAut) a = _
    split_ifs
    · ext <;> simp
    · ext <;> simp [heisActionHom_sr, heisReflAut, heisRotAut]
  let emb : G →* TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3 :=
    { toFun := fun x ↦
        ⟨x.left, if x.right.toAdd = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0⟩
      map_one' := by
        apply SemidirectProduct.ext
        · rfl
        · change DihedralGroup.r 0 = 1
          exact DihedralGroup.one_def.symm
      map_mul' := fun x y ↦ by
        rcases x with ⟨ax, rx⟩
        rcases y with ⟨ay, ry⟩
        apply SemidirectProduct.ext
        · change ax * reflTwoHom rx ay =
            ax * heisActionHom (if rx.toAdd = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0) ay
          rw [hrefl_emb rx ay]
        · dsimp only
          rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, toAdd_mul]
          have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rcases hz2 rx.toAdd with hx | hx <;> rcases hz2 ry.toAdd with hy | hy
          · simp [hx, hy]
          · simp [hx, hy, h10]
          · simp [hx, hy, h10]
          · simp [hx, hy, h10, h11, DihedralGroup.sr_mul_sr] }
  have hemb_inj : Function.Injective emb := by
    intro x y h
    apply SemidirectProduct.ext
    · exact congrArg (SemidirectProduct.left :
        TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3 → _) h
    · have hr := congrArg (SemidirectProduct.right :
        TauCeti.HeisenbergGroup (ZMod 3) ⋊[heisActionHom] DihedralGroup 3 → _) h
      change (if x.right.toAdd = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0) =
        (if y.right.toAdd = 0 then DihedralGroup.r 0 else DihedralGroup.sr 0) at hr
      have hne_rsr : DihedralGroup.r (0 : ZMod 3) ≠ DihedralGroup.sr 0 := by decide
      have hne_srr : DihedralGroup.sr (0 : ZMod 3) ≠ DihedralGroup.r 0 := by decide
      have hz2 : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u = v := by decide
      by_cases hx : x.right.toAdd = 0 <;> by_cases hy : y.right.toAdd = 0 <;>
        simp only [hx, hy, ↓reduceIte] at hr
      · exact Multiplicative.toAdd.injective (hx.trans hy.symm)
      · exact absurd hr hne_rsr
      · exact absurd hr hne_srr
      · exact Multiplicative.toAdd.injective (hz2 _ _ hx hy)
  have hsupG : Group.IsSupersolvable G :=
    @Group.IsSupersolvable.of_injective _ _ _ _ isSupersolvable_counterexampleG emb hemb_inj
  have hN₀_norm : N₀.Normal := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* Multiplicative (ZMod 2)).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hN₀_iso : TauCeti.HeisenbergGroup (ZMod 3) ≃* N₀ :=
    MulEquiv.ofBijective (SemidirectProduct.inl.codRestrict N₀ fun n ↦ ⟨n, rfl⟩)
      ⟨fun _ _ h ↦ SemidirectProduct.inl_injective (congrArg Subtype.val h),
        fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
  have hN₀_nil : Group.IsNilpotent N₀ :=
    Group.nilpotent_of_mulEquiv (hN₀_iso.trans (MulEquiv.refl _))
      (_h := (TauCeti.HeisenbergGroup.isPGroup_zmod 3).isNilpotent)
  have hN₀_noncomm : ¬ IsMulCommutative N₀ := by
    intro hcomm
    let x₁ : N₀ := ⟨SemidirectProduct.inl ⟨1, 0, 0⟩, ⟨⟨1, 0, 0⟩, rfl⟩⟩
    let x₂ : N₀ := ⟨SemidirectProduct.inl ⟨0, 1, 0⟩, ⟨⟨0, 1, 0⟩, rfl⟩⟩
    have hmul := congrArg (fun a : N₀ ↦ (a : G).left.z) (hcomm.is_comm.comm x₁ x₂)
    dsimp only [x₁, x₂] at hmul
    simp only [Subgroup.coe_mul] at hmul
    exact (by decide : (0 + 0 + 1 * 1 : ZMod 3) ≠ 0 + 0 + 0 * 0) hmul
  have hNJ₀ : N₀.IsComplement' J₀ := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro x ⟨⟨n, rfl⟩, ⟨j, hj⟩⟩
      have hn1 : n = 1 := by simpa using congrArg SemidirectProduct.left hj.symm
      subst hn1
      simp
    · ext x
      simp only [Set.mem_univ, iff_true, Set.mem_mul]
      exact ⟨SemidirectProduct.inl x.left, ⟨x.left, rfl⟩,
        SemidirectProduct.inr x.right, ⟨x.right, rfl⟩,
        SemidirectProduct.inl_left_mul_inr_right x⟩
  have hNJ₁ : N₀.IsComplement' J₁ := by
    dsimp only [J₁]
    convert @PaperLib.Subgroup.IsComplement'.conjAct_smul _ _ _ _ hN₀_norm hNJ₀ _
  have hne : J₀ ≠ J₁ := by
    intro heq
    have hmem : ConjAct.toConjAct (SemidirectProduct.inl (⟨0, 1, 0⟩ :
        TauCeti.HeisenbergGroup (ZMod 3)) : G) • SemidirectProduct.inr (Multiplicative.ofAdd 1) ∈
        J₀ := by
      rw [heq]
      exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨_, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    have hl := congrArg (fun x : G ↦ x.left.y) hj
    simp [reflTwoHom, heisReflAut] at hl
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hl.symm
  have hS : ∀ p : ℕ, p.Prime →
      ∃ S : Sylow p G, ∀ K₁ K₂ : Subgroup (S : Subgroup G),
        (N₀.subgroupOf (S : Subgroup G)).IsComplement' K₁ →
        (N₀.subgroupOf (S : Subgroup G)).IsComplement' K₂ →
        ∃ g : G, ConjAct.toConjAct g • K₁.map (S : Subgroup G).subtype =
          K₂.map (S : Subgroup G).subtype := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow p G))
    refine ⟨S, fun K₁ K₂ hK₁ hK₂ ↦ ⟨1, ?_⟩⟩
    rw [map_one, one_smul]
    by_cases hp2 : p = 2
    · subst hp2
      have hNS_bot : N₀.subgroupOf (S : Subgroup G) = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hxS⟩ hxN
        have hx_ord : orderOf x = 1 := by
          have hordS : ∃ k, orderOf x = 2 ^ k := by
            obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp S.isPGroup) ⟨x, hxS⟩
            exact ⟨k, by simpa [Subgroup.orderOf_mk] using hk⟩
          have hordN : orderOf x ∣ 27 := by
            have hcardN : Nat.card N₀ = 27 := by
              rw [← Nat.card_congr hN₀_iso.toEquiv, TauCeti.HeisenbergGroup.card_eq,
                Nat.card_eq_fintype_card, ZMod.card]
              norm_num
            have h1 := orderOf_dvd_natCard (⟨x, Subgroup.mem_subgroupOf.mp hxN⟩ : N₀)
            rwa [Subgroup.orderOf_mk, hcardN] at h1
          obtain ⟨k, hk⟩ := hordS
          rw [hk] at hordN
          have hk0 : k = 0 := by
            by_contra hne0
            have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 hne0
            have : 2 ∣ 27 := h2dvd.trans hordN
            omega
          rw [hk, hk0, pow_zero]
        exact Subtype.ext (orderOf_eq_one_iff.mp hx_ord)
      have hK₁_top : K₁ = ⊤ := by
        rw [hNS_bot] at hK₁
        exact eq_top_iff.mpr fun z _ ↦ by
          have hz := hK₁.mul_eq ▸ Set.mem_univ z
          obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
          rw [Subgroup.mem_bot.mp ha, one_mul]
          exact hb
      have hK₂_top : K₂ = ⊤ := by
        rw [hNS_bot] at hK₂
        exact eq_top_iff.mpr fun z _ ↦ by
          have hz := hK₂.mul_eq ▸ Set.mem_univ z
          obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
          rw [Subgroup.mem_bot.mp ha, one_mul]
          exact hb
      rw [hK₁_top, hK₂_top]
    · have hS_le : (S : Subgroup G) ≤ N₀ := by
        intro x hxS
        have hord_dvd2 : orderOf x.right ∣ 2 := by
          have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
            rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
          have h1 := orderOf_dvd_natCard x.right
          rwa [hcard2] at h1
        obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp S.isPGroup) ⟨x, hxS⟩
        have hord_p : orderOf x.right ∣ p ^ k := by
          have h1 : orderOf x = p ^ k := by simpa [Subgroup.orderOf_mk] using hk
          exact (orderOf_map_dvd (SemidirectProduct.rightHom : G →* _) x).trans (h1 ▸ dvd_rfl)
        have hxr1 : x.right = 1 := by
          have hcop2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
          have hcop : Nat.Coprime 2 (p ^ k) := hcop2p.pow_right k
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord_dvd2 hord_p)
        exact ⟨x.left, SemidirectProduct.ext rfl hxr1.symm⟩
      have hNS_top : N₀.subgroupOf (S : Subgroup G) = ⊤ :=
        eq_top_iff.mpr fun ⟨x, hxS⟩ _ ↦ hS_le hxS
      have hK₁_bot : K₁ = ⊥ := by
        rw [hNS_top] at hK₁
        rw [eq_bot_iff]
        intro z hz
        have hinf : z ∈ (⊤ : Subgroup _) ⊓ K₁ := ⟨trivial, hz⟩
        rwa [hK₁.disjoint.eq_bot] at hinf
      have hK₂_bot : K₂ = ⊥ := by
        rw [hNS_top] at hK₂
        rw [eq_bot_iff]
        intro z hz
        have hinf : z ∈ (⊤ : Subgroup _) ⊓ K₂ := ⟨trivial, hz⟩
        rwa [hK₂.disjoint.eq_bot] at hinf
      rw [hK₁_bot, hK₂_bot]
  exact ⟨hsupG, hN₀_norm, hN₀_nil, hN₀_noncomm, hNJ₀, hNJ₁, hne, hS,
    @cor_nil G _ _ hsupG N₀ hN₀_norm hN₀_nil hS J₀ J₁ hNJ₀ hNJ₁⟩

end NonVacuity

end Papers.arxiv_2308_12286

