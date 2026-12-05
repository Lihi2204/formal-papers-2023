module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bonatto, "Two Galois connections for
   left quasigroups", arXiv:2311.14574, https://arxiv.org/abs/2311.14574. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14574.Defs

import Mathlib.Tactic.Group

/-!
# Admissible Subgroups, Orbit Congruences, and Quotient Correspondence

Formalization of Section 1.2 (from Proposition `\ref{pi}` through Lemma
`\ref{image of orbit congruences}`) of Marco Bonatto's *Two Galois connections for left
quasigroups* (`arXiv:2311.14574`, `Galois_3.tex:258-313`).

## Main declarations

- `prop_pi_disRel`, `prop_pi_disUpper`: images of relative and upper displacement groups under
  the quotient maps $\mathrm{LMlt}(Q) \to \mathrm{LMlt}(Q/\alpha)$ and $\pi_\alpha$
  (Proposition `\ref{pi}`).
- `IsAdmissible`, `Admissible`, `Admissible.instCompleteLattice`: the complete lattice
  $\mathcal{N}'(Q)$ of admissible normal subgroups of $\mathrm{LMlt}(Q)$ contained in
  $\mathrm{Dis}(Q)$.
- `orbitCongruence`, `disRelCon`, `disUpperCon`: the orbit congruence $\mathcal{O}_N$ associated
  to an admissible subgroup $N \in \mathcal{N}'(Q)$, membership of $\mathrm{Dis}_\alpha$ and
  $\mathrm{Dis}^\alpha$ in $\mathcal{N}'(Q)$, and the inclusion chain
  $\mathcal{O}_{\mathrm{Dis}_\alpha} \le \mathcal{O}_{\mathrm{Dis}^\alpha} \le \alpha \le
  \mathrm{con}_{\mathrm{Dis}_\alpha} \le \mathrm{con}_{\mathrm{Dis}^\alpha}$.
- `admissibleCorrespondence`: lattice isomorphism between $\{N \in \mathcal{N}'(Q) \mid
  \mathrm{Dis}^\alpha \le N\}$ and $\mathcal{N}'(Q/\alpha)$ via $\pi_\alpha$ (Corollary
  `\ref{iso of lattice 2}`).
- `orbitCongruence_quot_eq`, `cayleySetoid_quot_eq`: behavior of $\mathcal{O}_*$ and
  $\mathrm{con}_*$ under quotient maps (Lemma `\ref{image of orbit congruences}`).

## Source correspondence

- `Galois_3.tex:258-264`: `prop_pi_disRel`, `prop_pi_disUpper`,
  `prop_pi_disRel_subgroupOf`, `prop_pi_disUpper_subgroupOf`.
- `Galois_3.tex:270-278`: `IsAdmissible`, `isAdmissible_iff_disRel_orbit_le`, `Admissible`,
  `orbitCongruence`, `disRelCon`, `disUpperCon`, `orbitCongruence_disRelCon_le_disUpperCon`,
  `orbitCongruence_disUpperCon_le`, `le_cayleySetoid_disRel`,
  `cayleySetoid_disRel_le_disUpper`.
- `Galois_3.tex:279-287`: `admissibleCorrespondence`.
- `Galois_3.tex:290-313`: `orbitCongruence_quot_eq`,
  `cayleySetoid_quot_eq`.
-/

public section

universe u

namespace Papers.arxiv_2311_14574

open FirstOrder FirstOrder.Language

section PropositionPi
variable {Q : Type*} [LeftQuasigroup Q]

/-- `[CP, Proposition 3.2]` (i), `lmlt`-subgroup form: for congruences `α ≤ β`,
$\mathrm{Dis}_{\beta/\alpha} = \pi_\alpha(\mathrm{Dis}_\beta)$ (`Galois_3.tex:261`). -/
theorem prop_pi_disRel {α β : Con Q} (h : α ≤ β) :
    disRel (quotCon h) = (disRel β).map (lmltMap α) := by
  refine le_antisymm ?_ ?_
  · rw [disRel_def, Subgroup.closure_le]
    rintro _ ⟨k', q₁, q₂, hq, rfl⟩
    obtain ⟨k, rfl⟩ := lmltMap_surjective α k'
    obtain ⟨x, rfl⟩ := quotMk_surjective α q₁
    obtain ⟨y, rfl⟩ := quotMk_surjective α q₂
    rw [quotCon_rel] at hq
    refine ⟨k * leftMulGen x * (leftMulGen y)⁻¹ * k⁻¹, mem_disRel_gen k hq, ?_⟩
    simp only [map_mul, map_inv, lmltMap_leftMulGen]
  · rw [Subgroup.map_le_iff_le_comap, disRel_def, Subgroup.closure_le]
    rintro _ ⟨k, x, y, hxy, rfl⟩
    change lmltMap α (k * leftMulGen x * (leftMulGen y)⁻¹ * k⁻¹) ∈ disRel (quotCon h)
    simp only [map_mul, map_inv, lmltMap_leftMulGen]
    exact mem_disRel_gen (lmltMap α k) ((quotCon_rel h x y).mpr hxy)

/-- `[CP, Proposition 3.2]` (i), `dis`-subgroup form (`Galois_3.tex:261`). -/
theorem prop_pi_disRel_subgroupOf {α β : Con Q} (h : α ≤ β) :
    (disRel (quotCon h)).subgroupOf (dis (Quot α)) =
      ((disRel β).subgroupOf (dis Q)).map (disMap α) := by
  ext g'
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, prop_pi_disRel h]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨⟨u, disRel_le_dis _ hu⟩, hu, Subtype.ext heq⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.1, hu, rfl⟩

/-- `[CP, Proposition 3.2]` (ii), `lmlt`-subgroup form: for congruences `α ≤ β`,
$\mathrm{Dis}^{\beta/\alpha} = \pi_\alpha(\mathrm{Dis}^\beta)$ (`Galois_3.tex:262`). -/
theorem prop_pi_disUpper {α β : Con Q} (h : α ≤ β) :
    disUpper (quotCon h).toSetoid = (disUpper β.toSetoid).map (lmltMap α) := by
  ext g'
  simp only [Subgroup.mem_map]
  refine ⟨fun ⟨hg', hact⟩ ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := disMap_surjective α ⟨g', hg'⟩
    have heqg : lmltMap α g.1 = g' := congrArg Subtype.val hg
    refine ⟨g.1, ⟨g.2, fun x ↦ ?_⟩, heqg⟩
    have hq : quotCon h (quotMk α (g.1.1 x)) (quotMk α x) := by
      have := hact (quotMk α x)
      rwa [← heqg, lmltMap_apply_quotMk] at this
    exact (quotCon_rel h (g.1.1 x) x).mp hq
  · rintro ⟨g, ⟨hg, hact⟩, rfl⟩
    refine ⟨lmltMap_mem_dis α hg, fun q ↦ ?_⟩
    induction q using quotInduction with | h x
    exact (quotCon_rel h (g.1 x) x).mpr (hact x)

/-- `[CP, Proposition 3.2]` (ii), `dis`-subgroup form (`Galois_3.tex:262`). -/
theorem prop_pi_disUpper_subgroupOf {α β : Con Q} (h : α ≤ β) :
    (disUpper (quotCon h).toSetoid).subgroupOf (dis (Quot α)) =
      ((disUpper β.toSetoid).subgroupOf (dis Q)).map (disMap α) := by
  ext g'
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, prop_pi_disUpper h]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, heq⟩
    exact ⟨⟨u, hu.1⟩, hu, Subtype.ext heq⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.1, hu, rfl⟩

end PropositionPi

/-! ### Admissible Subgroups and the Complete Lattice `Admissible Q` -/

section AdmissibleSubgroups
variable {Q : Type*} [LeftQuasigroup Q]

/-- A subgroup $N \le \mathrm{LMlt}(Q)$ is admissible (`N ∈ N'(Q)`) if it is normal in
$\mathrm{LMlt}(Q)$, contained in $\mathrm{Dis}(Q)$, and satisfies $\mathcal{O}_N \le
\mathrm{con}_N$ (`Galois_3.tex:271`). -/
@[expose] def IsAdmissible (N : Subgroup (lmlt Q)) : Prop :=
  N.Normal ∧ N ≤ dis Q ∧ orbitSetoid N ≤ cayleySetoid N

theorem isAdmissible_def (N : Subgroup (lmlt Q)) :
    IsAdmissible N = (N.Normal ∧ N ≤ dis Q ∧ orbitSetoid N ≤ cayleySetoid N) := rfl

@[simp, grind =]
theorem isAdmissible_iff {N : Subgroup (lmlt Q)} :
    IsAdmissible N ↔ N.Normal ∧ N ≤ dis Q ∧ orbitSetoid N ≤ cayleySetoid N := Iff.rfl

/-- Equivalent characterization `N'(Q) = {N ◁ LMlt(Q) | Dis_{O_N} ≤ N ≤ Dis(Q)}`
(`Galois_3.tex:272`). -/
theorem isAdmissible_iff_disRel_orbit_le {N : Subgroup (lmlt Q)} :
    IsAdmissible N ↔ N.Normal ∧ disRel (orbitSetoid N) ≤ N ∧ N ≤ dis Q := by
  refine ⟨fun ⟨hnorm, hdis, hoc⟩ ↦ ⟨hnorm, ?_, hdis⟩,
    fun ⟨hnorm, hrel, hdis⟩ ↦ ⟨hnorm, hdis, ?_⟩⟩
  · rw [disRel_def, Subgroup.closure_le]
    rintro _ ⟨k, x, y, hxy, rfl⟩
    exact hnorm.conj_mem _ (hoc hxy) k
  · intro x y hxy
    exact hrel (leftMulGen_mul_inv_mem_disRel hxy)

private def cayleyStabilizerSubgroup (S : Subgroup (lmlt Q)) :
    Subgroup (lmlt Q) where
  carrier := {h : lmlt Q | ∀ y : Q, leftMulGen (h.1 y) * (leftMulGen y)⁻¹ ∈ S}
  one_mem' y := by simp
  mul_mem' {a b} ha hb y := by
    have h1 := ha (b.1 y)
    have h2 := hb y
    have heq : leftMulGen (a.1 (b.1 y)) * (leftMulGen y)⁻¹ =
        (leftMulGen (a.1 (b.1 y)) * (leftMulGen (b.1 y))⁻¹) *
          (leftMulGen (b.1 y) * (leftMulGen y)⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    change leftMulGen (a.1 (b.1 y)) * (leftMulGen y)⁻¹ ∈ S
    rw [heq]
    exact S.mul_mem h1 h2
  inv_mem' {a} ha y := by
    have h1 := S.inv_mem (ha (a⁻¹.1 y))
    have hact : a.1 (a⁻¹.1 y) = y := by
      change (a * a⁻¹).1 y = y
      rw [mul_inv_cancel]; rfl
    rw [hact, mul_inv_rev, inv_inv] at h1
    exact h1

/-- Orbit equivalence relation $\mathcal{O}_N$ for an admissible subgroup $N$ is compatible
with multiplication (`[LTT, Corollary 1.9]`). -/
theorem orbitSetoid_mul_equiv {N : Subgroup (lmlt Q)} (hN : IsAdmissible N)
    {x₁ x₂ y₁ y₂ : Q} (hx : orbitSetoid N x₁ x₂) (hy : orbitSetoid N y₁ y₂) :
    orbitSetoid N (x₁ * y₁) (x₂ * y₂) := by
  rcases hy with ⟨k, hk, rfl⟩
  have h1 : orbitSetoid N (x₁ * k.1 y₂) (x₁ * y₂) := by
    refine ⟨leftMulGen x₁ * k * (leftMulGen x₁)⁻¹, hN.1.conj_mem k hk (leftMulGen x₁), ?_⟩
    change x₁ * k.1 y₂ = x₁ * k.1 (LeftQuasigroup.ldiv x₁ (x₁ * y₂))
    rw [LeftQuasigroup.ldiv_mul_cancel]
  have h2 : orbitSetoid N (x₁ * y₂) (x₂ * y₂) := by
    refine ⟨leftMulGen x₁ * (leftMulGen x₂)⁻¹, hN.2.2 hx, ?_⟩
    change x₁ * y₂ = x₁ * LeftQuasigroup.ldiv x₂ (x₂ * y₂)
    rw [LeftQuasigroup.ldiv_mul_cancel]
  exact (orbitSetoid N).trans h1 h2

/-- Orbit equivalence relation $\mathcal{O}_N$ for an admissible subgroup $N$ is compatible
with left division (`[LTT, Corollary 1.9]`). -/
theorem orbitSetoid_ldiv_equiv {N : Subgroup (lmlt Q)} (hN : IsAdmissible N)
    {x₁ x₂ y₁ y₂ : Q} (hx : orbitSetoid N x₁ x₂) (hy : orbitSetoid N y₁ y₂) :
    orbitSetoid N (LeftQuasigroup.ldiv x₁ y₁) (LeftQuasigroup.ldiv x₂ y₂) := by
  rcases hy with ⟨k, hk, rfl⟩
  have h1 : orbitSetoid N (LeftQuasigroup.ldiv x₁ (k.1 y₂)) (LeftQuasigroup.ldiv x₁ y₂) := by
    refine ⟨(leftMulGen x₁)⁻¹ * k * leftMulGen x₁, by
      simpa only [inv_inv] using hN.1.conj_mem k hk (leftMulGen x₁)⁻¹, ?_⟩
    change LeftQuasigroup.ldiv x₁ (k.1 y₂) =
      LeftQuasigroup.ldiv x₁ (k.1 (x₁ * LeftQuasigroup.ldiv x₁ y₂))
    rw [LeftQuasigroup.mul_ldiv_cancel]
  have h2 : orbitSetoid N (LeftQuasigroup.ldiv x₁ y₂) (LeftQuasigroup.ldiv x₂ y₂) := by
    have hconj : (leftMulGen x₁)⁻¹ * leftMulGen x₂ ∈ N := by
      have hc := hN.1.conj_mem _ (N.inv_mem (hN.2.2 hx)) (leftMulGen x₁)⁻¹
      have heq : (leftMulGen x₁)⁻¹ * (leftMulGen x₁ * (leftMulGen x₂)⁻¹)⁻¹ *
          ((leftMulGen x₁)⁻¹)⁻¹ = (leftMulGen x₁)⁻¹ * leftMulGen x₂ := by
        group
      rwa [heq] at hc
    refine ⟨(leftMulGen x₁)⁻¹ * leftMulGen x₂, hconj, ?_⟩
    change LeftQuasigroup.ldiv x₁ y₂ =
      LeftQuasigroup.ldiv x₁ (x₂ * LeftQuasigroup.ldiv x₂ y₂)
    rw [LeftQuasigroup.mul_ldiv_cancel]
  exact (orbitSetoid N).trans h1 h2

/-- `[LTT, Corollary 1.9]` (admissibility of `disRel α`): for every congruence `α : Con Q`,
`disRel α` is admissible (`Galois_3.tex:274`). -/
theorem isAdmissible_disRel (α : Con Q) : IsAdmissible (disRel α) := by
  refine ⟨disRel_normal α, disRel_le_dis α, fun {x y} hxy ↦ ?_⟩
  rcases hxy with ⟨h, hh, rfl⟩
  have hα : α (h.1 y) y := (disRel_le_disUpper α hh).2 y
  exact leftMulGen_mul_inv_mem_disRel hα

/-- `[LTT, Corollary 1.9]` (admissibility of `disUpper α`): for every congruence `α : Con Q`,
`disUpper α.toSetoid` is admissible (`Galois_3.tex:274`). -/
theorem isAdmissible_disUpper (α : Con Q) : IsAdmissible (disUpper α.toSetoid) := by
  refine ⟨disUpper_normal α, disUpper_le_dis α.toSetoid, fun {x y} hxy ↦ ?_⟩
  rcases hxy with ⟨h, hh, rfl⟩
  exact disRel_le_disUpper α (leftMulGen_mul_inv_mem_disRel (hh.2 y))

/-- The full displacement group `dis Q` is admissible. -/
theorem isAdmissible_dis : IsAdmissible (dis Q) := by
  refine ⟨dis_normal Q, le_rfl, fun {x y} _ ↦ ?_⟩
  exact leftMulGen_mul_inv_mem_disRel trivial

/-- The trivial subgroup `⊥ : Subgroup (lmlt Q)` is admissible. -/
theorem isAdmissible_bot : IsAdmissible (⊥ : Subgroup (lmlt Q)) := by
  refine ⟨Subgroup.normal_bot, bot_le, fun {x y} hxy ↦ ?_⟩
  rw [orbitSetoid_bot] at hxy
  cases hxy
  simp

end AdmissibleSubgroups

/-- Bundled admissible subgroup $N \in \mathcal{N}'(Q)$ (`Galois_3.tex:271`). -/
structure Admissible (Q : Type u) [LeftQuasigroup Q] : Type u where
  /-- Underlying normal subgroup of `lmlt Q` contained in `dis Q`. -/
  toSubgroup : Subgroup (lmlt Q)
  /-- Normality of `toSubgroup` in `lmlt Q`. -/
  normal' : toSubgroup.Normal
  /-- Containment `toSubgroup ≤ dis Q`. -/
  le_dis' : toSubgroup ≤ dis Q
  /-- Admissibility inclusion `orbitSetoid toSubgroup ≤ cayleySetoid toSubgroup`. -/
  orbit_le_cayley' : orbitSetoid toSubgroup ≤ cayleySetoid toSubgroup

namespace Admissible
section Lattice
variable {Q : Type*} [LeftQuasigroup Q]

instance instSetLike : SetLike (Admissible Q) (lmlt Q) where
  coe N := N.toSubgroup
  coe_injective N₁ N₂ h := by
    cases N₁; cases N₂; congr
    exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (Admissible Q) :=
  PartialOrder.lift toSubgroup fun N₁ N₂ h ↦ by
    cases N₁; cases N₂; cases h; rfl

@[ext]
theorem ext {N M : Admissible Q} (h : ∀ g, g ∈ N ↔ g ∈ M) : N = M :=
  SetLike.ext h

theorem toSubgroup_injective : Function.Injective (toSubgroup : Admissible Q → Subgroup (lmlt Q)) :=
  fun N₁ N₂ h ↦ ext fun g ↦ by change g ∈ N₁.toSubgroup ↔ g ∈ N₂.toSubgroup; simp [h]

theorem le_iff_toSubgroup {N M : Admissible Q} : N ≤ M ↔ N.toSubgroup ≤ M.toSubgroup := Iff.rfl

@[simp]
theorem mem_toSubgroup {N : Admissible Q} {g : lmlt Q} : g ∈ N.toSubgroup ↔ g ∈ N := Iff.rfl

theorem isAdmissible (N : Admissible Q) : IsAdmissible N.toSubgroup :=
  ⟨N.normal', N.le_dis', N.orbit_le_cayley'⟩

theorem normal (N : Admissible Q) : N.toSubgroup.Normal := N.normal'

theorem le_dis (N : Admissible Q) : N.toSubgroup ≤ dis Q := N.le_dis'

theorem orbit_le_cayley (N : Admissible Q) : orbitSetoid N.toSubgroup ≤ cayleySetoid N.toSubgroup :=
  N.orbit_le_cayley'

theorem normal_iSup_fam {ι : Sort*} (f : ι → Subgroup (lmlt Q))
    (hf : ∀ i, (f i).Normal) : (⨆ i, f i).Normal where
  conj_mem g hg k := by
    rw [Subgroup.iSup_eq_closure] at hg ⊢
    refine Subgroup.closure_induction
      (p := fun x _ ↦ k * x * k⁻¹ ∈ Subgroup.closure (⋃ i, (f i : Set (lmlt Q))))
      ?_ ?_ ?_ ?_ hg
    · rintro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, (hf i).conj_mem x hi k⟩)
    · simp
    · intro a b _ _ iha ihb
      have heq : k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
      rw [heq]; exact Subgroup.mul_mem _ iha ihb
    · intro a _ iha
      have heq : k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
      rw [heq]; exact Subgroup.inv_mem _ iha

theorem normal_iInf₂_fam (𝒜 : Set (Admissible Q)) :
    (dis Q ⊓ ⨅ N ∈ 𝒜, N.toSubgroup).Normal where
  conj_mem g hg k := by
    rw [Subgroup.mem_inf] at hg ⊢
    refine ⟨(dis_normal Q).conj_mem g hg.1 k, Subgroup.mem_iInf.mpr fun N ↦ ?_⟩
    rw [Subgroup.mem_iInf]
    intro hN
    have hgi := Subgroup.mem_iInf.mp hg.2 N
    rw [Subgroup.mem_iInf] at hgi
    exact N.normal'.conj_mem g (hgi hN) k

instance instTop : Top (Admissible Q) where
  top := ⟨dis Q, isAdmissible_dis.1, isAdmissible_dis.2.1, isAdmissible_dis.2.2⟩

instance instBot : Bot (Admissible Q) where
  bot := ⟨⊥, isAdmissible_bot.1, isAdmissible_bot.2.1, isAdmissible_bot.2.2⟩

instance instInhabited : Inhabited (Admissible Q) := ⟨⊥⟩

instance instMin : Min (Admissible Q) where
  min N M :=
    { toSubgroup := N.toSubgroup ⊓ M.toSubgroup
      normal' := ⟨fun g ⟨h1, h2⟩ k ↦ ⟨N.normal'.conj_mem g h1 k, M.normal'.conj_mem g h2 k⟩⟩
      le_dis' := le_trans inf_le_left N.le_dis'
      orbit_le_cayley' := fun _ _ ⟨h, hh, heq⟩ ↦
        ⟨N.orbit_le_cayley' ⟨h, hh.1, heq⟩, M.orbit_le_cayley' ⟨h, hh.2, heq⟩⟩ }

instance instMax : Max (Admissible Q) where
  max N M :=
    { toSubgroup := N.toSubgroup ⊔ M.toSubgroup
      normal' := by
        rw [sup_eq_iSup]
        refine normal_iSup_fam (fun b ↦ cond b N.toSubgroup M.toSubgroup) ?_
        rintro (_ | _)
        · exact M.normal'
        · exact N.normal'
      le_dis' := sup_le N.le_dis' M.le_dis'
      orbit_le_cayley' := fun _ _ ⟨h, hh, heq⟩ ↦ by
        let S := cayleyStabilizerSubgroup (N.toSubgroup ⊔ M.toSubgroup)
        have hle : N.toSubgroup ⊔ M.toSubgroup ≤ S := by
          refine sup_le ?_ ?_
          · intro g hg y
            exact Subgroup.mem_sup_left (N.orbit_le_cayley' ⟨g, hg, rfl⟩)
          · intro g hg y
            exact Subgroup.mem_sup_right (M.orbit_le_cayley' ⟨g, hg, rfl⟩)
        subst heq
        exact hle hh _ }

instance instInfSet : InfSet (Admissible Q) where
  sInf 𝒜 :=
    { toSubgroup := dis Q ⊓ ⨅ N ∈ 𝒜, N.toSubgroup
      normal' := normal_iInf₂_fam 𝒜
      le_dis' := inf_le_left
      orbit_le_cayley' := fun x y ⟨h, hh, heq⟩ ↦ by
        rw [Subgroup.mem_inf, Subgroup.mem_iInf] at hh
        rw [cayleySetoid_rel, Subgroup.mem_inf, Subgroup.mem_iInf]
        refine ⟨isAdmissible_dis.2.2 ⟨h, hh.1, heq⟩, fun N ↦ ?_⟩
        rw [Subgroup.mem_iInf]
        intro hN
        have hNi := hh.2 N
        rw [Subgroup.mem_iInf] at hNi
        exact N.orbit_le_cayley' ⟨h, hNi hN, heq⟩ }

instance instSupSet : SupSet (Admissible Q) where
  sSup 𝒜 :=
    { toSubgroup := ⨆ N ∈ 𝒜, N.toSubgroup
      normal' := normal_iSup_fam _ fun N ↦ normal_iSup_fam _ fun _ ↦ N.normal'
      le_dis' := iSup₂_le fun N _ ↦ N.le_dis'
      orbit_le_cayley' := fun _ _ ⟨h, hh, heq⟩ ↦ by
        let S := cayleyStabilizerSubgroup (⨆ N ∈ 𝒜, N.toSubgroup)
        have hle : (⨆ N ∈ 𝒜, N.toSubgroup) ≤ S := by
          refine iSup₂_le fun N hN g hg y ↦ ?_
          exact (le_iSup₂ (f := fun M _ ↦ M.toSubgroup) N hN)
            (N.orbit_le_cayley' ⟨g, hg, rfl⟩)
        subst heq
        exact hle hh _ }

@[simp]
theorem toSubgroup_top : (⊤ : Admissible Q).toSubgroup = dis Q := rfl

@[simp]
theorem toSubgroup_bot : (⊥ : Admissible Q).toSubgroup = ⊥ := rfl

@[simp]
theorem toSubgroup_inf (N M : Admissible Q) :
    (N ⊓ M).toSubgroup = N.toSubgroup ⊓ M.toSubgroup := rfl

@[simp]
theorem toSubgroup_sup (N M : Admissible Q) :
    (N ⊔ M).toSubgroup = N.toSubgroup ⊔ M.toSubgroup := rfl

@[simp]
theorem toSubgroup_sInf (𝒜 : Set (Admissible Q)) :
    (sInf 𝒜).toSubgroup = dis Q ⊓ ⨅ N ∈ 𝒜, N.toSubgroup := rfl

@[simp]
theorem toSubgroup_sSup (𝒜 : Set (Admissible Q)) :
    (sSup 𝒜).toSubgroup = ⨆ N ∈ 𝒜, N.toSubgroup := rfl

theorem isLUB_sSup_admissible (𝒜 : Set (Admissible Q)) : IsLUB 𝒜 (sSup 𝒜) := by
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · change N.toSubgroup ≤ (sSup 𝒜).toSubgroup
    rw [toSubgroup_sSup]
    exact le_iSup_of_le N (le_iSup (fun (_ : N ∈ 𝒜) ↦ N.toSubgroup) hN)
  · change (sSup 𝒜).toSubgroup ≤ N.toSubgroup
    rw [toSubgroup_sSup]
    exact iSup_le fun M ↦ iSup_le fun hM ↦ le_iff_toSubgroup.mp (hN hM)

theorem isGLB_sInf_admissible (𝒜 : Set (Admissible Q)) : IsGLB 𝒜 (sInf 𝒜) := by
  refine ⟨fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · change (sInf 𝒜).toSubgroup ≤ N.toSubgroup
    rw [toSubgroup_sInf]
    exact le_trans inf_le_right
      (iInf_le_of_le N (iInf_le (fun (_ : N ∈ 𝒜) ↦ N.toSubgroup) hN))
  · change N.toSubgroup ≤ (sInf 𝒜).toSubgroup
    rw [toSubgroup_sInf]
    exact le_inf N.le_dis'
      (le_iInf fun M ↦ le_iInf fun hM ↦ le_iff_toSubgroup.mp (hN hM))

/-- `[LTT, Lemma 1.7]`: $\mathcal{N}'(Q)$ is a complete sublattice of the lattice of normal
subgroups of $\mathrm{LMlt}(Q)$ contained in $\mathrm{Dis}(Q)$ (`Galois_3.tex:278`). -/
instance instCompleteLattice : CompleteLattice (Admissible Q) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ := le_antisymm
  top := ⊤
  le_top N := N.le_dis'
  bot := ⊥
  bot_le _ _ h := (Subgroup.mem_bot.mp h).symm ▸ Subgroup.one_mem _
  sup := (· ⊔ ·)
  le_sup_left N M := show N.toSubgroup ≤ N.toSubgroup ⊔ M.toSubgroup from le_sup_left
  le_sup_right N M := show M.toSubgroup ≤ N.toSubgroup ⊔ M.toSubgroup from le_sup_right
  sup_le N₁ N₂ N h₁ h₂ :=
    show N₁.toSubgroup ⊔ N₂.toSubgroup ≤ N.toSubgroup from sup_le h₁ h₂
  inf := (· ⊓ ·)
  inf_le_left N M := show N.toSubgroup ⊓ M.toSubgroup ≤ N.toSubgroup from inf_le_left
  inf_le_right N M := show N.toSubgroup ⊓ M.toSubgroup ≤ M.toSubgroup from inf_le_right
  le_inf N N₁ N₂ h₁ h₂ :=
    show N.toSubgroup ≤ N₁.toSubgroup ⊓ N₂.toSubgroup from le_inf h₁ h₂
  sSup := sSup
  isLUB_sSup := isLUB_sSup_admissible
  sInf := sInf
  isGLB_sInf := isGLB_sInf_admissible

@[simp]
theorem toSubgroup_iSup {ι : Sort*} (f : ι → Admissible Q) :
    (⨆ i, f i).toSubgroup = ⨆ i, (f i).toSubgroup := by
  change (sSup (Set.range f)).toSubgroup = ⨆ i, (f i).toSubgroup
  rw [toSubgroup_sSup]
  refine le_antisymm (iSup₂_le ?_) (iSup_le fun i ↦ le_iSup₂ (f := fun M _ ↦ M.toSubgroup)
    (f i) ⟨i, rfl⟩)
  rintro _ ⟨i, rfl⟩
  exact le_iSup (fun j ↦ (f j).toSubgroup) i

@[simp]
theorem toSubgroup_iInf {ι : Sort*} (f : ι → Admissible Q) :
    (⨅ i, f i).toSubgroup = dis Q ⊓ ⨅ i, (f i).toSubgroup := by
  ext g
  change g ∈ dis Q ⊓ ⨅ N ∈ Set.range f, N.toSubgroup ↔ g ∈ dis Q ⊓ ⨅ i, (f i).toSubgroup
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf]
  refine ⟨fun ⟨hg, h⟩ ↦ ⟨hg, fun i ↦ h (f i) ⟨i, rfl⟩⟩, fun ⟨hg, h⟩ ↦ ⟨hg, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  exact h i

end Lattice
end Admissible

/-! ### Orbit Congruences and the Inclusion Chain -/

section OrbitAndChain
variable {Q : Type*} [LeftQuasigroup Q]

/-- Orbit congruence $\mathcal{O}_N \in \mathrm{Con}(Q)$ associated to $N \in \mathcal{N}'(Q)$
(`[LTT, Corollary 1.9]`, `Galois_3.tex:274`). -/
@[expose] def orbitCongruence (N : Admissible Q) : Con Q :=
  Con.mk' (orbitSetoid N.toSubgroup) (orbitSetoid_mul_equiv N.isAdmissible)
    (orbitSetoid_ldiv_equiv N.isAdmissible)

@[simp, grind =]
theorem orbitCongruence_rel (N : Admissible Q) {x y : Q} :
    orbitCongruence N x y ↔ ∃ h ∈ N, x = h.1 y := Iff.rfl

@[simp]
theorem orbitCongruence_toSetoid (N : Admissible Q) :
    (orbitCongruence N).toSetoid = orbitSetoid N.toSubgroup := rfl

theorem orbitCongruence_mono {N M : Admissible Q} (h : N ≤ M) :
    orbitCongruence N ≤ orbitCongruence M :=
  orbitSetoid_mono h

@[simp]
theorem orbitCongruence_bot : orbitCongruence (⊥ : Admissible Q) = ⊥ := by
  ext x y
  rw [orbitCongruence_rel, Congruence.bot_rel]
  refine ⟨?_, fun h ↦ ⟨1, Subgroup.one_mem _, h⟩⟩
  rintro ⟨h, hh, rfl⟩
  rw [← Admissible.mem_toSubgroup, Admissible.toSubgroup_bot, Subgroup.mem_bot] at hh
  subst hh
  rfl

/-- Relative displacement group `disRel α` packaged in `Admissible Q`
(`[LTT, Corollary 1.9]`, `Galois_3.tex:274`). -/
@[expose] def disRelCon (α : Con Q) : Admissible Q where
  toSubgroup := disRel α
  normal' := (isAdmissible_disRel α).1
  le_dis' := (isAdmissible_disRel α).2.1
  orbit_le_cayley' := (isAdmissible_disRel α).2.2

@[simp]
theorem disRelCon_toSubgroup (α : Con Q) : (disRelCon α).toSubgroup = disRel α := rfl

@[simp]
theorem mem_disRelCon_iff {α : Con Q} {h : lmlt Q} : h ∈ disRelCon α ↔ h ∈ disRel α := Iff.rfl

theorem disRelCon_mono {α β : Con Q} (h : α ≤ β) : disRelCon α ≤ disRelCon β :=
  disRel_mono fun _ _ hxy ↦ h hxy

@[simp]
theorem disRelCon_bot : disRelCon (⊥ : Con Q) = ⊥ := by
  ext h
  change h ∈ disRel (⊥ : Con Q) ↔ h ∈ (⊥ : Subgroup (lmlt Q))
  rw [Subgroup.mem_bot]
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh ▸ (disRel (⊥ : Con Q)).one_mem⟩
  rw [disRel_def] at hh
  induction hh using Subgroup.closure_induction with
  | mem u hm =>
    rcases hm with ⟨k, x, y, hxy, rfl⟩
    rw [Congruence.bot_rel] at hxy
    subst hxy
    simp
  | one => rfl
  | mul _ _ _ _ iha ihb => rw [iha, ihb, mul_one]
  | inv _ _ iha => rw [iha, inv_one]

@[simp]
theorem disRelCon_top : disRelCon (⊤ : Con Q) = ⊤ := by
  ext h
  change h ∈ dis Q ↔ h ∈ dis Q
  exact Iff.rfl

/-- Upper displacement group `disUpper α.toSetoid` packaged in `Admissible Q`
(`[LTT, Corollary 1.9]`, `Galois_3.tex:274`). -/
@[expose] def disUpperCon (α : Con Q) : Admissible Q where
  toSubgroup := disUpper α.toSetoid
  normal' := (isAdmissible_disUpper α).1
  le_dis' := (isAdmissible_disUpper α).2.1
  orbit_le_cayley' := (isAdmissible_disUpper α).2.2

@[simp]
theorem disUpperCon_toSubgroup (α : Con Q) :
    (disUpperCon α).toSubgroup = disUpper α.toSetoid := rfl

@[simp]
theorem mem_disUpperCon_iff {α : Con Q} {h : lmlt Q} :
    h ∈ disUpperCon α ↔ h ∈ dis Q ∧ ∀ x : Q, α (h.1 x) x := Iff.rfl

theorem disUpperCon_mono {α β : Con Q} (h : α ≤ β) : disUpperCon α ≤ disUpperCon β :=
  disUpper_mono h

@[simp]
theorem disUpperCon_top : disUpperCon (⊤ : Con Q) = ⊤ := by
  ext h
  change h ∈ disUpper (⊤ : Con Q).toSetoid ↔ h ∈ dis Q
  exact ⟨And.left, fun hd ↦ ⟨hd, fun _ ↦ trivial⟩⟩

theorem disRelCon_le_disUpperCon (α : Con Q) : disRelCon α ≤ disUpperCon α :=
  disRel_le_disUpper α

/-- For every $N \in \mathcal{N}'(Q)$, $N \le \mathrm{Dis}^{\mathcal{O}_N}$
(`[LTT, Corollary 1.9]`, `Galois_3.tex:274`). -/
theorem admissible_le_disUpperCon_orbitCongruence (N : Admissible Q) :
    N ≤ disUpperCon (orbitCongruence N) := by
  intro h hh
  exact ⟨N.le_dis hh, fun x ↦ ⟨h, hh, rfl⟩⟩

/-- Inclusion chain $\mathcal{O}_{\mathrm{Dis}_\alpha} \le \mathcal{O}_{\mathrm{Dis}^\alpha}
\le \alpha \le \mathrm{con}_{\mathrm{Dis}_\alpha} \le \mathrm{con}_{\mathrm{Dis}^\alpha}$
(`Galois_3.tex:275`). -/
theorem orbitCongruence_disRelCon_le_disUpperCon (α : Con Q) :
    orbitCongruence (disRelCon α) ≤ orbitCongruence (disUpperCon α) :=
  orbitCongruence_mono (disRelCon_le_disUpperCon α)

theorem orbitCongruence_disUpperCon_le (α : Con Q) :
    orbitCongruence (disUpperCon α) ≤ α := by
  rintro x y ⟨h, hh, rfl⟩
  exact hh.2 y

theorem orbitCongruence_disRelCon_le (α : Con Q) :
    orbitCongruence (disRelCon α) ≤ α :=
  le_trans (orbitCongruence_disRelCon_le_disUpperCon α) (orbitCongruence_disUpperCon_le α)

theorem le_cayleySetoid_disRel (α : Con Q) : α.toSetoid ≤ cayleySetoid (disRel α) :=
  fun _ _ hxy ↦ leftMulGen_mul_inv_mem_disRel hxy

theorem cayleySetoid_disRel_le_disUpper (α : Con Q) :
    cayleySetoid (disRel α) ≤ cayleySetoid (disUpper α.toSetoid) :=
  cayleySetoid_mono (disRel_le_disUpper α)

theorem le_cayleySetoid_disUpper (α : Con Q) :
    α.toSetoid ≤ cayleySetoid (disUpper α.toSetoid) :=
  le_trans (le_cayleySetoid_disRel α) (cayleySetoid_disRel_le_disUpper α)

end OrbitAndChain

/-! ### Correspondence for Admissible Subgroups (`Cor \ref{iso of lattice 2}`) -/

section AdmissibleCorrespondence
variable {Q : Type*} [LeftQuasigroup Q]

theorem normal_map_lmltMap (α : Con Q) {N : Subgroup (lmlt Q)} (hN : N.Normal) :
    (N.map (lmltMap α)).Normal where
  conj_mem g hg k := by
    obtain ⟨u, hu, rfl⟩ := hg
    obtain ⟨k₀, rfl⟩ := lmltMap_surjective α k
    exact ⟨k₀ * u * k₀⁻¹, hN.conj_mem u hu k₀, by simp only [map_mul, map_inv]⟩

theorem normal_comap_disMap (α : Con Q) {K : Admissible (Quot α)} :
    (((K.toSubgroup.subgroupOf (dis (Quot α))).comap (disMap α)).map (dis Q).subtype).Normal where
  conj_mem g hg k := by
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hconj : k * g₀.1 * k⁻¹ ∈ dis Q := (dis_normal Q).conj_mem g₀.1 g₀.2 k
    refine ⟨⟨k * g₀.1 * k⁻¹, hconj⟩, ?_, rfl⟩
    change (disMap α ⟨k * g₀.1 * k⁻¹, hconj⟩).1 ∈ K.toSubgroup
    have heq : ((disMap α ⟨k * g₀.1 * k⁻¹, hconj⟩ : dis (Quot α)) : lmlt (Quot α)) =
        lmltMap α k * ((disMap α g₀ : dis (Quot α)) : lmlt (Quot α)) * (lmltMap α k)⁻¹ := by
      simp only [coe_disMap, map_mul, map_inv]
    rw [heq]
    exact K.normal.conj_mem _ hg₀ (lmltMap α k)

theorem admissibleForward_le_dis (α : Con Q) (N : Admissible Q) :
    N.toSubgroup.map (lmltMap α) ≤ dis (Quot α) := by
  rintro _ ⟨h, hh, rfl⟩
  exact lmltMap_mem_dis α (N.le_dis hh)

theorem admissibleForward_orbit_le_cayley (α : Con Q) (N : Admissible Q) :
    orbitSetoid (N.toSubgroup.map (lmltMap α)) ≤ cayleySetoid (N.toSubgroup.map (lmltMap α)) := by
  rintro q₁ q₂ ⟨g', ⟨h, hhN, rfl⟩, rfl⟩
  induction q₂ using quotInduction with | h y
  rw [lmltMap_apply_quotMk]
  have hxy : leftMulGen (h.1 y) * (leftMulGen y)⁻¹ ∈ N.toSubgroup :=
    N.orbit_le_cayley ⟨h, hhN, rfl⟩
  refine ⟨leftMulGen (h.1 y) * (leftMulGen y)⁻¹, hxy, ?_⟩
  simp only [map_mul, map_inv, lmltMap_leftMulGen]

theorem admissibleBackward_mem_iff (α : Con Q) (K : Admissible (Quot α)) (h : lmlt Q) :
    h ∈ ((K.toSubgroup.subgroupOf (dis (Quot α))).comap (disMap α)).map (dis Q).subtype ↔
      ∃ hd : h ∈ dis Q, (disMap α ⟨h, hd⟩).1 ∈ K.toSubgroup := by
  simp only [Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
  exact ⟨fun ⟨⟨a, ha⟩, hK, heq⟩ ↦ heq ▸ ⟨ha, hK⟩, fun ⟨ha, hK⟩ ↦ ⟨⟨h, ha⟩, hK, rfl⟩⟩

theorem admissibleBackward_orbit_le_cayley (α : Con Q) (K : Admissible (Quot α)) :
    orbitSetoid
        (((K.toSubgroup.subgroupOf (dis (Quot α))).comap (disMap α)).map (dis Q).subtype) ≤
      cayleySetoid
        (((K.toSubgroup.subgroupOf (dis (Quot α))).comap (disMap α)).map (dis Q).subtype) := by
  rintro x y ⟨h, hh, rfl⟩
  obtain ⟨_, hK⟩ := (admissibleBackward_mem_iff α K h).mp hh
  have hdis : leftMulGen (h.1 y) * (leftMulGen y)⁻¹ ∈ dis Q :=
    leftMulGen_mul_inv_mem_disRel trivial
  refine (admissibleBackward_mem_iff α K _).mpr ⟨hdis, ?_⟩
  have heq : (disMap α ⟨leftMulGen (h.1 y) * (leftMulGen y)⁻¹, hdis⟩).1 =
      leftMulGen (quotMk α (h.1 y)) * (leftMulGen (quotMk α y))⁻¹ := by
    simp only [coe_disMap, map_mul, map_inv, lmltMap_leftMulGen]
  rw [heq]
  exact K.orbit_le_cayley ⟨lmltMap α h, hK, rfl⟩

/-- Forward map of the admissible subgroup correspondence sending $N \ge \mathrm{Dis}^\alpha$ to
$\pi_\alpha(N) \in \mathcal{N}'(Q/\alpha)$. -/
@[expose] def admissibleForward (α : Con Q) (N : {N : Admissible Q // disUpperCon α ≤ N}) :
    Admissible (Quot α) where
  toSubgroup := N.1.toSubgroup.map (lmltMap α)
  normal' := normal_map_lmltMap α N.1.normal
  le_dis' := admissibleForward_le_dis α N.1
  orbit_le_cayley' := admissibleForward_orbit_le_cayley α N.1

/-- Inverse map of the admissible subgroup correspondence pulling back
$K \in \mathcal{N}'(Q/\alpha)$ along $\pi_\alpha$. -/
@[expose] def admissibleBackward (α : Con Q) (K : Admissible (Quot α)) :
    {N : Admissible Q // disUpperCon α ≤ N} :=
  ⟨{ toSubgroup :=
       ((K.toSubgroup.subgroupOf (dis (Quot α))).comap (disMap α)).map (dis Q).subtype
     normal' := normal_comap_disMap α
     le_dis' := fun h hh ↦ ((admissibleBackward_mem_iff α K h).mp hh).1
     orbit_le_cayley' := admissibleBackward_orbit_le_cayley α K },
   fun h hh ↦ (admissibleBackward_mem_iff α K h).mpr ⟨hh.1, by
     have hker : disMap α ⟨h, hh.1⟩ = 1 := (disMap_eq_one_iff α).mpr hh
     rw [hker, Subgroup.coe_one]
     exact K.toSubgroup.one_mem⟩⟩

theorem admissibleForward_left_inv (α : Con Q)
    (N : {N : Admissible Q // disUpperCon α ≤ N}) :
    admissibleBackward α (admissibleForward α N) = N := by
  refine Subtype.ext (Admissible.ext fun h ↦ ?_)
  change h ∈ (((admissibleForward α N).toSubgroup.subgroupOf
      (dis (Quot α))).comap (disMap α)).map (dis Q).subtype ↔ h ∈ N.1.toSubgroup
  rw [admissibleBackward_mem_iff α (admissibleForward α N) h]
  refine ⟨?_, fun hh ↦ ⟨N.1.le_dis hh, ⟨h, hh, rfl⟩⟩⟩
  rintro ⟨hg, u, hu, heq⟩
  have hdis : disMap α ⟨u, N.1.le_dis hu⟩ = disMap α ⟨h, hg⟩ := Subtype.ext heq
  have hker : u⁻¹ * h ∈ disUpper α.toSetoid := by
    have h1 : disMap α (⟨u, N.1.le_dis hu⟩⁻¹ * ⟨h, hg⟩) = 1 := by
      rw [map_mul, map_inv, hdis, inv_mul_cancel]
    exact (disMap_eq_one_iff α).mp h1
  have hmul : u * (u⁻¹ * h) ∈ N.1.toSubgroup := N.1.toSubgroup.mul_mem hu (N.2 hker)
  simpa only [mul_inv_cancel_left] using hmul

theorem admissibleForward_right_inv (α : Con Q) (K : Admissible (Quot α)) :
    admissibleForward α (admissibleBackward α K) = K := by
  refine Admissible.ext fun g' ↦ ?_
  change g' ∈ (admissibleBackward α K).1.toSubgroup.map (lmltMap α) ↔ g' ∈ K.toSubgroup
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hg' ↦ ?_⟩
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨_, hK⟩ := (admissibleBackward_mem_iff α K h).mp hh
    exact hK
  · obtain ⟨h, hh⟩ := disMap_surjective α ⟨g', K.le_dis hg'⟩
    have heqh : lmltMap α h.1 = g' := congrArg Subtype.val hh
    refine ⟨h.1, (admissibleBackward_mem_iff α K h.1).mpr ⟨h.2, ?_⟩, heqh⟩
    change (disMap α h).1 ∈ K.toSubgroup
    rw [hh]
    exact hg'

theorem admissibleForward_map_rel_iff (α : Con Q)
    {N₁ N₂ : {N : Admissible Q // disUpperCon α ≤ N}} :
    admissibleForward α N₁ ≤ admissibleForward α N₂ ↔ N₁ ≤ N₂ := by
  refine ⟨fun h g hg ↦ ?_, fun h x hx ↦ let ⟨g, hg, heq⟩ := hx; ⟨g, h hg, heq⟩⟩
  have himg : lmltMap α g ∈ N₂.1.toSubgroup.map (lmltMap α) := h ⟨g, hg, rfl⟩
  rcases himg with ⟨u, hu, heq⟩
  have hdis : disMap α ⟨u, N₂.1.le_dis hu⟩ = disMap α ⟨g, N₁.1.le_dis hg⟩ := Subtype.ext heq
  have hker : u⁻¹ * g ∈ disUpper α.toSetoid := by
    have h1 : disMap α (⟨u, N₂.1.le_dis hu⟩⁻¹ * ⟨g, N₁.1.le_dis hg⟩) = 1 := by
      rw [map_mul, map_inv, hdis, inv_mul_cancel]
    exact (disMap_eq_one_iff α).mp h1
  have hmul : u * (u⁻¹ * g) ∈ N₂.1.toSubgroup := N₂.1.toSubgroup.mul_mem hu (N₂.2 hker)
  simpa only [mul_inv_cancel_left] using hmul

/-- `[nilpotentleft, Proposition 2.4]`: for `α : Con Q`,
`{N : Admissible Q // disUpperCon α ≤ N}` is order-isomorphic to `Admissible (Quot α)` via
`π_α` (`Galois_3.tex:279-287`). -/
@[expose] def admissibleCorrespondence (α : Con Q) :
    {N : Admissible Q // disUpperCon α ≤ N} ≃o Admissible (Quot α) where
  toFun := admissibleForward α
  invFun := admissibleBackward α
  left_inv := admissibleForward_left_inv α
  right_inv := admissibleForward_right_inv α
  map_rel_iff' := admissibleForward_map_rel_iff α

@[simp]
theorem admissibleCorrespondence_apply_toSubgroup (α : Con Q)
    (N : {N : Admissible Q // disUpperCon α ≤ N}) :
    (admissibleCorrespondence α N).toSubgroup = N.1.toSubgroup.map (lmltMap α) := rfl

theorem admissibleCorrespondence_symm_mem (α : Con Q) (K : Admissible (Quot α)) {h : lmlt Q} :
    h ∈ ((admissibleCorrespondence α).symm K).1 ↔
      ∃ hd : h ∈ dis Q, (disMap α ⟨h, hd⟩).1 ∈ K.toSubgroup :=
  admissibleBackward_mem_iff α K h

end AdmissibleCorrespondence

/-! ### Behavior Under Quotient Maps (`Lem \ref{image of orbit congruences}`) -/

section ImageOfOrbitCongruences
variable {Q : Type*} [LeftQuasigroup Q]

theorem disUpperCon_orbitCongruence_disUpperCon (α : Con Q) :
    disUpperCon (orbitCongruence (disUpperCon α)) = disUpperCon α :=
  le_antisymm (disUpperCon_mono (orbitCongruence_disUpperCon_le α))
    (admissible_le_disUpperCon_orbitCongruence (disUpperCon α))

theorem orbitCongruence_disUpper_le (α : Con Q) {N : Admissible Q} (h : disUpperCon α ≤ N) :
    orbitCongruence (disUpperCon α) ≤ orbitCongruence N :=
  orbitCongruence_mono h

/-- `Lemma \ref{image of orbit congruences}` (i): for `β = O_{Dis^α}` and `Dis^α ≤ N ∈ N'(Q)`,
`O_N / β = O_{π_β(N)}` (`Galois_3.tex:293`). -/
theorem orbitCongruence_quot_eq (α : Con Q) {N : Admissible Q} (h : disUpperCon α ≤ N) :
    quotCon (orbitCongruence_disUpper_le α h) =
      orbitCongruence (admissibleCorrespondence (orbitCongruence (disUpperCon α))
        ⟨N, (disUpperCon_orbitCongruence_disUpperCon α).symm ▸ h⟩) := by
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotCon_rel, orbitCongruence_rel]
  refine ⟨fun ⟨g, hg, heq⟩ ↦ ⟨lmltMap _ g, ?_, by rw [heq]; rfl⟩, ?_⟩
  · rw [← Admissible.mem_toSubgroup, admissibleCorrespondence_apply_toSubgroup]
    exact ⟨g, hg, rfl⟩
  · rintro ⟨k, hk, heq⟩
    rw [← Admissible.mem_toSubgroup, admissibleCorrespondence_apply_toSubgroup,
      Subgroup.mem_map] at hk
    rcases hk with ⟨g, hg, rfl⟩
    rw [lmltMap_apply_quotMk, quotMk_eq_iff, orbitCongruence_rel] at heq
    rcases heq with ⟨k₀, hk₀, hxk⟩
    exact ⟨k₀ * g, N.toSubgroup.mul_mem (h hk₀) hg, hxk⟩

/-- `Lemma \ref{image of orbit congruences}` (ii): for `α : Con Q` and `Dis^α ≤ N ∈ N'(Q)`,
`con_N / α = con_{π_α(N)}` (`Galois_3.tex:294`). -/
theorem cayleySetoid_quot_eq (α : Con Q) {N : Admissible Q} (h : disUpperCon α ≤ N) :
    quotSetoid (le_trans (le_cayleySetoid_disUpper α) (cayleySetoid_mono h)) =
      cayleySetoid (admissibleCorrespondence α ⟨N, h⟩).toSubgroup := by
  ext q₁ q₂
  induction q₁ using quotInduction with | h x
  induction q₂ using quotInduction with | h y
  simp only [quotSetoid_rel, cayleySetoid_rel, admissibleCorrespondence_apply_toSubgroup,
    Subgroup.mem_map]
  refine ⟨fun hxy ↦ ⟨leftMulGen x * (leftMulGen y)⁻¹, hxy, by simp⟩, ?_⟩
  rintro ⟨g, hg, heq⟩
  have heq' : lmltMap α (leftMulGen x * (leftMulGen y)⁻¹) = lmltMap α g := by
    simp only [map_mul, map_inv, lmltMap_leftMulGen]
    exact heq.symm
  have hdis : disMap α ⟨leftMulGen x * (leftMulGen y)⁻¹, leftMulGen_mul_inv_mem_disRel trivial⟩ =
      disMap α ⟨g, N.le_dis hg⟩ := Subtype.ext heq'
  have hker : g⁻¹ * (leftMulGen x * (leftMulGen y)⁻¹) ∈ disUpper α.toSetoid := by
    have h1 : disMap α (⟨g, N.le_dis hg⟩⁻¹ *
        ⟨leftMulGen x * (leftMulGen y)⁻¹, leftMulGen_mul_inv_mem_disRel trivial⟩) = 1 := by
      rw [map_mul, map_inv, hdis, inv_mul_cancel]
    exact (disMap_eq_one_iff α).mp h1
  have hmul := N.toSubgroup.mul_mem hg (h hker)
  simpa only [mul_inv_cancel_left] using hmul

end ImageOfOrbitCongruences

end Papers.arxiv_2311_14574
