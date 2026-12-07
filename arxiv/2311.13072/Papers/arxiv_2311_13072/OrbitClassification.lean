module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v2),
   https://arxiv.org/abs/2311.13072v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2311_13072.SemidirectActions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Orbit Classification of Tile Designs (Section 1.6)

This module formalizes Section 1.6 (together with Example 1.5.5) of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v2`), under
standard Lean axioms:

1. **Stabilizer-conjugacy orbit counts** $\mathcal{O}^R_S(T)$ (`orbitCountByStab`), counting the
   orbits of a finite right $R$-set $T$ whose representatives have right stabilizer subgroup
   conjugate to $S \le R$.
2. **Lemma 1.6.3** (`tiling_orbit_count_depends_only_on_orbitCountByStab`): any two finite right
   $R$-sets of tile designs with equal orbit-count tuples $\mathcal{O}^R_S$ admit an
   $R$-equivariant bijection (`exists_tileEquiv_of_orbitCountEq`), hence induce bijections on
   tilings and equal counts of tilings up to any symmetry group projecting to $R$.
3. **Single-orbit-type configurations and canonical coset witnesses** (`IsSingleOrbitType`,
   `CanonicalOrbitTile`, `isSingleOrbitType_canonicalOrbitTile`), used across Appendix A and B
   enumerations.
4. **Examples 1.5.5 and 1.6.2** (`RectSampleTile`, `rectSampleTile_tilingGraph`,
   `rectSampleTile_orbitCounts`): verification of the 12-tile $D_4$-set, its $3 \times 2$ sample
   tiling graph, and its orbit counts $\mathcal{O}^{D_4}_{D_4} = 2$,
   $\mathcal{O}^{D_4}_{\langle f \rangle} = 1$, $\mathcal{O}^{D_4}_{\langle r^2 \rangle} = 2$,
   $\mathcal{O}^{D_4}_{\langle r^2 f \rangle} = 0$, and $\mathcal{O}^{D_4}_{\mathbbm{1}} = 1$.

## Main declarations

- `Papers.arxiv_2311_13072.SubgroupConjClass`: conjugacy classes $\mathrm{conj}(R)$ of
  subgroups of $R$.
- `Papers.arxiv_2311_13072.orbitCountByStab`: the orbit count $\mathcal{O}^R_S(T)$.
- `Papers.arxiv_2311_13072.exists_tileEquiv_of_orbitCountEq`: $R$-equivariant bijection between
  tile sets with matching stabilizer-conjugacy orbit counts.
- `Papers.arxiv_2311_13072.tiling_orbit_count_depends_only_on_orbitCountByStab`: Lemma 1.6.3.
- `Papers.arxiv_2311_13072.IsSingleOrbitType`, `Papers.arxiv_2311_13072.CanonicalOrbitTile`:
  single-orbit-type predicate and canonical coset $R$-set witness.
- `Papers.arxiv_2311_13072.RectSampleTile`,
  `Papers.arxiv_2311_13072.rectSampleTile_tilingGraph`,
  `Papers.arxiv_2311_13072.rectSampleTile_orbitCounts`: Examples 1.5.5 and 1.6.2.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v2`):
  - Section 1.5, Example 1.5.5 (`main.tex:478-518`): `RectSampleTile`,
    `rectSampleTile_tilingGraph`.
  - Section 1.6 (`main.tex:612-684`): `SubgroupConjClass`, `orbitStabClass`, `orbitCountByStab`,
    `rectSampleTile_orbitCounts`, `tiling_orbit_count_depends_only_on_orbitCountByStab`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

open scoped Pointwise

/-! ### 1.6 Classifying Sets of Tile Designs by Stabilizer Conjugacy Class -/

/-- The set $\mathrm{conj}(R)$ of conjugacy classes of subgroups of a group $R$. -/
abbrev SubgroupConjClass (R : Type*) [Group R] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct R) (Subgroup R)

/-- Map a subgroup $S \le R$ to its conjugacy class $[S] \in \mathrm{conj}(R)$. -/
def toSubgroupConjClass {R : Type*} [Group R] (S : Subgroup R) : SubgroupConjClass R :=
  Quotient.mk'' S

/-- Membership in a conjugate subgroup under the `ConjAct` action. -/
theorem mem_conjAct_smul_subgroup_iff {R : Type*} [Group R] (g : R) (S : Subgroup R) (h : R) :
    h ∈ ConjAct.toConjAct g • S ↔ ∃ x ∈ S, g * x * g⁻¹ = h := by
  change h ∈ S.map (MulAut.conj g).toMonoidHom ↔ _
  simp [Subgroup.mem_map, MulAut.conj_apply]

/-- The conjugacy class of `rightStabilizer R d` is invariant along an $R$-orbit. -/
theorem toSubgroupConjClass_rightStabilizer_smul {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    (d : T) (g : R) :
    toSubgroupConjClass (rightStabilizer R (MulOpposite.op g • d)) =
      toSubgroupConjClass (rightStabilizer R d) := by
  apply Quotient.sound
  refine ⟨ConjAct.toConjAct g⁻¹, ?_⟩
  change (ConjAct.toConjAct g⁻¹) • rightStabilizer R d =
    rightStabilizer R (MulOpposite.op g • d)
  rw [rightStabilizer_op_smul]
  ext h
  rw [mem_conjAct_smul_subgroup_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_map]
    exact ⟨x, hx, by simp⟩
  · intro hh
    change h ∈ (rightStabilizer R d).map (MulAut.conj g⁻¹).toMonoidHom at hh
    rw [Subgroup.mem_map] at hh
    rcases hh with ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩

/-- The well-defined conjugacy class of the stabilizer of any representative of an $R$-orbit in
`T`. -/
def orbitStabClass {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T] :
    MulAction.orbitRel.Quotient Rᵐᵒᵖ T → SubgroupConjClass R :=
  Quotient.lift (fun d ↦ toSubgroupConjClass (rightStabilizer R d)) fun d₁ d₂ h ↦ by
    rcases h with ⟨g, rfl⟩
    exact toSubgroupConjClass_rightStabilizer_smul d₂ g.unop

@[simp]
theorem orbitStabClass_mk {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T] (d : T) :
    orbitStabClass (Quotient.mk'' d : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) =
      toSubgroupConjClass (rightStabilizer R d) := rfl

/-- The number $\mathcal{O}^R_S(T)$ of $R$-orbits in $T$ whose representatives have right
stabilizer subgroup conjugate to $S \le R$. -/
noncomputable def orbitCountByStab (R : Type*) [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T]
    (S : Subgroup R) : ℕ :=
  Nat.card {ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T // orbitStabClass ω = toSubgroupConjClass S}

theorem orbitCountByStab_def (R : Type*) [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T]
    (S : Subgroup R) :
    orbitCountByStab R T S =
      Nat.card {ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T //
        orbitStabClass ω = toSubgroupConjClass S} := rfl

/-- `orbitCountByStab R T S` depends on $S$ only through its subgroup conjugacy class. -/
theorem orbitCountByStab_congr {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    {S₁ S₂ : Subgroup R} (h : toSubgroupConjClass S₁ = toSubgroupConjClass S₂) :
    orbitCountByStab R T S₁ = orbitCountByStab R T S₂ := by
  rw [orbitCountByStab_def, orbitCountByStab_def, h]

/-- An explicit $R$-equivariant bijection between two right $R$-orbits whose chosen representatives
have conjugate stabilizers, bundled with its equivariance proof. -/
private theorem exists_equiv_orbit_of_conj_stab {R T T' : Type*} [Group R]
    [MulAction Rᵐᵒᵖ T] [MulAction Rᵐᵒᵖ T']
    (d : T) (d' : T') (hconj : toSubgroupConjClass (rightStabilizer R d) =
      toSubgroupConjClass (rightStabilizer R d')) :
    ∃ e : MulAction.orbit Rᵐᵒᵖ d ≃ MulAction.orbit Rᵐᵒᵖ d',
      ∀ (r : Rᵐᵒᵖ) (x : MulAction.orbit Rᵐᵒᵖ d), e (r • x) = r • e x := by
  have hrel : ∃ c : ConjAct R, c • rightStabilizer R d' = rightStabilizer R d :=
    Quotient.exact hconj
  rcases hrel with ⟨c, hc⟩
  let g : R := ConjAct.ofConjAct c
  have hstab : rightStabilizer R (MulOpposite.op g⁻¹ • d') = rightStabilizer R d := by
    rw [rightStabilizer_op_smul, inv_inv, ← hc]
    ext h
    have hc' : c • rightStabilizer R d' = ConjAct.toConjAct g • rightStabilizer R d' := rfl
    rw [hc', mem_conjAct_smul_subgroup_iff]
    change h ∈ (rightStabilizer R d').map (MulAut.conj g).toMonoidHom ↔ _
    simp [Subgroup.mem_map, MulAut.conj_apply]
  let d'' : T' := MulOpposite.op g⁻¹ • d'
  have hmem : d'' ∈ MulAction.orbit Rᵐᵒᵖ d' := ⟨MulOpposite.op g⁻¹, rfl⟩
  have horbEq : MulAction.orbit Rᵐᵒᵖ d'' = MulAction.orbit Rᵐᵒᵖ d' :=
    MulAction.orbit_eq_iff.mpr hmem
  have hstabOp : MulAction.stabilizer Rᵐᵒᵖ d = MulAction.stabilizer Rᵐᵒᵖ d'' := by
    ext x
    change x.unop ∈ rightStabilizer R d ↔ x.unop ∈ rightStabilizer R d''
    exact hstab.symm ▸ Iff.rfl
  let e1 : MulAction.orbit Rᵐᵒᵖ d ≃ Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d :=
    MulAction.orbitEquivQuotientStabilizer Rᵐᵒᵖ d
  let e2 : MulAction.orbit Rᵐᵒᵖ d'' ≃ Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d'' :=
    MulAction.orbitEquivQuotientStabilizer Rᵐᵒᵖ d''
  let eMid : (Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d) ≃
      (Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d'') :=
    { toFun := Quotient.lift (fun a : Rᵐᵒᵖ ↦ (a : Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d''))
        fun a b hab ↦ by
          apply QuotientGroup.eq.mpr
          rw [← hstabOp]
          exact QuotientGroup.eq.mp (Quotient.sound hab)
      invFun := Quotient.lift (fun a : Rᵐᵒᵖ ↦ (a : Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d))
        fun a b hab ↦ by
          apply QuotientGroup.eq.mpr
          rw [hstabOp]
          exact QuotientGroup.eq.mp (Quotient.sound hab)
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  let eCast : MulAction.orbit Rᵐᵒᵖ d'' ≃ MulAction.orbit Rᵐᵒᵖ d' :=
    { toFun := fun x ↦ ⟨x.1, horbEq ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, horbEq.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : MulAction.orbit Rᵐᵒᵖ d ≃ MulAction.orbit Rᵐᵒᵖ d' :=
    (e1.trans eMid).trans (e2.symm.trans eCast)
  refine ⟨e, fun r x ↦ ?_⟩
  rcases x with ⟨y, s, rfl⟩
  have h1 : ∀ a : Rᵐᵒᵖ, e1 ⟨a • d, a, rfl⟩ = (a : Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d) := by
    intro a
    apply e1.symm.injective
    rw [e1.symm_apply_apply]
    apply Subtype.ext
    exact MulAction.orbitEquivQuotientStabilizer_symm_apply Rᵐᵒᵖ d a
  have h2 : ∀ a : Rᵐᵒᵖ, (e2.symm (a : Rᵐᵒᵖ ⧸ MulAction.stabilizer Rᵐᵒᵖ d'') : T') = a • d'' :=
    fun a ↦ MulAction.orbitEquivQuotientStabilizer_symm_apply Rᵐᵒᵖ d'' a
  have he_apply : ∀ a : Rᵐᵒᵖ, (e ⟨a • d, a, rfl⟩ : T') = a • d'' := by
    intro a
    change (e2.symm (eMid (e1 ⟨a • d, a, rfl⟩)) : T') = a • d''
    rw [h1 a]
    exact h2 a
  apply Subtype.ext
  have hlhs : (r • (⟨s • d, s, rfl⟩ : MulAction.orbit Rᵐᵒᵖ d)) =
      ⟨(r * s) • d, r * s, rfl⟩ := by
    apply Subtype.ext
    exact (mul_smul r s d).symm
  rw [hlhs, he_apply (r * s)]
  change (r * s) • d'' = r • (e ⟨s • d, s, rfl⟩ : T')
  rw [he_apply s, mul_smul]

/-- Any two finite right $R$-sets with equal stabilizer-conjugacy orbit counts $\mathcal{O}^R_S$
admit an $R$-equivariant bijection `T ≃ T'`. -/
theorem exists_tileEquiv_of_orbitCountEq {R T T' : Type*} [Group R] [Finite T] [Finite T']
    [MulAction Rᵐᵒᵖ T] [MulAction Rᵐᵒᵖ T']
    (h : ∀ S : Subgroup R, orbitCountByStab R T S = orbitCountByStab R T' S) :
    ∃ e : T ≃ T', ∀ (r : Rᵐᵒᵖ) (t : T), e (r • t) = r • e t := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype T' := Fintype.ofFinite T'
  have hfiber : ∀ C : SubgroupConjClass R,
      Nonempty ({ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T // orbitStabClass ω = C} ≃
        {ω' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T' // orbitStabClass ω' = C}) := by
    intro C
    refine Quotient.inductionOn' C fun S ↦ ?_
    have hEq := h S
    unfold orbitCountByStab toSubgroupConjClass at hEq
    exact ⟨Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hEq)⟩
  let eClass (C : SubgroupConjClass R) := (hfiber C).some
  have hcast_symm : ∀ {C₁ C₂ : SubgroupConjClass R} (hC : C₁ = C₂)
      (x : {ω' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T' // orbitStabClass ω' = C₁}),
      ((eClass C₁).symm x).1 = ((eClass C₂).symm ⟨x.1, x.2.trans hC⟩).1 := by
    rintro C _ rfl ⟨_, _⟩; rfl
  have hcast_fwd : ∀ {C₁ C₂ : SubgroupConjClass R} (hC : C₁ = C₂)
      (x : {ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T // orbitStabClass ω = C₁}),
      (eClass C₁ x).1 = (eClass C₂ ⟨x.1, x.2.trans hC⟩).1 := by
    rintro C _ rfl ⟨_, _⟩; rfl
  let eOrb : MulAction.orbitRel.Quotient Rᵐᵒᵖ T ≃ MulAction.orbitRel.Quotient Rᵐᵒᵖ T' :=
    { toFun := fun ω ↦ (eClass (orbitStabClass ω) ⟨ω, rfl⟩).1
      invFun := fun ω' ↦ ((eClass (orbitStabClass ω')).symm ⟨ω', rfl⟩).1
      left_inv := fun ω ↦ by
        let x := eClass (orbitStabClass ω) ⟨ω, rfl⟩
        change ((eClass (orbitStabClass x.1)).symm ⟨x.1, rfl⟩).1 = ω
        rw [hcast_symm x.2 ⟨x.1, rfl⟩]
        have hx : (⟨x.1, rfl.trans x.2⟩ :
            {ω' // orbitStabClass ω' = orbitStabClass ω}) = x := Subtype.ext rfl
        rw [hx, Equiv.symm_apply_apply]
      right_inv := fun ω' ↦ by
        let x := (eClass (orbitStabClass ω')).symm ⟨ω', rfl⟩
        change (eClass (orbitStabClass x.1) ⟨x.1, rfl⟩).1 = ω'
        rw [hcast_fwd x.2 ⟨x.1, rfl⟩]
        have hx : (⟨x.1, rfl.trans x.2⟩ :
            {ω // orbitStabClass ω = orbitStabClass ω'}) = x := Subtype.ext rfl
        rw [hx, Equiv.apply_symm_apply] }
  have hOrbStab : ∀ ω, orbitStabClass (eOrb ω) = orbitStabClass ω :=
    fun ω ↦ (eClass (orbitStabClass ω) ⟨ω, rfl⟩).2
  have hEach : ∀ ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T,
      ∃ e : MulAction.orbit Rᵐᵒᵖ ω.out ≃ MulAction.orbit Rᵐᵒᵖ (eOrb ω).out,
        ∀ (r : Rᵐᵒᵖ) (x : MulAction.orbit Rᵐᵒᵖ ω.out), e (r • x) = r • e x := fun ω ↦
    exists_equiv_orbit_of_conj_stab ω.out (eOrb ω).out (by
      have h1 : orbitStabClass (Quotient.mk'' ω.out : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) =
          orbitStabClass ω := by rw [Quotient.out_eq']
      have h2 : orbitStabClass (Quotient.mk'' (eOrb ω).out : MulAction.orbitRel.Quotient Rᵐᵒᵖ T') =
          orbitStabClass (eOrb ω) := by rw [Quotient.out_eq']
      rw [← orbitStabClass_mk, ← orbitStabClass_mk, h1, h2, hOrbStab])
  let eEach (ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) := Classical.choose (hEach ω)
  have heEach (ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) :
      ∀ (r : Rᵐᵒᵖ) (x : MulAction.orbit Rᵐᵒᵖ ω.out), eEach ω (r • x) = r • eEach ω x :=
    Classical.choose_spec (hEach ω)
  have hmemOrbT : ∀ t : T,
      t ∈ MulAction.orbit Rᵐᵒᵖ (Quotient.mk'' t : MulAction.orbitRel.Quotient Rᵐᵒᵖ T).out :=
    fun t ↦ by
      have hrel : (MulAction.orbitRel Rᵐᵒᵖ T) t
          (Quotient.mk'' t : MulAction.orbitRel.Quotient Rᵐᵒᵖ T).out :=
        Quotient.exact (Quotient.out_eq' (Quotient.mk'' t)).symm
      exact hrel
  have hmemOrbT' : ∀ t' : T',
      t' ∈ MulAction.orbit Rᵐᵒᵖ (Quotient.mk'' t' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T').out :=
    fun t' ↦ by
      have hrel : (MulAction.orbitRel Rᵐᵒᵖ T') t'
          (Quotient.mk'' t' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T').out :=
        Quotient.exact (Quotient.out_eq' (Quotient.mk'' t')).symm
      exact hrel
  let decompT : T ≃
      (ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) × MulAction.orbit Rᵐᵒᵖ ω.out :=
    { toFun := fun t ↦ ⟨Quotient.mk'' t, ⟨t, hmemOrbT t⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨ω, ⟨t, ht⟩⟩ ↦ by
        have hq : (Quotient.mk'' t : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) = ω := by
          rw [← Quotient.out_eq' ω]; exact Quotient.sound ht
        subst hq; rfl }
  let decompT' : T' ≃
      (ω' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T') × MulAction.orbit Rᵐᵒᵖ ω'.out :=
    { toFun := fun t' ↦ ⟨Quotient.mk'' t', ⟨t', hmemOrbT' t'⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨ω', ⟨t', ht'⟩⟩ ↦ by
        have hq : (Quotient.mk'' t' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T') = ω' := by
          rw [← Quotient.out_eq' ω']; exact Quotient.sound ht'
        subst hq; rfl }
  let eSigma :
      ((ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) × MulAction.orbit Rᵐᵒᵖ ω.out) ≃
      ((ω' : MulAction.orbitRel.Quotient Rᵐᵒᵖ T') × MulAction.orbit Rᵐᵒᵖ ω'.out) :=
    Equiv.sigmaCongr eOrb eEach
  let e : T ≃ T' := (decompT.trans eSigma).trans decompT'.symm
  refine ⟨e, fun r t ↦ ?_⟩
  let ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T := Quotient.mk'' t
  have hq : (Quotient.mk'' (r • t) : MulAction.orbitRel.Quotient Rᵐᵒᵖ T) = ω :=
    Quotient.sound ⟨r, rfl⟩
  have hcast : ∀ {ω₁ ω₂ : MulAction.orbitRel.Quotient Rᵐᵒᵖ T} (hω : ω₁ = ω₂)
      (x : MulAction.orbit Rᵐᵒᵖ ω₁.out),
      (eEach ω₁ x : T') = (eEach ω₂ ⟨x.1, hω ▸ x.2⟩ : T') := by
    rintro ω₁ _ rfl ⟨_, _⟩; rfl
  change (eEach (Quotient.mk'' (r • t)) ⟨r • t, hmemOrbT (r • t)⟩ : T') =
    r • (eEach ω ⟨t, hmemOrbT t⟩ : T')
  rw [hcast hq]
  have hmem : (⟨r • t, hq ▸ hmemOrbT (r • t)⟩ : MulAction.orbit Rᵐᵒᵖ ω.out) =
      r • (⟨t, hmemOrbT t⟩ : MulAction.orbit Rᵐᵒᵖ ω.out) :=
    Subtype.ext rfl
  rw [hmem, heEach ω r]
  rfl

/-- For any symmetry group $G$ acting on `Cell n m` with projection $\pi : G \to R$ into $R$, if
two finite right $R$-sets of tile designs $T, T'$ have the same orbit-count tuple
$\mathcal{O}^R_S$, then there is a $G$-equivariant bijection between tilings `Tiling n m T` and
`Tiling n m T'`, and in particular the number of tilings up to $G$ is equal. -/
theorem tiling_orbit_count_depends_only_on_orbitCountByStab
    {n m : ℕ} {G R T T' : Type*} [Group G] [Group R] [Finite T] [Finite T']
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] [MulAction Rᵐᵒᵖ T']
    (π : G →* R)
    (h : ∀ S : Subgroup R, orbitCountByStab R T S = orbitCountByStab R T' S) :
    (∃ e : Tiling n m T ≃ Tiling n m T',
      ∀ (s : Gᵐᵒᵖ) (F : Tiling n m T),
        e ((mkTilingRightMulAction π).smul s F) = (mkTilingRightMulAction π).smul s (e F)) ∧
      Nat.card (@MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)) =
        Nat.card (@MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T') _
          (mkTilingRightMulAction π)) := by
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T') := mkTilingRightMulAction π
  rcases exists_tileEquiv_of_orbitCountEq h with ⟨eT, heT⟩
  let eTiling : Tiling n m T ≃ Tiling n m T' :=
    { toFun := fun F c ↦ eT (F c)
      invFun := fun F' c ↦ eT.symm (F' c)
      left_inv := fun F ↦ funext fun c ↦ eT.symm_apply_apply (F c)
      right_inv := fun F' ↦ funext fun c ↦ eT.apply_symm_apply (F' c) }
  have heTiling : ∀ (s : Gᵐᵒᵖ) (F : Tiling n m T), eTiling (s • F) = s • eTiling F := by
    intro s F
    funext c
    change eT (MulOpposite.op (π s.unop) • F (MulOpposite.op s.unop⁻¹ • c)) =
      MulOpposite.op (π s.unop) • eT (F (MulOpposite.op s.unop⁻¹ • c))
    exact heT (MulOpposite.op (π s.unop)) _
  have heTiling_symm : ∀ (s : Gᵐᵒᵖ) (F' : Tiling n m T'),
      eTiling.symm (s • F') = s • eTiling.symm F' := by
    intro s F'
    apply eTiling.injective
    rw [eTiling.apply_symm_apply, heTiling, eTiling.apply_symm_apply]
  refine ⟨⟨eTiling, heTiling⟩, ?_⟩
  let eQ : MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T) ≃
      MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T') :=
    { toFun := Quotient.lift (fun F ↦ Quotient.mk'' (eTiling F)) fun F₁ F₂ ⟨s, hs⟩ ↦ by
        apply Quotient.sound
        refine ⟨s, ?_⟩
        change s • eTiling F₂ = eTiling F₁
        rw [← heTiling]
        exact congrArg eTiling hs
      invFun := Quotient.lift (fun F' ↦ Quotient.mk'' (eTiling.symm F')) fun F₁ F₂ ⟨s, hs⟩ ↦ by
        apply Quotient.sound
        refine ⟨s, ?_⟩
        change s • eTiling.symm F₂ = eTiling.symm F₁
        rw [← heTiling_symm]
        exact congrArg eTiling.symm hs
      left_inv := fun q ↦ Quotient.inductionOn' q fun F ↦ by
        change Quotient.mk'' (eTiling.symm (eTiling F)) = Quotient.mk'' F
        rw [eTiling.symm_apply_apply]
      right_inv := fun q ↦ Quotient.inductionOn' q fun F' ↦ by
        change Quotient.mk'' (eTiling (eTiling.symm F')) = Quotient.mk'' F'
        rw [eTiling.apply_symm_apply] }
  exact Nat.card_congr eQ

/-! ### Single-Orbit-Type Tile Sets and Canonical Coset Witnesses -/

/-- Predicate asserting that a right $R$-set $T$ of tile designs consists of $k$ orbits with
stabilizer subgroup conjugate to $S_0 \le R$ and zero orbits of any other stabilizer conjugacy
class: $\mathcal{O}^R_{S_0}(T) = k$ and $\mathcal{O}^R_S(T) = 0$ for $[S] \ne [S_0]$. -/
def IsSingleOrbitType (R : Type*) [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T]
    (S₀ : Subgroup R) (k : ℕ) : Prop :=
  orbitCountByStab R T S₀ = k ∧
    ∀ S : Subgroup R, toSubgroupConjClass S ≠ toSubgroupConjClass S₀ → orbitCountByStab R T S = 0

theorem isSingleOrbitType_def (R : Type*) [Group R] (T : Type*) [MulAction Rᵐᵒᵖ T]
    (S₀ : Subgroup R) (k : ℕ) :
    IsSingleOrbitType R T S₀ k ↔
      orbitCountByStab R T S₀ = k ∧
        ∀ S : Subgroup R, toSubgroupConjClass S ≠ toSubgroupConjClass S₀ →
          orbitCountByStab R T S = 0 := Iff.rfl

/-- Canonical right $R$-set witnessing `IsSingleOrbitType R · S₀ k`, realized as $k$ copies of the
coset space $R^{\mathrm{op}} / S_0^{\mathrm{op}}$. -/
def CanonicalOrbitTile (R : Type*) [Group R] (S₀ : Subgroup R) (k : ℕ) : Type _ :=
  Fin k × (Rᵐᵒᵖ ⧸ S₀.op)

/-- Right `MulAction` of `R` on `CanonicalOrbitTile R S₀ k`. -/
instance instMulActionCanonicalOrbitTile (R : Type*) [Group R] (S₀ : Subgroup R) (k : ℕ) :
    MulAction Rᵐᵒᵖ (CanonicalOrbitTile R S₀ k) where
  smul g p := (p.1, g • p.2)
  one_smul p := Prod.ext rfl (one_smul _ p.2)
  mul_smul g₁ g₂ p := Prod.ext rfl (mul_smul g₁ g₂ p.2)

/-- Finiteness of `CanonicalOrbitTile R S₀ k` whenever `R` is finite. -/
instance instFiniteCanonicalOrbitTile (R : Type*) [Group R] [Finite R] (S₀ : Subgroup R)
    (k : ℕ) : Finite (CanonicalOrbitTile R S₀ k) := by
  have : Finite Rᵐᵒᵖ := Finite.of_equiv R MulOpposite.opEquiv
  have : Finite (Rᵐᵒᵖ ⧸ S₀.op) := Quotient.finite (QuotientGroup.leftRel S₀.op)
  exact inferInstanceAs (Finite (Fin k × (Rᵐᵒᵖ ⧸ S₀.op)))

/-- Every single-orbit-type specification `IsSingleOrbitType R · S₀ k` is inhabited by
`CanonicalOrbitTile R S₀ k`. -/
theorem isSingleOrbitType_canonicalOrbitTile (R : Type*) [Group R] (S₀ : Subgroup R) (k : ℕ) :
    IsSingleOrbitType R (CanonicalOrbitTile R S₀ k) S₀ k := by
  let oneQ : Rᵐᵒᵖ ⧸ S₀.op := ((1 : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op)
  let base (i : Fin k) : CanonicalOrbitTile R S₀ k := (i, oneQ)
  have hbase_stab (i : Fin k) : rightStabilizer R (base i) = S₀ := by
    ext r; rw [mem_rightStabilizer_iff]
    change (i, ((MulOpposite.op r * 1 : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op)) = (i, oneQ) ↔ r ∈ S₀
    rw [Prod.mk.injEq, and_iff_right rfl, mul_one, QuotientGroup.eq]
    change ((MulOpposite.op r)⁻¹ * 1).unop ∈ S₀ ↔ r ∈ S₀
    rw [mul_one, MulOpposite.unop_inv, inv_mem_iff, MulOpposite.unop_op]
  let eOrb : MulAction.orbitRel.Quotient Rᵐᵒᵖ (CanonicalOrbitTile R S₀ k) ≃ Fin k :=
    { toFun := Quotient.lift (fun p : CanonicalOrbitTile R S₀ k ↦ p.1)
        fun _ _ ⟨_, hg⟩ ↦ (Prod.mk.inj hg).1.symm
      invFun := fun i ↦ Quotient.mk'' (base i)
      left_inv := fun q ↦ Quotient.inductionOn' q fun ⟨i, x⟩ ↦
        QuotientGroup.induction_on x fun a ↦ Quotient.sound ⟨a⁻¹, Prod.ext rfl <| by
          change ((a⁻¹ * a : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op) = oneQ; rw [inv_mul_cancel]⟩
      right_inv := fun _ ↦ rfl }
  have hclass (ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ (CanonicalOrbitTile R S₀ k)) :
      orbitStabClass ω = toSubgroupConjClass S₀ := by
    rw [← eOrb.symm_apply_apply ω]
    change orbitStabClass (Quotient.mk'' (base (eOrb ω))) = toSubgroupConjClass S₀
    rw [orbitStabClass_mk, hbase_stab]
  refine ⟨?_, fun S hne ↦ ?_⟩
  · change Nat.card {ω // orbitStabClass ω = toSubgroupConjClass S₀} = k
    rw [Nat.card_congr ((Equiv.subtypeUnivEquiv hclass).trans eOrb), Nat.card_fin]
  · change Nat.card {ω // orbitStabClass ω = toSubgroupConjClass S} = 0
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨ω, hω⟩ ↦ hne (hω.symm.trans (hclass ω))⟩)

/-- Any right $R$-set $T$ satisfying `IsSingleOrbitType R T S₀ k` has the same stabilizer-conjugacy
orbit counts $\mathcal{O}^R_S$ for all $S \le R$ as `CanonicalOrbitTile R S₀ k`. -/
theorem orbitCountByStab_eq_canonicalOrbitTile {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    {S₀ : Subgroup R} {k : ℕ} (hT : IsSingleOrbitType R T S₀ k) (S : Subgroup R) :
    orbitCountByStab R T S = orbitCountByStab R (CanonicalOrbitTile R S₀ k) S := by
  have hCan := isSingleOrbitType_canonicalOrbitTile R S₀ k
  by_cases hS : toSubgroupConjClass S = toSubgroupConjClass S₀
  · rw [orbitCountByStab_congr hS, orbitCountByStab_congr hS, hT.1, hCan.1]
  · rw [hT.2 S hS, hCan.2 S hS]

/-- Reduction of tiling orbit counts from any `IsSingleOrbitType R T S₀ k` tile set to
`CanonicalOrbitTile R S₀ k`. -/
theorem card_tiling_quotient_eq_canonicalOrbitTile
    {n m : ℕ} {G R T : Type*} [Group G] [Group R] [Finite R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T]
    (π : G →* R) {S₀ : Subgroup R} {k : ℕ} (hT : IsSingleOrbitType R T S₀ k) :
    Nat.card (@MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π)) =
      Nat.card (@MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m (CanonicalOrbitTile R S₀ k)) _
        (mkTilingRightMulAction π)) :=
  (tiling_orbit_count_depends_only_on_orbitCountByStab π
    (orbitCountByStab_eq_canonicalOrbitTile hT)).2

/-! ### Worked 12-Tile $D_4$-Set, Sample $3 \times 2$ Tiling, and Orbit Classification -/

/-- The 12-element right $D_4$-set of tile designs consisting of two $D_4$-fixed designs
(`solid`, `vert`), one $\langle f \rangle$-orbit (`up`, `down`), two $\langle r^2 \rangle$-orbits
(`rrA0`/`rrA1` and `rrB0`/`rrB1`), and one free $D_4$-orbit (`nw`, `ne`, `sw`, `se`). -/
inductive RectSampleTile : Type
  | solid | vert
  | up | down
  | rrA0 | rrA1 | rrB0 | rrB1
  | nw | ne | sw | se
  deriving DecidableEq

/-- Finite instance for `RectSampleTile`. -/
instance instFintypeRectSampleTile : Fintype RectSampleTile where
  elems := {.solid, .vert, .up, .down, .rrA0, .rrA1, .rrB0, .rrB1, .nw, .ne, .sw, .se}
  complete := fun t ↦ by cases t <;> simp

/-- Right action of `rectDihedral` ($D_4$) on `RectSampleTile`. -/
def rectSampleAct (g : rectDihedral) (t : RectSampleTile) : RectSampleTile :=
  match g.1 with
  | .r i => match Fin.val i with
    | 2 => match t with
      | .solid => .solid | .vert => .vert
      | .up => .down | .down => .up
      | .rrA0 => .rrA0 | .rrA1 => .rrA1 | .rrB0 => .rrB0 | .rrB1 => .rrB1
      | .nw => .se | .ne => .sw | .sw => .ne | .se => .nw
    | _ => t
  | .sr i => match Fin.val i with
    | 2 => match t with
      | .solid => .solid | .vert => .vert
      | .up => .down | .down => .up
      | .rrA0 => .rrA1 | .rrA1 => .rrA0 | .rrB0 => .rrB1 | .rrB1 => .rrB0
      | .nw => .sw | .ne => .se | .sw => .nw | .se => .ne
    | _ => match t with
      | .solid => .solid | .vert => .vert
      | .up => .up | .down => .down
      | .rrA0 => .rrA1 | .rrA1 => .rrA0 | .rrB0 => .rrB1 | .rrB1 => .rrB0
      | .nw => .ne | .ne => .nw | .sw => .se | .se => .sw

/-- Right `MulAction` of `rectDihedral` ($D_4$) on `RectSampleTile`. -/
instance instMulActionRectSampleTile : MulAction rectDihedralᵐᵒᵖ RectSampleTile where
  smul g t := rectSampleAct g.unop t
  one_smul t := by
    change rectSampleAct 1 t = t
    cases t <;> simp only [rectSampleAct, Subgroup.coe_one, DihedralGroup.one_def]
  mul_smul g₁ g₂ t := by
    change rectSampleAct (g₂.unop * g₁.unop) t = rectSampleAct g₁.unop (rectSampleAct g₂.unop t)
    rcases rectDihedral_cases g₂.unop with h2 | h2 | h2 | h2 <;>
      rcases rectDihedral_cases g₁.unop with h1 | h1 | h1 | h1 <;>
      rw [h1, h2] <;>
      (simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
         rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
         rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self]
       cases t <;>
         simp only [rectSampleAct, Subgroup.coe_one, DihedralGroup.one_def, rectRot180_def,
           rectFlipH_def, rectFlipV_def, rot180_def, flipH_def, flipV_def] <;> rfl)

/-- The worked $3 \times 2$ sample tiling assigning `solid` to $(0, 0)$ and $(2, 1)$, `vert` to
$(0, 1)$, `se` to $(1, 0)$, `up` to $(1, 1)$, and `down` to $(2, 0)$. -/
def rectSampleTiling : Tiling 3 2 RectSampleTile := fun (x, y) ↦
  match x.val, y.val with
  | 0, 0 => .solid
  | 0, 1 => .vert
  | 1, 0 => .se
  | 1, 1 => .up
  | 2, 0 => .down
  | _, _ => .solid

/-- The tiling graph of `rectSampleTiling` on the $3 \times 2$ grid consists of the six tiles
$((0, 0), \mathrm{solid})$, $((0, 1), \mathrm{vert})$, $((1, 0), \mathrm{se})$,
$((1, 1), \mathrm{up})$, $((2, 0), \mathrm{down})$, and $((2, 1), \mathrm{solid})$. -/
theorem rectSampleTile_tilingGraph :
    tilingGraph rectSampleTiling =
      {((0, 0), .solid), ((0, 1), .vert), ((1, 0), .se),
       ((1, 1), .up), ((2, 0), .down), ((2, 1), .solid)} := by
  ext ⟨⟨x, y⟩, d⟩
  rw [mem_tilingGraph_iff]
  fin_cases x <;> fin_cases y <;> cases d <;> decide

/-- The 12-tile $D_4$-set `RectSampleTile` has stabilizer-conjugacy orbit counts
$\mathcal{O}^{D_4}_{D_4} = 2$, $\mathcal{O}^{D_4}_{\langle f \rangle} = 1$,
$\mathcal{O}^{D_4}_{\langle r^2 \rangle} = 2$, $\mathcal{O}^{D_4}_{\langle r^2 f \rangle} = 0$,
and $\mathcal{O}^{D_4}_{\mathbbm{1}} = 1$. -/
theorem rectSampleTile_orbitCounts :
    orbitCountByStab rectDihedral RectSampleTile ⊤ = 2 ∧
    orbitCountByStab rectDihedral RectSampleTile (Subgroup.zpowers rectFlipH) = 1 ∧
    orbitCountByStab rectDihedral RectSampleTile (Subgroup.zpowers rectRot180) = 2 ∧
    orbitCountByStab rectDihedral RectSampleTile (Subgroup.zpowers rectFlipV) = 0 ∧
    orbitCountByStab rectDihedral RectSampleTile ⊥ = 1 := by
  classical
  have hcomm : ∀ a b : rectDihedral, a * b = b * a := fun a b ↦ by
    rcases rectDihedral_cases a with rfl | rfl | rfl | rfl <;>
      rcases rectDihedral_cases b with rfl | rfl | rfl | rfl <;> simp
  have hconj_eq : ∀ S₁ S₂ : Subgroup rectDihedral,
      toSubgroupConjClass S₁ = toSubgroupConjClass S₂ ↔ S₁ = S₂ := fun S₁ S₂ ↦ by
    constructor
    · intro h
      rcases Quotient.exact h with ⟨c, hc⟩
      rw [← hc]
      ext x
      change x ∈ c • S₂ ↔ x ∈ S₂
      have hc' : c • S₂ = (ConjAct.toConjAct (ConjAct.ofConjAct c)) • S₂ := rfl
      rw [hc', mem_conjAct_smul_subgroup_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hcomm (ConjAct.ofConjAct c) y, mul_assoc, mul_inv_cancel, mul_one]
      · intro hx
        exact ⟨x, hx, by rw [hcomm (ConjAct.ofConjAct c) x, mul_assoc, mul_inv_cancel, mul_one]⟩
    · rintro rfl; rfl
  let reps : Fin 6 → RectSampleTile
    | 0 => .solid | 1 => .vert | 2 => .up | 3 => .rrA0 | 4 => .rrB0 | 5 => .nw
  let idx : RectSampleTile → Fin 6
    | .solid => 0 | .vert => 1
    | .up | .down => 2
    | .rrA0 | .rrA1 => 3
    | .rrB0 | .rrB1 => 4
    | .nw | .ne | .sw | .se => 5
  have hidx_smul : ∀ (g : rectDihedral) (t : RectSampleTile),
      idx (MulOpposite.op g • t) = idx t := fun g t ↦ by
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · rw [MulOpposite.op_one, one_smul]
    · cases t <;> rfl
    · cases t <;> rfl
    · cases t <;> rfl
  have hrep_orb : ∀ t : RectSampleTile,
      (MulAction.orbitRel rectDihedralᵐᵒᵖ RectSampleTile) t (reps (idx t)) := fun t ↦ by
    cases t
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨MulOpposite.op rectRot180, rfl⟩
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨MulOpposite.op rectFlipH, rfl⟩
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨MulOpposite.op rectFlipH, rfl⟩
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨MulOpposite.op rectFlipH, rfl⟩
    · exact ⟨MulOpposite.op rectFlipV, rfl⟩
    · exact ⟨MulOpposite.op rectRot180, rfl⟩
  let eOrb : MulAction.orbitRel.Quotient rectDihedralᵐᵒᵖ RectSampleTile ≃ Fin 6 :=
    { toFun := Quotient.lift idx fun t₁ t₂ ⟨g, hg⟩ ↦ by rw [← hg]; exact hidx_smul g.unop t₂
      invFun := fun i ↦ Quotient.mk'' (reps i)
      left_inv := fun q ↦ Quotient.inductionOn' q fun t ↦ (Quotient.sound (hrep_orb t)).symm
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hmem_zpow : ∀ {x y : rectDihedral}, x ∈ Subgroup.zpowers y →
      y ^ 2 = 1 → x = 1 ∨ x = y := by
    rintro x y ⟨k, rfl⟩ hsq
    change y ^ k = 1 ∨ y ^ k = y
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [show m + m = 2 * m by omega, zpow_mul, zpow_ofNat, hsq, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]
  have hne_1_rr : (1 : rectDihedral) ≠ rectRot180 := fun h ↦ by
    have h' : (1 : DihedralGroup 4) = rot180 := congrArg Subtype.val h
    rw [DihedralGroup.one_def] at h'
    exact absurd h' (by decide)
  have hne_1_f : (1 : rectDihedral) ≠ rectFlipH := fun h ↦ by
    have h' : (1 : DihedralGroup 4) = flipH := congrArg Subtype.val h
    rw [DihedralGroup.one_def] at h'
    exact absurd h' (by decide)
  have hne_1_fv : (1 : rectDihedral) ≠ rectFlipV := fun h ↦ by
    have h' : (1 : DihedralGroup 4) = flipV := congrArg Subtype.val h
    rw [DihedralGroup.one_def] at h'
    exact absurd h' (by decide)
  have hne_rr_f : rectRot180 ≠ rectFlipH := fun h ↦
    absurd (congrArg Subtype.val h) (by decide)
  have hne_rr_fv : rectRot180 ≠ rectFlipV := fun h ↦
    absurd (congrArg Subtype.val h) (by decide)
  have hne_f_fv : rectFlipH ≠ rectFlipV := fun h ↦
    absurd (congrArg Subtype.val h) (by decide)
  have hstab_solid : rightStabilizer rectDihedral RectSampleTile.solid = ⊤ := by
    ext g; simp only [mem_rightStabilizer_iff, Subgroup.mem_top, iff_true]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · rw [MulOpposite.op_one, one_smul]
    · rfl
    · rfl
    · rfl
  have hstab_vert : rightStabilizer rectDihedral RectSampleTile.vert = ⊤ := by
    ext g; simp only [mem_rightStabilizer_iff, Subgroup.mem_top, iff_true]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · rw [MulOpposite.op_one, one_smul]
    · rfl
    · rfl
    · rfl
  have hstab_up : rightStabilizer rectDihedral RectSampleTile.up =
      Subgroup.zpowers rectFlipH := by
    ext g
    simp only [mem_rightStabilizer_iff]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ Subgroup.one_mem _, fun _ ↦ by rw [MulOpposite.op_one, one_smul]⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectFlipH_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_rr
        · exact absurd h0 hne_rr_f⟩
    · exact ⟨fun _ ↦ Subgroup.mem_zpowers _, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectFlipH_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_fv
        · exact absurd h0.symm hne_f_fv⟩
  have hstab_rrA0 : rightStabilizer rectDihedral RectSampleTile.rrA0 =
      Subgroup.zpowers rectRot180 := by
    ext g
    simp only [mem_rightStabilizer_iff]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ Subgroup.one_mem _, fun _ ↦ by rw [MulOpposite.op_one, one_smul]⟩
    · exact ⟨fun _ ↦ Subgroup.mem_zpowers _, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_f
        · exact absurd h0.symm hne_rr_f⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_fv
        · exact absurd h0.symm hne_rr_fv⟩
  have hstab_rrB0 : rightStabilizer rectDihedral RectSampleTile.rrB0 =
      Subgroup.zpowers rectRot180 := by
    ext g
    simp only [mem_rightStabilizer_iff]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ Subgroup.one_mem _, fun _ ↦ by rw [MulOpposite.op_one, one_smul]⟩
    · exact ⟨fun _ ↦ Subgroup.mem_zpowers _, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_f
        · exact absurd h0.symm hne_rr_f⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by
        rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
        · exact absurd h0.symm hne_1_fv
        · exact absurd h0.symm hne_rr_fv⟩
  have hstab_nw : rightStabilizer rectDihedral RectSampleTile.nw = ⊥ := by
    ext g
    simp only [mem_rightStabilizer_iff, Subgroup.mem_bot]
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by rw [MulOpposite.op_one, one_smul]⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm hne_1_rr⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm hne_1_f⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm hne_1_fv⟩
  have hcard : ∀ S : Subgroup rectDihedral,
      orbitCountByStab rectDihedral RectSampleTile S =
        (Finset.univ.filter fun i : Fin 6 ↦
          rightStabilizer rectDihedral (reps i) = S).card := fun S ↦ by
    unfold orbitCountByStab
    rw [Nat.card_eq_fintype_card]
    let eSub : {ω : MulAction.orbitRel.Quotient rectDihedralᵐᵒᵖ RectSampleTile //
        orbitStabClass ω = toSubgroupConjClass S} ≃
        {i : Fin 6 // rightStabilizer rectDihedral (reps i) = S} :=
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨eOrb ω, by
          have h1 : orbitStabClass (eOrb.symm (eOrb ω)) = toSubgroupConjClass S := by
            rwa [eOrb.symm_apply_apply]
          exact (hconj_eq _ _).mp h1⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨eOrb.symm i, by
          change toSubgroupConjClass (rightStabilizer rectDihedral (reps i)) =
            toSubgroupConjClass S
          rw [hi]⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (eOrb.symm_apply_apply ω)
        right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (eOrb.apply_symm_apply i) }
    rw [Fintype.card_congr eSub, Fintype.card_subtype]
  have hne : ∀ {A B : Subgroup rectDihedral}, (∃ g, g ∈ A ∧ g ∉ B) → A ≠ B := by
    rintro A B ⟨g, hgA, hgB⟩ h; exact hgB (h ▸ hgA)
  have htop_ne_f : (⊤ : Subgroup rectDihedral) ≠ Subgroup.zpowers rectFlipH :=
    hne ⟨rectRot180, trivial, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectFlipH_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_rr
      · exact absurd h0 hne_rr_f⟩
  have htop_ne_rr : (⊤ : Subgroup rectDihedral) ≠ Subgroup.zpowers rectRot180 :=
    hne ⟨rectFlipH, trivial, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_f
      · exact absurd h0.symm hne_rr_f⟩
  have htop_ne_fv : (⊤ : Subgroup rectDihedral) ≠ Subgroup.zpowers rectFlipV :=
    hne ⟨rectFlipH, trivial, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectFlipV_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_f
      · exact absurd h0 hne_f_fv⟩
  have htop_ne_bot : (⊤ : Subgroup rectDihedral) ≠ ⊥ :=
    hne ⟨rectFlipH, trivial, fun h ↦ absurd h.symm hne_1_f⟩
  have hf_ne_rr : Subgroup.zpowers rectFlipH ≠ Subgroup.zpowers rectRot180 :=
    hne ⟨rectFlipH, Subgroup.mem_zpowers _, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectRot180_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_f
      · exact absurd h0.symm hne_rr_f⟩
  have hf_ne_fv : Subgroup.zpowers rectFlipH ≠ Subgroup.zpowers rectFlipV :=
    hne ⟨rectFlipH, Subgroup.mem_zpowers _, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectFlipV_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_f
      · exact absurd h0 hne_f_fv⟩
  have hf_ne_bot : Subgroup.zpowers rectFlipH ≠ ⊥ :=
    hne ⟨rectFlipH, Subgroup.mem_zpowers _, fun h ↦ absurd h.symm hne_1_f⟩
  have hrr_ne_fv : Subgroup.zpowers rectRot180 ≠ Subgroup.zpowers rectFlipV :=
    hne ⟨rectRot180, Subgroup.mem_zpowers _, fun h ↦ by
      rcases hmem_zpow h (by rw [sq, rectFlipV_mul_self]) with h0 | h0
      · exact absurd h0.symm hne_1_rr
      · exact absurd h0 hne_rr_fv⟩
  have hrr_ne_bot : Subgroup.zpowers rectRot180 ≠ ⊥ :=
    hne ⟨rectRot180, Subgroup.mem_zpowers _, fun h ↦ absurd h.symm hne_1_rr⟩
  have hbot_ne_fv : (⊥ : Subgroup rectDihedral) ≠ Subgroup.zpowers rectFlipV :=
    (hne ⟨rectFlipV, Subgroup.mem_zpowers _, fun h ↦ by
      rw [Subgroup.mem_bot] at h; exact absurd h.symm hne_1_fv⟩).symm
  have hsum : ∀ S : Subgroup rectDihedral,
      (Finset.univ.filter fun i : Fin 6 ↦ rightStabilizer rectDihedral (reps i) = S).card =
        (if (⊤ : Subgroup rectDihedral) = S then 1 else 0) +
        (if (⊤ : Subgroup rectDihedral) = S then 1 else 0) +
        (if Subgroup.zpowers rectFlipH = S then 1 else 0) +
        (if Subgroup.zpowers rectRot180 = S then 1 else 0) +
        (if Subgroup.zpowers rectRot180 = S then 1 else 0) +
        (if (⊥ : Subgroup rectDihedral) = S then 1 else 0) := fun S ↦ by
    rw [Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    simp only [Fin.castSucc_zero, Fin.castSucc_mk, Fin.last, reps, hstab_solid,
      hstab_vert, hstab_up, hstab_rrA0, hstab_rrB0, hstab_nw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard, hsum]; simp [htop_ne_f.symm, htop_ne_rr.symm, htop_ne_bot.symm]
  · rw [hcard, hsum]; simp [htop_ne_f, hf_ne_rr.symm, hf_ne_bot.symm]
  · rw [hcard, hsum]; simp [htop_ne_rr, hf_ne_rr, hrr_ne_bot.symm]
  · rw [hcard, hsum]; simp [htop_ne_fv, hf_ne_fv, hrr_ne_fv, hbot_ne_fv]
  · rw [hcard, hsum]; simp [htop_ne_bot, hf_ne_bot, hrr_ne_bot]

end Papers.arxiv_2311_13072
