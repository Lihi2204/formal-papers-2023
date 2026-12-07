module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail A. Mikheenko,
   Vitaly A. Roman'kov, "Equations over solvable groups", arXiv:2303.13240,
   https://arxiv.org/abs/2303.13240v3, DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.Nonsingular
public import Papers.arxiv_2303_13240.MainTheorem
public import Papers.arxiv_2303_13240.MetabelianWitnesses

/-!
# Discouraging Examples for Metabelian Groups (Proposition 1 and Non-Howie Property)

This module formalizes the discouraging examples and non-Howie results from Section 0
(`lines 250–254`) and Section 1 (`lines 345–553`) of Klyachko–Mikheenko–Roman'kov,
*Equations over solvable groups* (`arXiv:2303.13240`), under standard Lean axioms:

1. **Unimodular metabelian obstruction equation**:
   For elements `a, c : G`, the single-variable equation word
   `x * (a⁻¹ * x⁻¹ * a) * ((a ^ 2)⁻¹ * x * a ^ 2) * c⁻¹` (`metabelianObstructionWord a c`,
   representing $x x^{-a} x^{a^2} = c$) has variable exponent sum `1` and is therefore unimodular
   (hence nonsingular). Whenever `a ^ 6` and `c` belong to `commutator G` and
   `c * (a⁻¹ * c * a) * ((a ^ 3)⁻¹ * c⁻¹ * a ^ 3) * ((a ^ 4)⁻¹ * c⁻¹ * a ^ 4) ≠ 1`, Lemma 1
   (`isMetabelian_conj_prod_eq_one`) prevents the equation from having a solution in any
   metabelian overgroup of `G`.
2. **Proposition 1(a) (finite metabelian witness of order `42`)**:
   Instantiating the obstruction word on `TauCeti.AffineGroup (ZMod 7)` produces a finite
   metabelian group of order `42` and a unimodular single-variable equation with no solution in
   any metabelian overgroup.
3. **Proposition 1(b) (torsion-free metabelian witness solvable in 3-step solvable overgroups)**:
   The central product `TorsionFreeMetabelianWitness` admits the length-3 subnormal series
   `⊤ ⊵ tfWitnessSub1 ⊵ tfWitnessSub2 ⊵ ⊥` with torsion-free abelian quotients
   (`hasTorsionFreeAbelianSubnormalSeries_three_tfWitness`). Consequently, it is torsion-free and
   metabelian, carries a unimodular equation with no solution in any metabelian overgroup, and yet
   every nonsingular system over it is solvable in a 3-step solvable overgroup by the subnormal
   series corollary (`isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries`).
4. **Derived-length separation and parenthetical sharpness remark**:
   `TorsionFreeMetabelianWitness` has derived length `2` and admits a length-3 torsion-free abelian
   subnormal series, yet admits no length-2 abelian subnormal series with torsion-free top quotient
   (`not_hasAbelianSubnormalSeries_two_tfWitness`,
   `not_hasTorsionFreeAbelianSubnormalSeries_two_tfWitness`,
   `derivedLength_lt_min_abelianSubnormalSeries_witness`), since otherwise every nonsingular system
   over it would be solvable in a metabelian overgroup.
5. **Non-Howie property of metabelian groups and strict Howie-subclass witness**:
   In every universe `u`, the variety of metabelian groups is neither a Howie class
   (`not_isHowieClass_isMetabelian`) nor a Howie quasivariety
   (`not_isHowieQuasivariety_isMetabelian`), and `howieSubClass.{0} Group.IsMetabelian` is a
   nonempty strict subclass of metabelian groups containing `Multiplicative ℤ` but not
   `TauCeti.AffineGroup (ZMod 7)` (`howieSubClass_isMetabelian_strict_witness`).

## Main declarations

- `Papers.arxiv_2303_13240.metabelianObstructionWord`,
  `Papers.arxiv_2303_13240.metabelianObstructionWord_def`,
  `Papers.arxiv_2303_13240.eval_metabelianObstructionWord`,
  `Papers.arxiv_2303_13240.exponentSum_metabelianObstructionWord`,
  `Papers.arxiv_2303_13240.isUnimodular_metabelianObstructionWord`,
  `Papers.arxiv_2303_13240.isNonsingular_metabelianObstructionWord`,
  `Papers.arxiv_2303_13240.not_isSolvableInClass_isMetabelian_metabelianObstructionWord`:
  universe-polymorphic unimodular metabelian obstruction equation and nonsolvability criterion in
  metabelian overgroups.
- `Papers.arxiv_2303_13240.exists_finite_metabelian_unimodular_not_solvable`:
  Proposition 1(a) (order-42 finite metabelian witness).
- `Papers.arxiv_2303_13240.hasTorsionFreeAbelianSubnormalSeries_three_tfWitness`,
  `exists_torsionFree_metabelian_unimodular_not_solvable_solvable_in_three_step`:
  Proposition 1(b) (torsion-free metabelian witness with length-3 torsion-free abelian
  subnormal series and 3-step solvable overgroup solvability).
- `Papers.arxiv_2303_13240.not_hasAbelianSubnormalSeries_two_tfWitness`,
  `Papers.arxiv_2303_13240.not_hasTorsionFreeAbelianSubnormalSeries_two_tfWitness`,
  `Papers.arxiv_2303_13240.derivedLength_lt_min_abelianSubnormalSeries_witness`:
  nonexistence of a length-2 abelian (or torsion-free abelian) subnormal series on the torsion-free
  witness and derived-length separation.
- `Papers.arxiv_2303_13240.not_isHowieClass_isMetabelian`,
  `Papers.arxiv_2303_13240.not_isHowieQuasivariety_isMetabelian`,
  `Papers.arxiv_2303_13240.howieSubClass_isMetabelian_strict_witness`:
  universe-polymorphic failure of the Howie-class and Howie-quasivariety properties for metabelian
  groups, plus strict inclusion witness for `howieSubClass.{0} Group.IsMetabelian`.

## Source correspondence

- `RAZR-U-E.TEX`:
  - Section 0 (`lines 250–254`):
    universe-polymorphic `Papers.arxiv_2303_13240.not_isHowieClass_isMetabelian`,
    `Papers.arxiv_2303_13240.not_isHowieQuasivariety_isMetabelian`.
  - Section 0 (`lines 289–291`):
    `Papers.arxiv_2303_13240.not_hasAbelianSubnormalSeries_two_tfWitness`,
    `Papers.arxiv_2303_13240.derivedLength_lt_min_abelianSubnormalSeries_witness`.
  - Section 1, Proposition 1 (`lines 345–370`):
    `Papers.arxiv_2303_13240.metabelianObstructionWord`,
    `Papers.arxiv_2303_13240.isUnimodular_metabelianObstructionWord`,
    `Papers.arxiv_2303_13240.isNonsingular_metabelianObstructionWord`,
    `Papers.arxiv_2303_13240.not_isSolvableInClass_isMetabelian_metabelianObstructionWord`.
  - Section 1, Proposition 1(a) (`lines 345–355`, `408–458`):
    `Papers.arxiv_2303_13240.exists_finite_metabelian_unimodular_not_solvable`.
  - Section 1, Proposition 1(b) (`lines 345–350`, `357–359`, `465–547`):
    `Papers.arxiv_2303_13240.hasTorsionFreeAbelianSubnormalSeries_three_tfWitness`,
    `exists_torsionFree_metabelian_unimodular_not_solvable_solvable_in_three_step`.
  - Section 1, parenthetical remark (`lines 548–552`):
    `Papers.arxiv_2303_13240.not_hasAbelianSubnormalSeries_two_tfWitness`,
    `Papers.arxiv_2303_13240.not_hasTorsionFreeAbelianSubnormalSeries_two_tfWitness`.
  - Section 2, Proposition 2 strict-subclass witness (`lines 595–610`):
    `Papers.arxiv_2303_13240.howieSubClass_isMetabelian_strict_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13240

open Group TauCeti.GroupAlgGeom
open scoped Papers.arxiv_2303_13240

universe u

/-! ### 1. Metabelian Obstruction Equation Word -/

section MetabelianObstructionWord

/-- The single-variable formal equation word
`x * (a⁻¹ * x⁻¹ * a) * ((a ^ 2)⁻¹ * x * a ^ 2) * c⁻¹ ∈ G[{x}]`, representing
`x * (a⁻¹ * x⁻¹ * a) * ((a ^ 2)⁻¹ * x * a ^ 2) = c`. -/
def metabelianObstructionWord {G : Type u} [Group G] (a c : G) : GX G PUnit.{u + 1} :=
  Monoid.Coprod.inr (FreeGroup.of PUnit.unit) *
    (Monoid.Coprod.inl a⁻¹ * (Monoid.Coprod.inr (FreeGroup.of PUnit.unit))⁻¹ *
      Monoid.Coprod.inl a) *
    (Monoid.Coprod.inl (a ^ 2)⁻¹ * Monoid.Coprod.inr (FreeGroup.of PUnit.unit) *
      Monoid.Coprod.inl (a ^ 2)) *
    Monoid.Coprod.inl c⁻¹

/-- Definitional expansion of `Papers.arxiv_2303_13240.metabelianObstructionWord`. -/
theorem metabelianObstructionWord_def {G : Type u} [Group G] (a c : G) :
    metabelianObstructionWord a c =
      Monoid.Coprod.inr (FreeGroup.of PUnit.unit) *
        (Monoid.Coprod.inl a⁻¹ * (Monoid.Coprod.inr (FreeGroup.of PUnit.unit))⁻¹ *
          Monoid.Coprod.inl a) *
        (Monoid.Coprod.inl (a ^ 2)⁻¹ * Monoid.Coprod.inr (FreeGroup.of PUnit.unit) *
          Monoid.Coprod.inl (a ^ 2)) *
        Monoid.Coprod.inl c⁻¹ :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2303_13240.metabelianObstructionWord` under a coefficient
homomorphism `ι : G →* H` and variable assignment `v : PUnit.{u + 1} → H`. -/
@[simp, grind =]
theorem eval_metabelianObstructionWord {G : Type u} {H : Type*} [Group G] [Group H]
    (ι : G →* H) (v : PUnit.{u + 1} → H) (a c : G) :
    eval ι v (metabelianObstructionWord a c) =
      v PUnit.unit * ((ι a)⁻¹ * (v PUnit.unit)⁻¹ * ι a) *
        ((ι a ^ 2)⁻¹ * v PUnit.unit * ι a ^ 2) * (ι c)⁻¹ := by
  simp [metabelianObstructionWord_def]

/-- The unknown `PUnit.unit` appears with net exponent sum `1` in
`Papers.arxiv_2303_13240.metabelianObstructionWord a c`. -/
@[simp, grind =]
theorem exponentSum_metabelianObstructionWord {G : Type u} [Group G] (a c : G) :
    exponentSum (metabelianObstructionWord a c) PUnit.unit = 1 := by
  simp [metabelianObstructionWord_def]

/-- The single-equation system `fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c` is
unimodular. -/
theorem isUnimodular_metabelianObstructionWord {G : Type u} [Group G] (a c : G) :
    IsUnimodular (fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c) :=
  (isUnimodular_singleton_iff _).mpr (Or.inl (exponentSum_metabelianObstructionWord a c))

/-- The single-equation system `fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c` is
nonsingular. -/
theorem isNonsingular_metabelianObstructionWord {G : Type u} [Group G] (a c : G) :
    IsNonsingular (fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c) :=
  (isUnimodular_metabelianObstructionWord a c).isNonsingular

/-- If `a ^ 6` and `c` lie in `commutator G` and the metabelian obstruction product at `(c, a)` is
nontrivial, then `metabelianObstructionWord a c = 1` has no solution in any metabelian overgroup
of `G`. -/
theorem not_isSolvableInClass_isMetabelian_metabelianObstructionWord
    {G : Type u} [Group G] {a c : G}
    (ha6 : a ^ 6 ∈ commutator G) (hc : c ∈ commutator G)
    (hobs : c * (a⁻¹ * c * a) * ((a ^ 3)⁻¹ * c⁻¹ * a ^ 3) * ((a ^ 4)⁻¹ * c⁻¹ * a ^ 4) ≠ 1) :
    ¬ IsSolvableInClass Group.IsMetabelian
        (fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c) := by
  intro hsol
  obtain ⟨H, instH, ι, v, hH, hι, heval⟩ := isSolvableInClass_iff.mp hsol
  have hcomm_map : (commutator G).map ι ≤ commutator H := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have hιa6 : (ι a) ^ 6 ∈ commutator H := by
    rw [← map_pow]
    exact hcomm_map ⟨a ^ 6, ha6, rfl⟩
  have hιc : ι c ∈ commutator H :=
    hcomm_map ⟨c, hc, rfl⟩
  have hu_eq :
      v PUnit.unit * ((ι a)⁻¹ * (v PUnit.unit)⁻¹ * ι a) *
        ((ι a ^ 2)⁻¹ * v PUnit.unit * ι a ^ 2) = ι c := by
    have hev := heval PUnit.unit
    rw [eval_metabelianObstructionWord] at hev
    exact mul_inv_eq_one.mp hev
  have hu_mem :
      v PUnit.unit * ((ι a)⁻¹ * (v PUnit.unit)⁻¹ * ι a) *
        ((ι a ^ 2)⁻¹ * v PUnit.unit * ι a ^ 2) ∈ commutator H := by
    rwa [hu_eq]
  have hprod1 := isMetabelian_conj_prod_eq_one hH hιa6 hu_mem
  dsimp only at hprod1
  rw [hu_eq] at hprod1
  have hmap_obs :
      ι (c * (a⁻¹ * c * a) * ((a ^ 3)⁻¹ * c⁻¹ * a ^ 3) * ((a ^ 4)⁻¹ * c⁻¹ * a ^ 4)) = 1 := by
    simpa only [map_mul, map_inv, map_pow] using hprod1
  exact hobs (hι.eq_iff.mp (hmap_obs.trans (map_one ι).symm))

end MetabelianObstructionWord

/-! ### 2. Proposition 1(a): Finite Order-42 Metabelian Witness -/

section PropositionOneA

/-- **Proposition 1(a)**: there exists a finite metabelian group `G` of order `42` (realized by
`TauCeti.AffineGroup (ZMod 7)`) and a unimodular single-variable equation `w` over `G` having no
solution in any metabelian overgroup of `G`. -/
theorem exists_finite_metabelian_unimodular_not_solvable :
    ∃ (G : Type) (_ : Group G) (w : Unit → GX G Unit),
      Finite G ∧
      Nat.card G = 42 ∧
      Group.IsMetabelian G ∧
      IsUnimodular w ∧
      ¬ IsSolvableInClass Group.IsMetabelian w := by
  refine ⟨TauCeti.AffineGroup (ZMod 7), inferInstance,
    fun _ : Unit ↦ metabelianObstructionWord affine7A affine7C,
    inferInstance, natCard_affineGroup_zmod_seven, isMetabelian_affineGroup_zmod_seven,
    isUnimodular_metabelianObstructionWord affine7A affine7C, ?_⟩
  exact not_isSolvableInClass_isMetabelian_metabelianObstructionWord
    (by rw [affine7A_pow_six]; exact one_mem _)
    affine7C_mem_commutator
    affine7_obstruction_ne_one

end PropositionOneA

/-! ### 3. Proposition 1(b), Parenthetical Remark, and Non-Howie Property -/

section PropositionOneBAndNonHowie

private lemma isMulCommutative_of_mulEquiv_disc {G H : Type*} [Group G] [Group H]
    [IsMulCommutative H] (e : G ≃* H) : IsMulCommutative G :=
  ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private noncomputable def tfWitnessSeries : Fin 4 → Subgroup TorsionFreeMetabelianWitness
  | 0 => ⊤
  | 1 => tfWitnessSub1
  | 2 => tfWitnessSub2
  | 3 => ⊥

private noncomputable def quotientTopSubgroupEquiv {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [((N.subgroupOf ⊤)).Normal] :
    ((⊤ : Subgroup G) ⧸ N.subgroupOf ⊤) ≃* (G ⧸ N) :=
  QuotientGroup.congr (N.subgroupOf ⊤) N Subgroup.topEquiv <| by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩

private noncomputable def quotientSubgroupBotSubgroupOfEquiv {G : Type*} [Group G]
    (K : Subgroup G) [(((⊥ : Subgroup G).subgroupOf K)).Normal] :
    (K ⧸ (⊥ : Subgroup G).subgroupOf K) ≃* K :=
  (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf K)).trans QuotientGroup.quotientBot

/-- The torsion-free metabelian central product
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` admits the length-`3` subnormal series
`⊤ ⊵ tfWitnessSub1 ⊵ tfWitnessSub2 ⊵ ⊥` with torsion-free abelian successive quotients. -/
theorem hasTorsionFreeAbelianSubnormalSeries_three_tfWitness :
    HasTorsionFreeAbelianSubnormalSeries 3 TorsionFreeMetabelianWitness := by
  have hnorm0 :
      ((tfWitnessSeries (0 : Fin 3).succ).subgroupOf
        (tfWitnessSeries (0 : Fin 3).castSucc)).Normal := by
    change (tfWitnessSub1.subgroupOf (⊤ : Subgroup TorsionFreeMetabelianWitness)).Normal
    exact Subgroup.normal_subgroupOf
  have hnorm2 :
      ((tfWitnessSeries (2 : Fin 3).succ).subgroupOf
        (tfWitnessSeries (2 : Fin 3).castSucc)).Normal := by
    change ((⊥ : Subgroup TorsionFreeMetabelianWitness).subgroupOf tfWitnessSub2).Normal
    rw [Subgroup.bot_subgroupOf]
    exact inferInstance
  have hnorm : ∀ i : Fin 3,
      ((tfWitnessSeries i.succ).subgroupOf (tfWitnessSeries i.castSucc)).Normal := by
    intro i
    fin_cases i
    · exact hnorm0
    · exact tfWitnessSub2_subgroupOf_normal
    · exact hnorm2
  refine hasTorsionFreeAbelianSubnormalSeries_iff.mpr ⟨tfWitnessSeries, hnorm, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact le_top
    · exact tfWitnessSub2_le_tfWitnessSub1
    · exact bot_le
  · intro i
    fin_cases i
    · change IsMulCommutative
          ((⊤ : Subgroup TorsionFreeMetabelianWitness) ⧸ tfWitnessSub1.subgroupOf ⊤) ∧
        IsMulTorsionFree
          ((⊤ : Subgroup TorsionFreeMetabelianWitness) ⧸ tfWitnessSub1.subgroupOf ⊤)
      let e0 := quotientTopSubgroupEquiv tfWitnessSub1
      have hcomm1 : IsMulCommutative (TorsionFreeMetabelianWitness ⧸ tfWitnessSub1) :=
        isMulCommutative_quotient_tfWitnessSub1
      have htf1 : IsMulTorsionFree (TorsionFreeMetabelianWitness ⧸ tfWitnessSub1) :=
        isMulTorsionFree_quotient_tfWitnessSub1
      exact ⟨isMulCommutative_of_mulEquiv_disc e0,
        Function.Injective.isMulTorsionFree e0.toMonoidHom e0.injective⟩
    · change IsMulCommutative (tfWitnessSub1 ⧸ tfWitnessSub2.subgroupOf tfWitnessSub1) ∧
        IsMulTorsionFree (tfWitnessSub1 ⧸ tfWitnessSub2.subgroupOf tfWitnessSub1)
      exact ⟨isMulCommutative_quotient_tfWitnessSub1_sub2,
        isMulTorsionFree_quotient_tfWitnessSub1_sub2⟩
    · change IsMulCommutative
          (tfWitnessSub2 ⧸
            (⊥ : Subgroup TorsionFreeMetabelianWitness).subgroupOf tfWitnessSub2) ∧
        IsMulTorsionFree
          (tfWitnessSub2 ⧸
            (⊥ : Subgroup TorsionFreeMetabelianWitness).subgroupOf tfWitnessSub2)
      let e2 := quotientSubgroupBotSubgroupOfEquiv tfWitnessSub2
      have hcomm2 : IsMulCommutative tfWitnessSub2 := isMulCommutative_tfWitnessSub2
      have htf2 : IsMulTorsionFree tfWitnessSub2 := isMulTorsionFree_tfWitnessSub2
      exact ⟨isMulCommutative_of_mulEquiv_disc e2,
        Function.Injective.isMulTorsionFree e2.toMonoidHom e2.injective⟩

/-- **Proposition 1(b)**: there exists a torsion-free metabelian group `G` (realized by
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`) and a unimodular single-variable
equation `w` over `G` having no solution in any metabelian overgroup of `G`, such that `G`
admits a length-`3` subnormal series with torsion-free abelian quotients and every nonsingular
system of equations over `G` is solvable in a `3`-step solvable overgroup. -/
theorem exists_torsionFree_metabelian_unimodular_not_solvable_solvable_in_three_step :
    ∃ (G : Type) (_ : Group G) (w : Unit → GX G Unit),
      Group.IsMetabelian G ∧
      IsMulTorsionFree G ∧
      IsUnimodular w ∧
      ¬ IsSolvableInClass Group.IsMetabelian w ∧
      HasTorsionFreeAbelianSubnormalSeries 3 G ∧
      ∀ (X I : Type) (v : I → GX G X),
        IsNonsingular v →
        IsSolvableInClass (fun H _ ↦ Group.IsSolvable H ∧ Group.derivedLength H ≤ 3) v := by
  refine ⟨TorsionFreeMetabelianWitness, inferInstance,
    fun _ : Unit ↦ metabelianObstructionWord tfWitnessA tfWitnessC,
    isMetabelian_torsionFreeMetabelianWitness, inferInstance,
    isUnimodular_metabelianObstructionWord tfWitnessA tfWitnessC,
    not_isSolvableInClass_isMetabelian_metabelianObstructionWord
      tfWitnessA_pow_six_mem_commutator tfWitnessC_mem_commutator tfWitness_obstruction_ne_one,
    hasTorsionFreeAbelianSubnormalSeries_three_tfWitness,
    fun X I v hv ↦ ?_⟩
  exact (isSolvableInClass_hasTorsionFreeAbelianSubnormalSeries 3
    hasTorsionFreeAbelianSubnormalSeries_three_tfWitness hv).mono_class
    fun H _ hH ↦ derivedLength_le_of_hasTorsionFreeAbelianSubnormalSeries hH

/-- `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` admits no length-`2` subnormal series
with abelian quotients whose top quotient is torsion-free, because such a series would imply
solvability of the unimodular obstruction equation in a metabelian overgroup. -/
theorem not_hasAbelianSubnormalSeries_two_tfWitness :
    ¬ HasAbelianSubnormalSeries 2 TorsionFreeMetabelianWitness := by
  intro h2
  let w : Unit → GX TorsionFreeMetabelianWitness Unit :=
    fun _ ↦ metabelianObstructionWord tfWitnessA tfWitnessC
  have hsol2 : IsSolvableInClass (HasAbelianSubnormalSeries 2) w :=
    isSolvableInClass_hasAbelianSubnormalSeries 1 h2
      (isNonsingular_metabelianObstructionWord tfWitnessA tfWitnessC)
  have hsolMet : IsSolvableInClass Group.IsMetabelian w :=
    hsol2.mono_class fun H _ hH ↦ by
      obtain ⟨hsolv, hlen⟩ := derivedLength_le_of_hasAbelianSubnormalSeries hH
      have : Group.IsSolvable H := hsolv
      exact Group.derivedLength_le_two_iff_isMetabelian.mp hlen
  exact not_isSolvableInClass_isMetabelian_metabelianObstructionWord
    tfWitnessA_pow_six_mem_commutator tfWitnessC_mem_commutator
    tfWitness_obstruction_ne_one hsolMet

/-- **Parenthetical remark (Section 1)**: `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`
admits no length-`2` subnormal series with torsion-free abelian quotients, because such a series
would imply solvability of the unimodular obstruction equation in a metabelian overgroup. -/
theorem not_hasTorsionFreeAbelianSubnormalSeries_two_tfWitness :
    ¬ HasTorsionFreeAbelianSubnormalSeries 2 TorsionFreeMetabelianWitness :=
  fun h2 ↦ not_hasAbelianSubnormalSeries_two_tfWitness h2.toHasAbelianSubnormalSeries

/-- **Derived-length separation witness (Section 0)**:
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` has derived length `2` and admits a
length-`3` torsion-free abelian subnormal series, yet admits no length-`2` abelian subnormal series
with torsion-free top quotient. -/
theorem derivedLength_lt_min_abelianSubnormalSeries_witness :
    Group.derivedLength TorsionFreeMetabelianWitness = 2 ∧
      HasTorsionFreeAbelianSubnormalSeries 3 TorsionFreeMetabelianWitness ∧
      ¬ HasAbelianSubnormalSeries 2 TorsionFreeMetabelianWitness :=
  ⟨derivedLength_torsionFreeMetabelianWitness,
    hasTorsionFreeAbelianSubnormalSeries_three_tfWitness,
    not_hasAbelianSubnormalSeries_two_tfWitness⟩

/-- The class `Group.IsMetabelian` of metabelian groups in any universe `u` is not a Howie
class. -/
theorem not_isHowieClass_isMetabelian : ¬ IsHowieClass.{u} Group.IsMetabelian := by
  intro hhowie
  let G : Type u := ULift.{u} (TauCeti.AffineGroup (ZMod 7))
  let e : G ≃* TauCeti.AffineGroup (ZMod 7) := MulEquiv.ulift
  have hmet : Group.IsMetabelian G :=
    e.isMetabelian_congr.mpr isMetabelian_affineGroup_zmod_seven
  let a : G := e.symm affine7A
  let c : G := e.symm affine7C
  have ha6 : a ^ 6 ∈ commutator G := by
    have ha6_one : a ^ 6 = 1 := by
      rw [← map_pow, affine7A_pow_six, map_one]
    rw [ha6_one]
    exact one_mem _
  have hc : c ∈ commutator G := by
    have hle : (commutator (TauCeti.AffineGroup (ZMod 7))).map e.symm.toMonoidHom ≤
        commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨affine7C, affine7C_mem_commutator, rfl⟩
  have hobs :
      c * (a⁻¹ * c * a) * ((a ^ 3)⁻¹ * c⁻¹ * a ^ 3) * ((a ^ 4)⁻¹ * c⁻¹ * a ^ 4) ≠ 1 := by
    intro h
    apply affine7_obstruction_ne_one
    have hmap := congrArg e h
    simpa only [a, c, map_mul, map_inv, map_pow, map_one, MulEquiv.apply_symm_apply] using hmap
  have hnsol := not_isSolvableInClass_isMetabelian_metabelianObstructionWord ha6 hc hobs
  exact hnsol (isHowieClass_iff.mp hhowie G hmet PUnit.{u + 1} PUnit.{u + 1}
    (fun _ : PUnit.{u + 1} ↦ metabelianObstructionWord a c)
    (isNonsingular_metabelianObstructionWord a c))

/-- The variety `Group.IsMetabelian` of metabelian groups in any universe `u` is not a Howie
quasivariety. -/
theorem not_isHowieQuasivariety_isMetabelian : ¬ IsHowieQuasivariety.{u} Group.IsMetabelian := by
  intro hqvar
  exact not_isHowieClass_isMetabelian.{u} (isHowieQuasivariety_iff.mp hqvar).2

/-- **Strict Howie-subclass witness for metabelian groups**: `Multiplicative ℤ` lies in
`howieSubClass.{0} Group.IsMetabelian`, whereas the metabelian group
`TauCeti.AffineGroup (ZMod 7)` does not. -/
theorem howieSubClass_isMetabelian_strict_witness :
    howieSubClass.{0} Group.IsMetabelian (Multiplicative ℤ) ∧
      Group.IsMetabelian (TauCeti.AffineGroup (ZMod 7)) ∧
      ¬ howieSubClass.{0} Group.IsMetabelian (TauCeti.AffineGroup (ZMod 7)) := by
  refine ⟨?_, isMetabelian_affineGroup_zmod_seven, ?_⟩
  · refine howieSubClass_iff.mpr ⟨inferInstance, fun X I w hw ↦ ?_⟩
    have hsol : IsSolvableInClass (fun G _ ↦ IsMulCommutative G) w :=
      isHowieClass_iff.mp isHowieClass_isMulCommutative.{0} (Multiplicative ℤ) inferInstance
        X I w hw
    exact hsol.mono_class fun H _ hcomm ↦ by
      have : IsMulCommutative H := hcomm
      infer_instance
  · intro hhowie
    have hsol := (howieSubClass_iff.mp hhowie).2 Unit Unit
      (fun _ : Unit ↦ metabelianObstructionWord affine7A affine7C)
      (isNonsingular_metabelianObstructionWord affine7A affine7C)
    exact not_isSolvableInClass_isMetabelian_metabelianObstructionWord
      (by rw [affine7A_pow_six]; exact one_mem _)
      affine7C_mem_commutator
      affine7_obstruction_ne_one hsol

end PropositionOneBAndNonHowie

end Papers.arxiv_2303_13240
