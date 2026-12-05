module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2302_09589.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import Mathlib.Algebra.Module.PID
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_09589.LowerCentralSeries

/-!
# Applications of Generalized Torsion to Bi-Orderability and Nilpotent $p$-Groups

This module formalizes the applications of Theorem  from Section 4 of
Raimundo Bastos, Csaba Schneider, and Danilo Silveira, *"Generalized torsion elements in groups"*
(`arXiv:2302.09589v1`), under standard Lean axioms:

1. **Bi-orderable nilpotent groups**: a nilpotent group $G$ is bi-orderable if and only if
   $\mathrm{T}_{\bullet}(G) = \{1\}$.
2. **Prime divisibility in nilpotent $p$-groups**: the unguarded
   statement $p \mid o_{\bullet}(x)$ fails at $x = 1$ (refuted on the order-$27$ Heisenberg group
   over $\mathbb{Z}/3\mathbb{Z}$), holds for every nontrivial element $x \ne 1$ in any nilpotent
   (in particular, finite) $p$-group, and implies $o_{\bullet}(g) = o(g)$ for every element $g$ of
   a finite $p$-group of exponent $p$.
3. **Order-$81$ $3$-group with $o_{\bullet}(g) = 6$**: the concrete semidirect product
   $(\mathbb{Z}/9\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}) \rtimes \mathbb{Z}/3\mathbb{Z}$ of
   order $81$ has an element of generalized order $6$ (not a power of $3$).

## Main declarations

* `Papers.arxiv_2302_09589.generalizedTorsion_eq_singleton_one_of_isBiOrderable`,
  `Papers.arxiv_2302_09589.isBiOrderable_of_isNilpotent_of_isMulTorsionFree`,
  `Papers.arxiv_2302_09589.isBiOrderable_of_isNilpotent_of_generalizedTorsion_eq_singleton_one`,
  `Papers.arxiv_2302_09589.isBiOrderable_iff_generalizedTorsion_eq_singleton_one_of_isNilpotent`:
  bi-orderability characterization for nilpotent groups.
* `Papers.arxiv_2302_09589.heisenberg_zmod_three_not_dvd_generalizedOrder_one`,
  `Papers.arxiv_2302_09589.not_forall_isPGroup_isNilpotent_dvd_generalizedOrder`,
  `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isNilpotent_of_isPGroup`,
  `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isPGroup_of_finite`,
  `Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_pow_eq_one`,
  `Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq`: prime
  divisibility counterexample, negation, sharp repairs, and exponent-$p$ corollary.
* `Papers.arxiv_2302_09589.smallGroup81AddEquiv`,
  `Papers.arxiv_2302_09589.smallGroup81BaseAut`,
  `Papers.arxiv_2302_09589.orderOf_smallGroup81BaseAut`,
  `Papers.arxiv_2302_09589.smallGroup81MulAut`,
  `Papers.arxiv_2302_09589.SmallGroup81Eight`,
  `Papers.arxiv_2302_09589.natCard_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.isPGroup_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.isNilpotent_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.smallGroup81Elem`,
  `Papers.arxiv_2302_09589.generalizedOrder_smallGroup81Elem`,
  `Papers.arxiv_2302_09589.not_exists_pow_three_generalizedOrder_smallGroup81Elem`,
  `Papers.arxiv_2302_09589.exists_generalizedOrder_eq_six_smallGroup81Eight`: order-$81$
  $3$-group example with $o_{\bullet} = 6$.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 2, exponent-$p$ consequence of :
  `Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_pow_eq_one`,
  `Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq`.
* Section 4, remark on orderable and nilpotent groups:
  `Papers.arxiv_2302_09589.generalizedTorsion_eq_singleton_one_of_isBiOrderable`,
  `Papers.arxiv_2302_09589.isBiOrderable_of_isNilpotent_of_isMulTorsionFree`,
  `Papers.arxiv_2302_09589.isBiOrderable_of_isNilpotent_of_generalizedTorsion_eq_singleton_one`,
  `Papers.arxiv_2302_09589.isBiOrderable_iff_generalizedTorsion_eq_singleton_one_of_isNilpotent`.
* Section 4,  and concluding remark:
  `Papers.arxiv_2302_09589.heisenberg_zmod_three_not_dvd_generalizedOrder_one`,
  `Papers.arxiv_2302_09589.not_forall_isPGroup_isNilpotent_dvd_generalizedOrder`,
  `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isNilpotent_of_isPGroup`,
  `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isPGroup_of_finite`,
  `Papers.arxiv_2302_09589.SmallGroup81Eight`,
  `Papers.arxiv_2302_09589.natCard_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.isPGroup_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.isNilpotent_smallGroup81Eight`,
  `Papers.arxiv_2302_09589.generalizedOrder_smallGroup81Elem`,
  `Papers.arxiv_2302_09589.not_exists_pow_three_generalizedOrder_smallGroup81Elem`,
  `Papers.arxiv_2302_09589.exists_generalizedOrder_eq_six_smallGroup81Eight`.

## Formalization notes

* Section 4, : the statement omits $x \ne 1$,
  asserting $p \mid o_{\bullet}(x)$ for every element $x$ of a nilpotent $p$-group $G$. Since
  $o_{\bullet}(1) = 1$, no prime divides $o_{\bullet}(1)$, as witnessed on the non-abelian finite
  nilpotent $3$-group `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$ by
  `Papers.arxiv_2302_09589.heisenberg_zmod_three_not_dvd_generalizedOrder_one` and
  `Papers.arxiv_2302_09589.not_forall_isPGroup_isNilpotent_dvd_generalizedOrder`. Adding $x \ne 1$
  validates the proof's step $p \mid o(x) \mid k^{c+1}$
  (`Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isNilpotent_of_isPGroup`,
  `Papers.arxiv_2302_09589.dvd_generalizedOrder_of_isPGroup_of_finite`), while the exponent-$p$
  corollary in Section 2 holds for all $g \in G$ since $o_{\bullet}(1) = 1 = o(1)$
  (`Papers.arxiv_2302_09589.generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq`).
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

open scoped commutatorElement

private lemma evalConjWord_eq_prod_rightConj {G : Type*} [Group G] {k : ℕ} (g : Fin k → G)
    (x : G) : Group.evalConjWord g x = (List.ofFn fun i ↦ rightConj x (g i)).prod := by
  rw [Group.evalConjWord_def]
  simp only [rightConj_def]

section BiOrderableNilpotent

private lemma list_prod_mem_of_isLeftPositiveCone {G : Type*} [Group G] {P : Set G}
    (hP : Group.IsLeftPositiveCone P) :
    ∀ {l : List G}, l ≠ [] → (∀ y ∈ l, y ∈ P) → l.prod ∈ P
  | [], hl, _ => False.elim (hl rfl)
  | [x], _, hall => by simpa using hall x List.mem_cons_self
  | x :: y :: xs, _, hall => by
    rw [List.prod_cons]
    exact hP.mul_mem (hall x List.mem_cons_self)
      (list_prod_mem_of_isLeftPositiveCone hP (List.cons_ne_nil y xs)
        fun z hz ↦ hall z (List.mem_cons_of_mem x hz))

private lemma not_mem_biPositiveCone_of_isGeneralizedTorsion {G : Type*} [Group G] {P : Set G}
    (hP : Group.IsBiPositiveCone P) {x : G} (hx : Group.IsGeneralizedTorsion x) (hxP : x ∈ P) :
    False := by
  obtain ⟨n, hn, g, hprod⟩ := Group.isGeneralizedTorsion_iff.mp hx
  rw [Group.evalConjWord_def] at hprod
  refine hP.isLeftPositiveCone.one_notMem (hprod ▸
    list_prod_mem_of_isLeftPositiveCone hP.isLeftPositiveCone
      (by simpa [List.ofFn_eq_nil_iff] using hn.ne') fun y hy ↦ ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  simpa using hP.conj_mem (g i)⁻¹ hxP

/-- Every bi-orderable group $G$ satisfies $\mathrm{T}_{\bullet}(G) = \{1\}$. -/
theorem generalizedTorsion_eq_singleton_one_of_isBiOrderable {G : Type*} [Group G]
    (hG : Group.IsBiOrderable G) : Group.generalizedTorsion G = {1} := by
  obtain ⟨P, hP⟩ := Group.isBiOrderable_iff_exists_biPositiveCone.mp hG
  ext x
  rw [Group.mem_generalizedTorsion_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h1 ↦ h1 ▸ Group.IsGeneralizedTorsion.one⟩
  rcases hP.isLeftPositiveCone.trichotomy x with rfl | hxP | hxinvP
  · rfl
  · exact False.elim (not_mem_biPositiveCone_of_isGeneralizedTorsion hP hx hxP)
  · exact False.elim
      (not_mem_biPositiveCone_of_isGeneralizedTorsion hP
        (Group.isGeneralizedTorsion_inv_iff.mpr hx) hxinvP)

private lemma isMulTorsionFree_of_injective {G H : Type*} [Group G] [Group H]
    [IsMulTorsionFree G] (f : H →* G) (hf : Function.Injective f) : IsMulTorsionFree H where
  eq_of_pow_eq_pow_of_commute _ hn _ _ hab hpow := hf <|
    eq_of_pow_eq_pow_of_commute hn (hab.map f) (by rw [← map_pow, ← map_pow, hpow])

private lemma isBiOrderable_of_isMulCommutative_of_isMulTorsionFree (A : Type*) [Group A]
    [IsMulCommutative A] [IsMulTorsionFree A] : Group.IsBiOrderable A := by
  let hCG : CommGroup A := Group.commGroupOfCenterEqTop Subgroup.center_eq_top
  have hLI : Group.IsLocallyIndicable A := Group.isLocallyIndicable_iff.mpr fun H hHFG hHne ↦ by
    obtain ⟨x₀, hx₀⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hHne
    have hnt : Nontrivial H := ⟨⟨x₀, 1, hx₀⟩⟩
    have hFG : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hHFG
    have hTF : IsMulTorsionFree H := isMulTorsionFree_of_injective H.subtype H.subtype_injective
    have hUR : HasUniqueRoots H := @IsMulTorsionFree.hasUniqueRoots _ _ hTF
    have hModFin : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have hModFree : Module.Free ℤ (Additive H) := Module.free_of_finite_type_torsion_free'
    let b := Module.Free.chooseBasis ℤ (Additive H)
    obtain ⟨i⟩ := b.index_nonempty
    let φ : H →* Multiplicative ℤ :=
      ⟨⟨fun a ↦ Multiplicative.ofAdd (b.coord i (Additive.ofMul a)), by simp⟩,
        fun x y ↦ by simp [ofAdd_add]⟩
    exact Group.isIndicable_iff.mpr ⟨φ, fun k ↦
      ⟨Additive.toMul (Multiplicative.toAdd k • b i), by simp [φ]⟩⟩
  obtain ⟨P, hP⟩ := Group.isLeftOrderable_iff_exists_leftPositiveCone.mp hLI.isLeftOrderable
  exact Group.isBiOrderable_iff_exists_biPositiveCone.mpr ⟨P, Group.isBiPositiveCone_iff.mpr
    ⟨hP, fun g a ha ↦ by rw [mul_comm g a, mul_inv_cancel_right]; exact ha⟩⟩

private lemma isMulTorsionFree_quotient_center (G : Type*) [Group G] [Group.IsNilpotent G]
    [IsMulTorsionFree G] : IsMulTorsionFree (G ⧸ Subgroup.center G) where
  eq_of_pow_eq_pow_of_commute n hn qa qb hcomm hpow := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) qa
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) qb
    let g := b⁻¹ * a
    have hgn : g ^ n ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow, map_mul, map_inv,
        hcomm.symm.inv_left.mul_pow, inv_pow, hpow, inv_mul_cancel]
    have hucs : ∀ (k : ℕ) {y : G}, y ∈ Subgroup.upperCentralSeries G k → Commute g y := by
      intro k
      induction k with
      | zero =>
        intro y hy
        rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hy
        exact hy ▸ Commute.one_right g
      | succ k ih =>
        intro y hy
        rw [Subgroup.mem_upperCentralSeries_succ_iff] at hy
        have hpow_c : ⁅y, g⁆ ^ n = 1 := by
          rw [(ih (hy g)).commutatorElement_pow_right n, commutatorElement_eq_one_iff_mul_comm]
          exact Subgroup.mem_center_iff.mp hgn y
        exact (commutatorElement_eq_one_iff_commute.mp <|
          eq_of_pow_eq_pow_of_commute hn (Commute.one_right _) (by simpa using hpow_c)).symm
    have hqg : QuotientGroup.mk' (Subgroup.center G) g = 1 :=
      (QuotientGroup.eq_one_iff g).mpr <| Subgroup.mem_center_iff.mpr fun y ↦
        (hucs (Group.nilpotencyClass G)
          (Subgroup.upperCentralSeries_nilpotencyClass (G := G) ▸ Subgroup.mem_top y)).eq.symm
    rw [map_mul, map_inv, inv_mul_eq_one] at hqg
    exact hqg.symm

private lemma isBiOrderable_of_center_and_quotient {G : Type*} [Group G]
    (hZ : Group.IsBiOrderable (Subgroup.center G))
    (hQ : Group.IsBiOrderable (G ⧸ Subgroup.center G)) : Group.IsBiOrderable G := by
  obtain ⟨PZ, hPZ⟩ := Group.isBiOrderable_iff_exists_biPositiveCone.mp hZ
  obtain ⟨PQ, hPQ⟩ := Group.isBiOrderable_iff_exists_biPositiveCone.mp hQ
  let q := QuotientGroup.mk' (Subgroup.center G)
  let P : Set G :=
    {g : G | q g ∈ PQ ∨ ∃ hz : g ∈ Subgroup.center G, (⟨g, hz⟩ : Subgroup.center G) ∈ PZ}
  refine Group.isBiOrderable_iff_exists_biPositiveCone.mpr ⟨P, Group.isBiPositiveCone_iff.mpr
    ⟨Group.isLeftPositiveCone_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rintro a b (haQ | ⟨haZ, haPZ⟩) (hbQ | ⟨hbZ, hbPZ⟩)
    · exact Or.inl (by rw [map_mul]; exact hPQ.isLeftPositiveCone.mul_mem haQ hbQ)
    · have hqb : q b = 1 := (QuotientGroup.eq_one_iff b).mpr hbZ
      exact Or.inl (by rw [map_mul, hqb, mul_one]; exact haQ)
    · have hqa : q a = 1 := (QuotientGroup.eq_one_iff a).mpr haZ
      exact Or.inl (by rw [map_mul, hqa, one_mul]; exact hbQ)
    · exact Or.inr ⟨mul_mem haZ hbZ, hPZ.isLeftPositiveCone.mul_mem haPZ hbPZ⟩
  · rintro (h1Q | ⟨_, h1PZ⟩)
    · exact hPQ.isLeftPositiveCone.one_notMem (map_one q ▸ h1Q)
    · exact hPZ.isLeftPositiveCone.one_notMem h1PZ
  · intro g
    rcases hPQ.isLeftPositiveCone.trichotomy (q g) with hqg1 | hqgP | hqginvP
    · have hz : g ∈ Subgroup.center G := (QuotientGroup.eq_one_iff g).mp hqg1
      rcases hPZ.isLeftPositiveCone.trichotomy ⟨g, hz⟩ with hg1 | hgPZ | hginvPZ
      · exact Or.inl (congrArg Subtype.val hg1)
      · exact Or.inr (Or.inl (Or.inr ⟨hz, hgPZ⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨inv_mem hz, hginvPZ⟩))
    · exact Or.inr (Or.inl (Or.inl hqgP))
    · exact Or.inr (Or.inr (Or.inl (by rwa [map_inv])))
  · rintro x a (haQ | ⟨haZ, haPZ⟩)
    · exact Or.inl (by rw [map_mul, map_mul, map_inv]; exact hPQ.conj_mem (q x) haQ)
    · have hconj : x * a * x⁻¹ = a := by rw [Subgroup.mem_center_iff.mp haZ x]; group
      change x * a * x⁻¹ ∈ P
      rw [hconj]
      exact Or.inr ⟨haZ, haPZ⟩

/-- Every torsion-free nilpotent group is bi-orderable. -/
theorem isBiOrderable_of_isNilpotent_of_isMulTorsionFree (G : Type*) [Group G] [Group.IsNilpotent G]
    [IsMulTorsionFree G] : Group.IsBiOrderable G := by
  revert ‹IsMulTorsionFree G›
  refine @Group.nilpotent_center_quotient_ind
    (fun K _ _ ↦ IsMulTorsionFree K → Group.IsBiOrderable K) G _ _ ?_ ?_
  · intro K _ _ _
    exact Group.isBiOrderable_iff_exists_biPositiveCone.mpr ⟨∅, Group.isBiPositiveCone_iff.mpr
      ⟨Group.isLeftPositiveCone_iff.mpr ⟨fun _ _ ha _ ↦ False.elim ha, id,
        fun g ↦ Or.inl (Subsingleton.elim g 1)⟩, fun _ _ ha ↦ False.elim ha⟩⟩
  · intro K _ _ ih hTF
    have hTFZ : IsMulTorsionFree (Subgroup.center K) :=
      isMulTorsionFree_of_injective (Subgroup.center K).subtype
        (Subgroup.center K).subtype_injective
    have hTFQ : IsMulTorsionFree (K ⧸ Subgroup.center K) := isMulTorsionFree_quotient_center K
    exact isBiOrderable_of_center_and_quotient
      (isBiOrderable_of_isMulCommutative_of_isMulTorsionFree (Subgroup.center K)) (ih hTFQ)

/-- A nilpotent group with $\mathrm{T}_{\bullet}(G) = \{1\}$ is bi-orderable. -/
theorem isBiOrderable_of_isNilpotent_of_generalizedTorsion_eq_singleton_one (G : Type*) [Group G]
    [Group.IsNilpotent G] (h : Group.generalizedTorsion G = {1}) : Group.IsBiOrderable G := by
  have htors : torsionSet G = {1} :=
    (generalizedTorsion_eq_torsionSet_of_isNilpotent G).symm.trans h
  have hTF : IsMulTorsionFree G :=
    { eq_of_pow_eq_pow_of_commute := fun {n} hn a b hab hpow ↦ by
        have hxpow : (b⁻¹ * a) ^ n = 1 := by
          rw [hab.symm.inv_left.mul_pow, inv_pow, hpow, inv_mul_cancel]
        have hfin : IsOfFinOrder (b⁻¹ * a) :=
          isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hxpow⟩
        have hmem : b⁻¹ * a ∈ ({1} : Set G) := htors ▸ mem_torsionSet_iff.mpr hfin
        exact (inv_mul_eq_one.mp (Set.mem_singleton_iff.mp hmem)).symm }
  exact isBiOrderable_of_isNilpotent_of_isMulTorsionFree G

/-- A nilpotent group $G$ is bi-orderable if and only if $\mathrm{T}_{\bullet}(G) = \{1\}$. -/
theorem isBiOrderable_iff_generalizedTorsion_eq_singleton_one_of_isNilpotent (G : Type*) [Group G]
    [Group.IsNilpotent G] : Group.IsBiOrderable G ↔ Group.generalizedTorsion G = {1} :=
  ⟨generalizedTorsion_eq_singleton_one_of_isBiOrderable,
    isBiOrderable_of_isNilpotent_of_generalizedTorsion_eq_singleton_one G⟩

end BiOrderableNilpotent

section NilpotentPGroups

/-- On the non-abelian finite nilpotent $3$-group `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$,
the identity element has generalized order $1$, so $3 \nmid o_{\bullet}(1)$. -/
theorem heisenberg_zmod_three_not_dvd_generalizedOrder_one :
    Nat.Prime 3 ∧ IsPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      ¬ (3 ∣ Group.generalizedOrder (1 : TauCeti.HeisenbergGroup (ZMod 3))) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpG : IsPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) :=
    TauCeti.HeisenbergGroup.isPGroup_zmod 3
  refine ⟨Nat.prime_three, hpG, hpG.isNilpotent, ?_, by rw [Group.generalizedOrder_one]; decide⟩
  intro hcomm
  have hz := congrArg TauCeti.HeisenbergGroup.z
    (hcomm.is_comm.comm (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup (ZMod 3)) ⟨0, 1, 0⟩)
  simp at hz

/-- The unrestricted divisibility claim of Corollary  is false:
not every element of every nilpotent $p$-group has generalized order divisible by $p$. -/
theorem not_forall_isPGroup_isNilpotent_dvd_generalizedOrder :
    ¬ ∀ (G : Type) [Group G] [Group.IsNilpotent G] (p : ℕ) [Fact p.Prime],
      IsPGroup p G → ∀ x : G, p ∣ Group.generalizedOrder x := by
  intro hall
  obtain ⟨hp3, hpG, hnil, _, hndvd⟩ := heisenberg_zmod_three_not_dvd_generalizedOrder_one
  exact hndvd (@hall (TauCeti.HeisenbergGroup (ZMod 3)) _ hnil 3 ⟨hp3⟩ hpG 1)

/-- For every nontrivial element $x \ne 1$ of a nilpotent $p$-group $G$ ($p$ prime), $p$ divides
the generalized order $o_{\bullet}(x)$. -/
theorem dvd_generalizedOrder_of_isNilpotent_of_isPGroup {G : Type*} [Group G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (hpG : IsPGroup p G) {x : G} (hx : x ≠ 1) :
    p ∣ Group.generalizedOrder x := by
  have hp : p.Prime := Fact.out
  set c := Group.nilpotencyClass G
  have hmem :=
    pow_generalizedOrder_pow_mem_lowerCentralSeries x rfl (m := c + 1) (Nat.zero_lt_succ c)
  rw [Nat.add_sub_cancel, Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.mem_bot] at hmem
  exact hp.dvd_of_dvd_pow ((hpG.dvd_orderOf hx).trans (orderOf_dvd_of_pow_eq_one hmem))

/-- For every nontrivial element $x \ne 1$ of a finite $p$-group $G$ ($p$ prime), $p$ divides the
generalized order $o_{\bullet}(x)$. -/
theorem dvd_generalizedOrder_of_isPGroup_of_finite {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hpG : IsPGroup p G) {x : G} (hx : x ≠ 1) : p ∣ Group.generalizedOrder x := by
  have hnil : Group.IsNilpotent G := hpG.isNilpotent
  exact dvd_generalizedOrder_of_isNilpotent_of_isPGroup hpG hx

/-- In a finite $p$-group $G$ ($p$ prime) satisfying $g^p = 1$ for all $g \in G$, generalized order
coincides with ordinary order on all of $G$. -/
theorem generalizedOrder_eq_orderOf_of_isPGroup_of_pow_eq_one {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hpG : IsPGroup p G) (hpow : ∀ g : G, g ^ p = 1) (g : G) :
    Group.generalizedOrder g = orderOf g := by
  by_cases hg : g = 1
  · subst hg
    simp
  · have hp : p.Prime := Fact.out
    have hpos : 0 < Group.generalizedOrder g :=
      Group.generalizedOrder_pos_iff.mpr
        (Group.IsGeneralizedTorsion.of_isOfFinOrder (isOfFinOrder_of_finite g))
    have hple : p ≤ Group.generalizedOrder g :=
      Nat.le_of_dvd hpos (dvd_generalizedOrder_of_isPGroup_of_finite hpG hg)
    have hle_ord : Group.generalizedOrder g ≤ orderOf g :=
      Group.generalizedOrder_le_orderOf (isOfFinOrder_of_finite g)
    have hord_le : orderOf g ≤ p := orderOf_le_of_pow_eq_one hp.pos (hpow g)
    omega

/-- In a finite $p$-group $G$ ($p$ prime) of exponent $p$, generalized order coincides with
ordinary order for every element $g \in G$. -/
theorem generalizedOrder_eq_orderOf_of_isPGroup_of_exponent_eq {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hpG : IsPGroup p G) (hexp : Monoid.exponent G = p) (g : G) :
    Group.generalizedOrder g = orderOf g :=
  generalizedOrder_eq_orderOf_of_isPGroup_of_pow_eq_one hpG
    (fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x) g

end NilpotentPGroups

section SmallGroup81Eight

private lemma three_mul_val_add_zmod9 :
    ∀ a b : ZMod 3,
      (3 : ZMod 9) * ((a + b).val : ZMod 9) = 3 * (a.val : ZMod 9) + 3 * (b.val : ZMod 9) := by
  decide

private lemma val_cast_zmod3_add :
    ∀ a b : ZMod 9, ((a + b).val : ZMod 3) = (a.val : ZMod 3) + (b.val : ZMod 3) := by decide

/-- The order-$3$ additive automorphism $(u, v) \mapsto (u + 3 v, \bar{u} + v)$ of
`ZMod 9 × ZMod 3`. -/
@[expose] def smallGroup81AddEquiv : (ZMod 9 × ZMod 3) ≃+ (ZMod 9 × ZMod 3) where
  toFun p := (p.1 + 3 * (p.2.val : ZMod 9), (p.1.val : ZMod 3) + p.2)
  invFun p :=
    let q := (p.1 + 3 * (p.2.val : ZMod 9), (p.1.val : ZMod 3) + p.2)
    (q.1 + 3 * (q.2.val : ZMod 9), (q.1.val : ZMod 3) + q.2)
  left_inv := by decide
  right_inv := by decide
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, three_mul_val_add_zmod9]; ring
    · simp only [Prod.fst_add, Prod.snd_add, val_cast_zmod3_add]; ring

@[simp, grind =] theorem smallGroup81AddEquiv_apply (u : ZMod 9) (v : ZMod 3) :
    smallGroup81AddEquiv (u, v) = (u + 3 * (v.val : ZMod 9), (u.val : ZMod 3) + v) := rfl

/-- Multiplicative automorphism of `Multiplicative (ZMod 9 × ZMod 3)` of order $3$ induced by
`smallGroup81AddEquiv`. -/
@[expose] def smallGroup81BaseAut : MulAut (Multiplicative (ZMod 9 × ZMod 3)) where
  toFun x := Multiplicative.ofAdd (smallGroup81AddEquiv x.toAdd)
  invFun x := Multiplicative.ofAdd (smallGroup81AddEquiv.symm x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [toAdd_mul, ofAdd_add]

@[simp, grind =] theorem smallGroup81BaseAut_apply (x : Multiplicative (ZMod 9 × ZMod 3)) :
    smallGroup81BaseAut x = Multiplicative.ofAdd (smallGroup81AddEquiv x.toAdd) := rfl

/-- The multiplicative automorphism `smallGroup81BaseAut` satisfies $\alpha^3 = 1$. -/
theorem smallGroup81BaseAut_pow_three : smallGroup81BaseAut ^ 3 = 1 := by
  refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
  change smallGroup81AddEquiv (smallGroup81AddEquiv (smallGroup81AddEquiv x.toAdd)) = x.toAdd
  generalize x.toAdd = p
  revert p
  decide

/-- The multiplicative automorphism `smallGroup81BaseAut` has exact order $3$. -/
theorem orderOf_smallGroup81BaseAut : orderOf smallGroup81BaseAut = 3 := by
  refine orderOf_eq_prime smallGroup81BaseAut_pow_three fun h1 ↦ ?_
  have heval := congrArg (fun f : MulAut (Multiplicative (ZMod 9 × ZMod 3)) ↦
    (f (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)))).toAdd.2) h1
  simp only [smallGroup81BaseAut_apply, toAdd_ofAdd, smallGroup81AddEquiv_apply,
    MulAut.one_apply] at heval
  exact absurd heval (by decide)

/-- Action homomorphism `Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9 × ZMod 3))`
generated by `smallGroup81BaseAut`. -/
@[expose] def smallGroup81MulAut :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 9 × ZMod 3)) where
  toFun t := smallGroup81BaseAut ^ t.toAdd.val
  map_one' := by change smallGroup81BaseAut ^ (0 : ZMod 3).val = 1; simp
  map_mul' s t := by
    change smallGroup81BaseAut ^ (s.toAdd + t.toAdd).val =
      smallGroup81BaseAut ^ s.toAdd.val * smallGroup81BaseAut ^ t.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have hdiv := (Nat.mod_add_div (s.toAdd.val + t.toAdd.val) 3).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, smallGroup81BaseAut_pow_three, one_pow, mul_one]

@[simp, grind =] theorem smallGroup81MulAut_apply (t : Multiplicative (ZMod 3))
    (x : Multiplicative (ZMod 9 × ZMod 3)) :
    smallGroup81MulAut t x = (smallGroup81BaseAut ^ t.toAdd.val) x := rfl

/-- The non-abelian $3$-group `(ZMod 9 × ZMod 3) ⋊ ZMod 3` of order $81$ (isomorphic to the $8$-th
group of order $81$ in the Small Groups Library). -/
abbrev SmallGroup81Eight : Type :=
  (Multiplicative (ZMod 9 × ZMod 3)) ⋊[smallGroup81MulAut] Multiplicative (ZMod 3)

/-- `SmallGroup81Eight` has cardinality $81$. -/
theorem natCard_smallGroup81Eight : Nat.card SmallGroup81Eight = 81 := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private lemma finite_smallGroup81Eight : Finite SmallGroup81Eight :=
  Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup81Eight]; decide)

/-- `SmallGroup81Eight` is a $3$-group. -/
theorem isPGroup_smallGroup81Eight : IsPGroup 3 SmallGroup81Eight :=
  IsPGroup.of_card (n := 4) (by rw [natCard_smallGroup81Eight]; rfl)

/-- `SmallGroup81Eight` is a nilpotent group. -/
theorem isNilpotent_smallGroup81Eight : Group.IsNilpotent SmallGroup81Eight := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfin : Finite SmallGroup81Eight := finite_smallGroup81Eight
  exact isPGroup_smallGroup81Eight.isNilpotent

/-- The element $\mathrm{inl}(1, 0)$ of `SmallGroup81Eight`, which has generalized order $6$. -/
@[expose] def smallGroup81Elem : SmallGroup81Eight :=
  SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)))

/-- Definitional formula for `smallGroup81Elem`. -/
theorem smallGroup81Elem_def :
    smallGroup81Elem =
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) := rfl

private def smallGroup81ConjVec : Fin 3 → ZMod 9 × ZMod 3
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (4, 2)

private lemma inv_conj_smallGroup81Elem (x : SmallGroup81Eight) :
    x⁻¹ * smallGroup81Elem * x = SemidirectProduct.inl (Multiplicative.ofAdd
      (smallGroup81ConjVec ⟨x.right⁻¹.toAdd.val, x.right⁻¹.toAdd.val_lt⟩)) := by
  let n₀ : Multiplicative (ZMod 9 × ZMod 3) := Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))
  have hconj : x⁻¹ * smallGroup81Elem * x =
      SemidirectProduct.inl (smallGroup81MulAut x.right⁻¹ n₀) := by
    refine SemidirectProduct.ext ?_ (by simp [smallGroup81Elem_def])
    rw [smallGroup81Elem_def, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one, ← map_mul, ← map_mul,
      SemidirectProduct.left_inl, mul_comm x.left⁻¹ n₀, inv_mul_cancel_right]
  rw [hconj, smallGroup81MulAut_apply]
  set s : Fin 3 := ⟨x.right⁻¹.toAdd.val, x.right⁻¹.toAdd.val_lt⟩
  change SemidirectProduct.inl ((smallGroup81BaseAut ^ s.1) n₀) =
    SemidirectProduct.inl (Multiplicative.ofAdd (smallGroup81ConjVec s))
  rcases s with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · simp [pow_one, n₀, smallGroup81ConjVec]
  · change SemidirectProduct.inl ((smallGroup81BaseAut * smallGroup81BaseAut) n₀) = _
    simp only [MulAut.mul_apply, smallGroup81BaseAut_apply, toAdd_ofAdd, n₀, smallGroup81ConjVec,
      SemidirectProduct.inl_inj, EmbeddingLike.apply_eq_iff_eq, smallGroup81AddEquiv_apply]
    decide
  · omega

private lemma no_triple_sum_zero_smallGroup81 :
    ∀ s : Fin 3 → Fin 3,
      smallGroup81ConjVec (s 0) + smallGroup81ConjVec (s 1) + smallGroup81ConjVec (s 2) ≠ 0 := by
  decide

/-- In the $3$-group `SmallGroup81Eight` of order $81$, the element
`SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)))` has generalized order
$6$. -/
theorem generalizedOrder_smallGroup81Elem : Group.generalizedOrder smallGroup81Elem = 6 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfin : Finite SmallGroup81Eight := finite_smallGroup81Eight
  have hne1 : smallGroup81Elem ≠ 1 := fun h ↦ absurd (by
    simpa [smallGroup81Elem_def] using
      congrArg (fun z : SmallGroup81Eight ↦ z.left.toAdd.1) h : (1 : ZMod 9) = 0) (by decide)
  have hpos : 0 < Group.generalizedOrder smallGroup81Elem :=
    Group.generalizedOrder_pos_iff.mpr
      (Group.IsGeneralizedTorsion.of_isOfFinOrder (isOfFinOrder_of_finite smallGroup81Elem))
  have hdvd3 : 3 ∣ Group.generalizedOrder smallGroup81Elem :=
    dvd_generalizedOrder_of_isPGroup_of_finite isPGroup_smallGroup81Eight hne1
  have hle6 : Group.generalizedOrder smallGroup81Elem ≤ 6 := by
    let r : Fin 6 → ZMod 3 := ![0, 2, 1, 0, 0, 0]
    let g : Fin 6 → SmallGroup81Eight := fun i ↦ SemidirectProduct.inr (Multiplicative.ofAdd (r i))
    refine Group.generalizedOrder_le_of_evalConjWord_eq_one (by omega) (c := g) ?_
    rw [evalConjWord_eq_prod_rightConj]
    simp only [rightConj_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, inv_conj_smallGroup81Elem, ← map_mul, ← ofAdd_add]
    rw [← SemidirectProduct.inl.map_one, SemidirectProduct.inl_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_one, g, r, SemidirectProduct.right_inr, ← ofAdd_neg,
      Matrix.cons_val_zero]
    decide
  have hne3 : Group.generalizedOrder smallGroup81Elem ≠ 3 := fun h3 ↦ by
    obtain ⟨g₀, hg₀⟩ := Group.exists_evalConjWord_eq_one_generalizedOrder
      (Group.IsGeneralizedTorsion.of_isOfFinOrder (isOfFinOrder_of_finite smallGroup81Elem))
    let g : Fin 3 → SmallGroup81Eight := g₀ ∘ Fin.cast h3.symm
    have hg_prod : (List.ofFn fun i : Fin 3 ↦ (g i)⁻¹ * smallGroup81Elem * g i).prod = 1 := by
      have hg_eval : Group.evalConjWord g smallGroup81Elem = 1 := by
        dsimp only [g]
        rwa [Group.evalConjWord_comp_cast]
      rwa [Group.evalConjWord_def] at hg_eval
    let s : Fin 3 → Fin 3 := fun i ↦ ⟨(g i).right⁻¹.toAdd.val, (g i).right⁻¹.toAdd.val_lt⟩
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      inv_conj_smallGroup81Elem, ← map_mul, ← ofAdd_add] at hg_prod
    have hadd : smallGroup81ConjVec (s 0) +
        (smallGroup81ConjVec (s 1) + smallGroup81ConjVec (s 2)) = 0 :=
      Multiplicative.ofAdd.injective
        (SemidirectProduct.inl_injective (hg_prod.trans SemidirectProduct.inl.map_one.symm))
    rw [← add_assoc] at hadd
    exact no_triple_sum_zero_smallGroup81 s hadd
  omega

/-- The generalized order of `smallGroup81Elem` in the $3$-group `SmallGroup81Eight` is not a
power of $3$. -/
theorem not_exists_pow_three_generalizedOrder_smallGroup81Elem :
    ¬ ∃ r : ℕ, Group.generalizedOrder smallGroup81Elem = 3 ^ r := by
  rintro ⟨r, hr⟩
  rw [generalizedOrder_smallGroup81Elem] at hr
  rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr2
  · omega
  · omega
  · have h9 : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr2
    omega

/-- The $3$-group `SmallGroup81Eight` of order $81$ contains an element whose generalized order is
$6$ (hence not a power of $3$). -/
theorem exists_generalizedOrder_eq_six_smallGroup81Eight :
    ∃ g : SmallGroup81Eight, Group.generalizedOrder g = 6 ∧
      ¬ ∃ r : ℕ, Group.generalizedOrder g = 3 ^ r :=
  ⟨smallGroup81Elem, generalizedOrder_smallGroup81Elem,
    not_exists_pow_three_generalizedOrder_smallGroup81Elem⟩

end SmallGroup81Eight

end Papers.arxiv_2302_09589
