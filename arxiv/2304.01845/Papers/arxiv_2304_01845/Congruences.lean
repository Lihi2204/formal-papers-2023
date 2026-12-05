module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quotient
   quantum-Wajsberg algebras", arXiv:2304.01845, https://arxiv.org/abs/2304.01845. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_01845/README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2304_01845.DeductiveSystems
public import Papers.arxiv_2304_01845.Preliminaries

import Mathlib.Tactic.TFAE

/-!
# Congruences and Quotient Quantum-Wajsberg Algebras

Formalization of Section 4 (Congruences and quotient quantum-Wajsberg algebras) of Lavinia Corina
Ciungu, "Quotient quantum-Wajsberg algebras" (`arXiv:2304.01845`), covering the congruence
relation $\equiv_F$ induced by a deductive system $F$, its equivalent characterizations and
compatibility with all quantum-Wajsberg operations, the correspondence between congruences and
deductive systems, the quotient quantum-Wajsberg algebra $X / F$, element order $\mathrm{ord}(x)$,
locally finite quantum-Wajsberg algebras, the characterization of strongly maximal deductive
systems via local finiteness of $X / F$, and concrete Boolean and six-element orthomodular
quantum-Wajsberg witnesses.

## Main declarations

- Congruence relation $\equiv_F$ and basic properties: `qwRel`, `qwRel_def`, `qwRel_iff`,
  `qwRel_tfae`, `qwRel_iff_exists_leQ_imp_eq`, `qwRel_iff_exists_leQ_imp`,
  `exists_leQ_imp_eq_iff_exists_leQ_imp`, `imp_mem_of_qwRel_of_isQDeductive`, `mem_of_qwRel`,
  `qwRel_iff_imp_mem_of_isSupComm`, `qwRel_refl_of_isQDeductive`, `qwRel_refl`, `qwRel_symm`,
  `qwRel_trans`, `qwRel_equivalence`, `qwRel_bCompl`, `qwRel_odot`.
- Congruence predicates, bundled congruences, and correspondence with deductive systems:
  `IsQWCongruence`, `isQWCongruence_def`, `isQWCongruence_iff`, `bCompl_of_isQWCongruence`,
  `odot_of_isQWCongruence`, `cup_of_isQWCongruence`, `cap_of_isQWCongruence`,
  `oplus_of_isQWCongruence`, `QWCongruence`, `QWCongruence.isQWCongruence`,
  `QWCongruence.ofIsQWCongruence`, `QWCongruence.kernel`, `QWCongruence.isDeductive_kernel`,
  `qwRel_imp`, `isQWCongruence_qwRel`, `qwRel_one_right_iff`, `qwRel_one_left_iff`,
  `qwRel_zero_right_iff`, `qwRel_zero_left_iff`, `setOf_qwRel_one_eq`,
  `isDeductive_setOf_rel_one`, `mem_ds_setOf_rel_one`, `QWCongruence.ofDeductive`,
  `QWCongruence.kernel_ofDeductive`, `qwRel_oplus`, `qwRel_cup`, `qwRel_cap`, `qwRel_odotPow`,
  `qwRel_cup_and_cap`, `qwRel_singleton_one_iff`, `qwRel_univ_iff`.
- Quotient quantum-Wajsberg algebra $X / F$: `qwSetoid`, `QuotientQW`, `QuotientQW.mk`,
  `QuotientQW.ind`, `QuotientQW.inductionOn`, `QuotientQW.sound`, `QuotientQW.exact`,
  `QuotientQW.surjective_mk`, `QuotientQW.lift`, `QuotientQW.lift_mk`, `QuotientQW.lift₂`,
  `QuotientQW.lift₂_mk`, `instBEAlgebraQuotientQW`, `instBoundedBEAlgebraQuotientQW`,
  `instInvolutiveBEAlgebraQuotientQW`, `instQuantumWajsbergAlgebraQuotientQW`, `QuotientQW.mk_one`,
  `QuotientQW.mk_zero`, `QuotientQW.mk_imp`, `QuotientQW.mk_bCompl`, `QuotientQW.mk_cup`,
  `QuotientQW.mk_cap`, `QuotientQW.mk_odot`, `QuotientQW.mk_oplus`, `QuotientQW.mk_odotPow`,
  `QuotientQW.mk_eq_mk_iff`, `QuotientQW.mk_eq_one_iff`, `QuotientQW.one_eq_mk_iff`,
  `QuotientQW.mk_eq_zero_iff`, `QuotientQW.zero_eq_mk_iff`, `QuotientQW.ne_one_iff`,
  `QuotientQW.mk_le_mk_iff`, `QuotientQW.mk_leQ_mk_iff`, `QuotientQW.isSupComm_quotientQW`.
- Element order, local finiteness, and strong maximality characterization:
  `qwOrd`, `qwOrd_def`, `qwOrd_eq_top_iff`, `qwOrd_ne_top_iff`, `qwOrd_lt_top_iff`,
  `qwOrd_eq_natCast_iff`, `zero_ne_one_of_ne_one`, `zero_ne_one_of_nontrivial`,
  `qwOrd_lt_top_iff_of_ne_one`, `qwOrd_one`, `qwOrd_zero`, `IsLocallyFiniteQW`,
  `isLocallyFiniteQW_def`, `isLocallyFiniteQW_iff`, `isLocallyFiniteQW_iff_exists`,
  `isLocallyFiniteQW_of_subsingleton`, `isStronglyMaximalQDeductive_iff_isLocallyFiniteQW_quotient`.
- Concrete domain witnesses: `qwCongruence_singleton_one_bool`,
  `qwCongruence_singleton_one_sixElemOMLQW`, `isStronglyMaximalQDeductive_singleton_one_bool`,
  `isLocallyFiniteQW_bool`, `isLocallyFiniteQW_quotient_singleton_one_bool`,
  `qwOrd_b_sixElemOMLQW`, `not_isLocallyFiniteQW_sixElemOMLQW`,
  `not_isLocallyFiniteQW_quotient_singleton_one_sixElemOMLQW`,
  `isLocallyFiniteQW_quotient_univ_sixElemOMLQW`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`arXiv:2304.01845`,
lines 702–908): `\label{cqbe-10}`–`\label{cqbe-80}` and lines 889–894.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01845

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma odot_leQ_left_aux {X : Type*} [QuantumWajsbergAlgebra X] (a b : X) :
    leQ (odot a b) a := by
  have h := bCompl_leQ_bCompl (leQ_imp (bCompl a) b)
  rwa [bCompl_bCompl, ← odot_def, odot_comm] at h

private lemma odot_leQ_right_aux {X : Type*} [QuantumWajsbergAlgebra X] (a b : X) :
    leQ (odot a b) b := by
  rw [odot_comm]
  exact odot_leQ_left_aux b a

private lemma odot_leQ_odot_aux {X : Type*} [QuantumWajsbergAlgebra X] {a b c d : X}
    (hab : leQ a b) (hcd : leQ c d) : leQ (odot a c) (odot b d) := by
  have h1 : leQ (odot a c) (odot b c) := odot_leQ_odot_right hab c
  have h2 : leQ (odot b c) (odot b d) := by
    rw [odot_comm b c, odot_comm b d]
    exact odot_leQ_odot_right hcd b
  exact leQ_trans h1 h2

private lemma leQ_of_le_of_isSupComm_aux {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) {x y : X} (hxy : x ≤ y) : leQ x y :=
  ((isSupComm_iff_le_iff_leQ X).1 hcomm x y).1 hxy

private lemma leQ_imp_odot_of_leQ_aux {X : Type*} [QuantumWajsbergAlgebra X]
    {a b u v w : X} (hu : leQ u a) (hv1 : leQ v a) (hv2 : leQ v b) (hw : leQ w b) :
    leQ u (imp (odot (imp a v) (imp b w)) w) := by
  have heq :
      imp (odot (imp a v) (imp b w)) w = imp (imp a v) b := by
    calc
      imp (odot (imp a v) (imp b w)) w
        = imp (bCompl w) (bCompl (odot (imp a v) (imp b w))) := by rw [bCompl_imp_bCompl]
      _ = imp (bCompl w) (imp (imp a v) (bCompl (imp b w))) := by
        rw [odot_def, bCompl_bCompl]
      _ = imp (imp a v) (imp (bCompl w) (bCompl (imp b w))) := imp_left_comm _ _ _
      _ = imp (imp a v) (imp (imp b w) w) := by rw [bCompl_imp_bCompl]
      _ = imp (imp a v) (cup b w) := by rw [← cup_def]
      _ = imp (imp a v) b := by rw [← cup_eq_left_of_leQ hw]
  rw [heq]
  have hstep : leQ (imp (imp a v) v) (imp (imp a v) b) := imp_leQ_imp_of_leQ_right hv2 (imp a v)
  rw [← cup_def, ← cup_eq_left_of_leQ hv1] at hstep
  exact leQ_trans hu hstep

end PrivateHelpers

/-! ### Congruence Relation Induced by a Deductive System -/

section CongruenceRelation

/-- The relation $x \equiv_F y$ associated with a subset $F \subseteq X$ of an involutive BE
algebra: there exists $\lambda \in X$ such that $x, y \le_Q \lambda$ and
$\lambda \to x, \lambda \to y \in F$. -/
def qwRel {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x y : X) : Prop :=
  ∃ l : X, leQ x l ∧ leQ y l ∧ imp l x ∈ F ∧ imp l y ∈ F

/-- Definitional unfolding of `qwRel`. -/
lemma qwRel_def {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x y : X) :
    qwRel F x y = (∃ l : X, leQ x l ∧ leQ y l ∧ imp l x ∈ F ∧ imp l y ∈ F) :=
  rfl

/-- Characterization of `qwRel`. -/
@[simp, grind =]
lemma qwRel_iff {X : Type*} [InvolutiveBEAlgebra X] (F : Set X) (x y : X) :
    qwRel F x y ↔ ∃ l : X, leQ x l ∧ leQ y l ∧ imp l x ∈ F ∧ imp l y ∈ F :=
  Iff.rfl

/-- Reflexivity of `qwRel` whenever $F$ is a q-deductive system. -/
lemma qwRel_refl_of_isQDeductive {X : Type*} [InvolutiveBEAlgebra X] {F : Set X}
    (hF : IsQDeductive F) (x : X) : qwRel F x x :=
  ⟨x, leQ_refl x, leQ_refl x,
    by rw [BEAlgebra.imp_self]; exact one_mem_of_isQDeductive hF,
    by rw [BEAlgebra.imp_self]; exact one_mem_of_isQDeductive hF⟩

/-- Reflexivity of `qwRel` when $F$ is a deductive system. -/
lemma qwRel_refl {X : Type*} [InvolutiveBEAlgebra X] {F : Set X} (hF : IsDeductive F)
    (x : X) : qwRel F x x :=
  ⟨x, leQ_refl x, leQ_refl x,
    by rw [BEAlgebra.imp_self]; exact hF.1,
    by rw [BEAlgebra.imp_self]; exact hF.1⟩

/-- Symmetry of `qwRel` for any subset $F$. -/
lemma qwRel_symm {X : Type*} [InvolutiveBEAlgebra X] {F : Set X} {x y : X}
    (h : qwRel F x y) : qwRel F y x := by
  rcases h with ⟨l, hxl, hyl, hlx, hly⟩
  exact ⟨l, hyl, hxl, hly, hlx⟩

/-- Three-way characterization of $x \equiv_F y$ for a deductive system $F$ in a quantum-Wajsberg
algebra. -/
theorem qwRel_tfae {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    (x y : X) :
    List.TFAE
      [ qwRel F x y,
        ∃ a ∈ F, ∃ b ∈ F, leQ x a ∧ leQ y b ∧ imp a x = imp b y,
        ∃ a ∈ F, ∃ b ∈ F, leQ x (imp b y) ∧ leQ y (imp a x) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨l, hxl, hyl, hlx, hly⟩
    refine ⟨imp l x, hlx, imp l y, hly, leQ_imp x l, leQ_imp y l, ?_⟩
    rw [← cup_def, ← cup_def, ← cup_eq_left_of_leQ hxl, ← cup_eq_left_of_leQ hyl]
  tfae_have 2 → 1 := by
    rintro ⟨a, ha, b, hb, hxa, hyb, himp⟩
    refine ⟨imp a x, leQ_imp x a, ?_, ?_, ?_⟩
    · rw [himp]
      exact leQ_imp y b
    · rwa [← cup_def, ← cup_eq_left_of_leQ hxa]
    · rwa [himp, ← cup_def, ← cup_eq_left_of_leQ hyb]
  tfae_have 2 → 3 := by
    rintro ⟨a, ha, b, hb, _, _, himp⟩
    refine ⟨a, ha, b, hb, ?_, ?_⟩
    · rw [← himp]
      exact leQ_imp x a
    · rw [himp]
      exact leQ_imp y b
  tfae_have 3 → 2 := by
    rintro ⟨a, ha, b, hb, hxb, hya⟩
    let c : X := cup a x
    let d : X := imp (imp a x) y
    have hcF : c ∈ F := cup_mem_of_isDeductive hF ha x
    have hbd : imp b d = imp (imp a x) (imp b y) := imp_left_comm b (imp a x) y
    have hle_bd : leQ c (imp b d) := by
      rw [hbd]
      change leQ (cup a x) (imp (imp a x) (imp b y))
      rw [cup_def]
      exact imp_leQ_imp_of_leQ_right hxb (imp a x)
    have hdF : d ∈ F :=
      hF.2 hb (leQ_mem_of_isQDeductive (isQDeductive_of_isDeductive hF) hcF hle_bd)
    refine ⟨c, hcF, d, hdF, right_leQ_cup a x, leQ_imp y (imp a x), ?_⟩
    have hcx : imp c x = imp a x := (cup_imp_right a x).1
    have hdy : imp d y = imp a x := by
      change imp (imp (imp a x) y) y = imp a x
      rw [← cup_def, ← cup_eq_left_of_leQ hya]
    exact hcx.trans hdy.symm
  tfae_finish

/-- Equivalence between $x \equiv_F y$ and existence of $\alpha, \beta \in F$ with
$x \le_Q \alpha$, $y \le_Q \beta$, and $\alpha \to x = \beta \to y$. -/
theorem qwRel_iff_exists_leQ_imp_eq {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x y : X) :
    qwRel F x y ↔ ∃ a ∈ F, ∃ b ∈ F, leQ x a ∧ leQ y b ∧ imp a x = imp b y :=
  (qwRel_tfae hF x y).out 1 2

/-- Equivalence between $x \equiv_F y$ and existence of $\alpha, \beta \in F$ with
$x \le_Q \beta \to y$ and $y \le_Q \alpha \to x$. -/
theorem qwRel_iff_exists_leQ_imp {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x y : X) :
    qwRel F x y ↔ ∃ a ∈ F, ∃ b ∈ F, leQ x (imp b y) ∧ leQ y (imp a x) :=
  (qwRel_tfae hF x y).out 1 3

/-- Equivalence between the second and third characterizations of $x \equiv_F y$ for a deductive
system $F$. -/
theorem exists_leQ_imp_eq_iff_exists_leQ_imp {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x y : X) :
    (∃ a ∈ F, ∃ b ∈ F, leQ x a ∧ leQ y b ∧ imp a x = imp b y) ↔
      (∃ a ∈ F, ∃ b ∈ F, leQ x (imp b y) ∧ leQ y (imp a x)) :=
  (qwRel_tfae hF x y).out 2 3

/-- If $F \in \mathcal{DS}_q(X)$ and $x \equiv_F y$, then $x \to y \in F$ and $y \to x \in F$. -/
lemma imp_mem_of_qwRel_of_isQDeductive {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsQDeductive F) {x y : X} (h : qwRel F x y) : imp x y ∈ F ∧ imp y x ∈ F := by
  rcases (qwRel_iff F x y).1 h with ⟨a, hxa, hya, hax, hay⟩
  exact ⟨leQ_mem_of_isQDeductive hF hay (imp_leQ_imp_of_leQ_left hxa y),
    leQ_mem_of_isQDeductive hF hax (imp_leQ_imp_of_leQ_left hya x)⟩

/-- If $F \in \mathcal{DS}(X)$, $x \equiv_F y$, and $x \in F$, then $y \in F$. -/
lemma mem_of_qwRel {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y : X} (h : qwRel F x y) (hx : x ∈ F) : y ∈ F :=
  hF.2 hx (imp_mem_of_qwRel_of_isQDeductive (isQDeductive_of_isDeductive hF) h).1

/-- In a commutative quantum-Wajsberg algebra, $x \equiv_F y$ if and only if $x \to y \in F$
and $y \to x \in F$. -/
theorem qwRel_iff_imp_mem_of_isSupComm {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) {F : Set X} (hF : IsDeductive F) (x y : X) :
    qwRel F x y ↔ imp x y ∈ F ∧ imp y x ∈ F := by
  refine ⟨imp_mem_of_qwRel_of_isQDeductive (isQDeductive_of_isDeductive hF), ?_⟩
  rintro ⟨hxy, hyx⟩
  refine (qwRel_iff_exists_leQ_imp hF x y).2 ⟨imp y x, hyx, imp x y, hxy, ?_, ?_⟩
  · exact leQ_of_le_of_isSupComm_aux hcomm (le_imp_imp x y)
  · exact leQ_of_le_of_isSupComm_aux hcomm (le_imp_imp y x)

/-- Transitivity of `qwRel` for a deductive system $F$ in a quantum-Wajsberg algebra. -/
lemma qwRel_trans {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y z : X} (hxy : qwRel F x y) (hyz : qwRel F y z) : qwRel F x z := by
  rcases (qwRel_iff F x y).1 hxy with ⟨a, hxa, hya, hax, hay⟩
  rcases (qwRel_iff F y z).1 hyz with ⟨b, hyb, hzb, hby, hbz⟩
  let c : X := odot (imp a x) (imp b y)
  let d : X := odot (imp a y) (imp b z)
  have hcF : c ∈ F := odot_mem_of_isDeductive hF hax hby
  have hdF : d ∈ F := odot_mem_of_isDeductive hF hay hbz
  have hxd : leQ x (imp d z) := leQ_imp_odot_of_leQ_aux hxa hya hyb hzb
  have hzc : leQ z (imp c x) := by
    change leQ z (imp (odot (imp a x) (imp b y)) x)
    rw [odot_comm]
    exact leQ_imp_odot_of_leQ_aux hzb hyb hya hxa
  exact (qwRel_iff_exists_leQ_imp hF x z).2 ⟨c, hcF, d, hdF, hxd, hzc⟩

/-- For any deductive system $F$, `qwRel F` is an equivalence relation on $X$. -/
theorem qwRel_equivalence {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) : Equivalence (qwRel F) where
  refl := qwRel_refl hF
  symm := qwRel_symm
  trans := qwRel_trans hF

/-- Compatibility of `qwRel F` with complementation: $x \equiv_F y \implies x^* \equiv_F y^*$. -/
theorem qwRel_bCompl {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y : X} (h : qwRel F x y) : qwRel F (bCompl x) (bCompl y) := by
  rcases (qwRel_iff F x y).1 h with ⟨a, hxa, hya, hax, hay⟩
  let g : X := imp x (odot a (bCompl y))
  have hgx : leQ (bCompl x) g := by
    have h0 := leQ_bCompl_imp (bCompl x) (odot a (bCompl y))
    rwa [bCompl_bCompl] at h0
  have hgy : leQ (bCompl y) g := by
    have hstep : leQ (imp a (odot a (bCompl y))) g :=
      imp_leQ_imp_of_leQ_left hxa (odot a (bCompl y))
    have hby : bCompl (imp a y) = odot a (bCompl y) := by
      rw [odot_def, bCompl_bCompl]
    have ha_eq : imp a (odot a (bCompl y)) = bCompl y := by
      calc
        imp a (odot a (bCompl y))
          = imp (cup a y) (odot a (bCompl y)) := by rw [← cup_eq_left_of_leQ hya]
        _ = imp (imp (imp a y) y) (odot a (bCompl y)) := by rw [cup_def]
        _ = imp (imp (bCompl y) (bCompl (imp a y))) (odot a (bCompl y)) := by
          rw [bCompl_imp_bCompl]
        _ = imp (imp (bCompl y) (odot a (bCompl y))) (odot a (bCompl y)) := by rw [hby]
        _ = cup (bCompl y) (odot a (bCompl y)) := by rw [← cup_def]
        _ = bCompl y := by rw [← cup_eq_left_of_leQ (odot_leQ_right_aux a (bCompl y))]
    rwa [ha_eq] at hstep
  have hgxF : imp g (bCompl x) ∈ F := by
    have heq : imp g (bCompl x) = cup (imp a y) (bCompl x) := by
      calc
        imp g (bCompl x)
          = imp (imp x (odot a (bCompl y))) (bCompl x) := rfl
        _ = imp (imp (bCompl (odot a (bCompl y))) (bCompl x)) (bCompl x) := by
          rw [bCompl_imp_bCompl]
        _ = cup (bCompl (odot a (bCompl y))) (bCompl x) := by rw [← cup_def]
        _ = cup (imp a y) (bCompl x) := by rw [odot_def, bCompl_bCompl, bCompl_bCompl]
    rw [heq]
    exact cup_mem_of_isDeductive hF hay (bCompl x)
  have hgyF : imp g (bCompl y) ∈ F := by
    have hprod_leQ :
        leQ (odot (odot (imp a x) (imp a y)) y) (odot (odot (imp a x) (imp a y)) a) := by
      rw [odot_comm _ y, odot_comm _ a]
      exact odot_leQ_odot_right hya (odot (imp a x) (imp a y))
    have himp_leQ :
        leQ (imp (bCompl (odot (odot (imp a x) (imp a y)) y)) (bCompl y))
          (imp (bCompl (odot (odot (imp a x) (imp a y)) a)) (bCompl y)) :=
      imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hprod_leQ) (bCompl y)
    have hlhs :
        imp (bCompl (odot (odot (imp a x) (imp a y)) y)) (bCompl y) =
          cup (odot (imp a x) (imp a y)) (bCompl y) := by
      rw [odot_def, bCompl_bCompl, ← cup_def]
    have hrhs :
        bCompl (odot (odot (imp a x) (imp a y)) a) = g := by
      have hx_eq : odot (imp a x) a = x := imp_odot_eq_of_leQ hxa
      have hassoc :
          odot (odot (imp a x) (imp a y)) a = odot (imp a y) x := by
        calc
          odot (odot (imp a x) (imp a y)) a
            = odot (odot (imp a y) (imp a x)) a := by rw [odot_comm (imp a x) (imp a y)]
          _ = odot (imp a y) (odot (imp a x) a) := odot_assoc _ _ _
          _ = odot (imp a y) x := by rw [hx_eq]
      rw [hassoc, ← imp_odot_bCompl]
    rw [hlhs, hrhs] at himp_leQ
    have hmem : cup (odot (imp a x) (imp a y)) (bCompl y) ∈ F :=
      cup_mem_of_isDeductive hF (odot_mem_of_isDeductive hF hax hay) (bCompl y)
    exact leQ_mem_of_isQDeductive (isQDeductive_of_isDeductive hF) hmem himp_leQ
  exact (qwRel_iff F (bCompl x) (bCompl y)).2 ⟨g, hgx, hgy, hgxF, hgyF⟩

/-- Compatibility of `qwRel F` with $\odot$: $x \equiv_F y$ and $u \equiv_F v$ imply
$x \odot u \equiv_F y \odot v$. -/
theorem qwRel_odot {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) : qwRel F (odot x u) (odot y v) := by
  rcases (qwRel_iff F x y).1 hxy with ⟨a, hxa, hya, hax, hay⟩
  rcases (qwRel_iff F u v).1 huv with ⟨b, hub, hvb, hbu, hbv⟩
  let g : X := odot a b
  have imp_mem :
      ∀ {p q r s : X}, leQ p r → leQ q s → imp r p ∈ F → imp s q ∈ F →
        imp (odot r s) (odot p q) ∈ F := by
    intro p q r s hpr hqs hrp hsq
    have h1 :
        imp (odot (imp r p) (imp s q)) (imp (odot r s) (odot p q)) = 1 := by
      rw [imp_imp_eq_odot_imp]
      have hprod : odot (odot (imp r p) (imp s q)) (odot r s) = odot p q := by
        calc
          odot (odot (imp r p) (imp s q)) (odot r s)
            = odot (odot (imp r p) r) (odot (imp s q) s) := by
              simp only [odot_assoc]
              congr 1
              rw [← odot_assoc (imp s q), odot_comm (imp s q) r, odot_assoc]
          _ = odot p q := by rw [imp_odot_eq_of_leQ hpr, imp_odot_eq_of_leQ hqs]
      rw [hprod, BEAlgebra.imp_self]
    exact hF.2 (odot_mem_of_isDeductive hF hrp hsq) (h1.symm ▸ hF.1)
  exact (qwRel_iff F (odot x u) (odot y v)).2
    ⟨g, odot_leQ_odot_aux hxa hub, odot_leQ_odot_aux hya hvb,
      imp_mem hxa hub hax hbu, imp_mem hya hvb hay hbv⟩

end CongruenceRelation

/-! ### Congruences and Correspondence with Deductive Systems -/

section Congruences

/-- A relation $r$ on an involutive BE algebra $X$ is a *congruence* if it is an equivalence
relation compatible with implication $\to$. -/
def IsQWCongruence {X : Type*} [InvolutiveBEAlgebra X] (r : X → X → Prop) : Prop :=
  Equivalence r ∧ ∀ ⦃x y u v : X⦄, r x y → r u v → r (imp x u) (imp y v)

/-- Definitional unfolding of `IsQWCongruence`. -/
lemma isQWCongruence_def {X : Type*} [InvolutiveBEAlgebra X] (r : X → X → Prop) :
    IsQWCongruence r =
      (Equivalence r ∧ ∀ ⦃x y u v : X⦄, r x y → r u v → r (imp x u) (imp y v)) :=
  rfl

/-- Characterization of `IsQWCongruence`. -/
@[simp, grind =]
lemma isQWCongruence_iff {X : Type*} [InvolutiveBEAlgebra X] (r : X → X → Prop) :
    IsQWCongruence r ↔
      Equivalence r ∧ ∀ ⦃x y u v : X⦄, r x y → r u v → r (imp x u) (imp y v) :=
  Iff.rfl

/-- Any quantum-Wajsberg congruence is compatible with complementation $^*$. -/
lemma bCompl_of_isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) {x y : X} (hxy : r x y) : r (bCompl x) (bCompl y) := by
  rw [bCompl_def, bCompl_def]
  exact hr.2 hxy (hr.1.refl 0)

/-- Any quantum-Wajsberg congruence is compatible with $\odot$. -/
lemma odot_of_isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) {x y u v : X} (hxy : r x y) (huv : r u v) :
    r (odot x u) (odot y v) := by
  rw [odot_def, odot_def]
  exact bCompl_of_isQWCongruence hr (hr.2 hxy (bCompl_of_isQWCongruence hr huv))

/-- Any quantum-Wajsberg congruence is compatible with $\Cup$. -/
lemma cup_of_isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) {x y u v : X} (hxy : r x y) (huv : r u v) :
    r (cup x u) (cup y v) := by
  rw [cup_def, cup_def]
  exact hr.2 (hr.2 hxy huv) huv

/-- Any quantum-Wajsberg congruence is compatible with $\Cap$. -/
lemma cap_of_isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) {x y u v : X} (hxy : r x y) (huv : r u v) :
    r (cap x u) (cap y v) := by
  rw [cap_eq_bCompl_cup_bCompl, cap_eq_bCompl_cup_bCompl]
  exact bCompl_of_isQWCongruence hr
    (cup_of_isQWCongruence hr (bCompl_of_isQWCongruence hr hxy) (bCompl_of_isQWCongruence hr huv))

/-- Any quantum-Wajsberg congruence is compatible with $\oplus$. -/
lemma oplus_of_isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) {x y u v : X} (hxy : r x y) (huv : r u v) :
    r (oplus x u) (oplus y v) := by
  rw [oplus_def, oplus_def]
  exact hr.2 (bCompl_of_isQWCongruence hr hxy) huv

/-- Bundled congruence relation on an involutive BE algebra. -/
@[ext]
structure QWCongruence (X : Type*) [InvolutiveBEAlgebra X] extends Setoid X where
  /-- Compatibility of the underlying equivalence relation with implication $\to$. -/
  imp' : ∀ ⦃x y u v : X⦄, r x y → r u v → r (imp x u) (imp y v)

namespace QWCongruence

/-- Every bundled `QWCongruence` satisfies `IsQWCongruence`. -/
lemma isQWCongruence {X : Type*} [InvolutiveBEAlgebra X] (c : QWCongruence X) :
    IsQWCongruence c.r :=
  ⟨c.iseqv, c.imp'⟩

/-- Package an `IsQWCongruence` proof as a `QWCongruence`. -/
def ofIsQWCongruence {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) : QWCongruence X where
  r := r
  iseqv := hr.1
  imp' := hr.2

/-- The congruence class of $1$ under a congruence $c$, i.e.
$\{x \in X \mid c.\mathrm{r}\ x\ 1\}$. -/
def kernel {X : Type*} [InvolutiveBEAlgebra X] (c : QWCongruence X) : Set X :=
  {x : X | c.r x 1}

end QWCongruence

/-- Compatibility of `qwRel F` with implication $\to$. -/
theorem qwRel_imp {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) : qwRel F (imp x u) (imp y v) := by
  rw [imp_eq_bCompl_odot_bCompl x u, imp_eq_bCompl_odot_bCompl y v]
  exact qwRel_bCompl hF (qwRel_odot hF hxy (qwRel_bCompl hF huv))

/-- For any deductive system $F$, `qwRel F` is a congruence on $X$. -/
theorem isQWCongruence_qwRel {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) : IsQWCongruence (qwRel F) :=
  ⟨qwRel_equivalence hF, fun _ _ _ _ hxy huv ↦ qwRel_imp hF hxy huv⟩

/-- Characterization $x \equiv_F 1 \iff x \in F$ for a deductive system $F$. -/
theorem qwRel_one_right_iff {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x : X) : qwRel F x 1 ↔ x ∈ F := by
  constructor
  · intro h
    exact mem_of_qwRel hF (qwRel_symm h) hF.1
  · intro hx
    refine (qwRel_iff F x 1).2 ⟨1, leQ_one x, leQ_one 1, ?_, ?_⟩
    · rwa [one_imp]
    · rw [one_imp]; exact hF.1

/-- Characterization $1 \equiv_F x \iff x \in F$ for a deductive system $F$. -/
theorem qwRel_one_left_iff {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x : X) : qwRel F 1 x ↔ x ∈ F :=
  ⟨fun h ↦ (qwRel_one_right_iff hF x).1 (qwRel_symm h),
   fun hx ↦ qwRel_symm ((qwRel_one_right_iff hF x).2 hx)⟩

/-- Characterization $x \equiv_F 0 \iff x^* \in F$ for a deductive system $F$. -/
theorem qwRel_zero_right_iff {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x : X) : qwRel F x 0 ↔ bCompl x ∈ F := by
  constructor
  · intro h
    have hc : qwRel F (bCompl x) 1 := by
      simpa only [bCompl_zero] using qwRel_bCompl hF h
    exact (qwRel_one_right_iff hF (bCompl x)).1 hc
  · intro hx
    have hc : qwRel F (bCompl x) 1 := (qwRel_one_right_iff hF (bCompl x)).2 hx
    simpa only [bCompl_bCompl, bCompl_one] using qwRel_bCompl hF hc

/-- Characterization $0 \equiv_F x \iff x^* \in F$ for a deductive system $F$. -/
theorem qwRel_zero_left_iff {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) (x : X) : qwRel F 0 x ↔ bCompl x ∈ F :=
  ⟨fun h ↦ (qwRel_zero_right_iff hF x).1 (qwRel_symm h),
   fun hx ↦ qwRel_symm ((qwRel_zero_right_iff hF x).2 hx)⟩

/-- For any deductive system $F$, $\{x \in X \mid x \equiv_F 1\} = F$. -/
theorem setOf_qwRel_one_eq {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X}
    (hF : IsDeductive F) : {x : X | qwRel F x 1} = F :=
  Set.ext fun x ↦ qwRel_one_right_iff hF x

/-- Conversely, for any congruence relation $r$ on $X$, $\{x \in X \mid r\ x\ 1\}$ is a deductive
system of $X$. -/
theorem isDeductive_setOf_rel_one {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) : IsDeductive {x : X | r x 1} := by
  refine ⟨hr.1.refl 1, fun x y hx hxy ↦ ?_⟩
  have h1 : r (imp x y) (imp 1 y) := hr.2 hx (hr.1.refl y)
  rw [one_imp] at h1
  exact hr.1.symm (hr.1.trans (hr.1.symm hxy) h1)

/-- For any congruence $r$, $\{x \in X \mid r\ x\ 1\} \in \mathcal{DS}(X)$. -/
theorem mem_ds_setOf_rel_one {X : Type*} [InvolutiveBEAlgebra X] {r : X → X → Prop}
    (hr : IsQWCongruence r) : {x : X | r x 1} ∈ DS X :=
  isDeductive_setOf_rel_one hr

namespace QWCongruence

/-- The kernel $\{x \in X \mid c.\mathrm{r}\ x\ 1\}$ of any `QWCongruence` is a deductive
system. -/
lemma isDeductive_kernel {X : Type*} [InvolutiveBEAlgebra X] (c : QWCongruence X) :
    IsDeductive c.kernel :=
  isDeductive_setOf_rel_one c.isQWCongruence

/-- The bundled congruence `QWCongruence` induced by a deductive system $F$. -/
def ofDeductive {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    QWCongruence X :=
  ofIsQWCongruence (r := qwRel F) (isQWCongruence_qwRel hF)

/-- The kernel of `QWCongruence.ofDeductive F hF` equals $F$. -/
lemma kernel_ofDeductive {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X)
    (hF : IsDeductive F) : (ofDeductive F hF).kernel = F :=
  setOf_qwRel_one_eq hF

end QWCongruence

/-- Compatibility of `qwRel F` with $\oplus$. -/
theorem qwRel_oplus {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) : qwRel F (oplus x u) (oplus y v) :=
  oplus_of_isQWCongruence (isQWCongruence_qwRel hF) hxy huv

/-- Compatibility of `qwRel F` with $\Cup$. -/
theorem qwRel_cup {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) : qwRel F (cup x u) (cup y v) :=
  cup_of_isQWCongruence (isQWCongruence_qwRel hF) hxy huv

/-- Compatibility of `qwRel F` with $\Cap$. -/
theorem qwRel_cap {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) : qwRel F (cap x u) (cap y v) :=
  cap_of_isQWCongruence (isQWCongruence_qwRel hF) hxy huv

/-- Compatibility of `qwRel F` with iterated $\odot$-powers $x^n$. -/
theorem qwRel_odotPow {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y : X} (hxy : qwRel F x y) (n : ℕ) : qwRel F (odotPow x n) (odotPow y n) := by
  induction n with
  | zero => simp only [odotPow_zero]; exact qwRel_refl hF 1
  | succ n ih => simp only [odotPow_succ]; exact qwRel_odot hF ih hxy

/-- For any $F \in \mathcal{DS}(X)$, $x \equiv_F y$ and $u \equiv_F v$ imply
$x \Cup u \equiv_F y \Cup v$ and $x \Cap u \equiv_F y \Cap v$. -/
theorem qwRel_cup_and_cap {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F)
    {x y u v : X} (hxy : qwRel F x y) (huv : qwRel F u v) :
    qwRel F (cup x u) (cup y v) ∧ qwRel F (cap x u) (cap y v) :=
  ⟨qwRel_cup hF hxy huv, qwRel_cap hF hxy huv⟩

/-- The congruence induced by $\{1\}$ is equality. -/
theorem qwRel_singleton_one_iff {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    qwRel ({(1 : X)} : Set X) x y ↔ x = y := by
  constructor
  · rintro ⟨l, hxl, hyl, hlx, hly⟩
    rw [Set.mem_singleton_iff] at hlx hly
    exact eq_of_leQ_of_imp_eq hxl hyl (hlx.trans hly.symm)
  · rintro rfl
    exact qwRel_refl (isDeductive_singleton_one X) x

/-- The congruence induced by `Set.univ` relates all pairs of elements. -/
theorem qwRel_univ_iff {X : Type*} [QuantumWajsbergAlgebra X] (x y : X) :
    qwRel (Set.univ : Set X) x y ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ (qwRel_iff Set.univ x y).2 ⟨1, leQ_one x, leQ_one y, trivial, trivial⟩⟩

end Congruences

/-! ### Quotient Quantum-Wajsberg Algebra -/

section QuotientQuantumWajsberg

/-- The `Setoid` on a quantum-Wajsberg algebra $X$ given by the congruence $\equiv_F$ of a
deductive system $F$. -/
def qwSetoid {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    Setoid X :=
  ⟨qwRel F, qwRel_equivalence hF⟩

/-- The quotient quantum-Wajsberg algebra $X / F$ induced by a deductive system $F$. -/
def QuotientQW {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    Type _ :=
  Quotient (qwSetoid F hF)

namespace QuotientQW

/-- Canonical projection $x \mapsto [x]_F$ from $X$ to $X / F$. -/
def mk {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) (x : X) :
    QuotientQW F hF :=
  Quotient.mk (qwSetoid F hF) x

/-- Induction principle on `QuotientQW F hF`. -/
@[induction_eliminator, cases_eliminator]
theorem ind {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} {hF : IsDeductive F}
    {motive : QuotientQW F hF → Prop} (h : ∀ x : X, motive (mk F hF x))
    (q : QuotientQW F hF) : motive q :=
  Quotient.ind h q

/-- Induction helper with explicit target `q : QuotientQW F hF`. -/
theorem inductionOn {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} {hF : IsDeductive F}
    (q : QuotientQW F hF) {motive : QuotientQW F hF → Prop}
    (h : ∀ x : X, motive (mk F hF x)) : motive q :=
  Quotient.inductionOn q h

/-- Equal congruence classes from $x \equiv_F y$. -/
theorem sound {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} {hF : IsDeductive F}
    {x y : X} (h : qwRel F x y) : mk F hF x = mk F hF y :=
  Quotient.sound h

/-- Recover $x \equiv_F y$ from equality of classes in $X / F$. -/
theorem exact {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} {hF : IsDeductive F}
    {x y : X} (h : mk F hF x = mk F hF y) : qwRel F x y :=
  Quotient.exact h

/-- Surjectivity of the quotient projection $X \to X / F$. -/
theorem surjective_mk {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    Function.Surjective (mk F hF) :=
  Quotient.mk_surjective

/-- Descent of a unary function along `QuotientQW.mk`. -/
def lift {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    {β : Sort*} (f : X → β) (hf : ∀ x y : X, qwRel F x y → f x = f y) :
    QuotientQW F hF → β :=
  Quotient.lift (s := qwSetoid F hF) f hf

/-- Evaluation of `QuotientQW.lift` on `QuotientQW.mk`. -/
@[simp]
theorem lift_mk {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    {β : Sort*} (f : X → β) (hf : ∀ x y : X, qwRel F x y → f x = f y) (x : X) :
    lift F hF f hf (mk F hF x) = f x :=
  rfl

/-- Descent of a binary function along `QuotientQW.mk`. -/
def lift₂ {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    {β : Sort*} (f : X → X → β)
    (hf : ∀ x₁ y₁ x₂ y₂ : X, qwRel F x₁ x₂ → qwRel F y₁ y₂ → f x₁ y₁ = f x₂ y₂) :
    QuotientQW F hF → QuotientQW F hF → β :=
  Quotient.lift₂ (s₁ := qwSetoid F hF) (s₂ := qwSetoid F hF) f hf

/-- Evaluation of `QuotientQW.lift₂` on `QuotientQW.mk`. -/
@[simp]
theorem lift₂_mk {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    {β : Sort*} (f : X → X → β)
    (hf : ∀ x₁ y₁ x₂ y₂ : X, qwRel F x₁ x₂ → qwRel F y₁ y₂ → f x₁ y₁ = f x₂ y₂) (x y : X) :
    lift₂ F hF f hf (mk F hF x) (mk F hF y) = f x y :=
  rfl

/-- Equivalence of quotient classes in $X / F$ with $\equiv_F$. -/
@[simp]
theorem mk_eq_mk_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : mk F hF x = mk F hF y ↔ qwRel F x y :=
  Quotient.eq (r := qwSetoid F hF)

end QuotientQW

/-- Canonical BE algebra structure on the quotient $X / F$. -/
instance instBEAlgebraQuotientQW {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) (hF : IsDeductive F) : BEAlgebra (QuotientQW F hF) where
  one := QuotientQW.mk F hF 1
  imp := QuotientQW.lift₂ F hF (fun x y ↦ QuotientQW.mk F hF (imp x y))
    (fun _ _ _ _ hx hy ↦ QuotientQW.sound (qwRel_imp hF hx hy))
  le a b :=
    QuotientQW.lift₂ F hF (fun x y ↦ QuotientQW.mk F hF (imp x y))
      (fun _ _ _ _ hx hy ↦ QuotientQW.sound (qwRel_imp hF hx hy)) a b =
      QuotientQW.mk F hF 1
  imp_self a := by
    induction a with | _ x =>
    exact congrArg (QuotientQW.mk F hF) (BEAlgebra.imp_self x)
  imp_one a := by
    induction a with | _ x =>
    exact congrArg (QuotientQW.mk F hF) (BEAlgebra.imp_one x)
  one_imp a := by
    induction a with | _ x =>
    exact congrArg (QuotientQW.mk F hF) (BEAlgebra.one_imp x)
  imp_left_comm a b c := by
    induction a with | _ x =>
    induction b with | _ y =>
    induction c with | _ z =>
    exact congrArg (QuotientQW.mk F hF) (BEAlgebra.imp_left_comm x y z)
  le_iff_imp_eq_one _ _ := Iff.rfl

namespace QuotientQW

/-- The quotient map preserves $1$. -/
@[simp]
theorem mk_one {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    mk F hF 1 = 1 :=
  rfl

/-- The quotient map preserves $\to$. -/
@[simp]
theorem mk_imp {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : imp (mk F hF x) (mk F hF y) = mk F hF (imp x y) :=
  rfl

/-- The quotient map preserves $\Cup$. -/
@[simp]
theorem mk_cup {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : cup (mk F hF x) (mk F hF y) = mk F hF (cup x y) := by
  rw [cup_def, cup_def, mk_imp, mk_imp]

end QuotientQW

/-- Canonical bounded BE algebra structure on the quotient $X / F$. -/
instance instBoundedBEAlgebraQuotientQW {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) (hF : IsDeductive F) : BoundedBEAlgebra (QuotientQW F hF) where
  zero := QuotientQW.mk F hF 0
  zero_le a := by
    induction a with | _ x =>
    rw [BEAlgebra.le_iff_imp_eq_one]
    exact congrArg (QuotientQW.mk F hF) (BoundedBEAlgebra.zero_imp x)

namespace QuotientQW

/-- The quotient map preserves $0$. -/
@[simp]
theorem mk_zero {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F) :
    mk F hF 0 = 0 :=
  rfl

/-- The quotient map preserves complementation $^*$. -/
@[simp]
theorem mk_bCompl {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : bCompl (mk F hF x) = mk F hF (bCompl x) := by
  rw [bCompl_def, bCompl_def, ← mk_zero, mk_imp]

end QuotientQW

/-- Canonical involutive BE algebra structure on the quotient $X / F$. -/
instance instInvolutiveBEAlgebraQuotientQW {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) (hF : IsDeductive F) : InvolutiveBEAlgebra (QuotientQW F hF) where
  bCompl_bCompl a := by
    induction a with | _ x =>
    rw [QuotientQW.mk_bCompl, QuotientQW.mk_bCompl, InvolutiveBEAlgebra.bCompl_bCompl]

namespace QuotientQW

/-- The quotient map preserves $\Cap$. -/
@[simp]
theorem mk_cap {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : cap (mk F hF x) (mk F hF y) = mk F hF (cap x y) := by
  rw [cap_def, cap_def, mk_bCompl, mk_bCompl, mk_imp, mk_imp, mk_bCompl]

/-- The quotient map preserves $\odot$. -/
@[simp]
theorem mk_odot {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : odot (mk F hF x) (mk F hF y) = mk F hF (odot x y) := by
  rw [odot_def, odot_def, mk_bCompl, mk_imp, mk_bCompl]

/-- The quotient map preserves $\oplus$. -/
@[simp]
theorem mk_oplus {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : oplus (mk F hF x) (mk F hF y) = mk F hF (oplus x y) := by
  rw [oplus_def, oplus_def, mk_bCompl, mk_imp]

/-- The quotient map preserves iterated $\odot$-powers $x^n$. -/
@[simp]
theorem mk_odotPow {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) (n : ℕ) : odotPow (mk F hF x) n = mk F hF (odotPow x n) := by
  induction n with
  | zero => rw [odotPow_zero, odotPow_zero, mk_one]
  | succ n ih => rw [odotPow_succ, odotPow_succ, ih, mk_odot]

end QuotientQW

/-- Canonical quantum-Wajsberg algebra structure on the quotient $X / F$. -/
instance instQuantumWajsbergAlgebraQuotientQW {X : Type*} [QuantumWajsbergAlgebra X]
    (F : Set X) (hF : IsDeductive F) : QuantumWajsbergAlgebra (QuotientQW F hF) where
  imp_cap_cap a b c := by
    induction a with | _ x =>
    induction b with | _ y =>
    induction c with | _ z =>
    simp only [QuotientQW.mk_cap, QuotientQW.mk_imp, QuantumWajsbergAlgebra.imp_cap_cap]

namespace QuotientQW

/-- Characterization $[x]_F = 1 \iff x \in F$. -/
@[simp]
theorem mk_eq_one_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : mk F hF x = 1 ↔ x ∈ F := by
  rw [← mk_one F hF, mk_eq_mk_iff]
  exact qwRel_one_right_iff hF x

/-- Characterization $1 = [x]_F \iff x \in F$. -/
@[simp]
theorem one_eq_mk_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : 1 = mk F hF x ↔ x ∈ F := by
  rw [eq_comm, mk_eq_one_iff]

/-- Characterization $[x]_F = 0 \iff x^* \in F$. -/
@[simp]
theorem mk_eq_zero_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : mk F hF x = 0 ↔ bCompl x ∈ F := by
  rw [← mk_zero F hF, mk_eq_mk_iff]
  exact qwRel_zero_right_iff hF x

/-- Characterization $0 = [x]_F \iff x^* \in F$. -/
@[simp]
theorem zero_eq_mk_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : 0 = mk F hF x ↔ bCompl x ∈ F := by
  rw [eq_comm, mk_eq_zero_iff]

/-- Characterization $[x]_F \neq 1 \iff x \notin F$. -/
theorem ne_one_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x : X) : mk F hF x ≠ 1 ↔ x ∉ F :=
  not_congr (mk_eq_one_iff F hF x)

/-- Characterization $[x]_F \le [y]_F \iff x \to y \in F$. -/
@[simp]
theorem mk_le_mk_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : mk F hF x ≤ mk F hF y ↔ imp x y ∈ F := by
  rw [BEAlgebra.le_iff_imp_eq_one, mk_imp, mk_eq_one_iff]

/-- Characterization $[x]_F \le_Q [y]_F \iff x \equiv_F x \Cap y$. -/
@[simp]
theorem mk_leQ_mk_iff {X : Type*} [QuantumWajsbergAlgebra X] (F : Set X) (hF : IsDeductive F)
    (x y : X) : leQ (mk F hF x) (mk F hF y) ↔ qwRel F x (cap x y) := by
  rw [leQ_iff, mk_cap, mk_eq_mk_iff]

/-- If $X$ is commutative, then so is the quotient quantum-Wajsberg algebra $X / F$. -/
theorem isSupComm_quotientQW {X : Type*} [QuantumWajsbergAlgebra X]
    (hcomm : BEAlgebra.IsSupComm X) (F : Set X) (hF : IsDeductive F) :
    BEAlgebra.IsSupComm (QuotientQW F hF) := by
  rw [BEAlgebra.isSupComm_iff]
  intro a b
  induction a with | _ x =>
  induction b with | _ y =>
  simp only [mk_cup, (BEAlgebra.isSupComm_iff.mp hcomm) x y]

end QuotientQW

end QuotientQuantumWajsberg

/-! ### Element Order, Local Finiteness, and Strong Maximality -/

section OrderAndLocalFiniteness

/-- The *order* $\mathrm{ord}(x) \in \mathbb{N}^\infty$ of an element $x$ in an involutive BE
algebra: the smallest $n \in \mathbb{N}$ such that $x^n = 0$, or $\infty$ (`⊤`) if no such $n$
exists. -/
noncomputable def qwOrd {X : Type*} [InvolutiveBEAlgebra X] (x : X) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | odotPow x n = 0})

/-- Definitional unfolding of `qwOrd`. -/
lemma qwOrd_def {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    qwOrd x = sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | odotPow x n = 0}) :=
  rfl

/-- Characterization of infinite order: $\mathrm{ord}(x) = \infty$ if and only if $x^n \neq 0$ for
all $n \in \mathbb{N}$. -/
theorem qwOrd_eq_top_iff {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    qwOrd x = ⊤ ↔ ∀ n : ℕ, odotPow x n ≠ 0 := by
  rw [qwOrd_def, sInf_eq_top]
  constructor
  · intro h n hn
    exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, hn, rfl⟩)
  · rintro h _ ⟨n, hn, rfl⟩
    exact False.elim (h n hn)

/-- Characterization of finite order: $\mathrm{ord}(x) \neq \infty$ if and only if $x^n = 0$ for
some $n \in \mathbb{N}$. -/
theorem qwOrd_ne_top_iff {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    qwOrd x ≠ ⊤ ↔ ∃ n : ℕ, odotPow x n = 0 := by
  rw [ne_eq, qwOrd_eq_top_iff]
  push Not
  rfl

/-- Characterization $\mathrm{ord}(x) < \infty \iff \exists n \in \mathbb{N},\, x^n = 0$. -/
theorem qwOrd_lt_top_iff {X : Type*} [InvolutiveBEAlgebra X] (x : X) :
    qwOrd x < ⊤ ↔ ∃ n : ℕ, odotPow x n = 0 := by
  rw [lt_top_iff_ne_top, qwOrd_ne_top_iff]

/-- Exact characterization of $\mathrm{ord}(x) = n$ as the least $n \in \mathbb{N}$ with
$x^n = 0$. -/
theorem qwOrd_eq_natCast_iff {X : Type*} [InvolutiveBEAlgebra X] (x : X) (n : ℕ) :
    qwOrd x = (n : ℕ∞) ↔ odotPow x n = 0 ∧ ∀ m : ℕ, m < n → odotPow x m ≠ 0 := by
  let S : Set ℕ := {k : ℕ | odotPow x k = 0}
  have hsInf : ∀ hS : S.Nonempty, qwOrd x = ((sInf S : ℕ) : ℕ∞) := fun hS ↦ by
    rw [qwOrd_def, sInf_image, ← ENat.natCast_sInf hS]
  constructor
  · intro h
    have hlt : qwOrd x < ⊤ := by rw [h]; exact ENat.natCast_lt_top n
    obtain ⟨k, hk⟩ := (qwOrd_lt_top_iff x).1 hlt
    have hS : S.Nonempty := ⟨k, hk⟩
    have hEq : sInf S = n := by
      have hcast : ((sInf S : ℕ) : ℕ∞) = (n : ℕ∞) := (hsInf hS).symm.trans h
      exact Nat.cast_injective hcast
    refine ⟨hEq ▸ Nat.sInf_mem hS, fun m hm hm0 ↦ ?_⟩
    have hle : sInf S ≤ m := Nat.sInf_le hm0
    omega
  · rintro ⟨hn, hmin⟩
    have hS : S.Nonempty := ⟨n, hn⟩
    rw [hsInf hS]
    congr 1
    refine le_antisymm (Nat.sInf_le hn) ?_
    exact le_csInf hS fun m hm ↦ by
      by_contra hlt
      push Not at hlt
      exact hmin m hlt hm

/-- If a bounded BE algebra contains an element $x \neq 1$, then $0 \neq 1$. -/
lemma zero_ne_one_of_ne_one {X : Type*} [BoundedBEAlgebra X] {x : X} (hx : x ≠ 1) :
    (0 : X) ≠ 1 := by
  intro h01
  apply hx
  calc
    x = imp 1 x := (BEAlgebra.one_imp x).symm
    _ = imp 0 x := by rw [h01]
    _ = 1 := BoundedBEAlgebra.zero_imp x

/-- In any nontrivial bounded BE algebra, $0 \neq 1$. -/
lemma zero_ne_one_of_nontrivial {X : Type*} [BoundedBEAlgebra X] [Nontrivial X] :
    (0 : X) ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (1 : X)
  exact zero_ne_one_of_ne_one hx

/-- For any $x \neq 1$, $\mathrm{ord}(x) < \infty$ if and only if there exists $n \ge 1$ with
$x^n = 0$. -/
theorem qwOrd_lt_top_iff_of_ne_one {X : Type*} [InvolutiveBEAlgebra X] {x : X} (hx : x ≠ 1) :
    qwOrd x < ⊤ ↔ ∃ n : ℕ, 1 ≤ n ∧ odotPow x n = 0 := by
  rw [qwOrd_lt_top_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      rw [odotPow_zero] at hn
      exact False.elim (zero_ne_one_of_ne_one hx hn.symm)
    | succ k => exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- In any nontrivial involutive BE algebra, $\mathrm{ord}(1) = \infty$. -/
@[simp]
theorem qwOrd_one {X : Type*} [InvolutiveBEAlgebra X] [Nontrivial X] :
    qwOrd (1 : X) = ⊤ := by
  rw [qwOrd_eq_top_iff]
  intro n
  rw [one_odotPow]
  exact (zero_ne_one_of_nontrivial).symm

/-- In any nontrivial involutive BE algebra, $\mathrm{ord}(0) = 1$. -/
@[simp]
theorem qwOrd_zero {X : Type*} [InvolutiveBEAlgebra X] [Nontrivial X] :
    qwOrd (0 : X) = 1 := by
  change qwOrd (0 : X) = ((1 : ℕ) : ℕ∞)
  rw [qwOrd_eq_natCast_iff]
  refine ⟨by rw [odotPow_one], fun m hm ↦ ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  rw [odotPow_zero]
  exact (zero_ne_one_of_nontrivial).symm

/-- An involutive BE algebra $X$ is *locally finite* if every element $x \neq 1$ has finite
order. -/
def IsLocallyFiniteQW (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x : X, x ≠ 1 → qwOrd x < ⊤

/-- Definitional unfolding of `IsLocallyFiniteQW`. -/
lemma isLocallyFiniteQW_def (X : Type*) [InvolutiveBEAlgebra X] :
    IsLocallyFiniteQW X = (∀ x : X, x ≠ 1 → qwOrd x < ⊤) :=
  rfl

/-- Characterization of `IsLocallyFiniteQW`. -/
@[simp, grind =]
lemma isLocallyFiniteQW_iff (X : Type*) [InvolutiveBEAlgebra X] :
    IsLocallyFiniteQW X ↔ ∀ x : X, x ≠ 1 → qwOrd x < ⊤ :=
  Iff.rfl

/-- Characterization of local finiteness via positive powers: $X$ is locally finite iff every
$x \neq 1$ satisfies $x^n = 0$ for some $n \ge 1$. -/
theorem isLocallyFiniteQW_iff_exists (X : Type*) [InvolutiveBEAlgebra X] :
    IsLocallyFiniteQW X ↔ ∀ x : X, x ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ odotPow x n = 0 := by
  rw [isLocallyFiniteQW_iff]
  exact forall₂_congr fun _ hx ↦ qwOrd_lt_top_iff_of_ne_one hx

/-- Every subsingleton involutive BE algebra is vacuously locally finite. -/
lemma isLocallyFiniteQW_of_subsingleton (X : Type*) [InvolutiveBEAlgebra X] [Subsingleton X] :
    IsLocallyFiniteQW X :=
  fun x hx ↦ False.elim (hx (Subsingleton.elim x 1))

/-- A deductive system $F$ of a quantum-Wajsberg algebra $X$ is strongly maximal if and only if
the quotient quantum-Wajsberg algebra $X / F$ is locally finite. -/
theorem isStronglyMaximalQDeductive_iff_isLocallyFiniteQW_quotient
    {X : Type*} [QuantumWajsbergAlgebra X] {F : Set X} (hF : IsDeductive F) :
    IsStronglyMaximalQDeductive F ↔ IsLocallyFiniteQW (QuotientQW F hF) := by
  rw [isStronglyMaximalQDeductive_iff, isLocallyFiniteQW_iff_exists]
  constructor
  · rintro ⟨_, hsm⟩ q hq
    induction q with | _ x =>
    rw [QuotientQW.ne_one_iff] at hq
    obtain ⟨n, hn, hmem⟩ := hsm x hq
    refine ⟨n, hn, ?_⟩
    rw [QuotientQW.mk_odotPow, QuotientQW.mk_eq_zero_iff]
    exact hmem
  · intro hlf
    refine ⟨isQDeductive_of_isDeductive hF, fun x hx ↦ ?_⟩
    have hne : QuotientQW.mk F hF x ≠ 1 := (QuotientQW.ne_one_iff F hF x).2 hx
    obtain ⟨n, hn, hzero⟩ := hlf (QuotientQW.mk F hF x) hne
    rw [QuotientQW.mk_odotPow, QuotientQW.mk_eq_zero_iff] at hzero
    exact ⟨n, hn, hzero⟩

end OrderAndLocalFiniteness

/-! ### Concrete Domain Witnesses -/

section ConcreteWitnesses

/-- Bundled congruence on `Bool` induced by $\{1\}$. -/
def qwCongruence_singleton_one_bool : QWCongruence Bool :=
  QWCongruence.ofDeductive {(1 : Bool)} (isDeductive_singleton_one Bool)

/-- Bundled congruence on `SixElemOMLQW` induced by $\{1\}$. -/
def qwCongruence_singleton_one_sixElemOMLQW : QWCongruence SixElemOMLQW :=
  QWCongruence.ofDeductive {(1 : SixElemOMLQW)} (isDeductive_singleton_one SixElemOMLQW)

/-- In `Bool`, $\{1\}$ is a strongly maximal q-deductive system. -/
theorem isStronglyMaximalQDeductive_singleton_one_bool :
    IsStronglyMaximalQDeductive ({(1 : Bool)} : Set Bool) := by
  refine ⟨isQDeductive_of_isDeductive (isDeductive_singleton_one Bool), fun x hx ↦ ?_⟩
  cases x
  · exact ⟨1, le_rfl, by rw [odotPow_one, Bool.bCompl_eq]; rfl⟩
  · exact False.elim (hx rfl)

/-- `Bool` is locally finite as a quantum-Wajsberg algebra. -/
theorem isLocallyFiniteQW_bool : IsLocallyFiniteQW Bool := by
  rw [isLocallyFiniteQW_iff_exists]
  intro x hx
  cases x
  · exact ⟨1, le_rfl, by rw [odotPow_one]; rfl⟩
  · exact False.elim (hx rfl)

/-- The quotient `Bool / {1}` is locally finite. -/
theorem isLocallyFiniteQW_quotient_singleton_one_bool :
    IsLocallyFiniteQW (QuotientQW ({(1 : Bool)} : Set Bool) (isDeductive_singleton_one Bool)) :=
  (isStronglyMaximalQDeductive_iff_isLocallyFiniteQW_quotient
    (isDeductive_singleton_one Bool)).1 isStronglyMaximalQDeductive_singleton_one_bool

/-- In `SixElemOMLQW`, the element `b` satisfies $b^n = b$ for all $n \ge 1$ and hence
$\mathrm{ord}(b) = \infty$. -/
theorem qwOrd_b_sixElemOMLQW : qwOrd SixElemOMLQW.b = ⊤ := by
  rw [qwOrd_eq_top_iff]
  intro n
  cases n with
  | zero =>
    rw [odotPow_zero, SixElemOMLQW.one_eq, SixElemOMLQW.zero_eq]
    decide
  | succ k =>
    have hpow : ∀ m : ℕ, odotPow SixElemOMLQW.b (m + 1) = .b := by
      intro m
      induction m with
      | zero => rw [odotPow_one]
      | succ m ih =>
        rw [odotPow_succ, ih, SixElemOMLQW.odot_eq]
        decide
    rw [hpow k, SixElemOMLQW.zero_eq]
    decide

/-- `SixElemOMLQW` is not locally finite. -/
theorem not_isLocallyFiniteQW_sixElemOMLQW : ¬ IsLocallyFiniteQW SixElemOMLQW := by
  intro hlf
  have hlt := hlf SixElemOMLQW.b (by rw [SixElemOMLQW.one_eq]; decide)
  rw [qwOrd_b_sixElemOMLQW] at hlt
  exact (lt_self_iff_false (⊤ : ℕ∞)).1 hlt

/-- The quotient `SixElemOMLQW / {1}` is not locally finite, witnessing the failure of strong
maximality for the maximal deductive system $\{1\}$. -/
theorem not_isLocallyFiniteQW_quotient_singleton_one_sixElemOMLQW :
    ¬ IsLocallyFiniteQW
      (QuotientQW ({(1 : SixElemOMLQW)} : Set SixElemOMLQW)
        (isDeductive_singleton_one SixElemOMLQW)) := by
  rw [← isStronglyMaximalQDeductive_iff_isLocallyFiniteQW_quotient
    (isDeductive_singleton_one SixElemOMLQW)]
  exact not_isStronglyMaximalQDeductive_singleton_one_sixElemOMLQW

/-- For `Set.univ` on `SixElemOMLQW`, the quotient `SixElemOMLQW / Set.univ` is a subsingleton
and therefore locally finite. -/
theorem isLocallyFiniteQW_quotient_univ_sixElemOMLQW :
    IsLocallyFiniteQW
      (QuotientQW (Set.univ : Set SixElemOMLQW) (isDeductive_univ SixElemOMLQW)) := by
  have : Subsingleton
      (QuotientQW (Set.univ : Set SixElemOMLQW) (isDeductive_univ SixElemOMLQW)) :=
    ⟨fun a b ↦ by
      induction a with | _ x =>
      induction b with | _ y =>
      rw [QuotientQW.mk_eq_mk_iff, qwRel_univ_iff]
      trivial⟩
  exact isLocallyFiniteQW_of_subsingleton _

end ConcreteWitnesses

end Papers.arxiv_2304_01845

end
