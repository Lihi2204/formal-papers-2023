module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
public import Papers.arxiv_2306_06114.SquareRootClosure
public import Papers.arxiv_2306_06114.StrictClosure
public import Papers.arxiv_2306_06114.StrictIdeals

import PaperLib.Algebra.Order.RepresentableLatticeGroup
import PaperLib.Algebra.PseudoMVAlgebra.Hom
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
import Papers.arxiv_2306_06114.RDGEmbedding

/-!
# Chang's MV-Algebra Counterexample to Original Case (ii) and the Open Problem

This module formalizes the counterexample via Chang's MV-algebra
$\Gamma(\mathbb{Z} \times_{\mathrm{lex}} \mathbb{Z}, (1, 0))$ showing that $I_2 = \{0\}$ does
not imply existence of a square root closure (refuting original Theorem 6.12(ii) and
solving Problem 6.15 in the negative) under standard Lean axioms.

## Main declarations

- `changMV_nonBooleanPrimeNormalInf_eq_bot`: Chang's MV-algebra satisfies $I_2 = \{0\}$.
- `changMV_booleanPrimeNormalIdeals_nonempty`: $X(M)_1 \neq \emptyset$ on Chang's MV-algebra.
- `changMV_not_hasBoolNonBoolSplit`: splitting condition (6.3) fails on Chang's
  MV-algebra.
- `changMV_not_hasSquareRootClosure`: Chang's MV-algebra admits no square root closure.
- `changMV_not_isSquareRootClosure_quotientProd`: neither `mvStrictSquareRootClosure M` nor
  `I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient` is a square root closure of Chang's
  MV-algebra.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`):
- Theorem 6.12(ii) (`main.tex:869-877`), Remarks 6.13(i), (v),
  Example 6.14(5), and Problem 6.15 (Open Problem, `main.tex:1073-1075`).
  See `README.md#formalization-notes`.
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV

namespace Papers.arxiv_2306_06114

section ChangCounterexample

private def pmvComp {A B C : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (instC : PseudoMVAlgebra C) (ψ : @PseudoMVHom B C instB instC)
    (φ : @PseudoMVHom A B instA instB) : @PseudoMVHom A C instA instC :=
  @PseudoMVHom.comp A B instA instB C instC ψ φ

private def pmvSymm {A B : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (e : @PseudoMVEquiv A B instA instB) : @PseudoMVEquiv B A instB instA :=
  @PseudoMVEquiv.symm A B instA instB e

private def pmvEquivToHom {A B : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (e : @PseudoMVEquiv A B instA instB) : @PseudoMVHom A B instA instB :=
  @PseudoMVEquiv.toPseudoMVHom A B instA instB e

private def idPseudoMVEquiv {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x) :
    @PseudoMVEquiv P P inst₁ inst₂ :=
  @PseudoMVEquiv.mk P P inst₁ inst₂
    (@AddEquiv.mk P P inst₁.toAddMonoid.toAdd inst₂.toAddMonoid.toAdd (Equiv.refl P) hadd) hL hR

private theorem isSquareRoot_of_idEquiv {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x)
    {r : P → P} (hr : @IsSquareRoot P inst₁ r) : @IsSquareRoot P inst₂ r := by
  let s₁ := @IsSquareRoot.toSquareRoot P inst₁ r hr
  let s₂ := @PseudoMVEquiv.conjSquareRoot P P inst₁ inst₂
    (idPseudoMVEquiv inst₁ inst₂ hadd hL hR) s₁
  have hfun : @DFunLike.coe (@SquareRoot P inst₂) P (fun _ ↦ P)
      (@SquareRoot.instFunLike P inst₂) s₂ = r := funext fun _ ↦ rfl
  exact hfun ▸ s₂.isSquareRoot

private theorem isSquareRoot_prod_mv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    {rA : A → A} {rB : B → B}
    (hrA : @IsSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) rA)
    (hrB : @IsSquareRoot B (MVAlgebra.toPseudoMVAlgebra B) rB) :
    @IsSquareRoot (A × B) (MVAlgebra.toPseudoMVAlgebra (A × B)) (Prod.map rA rB) := by
  let instA := MVAlgebra.toPseudoMVAlgebra A
  let instB := MVAlgebra.toPseudoMVAlgebra B
  exact @isSquareRoot_of_idEquiv (A × B) (@Prod.instPseudoMVAlgebraProd A B instA instB)
    (MVAlgebra.toPseudoMVAlgebra (A × B)) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) _
    ((@Prod.isSquareRoot_prod_iff A B instA instB rA rB).mpr ⟨hrA, hrB⟩)

private def unitIntervalPMVToMVEquiv (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] :
    @PseudoMVEquiv (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV G u)
      UnitIntervalPseudoMV.instPseudoMVAlgebraFact
      (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u)) :=
  idPseudoMVEquiv _ _
    (fun x y ↦ UnitIntervalPseudoMV.ext <| by
      change (@HAdd.hAdd _ _ _
          (@instHAdd _ UnitIntervalPseudoMV.instPseudoMVAlgebraFact.toAddMonoid.toAdd) x y).val =
        (MVAlgebra.mvAdd x y).val
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_mvAdd])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_pNegL, MVAlgebra.pNegL_toPseudoMVAlgebra,
        UnitIntervalPseudoMV.val_mvNeg])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_pNegR, MVAlgebra.pNegR_toPseudoMVAlgebra,
        UnitIntervalPseudoMV.val_mvNeg, sub_eq_add_neg, add_comm])

private theorem isSquareRoot_unitInterval_mv {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u}
    (hr : @IsSquareRoot (UnitIntervalPseudoMV G u)
      UnitIntervalPseudoMV.instPseudoMVAlgebraFact r) :
    @IsSquareRoot (UnitIntervalPseudoMV G u)
      (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u)) r :=
  isSquareRoot_of_idEquiv UnitIntervalPseudoMV.instPseudoMVAlgebraFact
    (MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u))
    (fun x y ↦ UnitIntervalPseudoMV.ext <| by
      change (@HAdd.hAdd _ _ _
          (@instHAdd _ UnitIntervalPseudoMV.instPseudoMVAlgebraFact.toAddMonoid.toAdd) x y).val =
        (MVAlgebra.mvAdd x y).val
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_mvAdd])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_pNegL, MVAlgebra.pNegL_toPseudoMVAlgebra,
        UnitIntervalPseudoMV.val_mvNeg])
    (fun x ↦ UnitIntervalPseudoMV.ext <| by
      rw [UnitIntervalPseudoMV.val_pNegR, MVAlgebra.pNegR_toPseudoMVAlgebra,
        UnitIntervalPseudoMV.val_mvNeg, sub_eq_add_neg, add_comm])
    hr

private lemma lexLatticeProd_int_total (p q : LexLatticeProd ℤ ℤ) : p ≤ q ∨ q ≤ p := by
  rcases lt_trichotomy p.fst q.fst with h | h | h
  · exact Or.inl (LexLatticeProd.le_iff.mpr (Or.inl h))
  · exact (le_total p.snd q.snd).elim
      (fun hs ↦ Or.inl (LexLatticeProd.le_iff.mpr (Or.inr ⟨h, hs⟩)))
      (fun hs ↦ Or.inr (LexLatticeProd.le_iff.mpr (Or.inr ⟨h.symm, hs⟩)))
  · exact Or.inr (LexLatticeProd.le_iff.mpr (Or.inl h))

private lemma dyadicHull_lexInt_total
    (_instOrd : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ))
    (a b : dyadicHullSubgroup (LexLatticeProd ℤ ℤ)) :
    a ≤ b ∨ b ≤ a := by
  obtain ⟨m, ga, hga⟩ := mem_dyadicHullSubgroup_iff.mp a.2
  obtain ⟨n, gb, hgb⟩ := mem_dyadicHullSubgroup_iff.mp b.2
  have hkpos : 0 < 2 ^ (m + n) := pow_pos (by decide : 0 < 2) (m + n)
  have hga' : (2 ^ (m + n)) • a.1 =
      LatticeDivisibleHull.coeLatticeAddMonoidHom (LexLatticeProd ℤ ℤ) ((2 ^ n) • ga) := by
    rw [pow_add, mul_nsmul, hga, map_nsmul]
  have hgb' : (2 ^ (m + n)) • b.1 =
      LatticeDivisibleHull.coeLatticeAddMonoidHom (LexLatticeProd ℤ ℤ) ((2 ^ m) • gb) := by
    rw [pow_add, mul_comm, mul_nsmul, hgb, map_nsmul]
  rcases lexLatticeProd_int_total ((2 ^ n) • ga) ((2 ^ m) • gb) with h | h
  · left
    exact (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff hkpos).mp <| by
      change (2 ^ (m + n)) • a.1 ≤ (2 ^ (m + n)) • b.1
      rw [hga', hgb', LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff]
      exact h
  · right
    exact (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff hkpos).mp <| by
      change (2 ^ (m + n)) • b.1 ≤ (2 ^ (m + n)) • a.1
      rw [hga', hgb', LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff]
      exact h

private def changMV_mid : UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩ :=
  ⟨⟨0, 1⟩, LexLatticeProd.le_iff.mpr (Or.inr ⟨rfl, by decide⟩),
    LexLatticeProd.le_iff.mpr (Or.inl (by decide))⟩

private lemma changMV_mid_ne_zero : changMV_mid ≠ 0 := fun h ↦ by
  have hsnd := congrArg (fun x ↦ x.val.snd) h
  exact absurd hsnd (by decide)

private lemma changMV_mid_ne_one : changMV_mid ≠ 1 := fun h ↦ by
  have hfst := congrArg (fun x ↦ x.val.fst) h
  exact absurd hfst (by decide)

/-- Chang's MV-algebra `M = UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` satisfies
`nonBooleanPrimeNormalInf M = ⊥` (i.e., $I_2 = \{0\}$). -/
theorem changMV_nonBooleanPrimeNormalInf_eq_bot :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    @nonBooleanPrimeNormalInf M (MVAlgebra.toPseudoMVAlgebra M) = ⊥ := by
  intro instOrd M
  have hchain : IsPseudoMVChain M :=
    (isPseudoMVChain_iff_nontrivial_and_le_total (M := M)).mpr
      ⟨inferInstance, fun x y ↦ lexLatticeProd_int_total x.val y.val⟩
  have hbsi : IsBooleanSubdirectlyIrreducible M :=
    IsPseudoMVChain.isBooleanSubdirectlyIrreducible_of_exists_ne hchain
      changMV_mid_ne_zero changMV_mid_ne_one
  let e := unitIntervalPMVToMVEquiv (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  have hbsi_mv := (@IsBooleanSubdirectlyIrreducible.iff_of_equiv M
    UnitIntervalPseudoMV.instPseudoMVAlgebraFact M (MVAlgebra.toPseudoMVAlgebra M) e).mp hbsi
  exact (@isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot M
    (MVAlgebra.toPseudoMVAlgebra M) (MVAlgebra.isRepresentablePseudoMV M)).mp hbsi_mv

/-- Chang's MV-algebra `M = UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` has a nonempty set
of Boolean prime normal ideals (via the kernel of `UnitIntervalPseudoMV.lexFstHom`), so the
repaired condition `booleanPrimeNormalIdeals M = ∅` fails. -/
theorem changMV_booleanPrimeNormalIdeals_nonempty :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    (@booleanPrimeNormalIdeals M (MVAlgebra.toPseudoMVAlgebra M)).Nonempty := by
  intro instOrd M
  let instPMV := MVAlgebra.toPseudoMVAlgebra M
  let instZ1 := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := ℤ) (u := (1 : ℤ))
  let q : @PseudoMVHom M (UnitIntervalPseudoMV ℤ (1 : ℤ)) instPMV instZ1 :=
    let instFact := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := LexLatticeProd ℤ ℤ)
      (u := ⟨1, 0⟩)
    let q0 : @PseudoMVHom M (UnitIntervalPseudoMV ℤ (1 : ℤ)) instFact instZ1 :=
      UnitIntervalPseudoMV.lexFstHom (H := ℤ) (G := ℤ) (u := (1 : ℤ))
    let eInv := pmvSymm instFact instPMV (unitIntervalPMVToMVEquiv (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)
    pmvComp instPMV instFact instZ1 q0 (pmvEquivToHom instPMV instFact eInv)
  refine ⟨q.ker, ?_, ?_⟩
  · rw [@PseudoMVIdeal.isPrime_iff M instPMV]
    refine ⟨fun htop ↦ ?_, fun a b hab ↦ ?_⟩
    · have h1 : (1 : M) ∈ q.ker := htop ▸ PseudoMVIdeal.mem_top 1
      rw [PseudoMVHom.mem_ker] at h1
      have hq1 : q (1 : M) = 1 := by
        rw [← @PseudoMVAlgebra.pNegL_zero M instPMV, map_pNegL, map_zero,
          @PseudoMVAlgebra.pNegL_zero _ instZ1]
      have hfst : ((1 : UnitIntervalPseudoMV ℤ (1 : ℤ)).val : ℤ) = 0 :=
        congrArg UnitIntervalPseudoMV.val (hq1.symm.trans h1)
      rw [UnitIntervalPseudoMV.val_one] at hfst
      exact absurd hfst (by decide)
    · rw [PseudoMVHom.mem_ker] at hab ⊢
      rw [map_inf] at hab
      have hv := congrArg UnitIntervalPseudoMV.val hab
      rw [UnitIntervalPseudoMV.val_inf, UnitIntervalPseudoMV.val_zero] at hv
      have ha0 := (q a).val_nonneg
      have hb0 := (q b).val_nonneg
      rcases min_eq_iff.mp hv with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Or.inl (UnitIntervalPseudoMV.ext ha)
      · exact Or.inr (UnitIntervalPseudoMV.ext hb)
  · refine ⟨PseudoMVIdeal.isNormal_of_add_comm MVAlgebra.mvAdd_comm _, fun x ↦ ?_⟩
    rw [PseudoMVHom.mem_ker, map_inf, map_pNegL]
    apply UnitIntervalPseudoMV.ext
    rw [UnitIntervalPseudoMV.val_inf, UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_zero]
    have hx0 := (q x).val_nonneg
    have hx1 := (q x).val_le_unit
    omega

/-- Splitting condition (6.3) fails on Chang's MV-algebra `Γ(ℤ ×_lex ℤ, (1, 0))`. -/
theorem changMV_not_hasBoolNonBoolSplit :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    ¬ HasBoolNonBoolSplit (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) := by
  intro instOrd hsplit
  rw [hasBoolNonBoolSplit_iff] at hsplit
  obtain ⟨a, ha⟩ := hsplit
  let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
  let instPMV := MVAlgebra.toPseudoMVAlgebra M
  have h01 : a = (0 : M) ∨ a = (1 : M) := by
    let instFact := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := LexLatticeProd ℤ ℤ)
      (u := ⟨1, 0⟩)
    have hchain : @IsPseudoMVChain M instFact :=
      (@isPseudoMVChain_iff_nontrivial_and_le_total M instFact).mpr
        ⟨inferInstance, fun x y ↦
          (lexLatticeProd_int_total x.val y.val).imp
            UnitIntervalPseudoMV.le_def.mpr UnitIntervalPseudoMV.le_def.mpr⟩
    let eInv := pmvSymm instFact instPMV (unitIntervalPMVToMVEquiv (LexLatticeProd ℤ ℤ) ⟨1, 0⟩)
    have ha_bool : @IsBooleanElement M instFact a :=
      @PseudoMVAlgebra.IsBooleanElement.map M instPMV _ M instFact _ _ a ha.isBooleanElement
        (pmvEquivToHom instPMV instFact eInv)
    rcases @IsPseudoMVChain.eq_zero_or_eq_one_of_isBooleanElement M instFact hchain a ha_bool
      with ha0 | ha1
    · exact Or.inl (ha0.trans (UnitIntervalPseudoMV.ext
        (UnitIntervalPseudoMV.val_zero.trans UnitIntervalPseudoMV.val_mvZero.symm)))
    · exact Or.inr (ha1.trans (UnitIntervalPseudoMV.ext
        (UnitIntervalPseudoMV.val_one.trans UnitIntervalPseudoMV.val_mvOne.symm)))
  rcases h01 with ha0 | ha1
  · subst ha0
    obtain ⟨P, hP⟩ := changMV_booleanPrimeNormalIdeals_nonempty
    have h1 := ((isBoolNonBoolSplitElement_iff (0 : M)).mp ha).1
    rw [(@booleanPrimeNormalInf M instPMV).quotientMk_zero] at h1
    have htop : (@booleanPrimeNormalInf M instPMV) = ⊤ :=
      (PseudoMVIdeal.eq_top_iff_one_mem _).mpr <|
        ((@booleanPrimeNormalInf M instPMV).quotientMk_eq_zero_iff).mp h1.symm
    exact hP.1.ne_top (eq_top_iff.mpr (htop ▸ sInf_le hP))
  · subst ha1
    have h2 := ((isBoolNonBoolSplitElement_iff (1 : M)).mp ha).2
    rw [(@nonBooleanPrimeNormalInf M instPMV).quotientMk_one] at h2
    have htop : (@nonBooleanPrimeNormalInf M instPMV) = ⊤ :=
      (PseudoMVIdeal.eq_top_iff_one_mem _).mpr <|
        ((@nonBooleanPrimeNormalInf M instPMV).quotientMk_eq_zero_iff).mp h2
    rw [changMV_nonBooleanPrimeNormalInf_eq_bot] at htop
    have h01' : (1 : M) = 0 :=
      PseudoMVIdeal.mem_bot.mp (htop ▸ PseudoMVIdeal.mem_top 1)
    exact absurd (congrArg (fun x : M ↦ x.val.fst) h01') (by decide)

/-- Chang's MV-algebra `M = UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩` admits NO square
root closure (`¬ HasSquareRootClosure M`). This refutes original Theorem 6.12(ii)
(`main.tex:869-877`) and answers Problem 6.15 (Open Problem, `main.tex:1073-1075`)
in the negative. -/
theorem changMV_not_hasSquareRootClosure :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    ¬ HasSquareRootClosure (UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩) := by
  intro instOrd hhas
  rw [hasSquareRootClosure_iff] at hhas
  obtain ⟨D, instD, r, i, hcl⟩ := hhas
  let G := LexLatticeProd ℤ ℤ
  let u : G := ⟨1, 0⟩
  let M := UnitIntervalPseudoMV G u
  let instFactM := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := G) (u := u)
  let instMV_M := MVAlgebra.toPseudoMVAlgebra M
  let H := dyadicHullSubgroup G
  let uH : H := dyadicHullUnit u
  let N₁ := UnitIntervalPseudoMV H uH
  let instFactN₁ := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := H) (u := uH)
  let instMV_N₁ := MVAlgebra.toPseudoMVAlgebra N₁
  let r₁ := dyadicClosureRoot G u
  have hr₁_pmv : @IsStrictSquareRoot N₁ instFactN₁ r₁ := isStrictSquareRoot_dyadicClosureRoot G u
  have hr₁_mv : @IsSquareRoot N₁ instMV_N₁ r₁ :=
    isSquareRoot_unitInterval_mv uH (@IsStrictSquareRoot.isSquareRoot N₁ instFactN₁ r₁ hr₁_pmv)
  let j₁_pmv := UnitIntervalPseudoMV.mapHom (dyadicHullUnitalIncl G u)
  have hj₁_pmv_inj : Function.Injective j₁_pmv :=
    (UnitIntervalPseudoMV.mapHom_injective_iff
      (LexLatticeProd.isStrongOrderUnit_mk_of_pos Order.isStrongOrderUnit_one_int
        Int.zero_lt_one (0 : ℤ)) (dyadicHullUnitalIncl G u)).mpr
      (dyadicHullUnitalIncl_injective G u)
  let eM := unitIntervalPMVToMVEquiv G u
  let eMinv := pmvSymm instFactM instMV_M eM
  let eN₁ := unitIntervalPMVToMVEquiv H uH
  let j₁ : MVHom M N₁ := @PseudoMVHom.toMVHom M N₁ _ _
    (pmvComp instMV_M instFactN₁ instMV_N₁ (pmvEquivToHom instFactN₁ instMV_N₁ eN₁)
      (pmvComp instMV_M instFactM instFactN₁ j₁_pmv (pmvEquivToHom instMV_M instFactM eMinv)))
  have hj₁_inj : Function.Injective j₁ := eN₁.injective.comp (hj₁_pmv_inj.comp eMinv.injective)
  obtain ⟨β₁, ⟨hβ₁_inj, _⟩, _⟩ := hcl.existsUnique_injective hr₁_mv j₁ hj₁_inj
  let instPMV_D := MVAlgebra.toPseudoMVAlgebra D
  have hD_nt : Nontrivial D :=
    ⟨⟨i 0, i 1, fun h ↦ absurd (congrArg (fun x ↦ x.val.fst) (hcl.injective h)) (by decide)⟩⟩
  have hD_total : ∀ x y : D, @LE.le D instPMV_D.toLE x y ∨ @LE.le D instPMV_D.toLE y x := by
    intro x y
    rcases dyadicHull_lexInt_total instOrd (β₁ x).val (β₁ y).val with h | h
    · left
      have hle_N1 : @LE.le N₁ instMV_N₁.toLE (β₁ x) (β₁ y) :=
        (@PseudoMVEquiv.map_le_map_iff N₁ N₁ instFactN₁ instMV_N₁ eN₁ (β₁ x) (β₁ y)).mpr
          (UnitIntervalPseudoMV.le_def.mpr h)
      have hinf : β₁ (@Min.min D instPMV_D.toMin x y) = β₁ x := by
        change β₁.toPseudoMVHom (@Min.min D instPMV_D.toMin x y) = β₁.toPseudoMVHom x
        rw [@map_inf _ D N₁ instPMV_D.toMin instMV_N₁.toMin _ _ β₁.toPseudoMVHom]
        exact (@inf_eq_left N₁ instMV_N₁.toSemilatticeInf (β₁ x) (β₁ y)).mpr hle_N1
      exact (@inf_eq_left D instPMV_D.toSemilatticeInf x y).mp (hβ₁_inj hinf)
    · right
      have hle_N1 : @LE.le N₁ instMV_N₁.toLE (β₁ y) (β₁ x) :=
        (@PseudoMVEquiv.map_le_map_iff N₁ N₁ instFactN₁ instMV_N₁ eN₁ (β₁ y) (β₁ x)).mpr
          (UnitIntervalPseudoMV.le_def.mpr h)
      have hinf : β₁ (@Min.min D instPMV_D.toMin y x) = β₁ y := by
        change β₁.toPseudoMVHom (@Min.min D instPMV_D.toMin y x) = β₁.toPseudoMVHom y
        rw [@map_inf _ D N₁ instPMV_D.toMin instMV_N₁.toMin _ _ β₁.toPseudoMVHom]
        exact (@inf_eq_left N₁ instMV_N₁.toSemilatticeInf (β₁ y) (β₁ x)).mpr hle_N1
      exact (@inf_eq_left D instPMV_D.toSemilatticeInf y x).mp (hβ₁_inj hinf)
  have hD_chain : @IsPseudoMVChain D instPMV_D :=
    (@isPseudoMVChain_iff_nontrivial_and_le_total D instPMV_D).mpr ⟨hD_nt, hD_total⟩
  have hr_strict : @IsStrictSquareRoot D instPMV_D r :=
    @PseudoMVAlgebra.IsPseudoMVChain.isStrictSquareRoot_of_exists_ne D instPMV_D hD_chain r
      hcl.isSquareRoot (i changMV_mid)
      (fun h ↦ changMV_mid_ne_zero (hcl.injective (h.trans i.map_mvZero.symm)))
      (fun h ↦ changMV_mid_ne_one (hcl.injective (h.trans i.map_mvOne.symm)))
  let B₂ := UnitIntervalPseudoMV ℤ (1 : ℤ)
  let instFactB₂ := UnitIntervalPseudoMV.instPseudoMVAlgebraFact (G := ℤ) (u := (1 : ℤ))
  let instMV_B₂ := MVAlgebra.toPseudoMVAlgebra B₂
  let N₂ := B₂ × N₁
  have hB₂_bool : @IsBooleanPseudoMV B₂ instFactB₂ := fun b ↦ UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_add]
    have hb0 := b.val_nonneg
    have hb1 := b.val_le_unit
    omega
  have hB₂_sq : @IsSquareRoot B₂ instMV_B₂ id :=
    isSquareRoot_unitInterval_mv (1 : ℤ)
      ((@isSquareRoot_id_iff_forall_isBooleanElement B₂ instFactB₂).mpr hB₂_bool)
  have hr₂_sq : @IsSquareRoot N₂ (MVAlgebra.toPseudoMVAlgebra N₂) (Prod.map id r₁) :=
    isSquareRoot_prod_mv hB₂_sq hr₁_mv
  let q_pmv := UnitIntervalPseudoMV.lexFstHom (H := ℤ) (G := ℤ) (u := (1 : ℤ))
  let eB₂ := unitIntervalPMVToMVEquiv ℤ (1 : ℤ)
  let q : MVHom M B₂ := @PseudoMVHom.toMVHom M B₂ _ _
    (pmvComp instMV_M instFactB₂ instMV_B₂ (pmvEquivToHom instFactB₂ instMV_B₂ eB₂)
      (pmvComp instMV_M instFactM instFactB₂ q_pmv (pmvEquivToHom instMV_M instFactM eMinv)))
  let j₂ : MVHom M N₂ := MVHom.prod q j₁
  have hj₂_inj : Function.Injective j₂ := fun _ _ hxy ↦ hj₁_inj (congrArg Prod.snd hxy)
  obtain ⟨β₂, _, _⟩ := hcl.existsUnique_injective hr₂_sq j₂ hj₂_inj
  let b : B₂ := (β₂ (r 0)).1
  have hneg : MVAlgebra.mvNeg b = b := by
    have hr0 : MVAlgebra.mvNeg (r 0) = r 0 := hr_strict.apply_zero_eq_pNegL.symm
    have hβneg := congrArg (fun p : N₂ ↦ p.1) (β₂.map_mvNeg (r 0))
    rw [hr0] at hβneg
    exact hβneg.symm
  have hval := congrArg UnitIntervalPseudoMV.val hneg
  rw [UnitIntervalPseudoMV.val_mvNeg] at hval
  have hb0 := b.val_nonneg
  have hb1 := b.val_le_unit
  omega

/-- Explicit negative answer to the second part of Problem 6.15 (Open Problem,
`main.tex:1073-1075`) on Chang's MV-algebra
`M = UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩`: neither `mvStrictSquareRootClosure M` nor
`I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient` can be a square root closure of `M`. -/
theorem changMV_not_isSquareRootClosure_quotientProd :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c }
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    let I₁ := booleanPrimeNormalInf M
    let I₂ := nonBooleanPrimeNormalInf M
    let _ : MVAlgebra I₁.Quotient :=
      @PseudoMVAlgebra.toMVAlgebraOfAddComm I₁.Quotient _ fun q₁ q₂ ↦
        I₁.quotient_induction_on q₁ fun x ↦ I₁.quotient_induction_on q₂ fun y ↦ by
          rw [← I₁.quotientMk_add, ← I₁.quotientMk_add,
            show x + y = y + x from MVAlgebra.mvAdd_comm x y]
    let _ : MVAlgebra I₂.Quotient :=
      @PseudoMVAlgebra.toMVAlgebraOfAddComm I₂.Quotient _ fun q₁ q₂ ↦
        I₂.quotient_induction_on q₁ fun x ↦ I₂.quotient_induction_on q₂ fun y ↦ by
          rw [← I₂.quotientMk_add, ← I₂.quotientMk_add,
            show x + y = y + x from MVAlgebra.mvAdd_comm x y]
    (∀ (r : mvStrictSquareRootClosure M → mvStrictSquareRootClosure M)
        (i : MVHom M (mvStrictSquareRootClosure M)), ¬ IsSquareRootClosure r i) ∧
    (∀ (r : I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient →
          I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient)
        (i : MVHom M (I₁.Quotient × mvStrictSquareRootClosure I₂.Quotient)),
        ¬ IsSquareRootClosure r i) := by
  intro instOrd M instPMV I₁ I₂ instQ1 instQ2
  exact ⟨fun r i h ↦
      changMV_not_hasSquareRootClosure ((hasSquareRootClosure_iff _).mpr ⟨_, _, r, i, h⟩),
    fun r i h ↦
      changMV_not_hasSquareRootClosure ((hasSquareRootClosure_iff _).mpr ⟨_, _, r, i, h⟩)⟩

end ChangCounterexample

end Papers.arxiv_2306_06114
