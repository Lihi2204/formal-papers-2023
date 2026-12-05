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

public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
public import PaperLib.Algebra.PseudoMVAlgebra.Interval
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
public import Papers.arxiv_2306_06114.RDGEmbedding

/-!
# Strict Square Ideals, Boolean Ideals, and Boolean Subdirectly Irreducible Pseudo MV-Algebras

Formalization of `main.tex` (`arXiv:2306.06114`, lines 467–601 and
635–815) under standard Lean axioms: Boolean pseudo MV-algebras (`IsBooleanPseudoMV`), strict
square ideals (`IsStrictSquareIdeal`), Boolean ideals (`IsBooleanIdeal`), the prime-normal
spectrum partition $X(M) = X(M)_1 \sqcup X(M)_2$ and infima $I_1 = \bigcap X(M)_1$,
$I_2 = \bigcap X(M)_2$, symmetric $\mathcal{RDG}$ embeddings (Prop. `\label{10.1}`), strict
square ideal and representable characterizations (Lem. `\label{strictlem}`, Prop. `\label{10.5}`,
unlabelled theorem), Boolean subdirect irreducibility (Def. `\label{n1}`–Cor. `\label{n4}`),
Boolean-factor homomorphism decompositions (Thm. `\label{n5}`), and injective pullbacks
(Rmk. `\label{n7}`).

## Formalization Notes

None.
-/

@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v w

namespace Papers.arxiv_2306_06114

section CoreDefinitions

/-- A pseudo MV-algebra `M` is *Boolean* if every element is Boolean (`x + x = x`). -/
def IsBooleanPseudoMV (M : Type*) [PseudoMVAlgebra M] : Prop := ∀ x : M, IsBooleanElement x

/-- Definitional characterization of `IsBooleanPseudoMV`. -/
@[simp, grind =]
theorem isBooleanPseudoMV_iff (M : Type*) [PseudoMVAlgebra M] :
    IsBooleanPseudoMV M ↔ ∀ x : M, IsBooleanElement x := Iff.rfl

/-- `M` is Boolean iff every element satisfies `x + x = x`. -/
theorem isBooleanPseudoMV_iff_forall_add_self (M : Type*) [PseudoMVAlgebra M] :
    IsBooleanPseudoMV M ↔ ∀ x : M, x + x = x := forall_congr' fun x ↦ isBooleanElement_iff x

/-- `M` is Boolean iff `x ⊓ pNegL x = 0` for all `x : M`. -/
theorem isBooleanPseudoMV_iff_forall_inf_pNegL (M : Type*) [PseudoMVAlgebra M] :
    IsBooleanPseudoMV M ↔ ∀ x : M, x ⊓ pNegL x = 0 :=
  forall_congr' fun x ↦ isBooleanElement_iff_inf_pNegL_eq_zero x

/-- Every subsingleton pseudo MV-algebra is Boolean. -/
theorem isBooleanPseudoMV_of_subsingleton (M : Type*) [PseudoMVAlgebra M] [Subsingleton M] :
    IsBooleanPseudoMV M := fun x ↦ (isBooleanElement_iff x).mpr (Subsingleton.elim _ _)

/-- Every `BooleanAlgebra` viewed via `BooleanAlgebra.toPseudoMVAlgebra` is Boolean. -/
theorem BooleanAlgebra.isBooleanPseudoMV (B : Type*) [BooleanAlgebra B] :
    @IsBooleanPseudoMV B (BooleanAlgebra.toPseudoMVAlgebra B) := fun x ↦ by
  let _ : PseudoMVAlgebra B := BooleanAlgebra.toPseudoMVAlgebra B
  rw [isBooleanElement_iff_pMul_self, BooleanAlgebra.pMul_toPseudoMVAlgebra, inf_idem]

section
variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Every Boolean pseudo MV-algebra admits a square root (the identity). -/
theorem IsBooleanPseudoMV.hasSquareRoot (h : IsBooleanPseudoMV M) : HasSquareRoot M :=
  ⟨id, isSquareRoot_id_iff_forall_isBooleanElement.mpr h⟩

/-- No nontrivial Boolean pseudo MV-algebra admits a strict square root. -/
theorem IsBooleanPseudoMV.not_hasStrictSquareRoot [Nontrivial M] (h : IsBooleanPseudoMV M) :
    ¬ HasStrictSquareRoot M := fun ⟨r, hr⟩ ↦
  (nontrivial_iff_one_ne_zero (M := M)).mp ‹Nontrivial M› <|
    (show booleanSquareRootPart r = 1 by
      rw [booleanSquareRootPart_def,
        hr.isSquareRoot.apply_zero_eq_zero_iff_forall_isBooleanElement.mpr h, pNegL_zero,
        pMul_one]).symm.trans hr.booleanSquareRootPart_eq_zero

/-- `IsBooleanPseudoMV` reflects along injective homomorphisms. -/
theorem IsBooleanPseudoMV.of_injective (hN : IsBooleanPseudoMV N) {φ : PseudoMVHom M N}
    (hφ : Function.Injective φ) : IsBooleanPseudoMV M := fun x ↦ (isBooleanElement_iff x).mpr <|
  hφ ((map_add φ x x).trans ((isBooleanElement_iff (φ x)).mp (hN (φ x))))

/-- `IsBooleanPseudoMV` is preserved under surjective homomorphisms. -/
theorem IsBooleanPseudoMV.of_surjective (hM : IsBooleanPseudoMV M) {φ : PseudoMVHom M N}
    (hφ : Function.Surjective φ) : IsBooleanPseudoMV N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hφ y; exact (hM x).map φ

/-- Every subalgebra of a Boolean pseudo MV-algebra is Boolean. -/
theorem IsBooleanPseudoMV.subalgebra (hM : IsBooleanPseudoMV M) (S : PseudoMVSubalgebra M) :
    IsBooleanPseudoMV S := hM.of_injective S.subtypeHom_injective

/-- Every normal quotient of a Boolean pseudo MV-algebra is Boolean. -/
theorem IsBooleanPseudoMV.quotient (hM : IsBooleanPseudoMV M) (I : PseudoMVIdeal M)
    [I.IsNormalClass] : IsBooleanPseudoMV I.Quotient := hM.of_surjective I.quotientMkHom_surjective

/-- Binary product characterization of `IsBooleanPseudoMV`. -/
theorem isBooleanPseudoMV_prod_iff :
    IsBooleanPseudoMV (M × N) ↔ IsBooleanPseudoMV M ∧ IsBooleanPseudoMV N :=
  ⟨fun h ↦ ⟨fun x ↦ (isBooleanElement_iff x).mpr (congrArg Prod.fst
      ((isBooleanElement_iff (x, (0 : N))).mp (h (x, 0)))),
    fun y ↦ (isBooleanElement_iff y).mpr (congrArg Prod.snd
      ((isBooleanElement_iff ((0 : M), y)).mp (h (0, y))))⟩,
   fun ⟨hM, hN⟩ p ↦ (isBooleanElement_iff p).mpr (Prod.ext
      ((isBooleanElement_iff p.1).mp (hM p.1)) ((isBooleanElement_iff p.2).mp (hN p.2)))⟩

/-- Binary product of Boolean pseudo MV-algebras is Boolean. -/
theorem IsBooleanPseudoMV.prod (hM : IsBooleanPseudoMV M) (hN : IsBooleanPseudoMV N) :
    IsBooleanPseudoMV (M × N) := isBooleanPseudoMV_prod_iff.mpr ⟨hM, hN⟩

/-- Indexed product characterization of `IsBooleanPseudoMV`. -/
theorem isBooleanPseudoMV_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, PseudoMVAlgebra (F i)] :
    IsBooleanPseudoMV (∀ i, F i) ↔ ∀ i, IsBooleanPseudoMV (F i) :=
  ⟨fun h i ↦ h.of_surjective (φ := PseudoMVHom.proj F i) (Function.surjective_eval i),
   fun h f ↦ (isBooleanElement_iff f).mpr <|
     funext fun i ↦ (isBooleanElement_iff (f i)).mp (h i (f i))⟩

/-- Arbitrary direct product of Boolean pseudo MV-algebras is Boolean. -/
theorem IsBooleanPseudoMV.pi {ι : Type*} {F : ι → Type*} [∀ i, PseudoMVAlgebra (F i)]
    (h : ∀ i, IsBooleanPseudoMV (F i)) : IsBooleanPseudoMV (∀ i, F i) :=
  isBooleanPseudoMV_pi_iff.mpr h

/-- `IsBooleanPseudoMV` is invariant under pseudo MV-algebra isomorphism. -/
theorem IsBooleanPseudoMV.iff_of_equiv (e : PseudoMVEquiv M N) :
    IsBooleanPseudoMV M ↔ IsBooleanPseudoMV N :=
  ⟨fun h ↦ h.of_surjective (φ := e.toPseudoMVHom) e.surjective,
   fun h ↦ h.of_injective (φ := e.toPseudoMVHom) e.injective⟩

/-- A pseudo MV-chain is Boolean iff every element equals `0` or `1`. -/
theorem isBooleanPseudoMV_iff_eq_zero_or_eq_one_of_chain (hchain : IsPseudoMVChain M) :
    IsBooleanPseudoMV M ↔ ∀ x : M, x = 0 ∨ x = 1 :=
  ⟨fun h x ↦ hchain.eq_zero_or_eq_one_of_isBooleanElement (h x),
   fun h x ↦ (h x).elim (fun hx ↦ hx ▸ isBooleanElement_zero) (fun hx ↦ hx ▸ isBooleanElement_one)⟩

/-- A normal ideal `I` of `M` is a *strict square ideal* if `I.Quotient` has a strict root. -/
def IsStrictSquareIdeal (I : PseudoMVIdeal M) : Prop :=
  ∃ hI : I.IsNormal, @HasStrictSquareRoot I.Quotient (I.instPseudoMVAlgebraQuotientOfNormal hI)

/-- Definitional characterization of `IsStrictSquareIdeal`. -/
theorem isStrictSquareIdeal_iff (I : PseudoMVIdeal M) :
    IsStrictSquareIdeal I ↔
      ∃ hI : I.IsNormal,
        @HasStrictSquareRoot I.Quotient (I.instPseudoMVAlgebraQuotientOfNormal hI) := Iff.rfl

/-- For `[I.IsNormalClass]`, `IsStrictSquareIdeal I ↔ HasStrictSquareRoot I.Quotient`. -/
@[simp, grind =]
theorem isStrictSquareIdeal_iff_hasStrictSquareRoot (I : PseudoMVIdeal M) [hI : I.IsNormalClass] :
    IsStrictSquareIdeal I ↔ HasStrictSquareRoot I.Quotient := ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hI.1, h⟩⟩

/-- A normal ideal `I` of `M` is a *Boolean ideal* if `x ⊓ pNegL x ∈ I` for all `x : M`. -/
def IsBooleanIdeal (I : PseudoMVIdeal M) : Prop := I.IsNormal ∧ ∀ x : M, x ⊓ pNegL x ∈ I

/-- Definitional characterization of `IsBooleanIdeal`. -/
@[simp, grind =]
theorem isBooleanIdeal_iff (I : PseudoMVIdeal M) :
    IsBooleanIdeal I ↔ I.IsNormal ∧ ∀ x : M, x ⊓ pNegL x ∈ I := Iff.rfl

/-- Any normal ideal containing a Boolean ideal is Boolean. -/
theorem IsBooleanIdeal.of_le {I J : PseudoMVIdeal M} (hI : IsBooleanIdeal I) (hIJ : I ≤ J)
    (hJ : J.IsNormal) : IsBooleanIdeal J := ⟨hJ, fun x ↦ hIJ (hI.2 x)⟩

/-- Arbitrary infima of Boolean ideals are Boolean ideals. -/
theorem isBooleanIdeal_sInf {S : Set (PseudoMVIdeal M)} (hS : ∀ I ∈ S, IsBooleanIdeal I) :
    IsBooleanIdeal (sInf S) :=
  ⟨PseudoMVIdeal.isNormal_sInf fun I hI ↦ (hS I hI).1,
   fun x ↦ PseudoMVIdeal.mem_sInf.mpr fun I hI ↦ (hS I hI).2 x⟩

/-- Preimages of Boolean ideals under homomorphisms are Boolean ideals. -/
theorem IsBooleanIdeal.comap (φ : PseudoMVHom M N) {J : PseudoMVIdeal N} (hJ : IsBooleanIdeal J) :
    IsBooleanIdeal (J.comap φ) :=
  ⟨hJ.1.comap φ, fun x ↦ by rw [PseudoMVIdeal.mem_comap, map_inf, map_pNegL]; exact hJ.2 (φ x)⟩

/-- For `[I.IsNormalClass]`, `IsBooleanIdeal I ↔ IsBooleanPseudoMV I.Quotient`. -/
theorem isBooleanIdeal_iff_quotient_isBooleanPseudoMV (I : PseudoMVIdeal M)
    [hI : I.IsNormalClass] : IsBooleanIdeal I ↔ IsBooleanPseudoMV I.Quotient := by
  rw [isBooleanIdeal_iff, isBooleanPseudoMV_iff_forall_inf_pNegL]
  refine ⟨fun ⟨_, h⟩ q ↦ I.quotient_induction_on q fun x ↦ ?_, fun h ↦ ⟨hI.isNormal, fun x ↦ ?_⟩⟩
  · rw [← I.quotientMk_pNegL, ← I.quotientMk_inf, I.quotientMk_eq_zero_iff]; exact h x
  · rw [← I.quotientMk_eq_zero_iff, I.quotientMk_inf, I.quotientMk_pNegL]; exact h (I.quotientMk x)

end

/-- The set $X(M)$ of all proper prime normal ideals of `M`. -/
def primeNormalIdeals (M : Type*) [PseudoMVAlgebra M] : Set (PseudoMVIdeal M) :=
  {P | P.IsPrime ∧ P.IsNormal}

/-- The set $X(M)_1$ of all Boolean prime normal ideals of `M`. -/
def booleanPrimeNormalIdeals (M : Type*) [PseudoMVAlgebra M] : Set (PseudoMVIdeal M) :=
  {P | P.IsPrime ∧ IsBooleanIdeal P}

/-- The set $X(M)_2 = X(M) \setminus X(M)_1$ of non-Boolean prime normal ideals of `M`. -/
def nonBooleanPrimeNormalIdeals (M : Type*) [PseudoMVAlgebra M] : Set (PseudoMVIdeal M) :=
  primeNormalIdeals M \ booleanPrimeNormalIdeals M

/-- The intersection $I_1 = \bigcap X(M)_1$ of all Boolean prime normal ideals of `M`. -/
def booleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] : PseudoMVIdeal M :=
  sInf (booleanPrimeNormalIdeals M)

/-- Definitional unfolding of `booleanPrimeNormalInf`. -/
lemma booleanPrimeNormalInf_def (M : Type*) [PseudoMVAlgebra M] :
    booleanPrimeNormalInf M = sInf (booleanPrimeNormalIdeals M) := rfl

/-- The intersection $I_2 = \bigcap X(M)_2$ of all non-Boolean prime normal ideals of `M`. -/
def nonBooleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] : PseudoMVIdeal M :=
  sInf (nonBooleanPrimeNormalIdeals M)

/-- Definitional unfolding of `nonBooleanPrimeNormalInf`. -/
lemma nonBooleanPrimeNormalInf_def (M : Type*) [PseudoMVAlgebra M] :
    nonBooleanPrimeNormalInf M = sInf (nonBooleanPrimeNormalIdeals M) := rfl

/-- `booleanPrimeNormalInf M` is a normal ideal of `M`. -/
theorem isNormal_booleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] :
    (booleanPrimeNormalInf M).IsNormal := PseudoMVIdeal.isNormal_sInf fun _ hP ↦ hP.2.1

/-- `nonBooleanPrimeNormalInf M` is a normal ideal of `M`. -/
theorem isNormal_nonBooleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] :
    (nonBooleanPrimeNormalInf M).IsNormal := PseudoMVIdeal.isNormal_sInf fun _ hP ↦ hP.1.2

/-- Normality instance for `booleanPrimeNormalInf M`. -/
instance instIsNormalClassBooleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] :
    (booleanPrimeNormalInf M).IsNormalClass := ⟨isNormal_booleanPrimeNormalInf M⟩

/-- Normality instance for `nonBooleanPrimeNormalInf M`. -/
instance instIsNormalClassNonBooleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] :
    (nonBooleanPrimeNormalInf M).IsNormalClass := ⟨isNormal_nonBooleanPrimeNormalInf M⟩

/-- `booleanPrimeNormalInf M` is a Boolean ideal of `M`. -/
theorem isBooleanIdeal_booleanPrimeNormalInf (M : Type*) [PseudoMVAlgebra M] :
    IsBooleanIdeal (booleanPrimeNormalInf M) := isBooleanIdeal_sInf fun _ hP ↦ hP.2

/-- For a representable pseudo MV-algebra `M`, $I_1 \sqcap I_2 = \bot$. -/
theorem inf_booleanPrimeNormalInf_nonBooleanPrimeNormalInf_of_isRepresentable {M : Type u}
    [PseudoMVAlgebra M] (hrep : IsRepresentablePseudoMV M) :
    booleanPrimeNormalInf M ⊓ nonBooleanPrimeNormalInf M = ⊥ := by
  rw [booleanPrimeNormalInf_def, nonBooleanPrimeNormalInf_def, ← sInf_union,
    nonBooleanPrimeNormalIdeals, Set.union_sdiff_cancel (s := booleanPrimeNormalIdeals M)
      (t := primeNormalIdeals M) (fun _ h ↦ ⟨h.1, h.2.1⟩)]
  exact (isRepresentablePseudoMV_iff M).mp hrep

section
variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Membership characterization for `primeNormalIdeals M`. -/
@[simp, grind =]
theorem mem_primeNormalIdeals {P : PseudoMVIdeal M} :
    P ∈ primeNormalIdeals M ↔ P.IsPrime ∧ P.IsNormal := Iff.rfl

/-- Membership characterization for `booleanPrimeNormalIdeals M`. -/
@[simp, grind =]
theorem mem_booleanPrimeNormalIdeals {P : PseudoMVIdeal M} :
    P ∈ booleanPrimeNormalIdeals M ↔ P.IsPrime ∧ IsBooleanIdeal P := Iff.rfl

/-- Membership characterization for `nonBooleanPrimeNormalIdeals M`. -/
@[simp, grind =]
theorem mem_nonBooleanPrimeNormalIdeals {P : PseudoMVIdeal M} :
    P ∈ nonBooleanPrimeNormalIdeals M ↔ P.IsPrime ∧ P.IsNormal ∧ ¬ IsBooleanIdeal P := by
  simp only [nonBooleanPrimeNormalIdeals, Set.mem_sdiff, mem_primeNormalIdeals,
    mem_booleanPrimeNormalIdeals]; tauto

/-- Membership characterization for `booleanPrimeNormalInf M`. -/
@[simp, grind =]
theorem mem_booleanPrimeNormalInf {x : M} :
    x ∈ booleanPrimeNormalInf M ↔ ∀ P ∈ booleanPrimeNormalIdeals M, x ∈ P := PseudoMVIdeal.mem_sInf

/-- Membership characterization for `nonBooleanPrimeNormalInf M`. -/
@[simp, grind =]
theorem mem_nonBooleanPrimeNormalInf {x : M} :
    x ∈ nonBooleanPrimeNormalInf M ↔ ∀ P ∈ nonBooleanPrimeNormalIdeals M, x ∈ P :=
  PseudoMVIdeal.mem_sInf

/-- Normality instance for elements of `booleanPrimeNormalIdeals M`. -/
instance instIsNormalClassBooleanPrimeNormalSubtype (P : booleanPrimeNormalIdeals M) :
    P.1.IsNormalClass := ⟨P.2.2.1⟩

/-- Normality instance for elements of `nonBooleanPrimeNormalIdeals M`. -/
instance instIsNormalClassNonBooleanPrimeNormalSubtype (P : nonBooleanPrimeNormalIdeals M) :
    P.1.IsNormalClass := ⟨P.2.1.2⟩

/-- For prime normal `P`, `P ∈ booleanPrimeNormalIdeals M` iff `P.Quotient` has only `0` and `1`. -/
theorem mem_booleanPrimeNormalIdeals_iff_quotient_two_elements {P : PseudoMVIdeal M}
    (hP : P.IsPrime) [P.IsNormalClass] :
    P ∈ booleanPrimeNormalIdeals M ↔ ∀ q : P.Quotient, q = 0 ∨ q = 1 := by
  rw [mem_booleanPrimeNormalIdeals, and_iff_right hP,
    isBooleanIdeal_iff_quotient_isBooleanPseudoMV,
    isBooleanPseudoMV_iff_eq_zero_or_eq_one_of_chain
      ((P.isPseudoMVChain_quotient_iff_isPrime).mpr hP)]

/-- Preimage of a prime normal ideal under a homomorphism is a prime normal ideal. -/
theorem comap_mem_primeNormalIdeals (φ : PseudoMVHom M N) {Q : PseudoMVIdeal N}
    (hQ : Q ∈ primeNormalIdeals N) : Q.comap φ ∈ primeNormalIdeals M :=
  ⟨(PseudoMVIdeal.isPrime_iff _).mpr ⟨fun htop ↦ hQ.1.ne_top <|
    (PseudoMVIdeal.eq_top_iff_one_mem Q).mpr <| by
      have h1 : (1 : M) ∈ Q.comap φ := htop ▸ PseudoMVIdeal.mem_top 1
      simpa [PseudoMVIdeal.mem_comap] using h1,
    fun _ _ hxy ↦ hQ.1.mem_or_mem (by simpa [PseudoMVIdeal.mem_comap] using hxy)⟩, hQ.2.comap φ⟩

/-- Preimage of a Boolean prime normal ideal under a homomorphism is Boolean prime normal. -/
theorem comap_mem_booleanPrimeNormalIdeals (φ : PseudoMVHom M N) {Q : PseudoMVIdeal N}
    (hQ : Q ∈ booleanPrimeNormalIdeals N) : Q.comap φ ∈ booleanPrimeNormalIdeals M :=
  ⟨(comap_mem_primeNormalIdeals φ ⟨hQ.1, hQ.2.1⟩).1, hQ.2.comap φ⟩

/-- If `booleanPrimeNormalIdeals M = ∅` and `N` is Boolean, then any `φ : PseudoMVHom M N`
forces `Subsingleton N`. -/
theorem subsingleton_of_isBooleanPseudoMV_of_booleanPrimeNormalIdeals_eq_empty
    (hEmpty : booleanPrimeNormalIdeals M = ∅) (hN : IsBooleanPseudoMV N) (φ : PseudoMVHom M N) :
    Subsingleton N := by
  by_contra h; have _ : Nontrivial N := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨Q, hQmax⟩ := PseudoMVAlgebra.maximalIdeals_nonempty N
  have hmem := comap_mem_booleanPrimeNormalIdeals φ
    ⟨(PseudoMVAlgebra.mem_maximalIdeals.mp hQmax).isPrime,
     ⟨PseudoMVIdeal.isNormal_of_add_comm (fun x y ↦ (hN x).add_comm y) Q, fun y ↦ by
        rw [(isBooleanElement_iff_inf_pNegL_eq_zero y).mp (hN y)]; exact zero_mem Q⟩⟩
  rw [hEmpty] at hmem; exact hmem

end

end CoreDefinitions

section Proposition10_1

private lemma latticeHom_mono' {G H : Type*} [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] (f : LatticeAddMonoidHom G H) {a b : G} (h : a ≤ b) :
    f a ≤ f b := by rw [← sup_eq_right, ← map_sup f, sup_eq_right.mpr h]

/-- Every symmetric pseudo MV-algebra `M = UnitIntervalPseudoMV G u` with `G ∈ \mathcal{RDG}` and
strong unit `u` embeds into a symmetric pseudo MV-algebra `N` with square root, where `N` has a
strict square root iff `M` has no Boolean prime normal ideal. -/
theorem exists_symmetric_hasSquareRoot_of_isRDG
    {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    (hG : IsRDG G) {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N) (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      Function.Injective β ∧ IsSymmetricPseudoMV N ∧ HasSquareRoot N ∧
        (HasStrictSquareRoot N ↔ booleanPrimeNormalIdeals (UnitIntervalPseudoMV G u) = ∅) := by
  classical
  obtain ⟨H, _, _, _, _, hrepH, hdivH, f, hf⟩ := hG
  have hu_centG := (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym
  let M := UnitIntervalPseudoMV G u
  let ι₁ := {Q : AddSubgroup H // AddSubgroup.IsPrimeLatticeIdeal H Q}
  have hfactor : ∀ Q : ι₁, ∃ (KQ : Type u) (_ : PseudoMVAlgebra KQ) (βQ : PseudoMVHom M KQ),
      HasSquareRoot KQ ∧ (booleanPrimeNormalIdeals M = ∅ → HasStrictSquareRoot KQ) ∧
        (∀ x y : M, βQ x = βQ y → f (x.val - y.val) ∈ Q.1) := by
    intro Q
    have _ : AddSubgroup.IsPrimeLatticeIdeal H Q.1 := Q.2
    let I : AddSubgroup G := Q.1.comap (f : G →+ H)
    have _ : AddSubgroup.IsLatticeIdeal G I :=
      { toNormal := AddSubgroup.Normal.comap
          (inferInstance : AddSubgroup.IsLatticeIdeal H Q.1).toNormal _
        sup_mem' := fun {a b} ha hb ↦ by
          change f (a ⊔ b) ∈ Q.1; rw [map_sup]
          exact AddSubgroup.IsConvexLatticeSubgroup.sup_mem ha hb
        mem_of_nonneg_of_le' := fun {x y} hx hxy hy ↦ by
          change f x ∈ Q.1
          exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
            ((map_zero f).symm.trans_le (latticeHom_mono' f hx)) (latticeHom_mono' f hxy) hy }
    let GQ := G ⧸ I
    let _ : LinearOrder (H ⧸ Q.1) := Lattice.toLinearOrderOfIsTotal (H ⧸ Q.1)
    let gQ := LatticeAddMonoidHom.quotientLift I ((LatticeAddMonoidHom.mkQ Q.1).comp f)
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff (f x)).mpr hx)
    have hgQ_inj : Function.Injective gQ := (injective_iff_map_eq_zero gQ).mpr fun q hq ↦
      QuotientAddGroup.induction_on q (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr
        ((QuotientAddGroup.eq_zero_iff (f x)).mp hx)) hq
    have hGQ_rdg : IsRDG GQ := isRDG_of_exists_ulift
      (hdivH.of_surjective (LatticeAddMonoidHom.mkQ Q.1) QuotientAddGroup.mk_surjective) gQ hgQ_inj
    have htotGQ : Std.Total (α := GQ) (· ≤ ·) := ⟨fun a b ↦ (le_total (gQ a) (gQ b)).elim
      (fun hab ↦ Or.inl (hgQ_inj ((map_sup gQ a b).trans (sup_eq_right.mpr hab))))
      (fun hba ↦ Or.inr (hgQ_inj ((map_sup gQ b a).trans (sup_eq_right.mpr hba))))⟩
    let uQ : GQ := (u : GQ)
    have huQ : Order.IsStrongOrderUnit uQ :=
      ⟨(QuotientAddGroup.mk_zero I).symm.trans_le
        (latticeHom_mono' (LatticeAddMonoidHom.mkQ I) hu.nonneg), fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; obtain ⟨m, hm⟩ := hu.2 x
        exact ⟨m, ((LatticeHomClass.map_abs (LatticeAddMonoidHom.mkQ I) x).symm.trans_le
          (latticeHom_mono' (LatticeAddMonoidHom.mkQ I) hm)).trans_eq
          (QuotientAddGroup.mk_nsmul I u m)⟩⟩
    let _ : LinearOrder GQ := Lattice.toLinearOrderOfIsTotal GQ
    have _ : Fact (0 ≤ uQ) := ⟨huQ.nonneg⟩
    let MQ := UnitIntervalPseudoMV GQ uQ
    let πQ : PseudoMVHom M MQ := UnitIntervalPseudoMV.quotientMkHom I
    have hker_mem : ∀ x y : M, πQ x = πQ y → f (x.val - y.val) ∈ Q.1 := fun x y hxy ↦
      (QuotientAddGroup.eq_zero_iff (x.val - y.val)).mp <| by
        have hval : ((x.val : G) : GQ) = ((y.val : G) : GQ) :=
          congrArg UnitIntervalPseudoMV.val hxy
        change (LatticeAddMonoidHom.mkQ I) (x.val - y.val) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hval
    by_cases hsub : Subsingleton MQ
    · exact ⟨MQ, inferInstance, πQ, (isBooleanPseudoMV_of_subsingleton MQ).hasSquareRoot,
        fun _ ↦ ⟨id,
          isSquareRoot_id_iff_forall_isBooleanElement.mpr (isBooleanPseudoMV_of_subsingleton MQ),
          Subsingleton.elim _ _⟩, hker_mem⟩
    · have _ : Nontrivial MQ := not_subsingleton_iff_nontrivial.mp hsub
      have hchainMQ : IsPseudoMVChain MQ :=
        (isPseudoMVChain_iff_nontrivial_and_le_total (M := MQ)).mpr
          ⟨‹Nontrivial MQ›, ((UnitIntervalPseudoMV.total_le_iff huQ).mp htotGQ).total⟩
      by_cases hboolMQ : IsBooleanPseudoMV MQ
      · have hPmem : πQ.ker ∈ booleanPrimeNormalIdeals M := by
          let eQ := πQ.quotientKerEquivRange.trans (PseudoMVEquiv.ofBijective πQ.range.subtypeHom
            ⟨πQ.range.subtypeHom_injective, fun z ↦
              ⟨⟨z, UnitIntervalPseudoMV.quotientMkHom_surjective (u := u) I z⟩, rfl⟩⟩)
          exact ⟨(πQ.ker.isPseudoMVChain_quotient_iff_isPrime).mp
              ((PseudoMVEquiv.isPseudoMVChain_iff eQ).mpr hchainMQ),
            (isBooleanIdeal_iff_quotient_isBooleanPseudoMV πQ.ker).mpr
              ((IsBooleanPseudoMV.iff_of_equiv eQ).mpr hboolMQ)⟩
        exact ⟨MQ, inferInstance, πQ, hboolMQ.hasSquareRoot,
          fun hEmpty ↦ False.elim ((Set.eq_empty_iff_forall_notMem.mp hEmpty) _ hPmem), hker_mem⟩
      · have hsymQ := (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV huQ).mp <|
          AddSubgroup.mem_center_iff.mpr fun q ↦ QuotientAddGroup.induction_on q fun x ↦
            congrArg (fun z : G ↦ (z : GQ)) (AddSubgroup.mem_center_iff.mp hu_centG x)
        obtain ⟨NQ, _, γQ, hγQ_inj, _, hstrictQ⟩ :=
          exists_linearOrder_hasStrictSquareRoot_of_isRDG hGQ_rdg huQ hsymQ
        exact ⟨NQ, inferInstance, γQ.comp πQ, hstrictQ.hasSquareRoot, fun _ ↦ hstrictQ,
          fun x y hxy ↦ hker_mem x y (hγQ_inj hxy)⟩
  choose K1 instK1 β1 hsq1 hstr1 hmem1 using hfactor
  let ι := ι₁ ⊕ booleanPrimeNormalIdeals M
  let F : ι → Type u := fun i ↦ match i with | .inl Q => K1 Q | .inr P => P.1.Quotient
  let instF : ∀ i : ι, PseudoMVAlgebra (F i) :=
    fun i ↦ match i with | .inl Q => instK1 Q | .inr P => P.1.instPseudoMVAlgebraQuotient
  let βF : ∀ i : ι, PseudoMVHom M (F i) :=
    fun i ↦ match i with | .inl Q => β1 Q | .inr P => P.1.quotientMkHom
  let N := ∀ i : ι, F i
  have hΦ_inj : Function.Injective (PseudoMVHom.pi βF) := fun x y hxy ↦ by
    have hsInf : f (x.val - y.val) ∈
        sInf {Q : AddSubgroup H | AddSubgroup.IsPrimeLatticeIdeal H Q} :=
      AddSubgroup.mem_sInf.mpr fun Q hQp ↦ hmem1 ⟨Q, hQp⟩ x y (congrFun hxy (Sum.inl ⟨Q, hQp⟩))
    rw [IsRepresentableLatticeGroup.sInf_isPrimeLatticeIdeal_eq_bot, AddSubgroup.mem_bot] at hsInf
    exact UnitIntervalPseudoMV.ext (sub_eq_zero.mp (hf (hsInf.trans (map_zero f).symm)))
  have hsqN : HasSquareRoot N := Pi.hasSquareRoot_pi_iff.mpr fun i ↦ match i with
    | .inl Q => hsq1 Q
    | .inr P => ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P.1).mp P.2.2).hasSquareRoot
  have hstrict_iff : HasStrictSquareRoot N ↔ booleanPrimeNormalIdeals M = ∅ := by
    rw [Pi.hasStrictSquareRoot_pi_iff]
    refine ⟨fun hall ↦ Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_,
      fun hEmpty i ↦ match i with
        | .inl Q => hstr1 Q hEmpty
        | .inr P => False.elim ((Set.eq_empty_iff_forall_notMem.mp hEmpty) P.1 P.2)⟩
    have _ : P.IsNormalClass := ⟨hP.2.1⟩
    have _ : Nontrivial P.Quotient := (P.nontrivial_quotient_iff_isProper).mpr hP.1.isProper
    exact ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P).mp hP.2).not_hasStrictSquareRoot
      (hall (Sum.inr ⟨P, hP⟩))
  exact ⟨N, inferInstance, PseudoMVHom.pi βF, hΦ_inj, hsqN.isSymmetricPseudoMV, hsqN, hstrict_iff⟩

/-- If `M = UnitIntervalPseudoMV G u` is symmetric with `G ∈ \mathcal{RDG}`, strong unit `u`, and
at least one Boolean prime normal ideal, then `M` embeds into a symmetric pseudo MV-algebra with a
non-strict square root. -/
theorem exists_hasSquareRoot_not_strict_of_isSymmetric_of_isRDG
    {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    (hG : IsRDG G) {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    (hne : (booleanPrimeNormalIdeals (UnitIntervalPseudoMV G u)).Nonempty) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N) (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      Function.Injective β ∧ IsSymmetricPseudoMV N ∧ HasSquareRoot N ∧ ¬ HasStrictSquareRoot N :=
  let ⟨N, instN, β, hβ, hsymN, hsqN, hiff⟩ := exists_symmetric_hasSquareRoot_of_isRDG hG hu hsym
  ⟨N, instN, β, hβ, hsymN, hsqN, fun hstr ↦ hne.ne_empty (hiff.mp hstr)⟩

end Proposition10_1

section StrictSquareIdealsAndProp10_5

variable {M : Type u} [PseudoMVAlgebra M]

private theorem booleanSquareRootPart_descend {N : Type*} [PseudoMVAlgebra N] {r : M → M}
    (hr : IsSquareRoot r) {φ : PseudoMVHom M N} (hφ : Function.Surjective φ) :
    booleanSquareRootPart (descendSquareRootMap r hφ) = φ (booleanSquareRootPart r) := by
  rw [booleanSquareRootPart_def, booleanSquareRootPart_def, map_pMul, map_pNegL,
    ← map_zero φ, hr.descendSquareRootMap_apply_map hφ 0]

/-- Normal ideal `I` of `M` with square root `r` is strict iff `booleanSquareRootPart r ∈ I`. -/
theorem isStrictSquareIdeal_iff_mem {r : M → M} (hr : IsSquareRoot r) {I : PseudoMVIdeal M}
    (hI : I.IsNormal) : IsStrictSquareIdeal I ↔ booleanSquareRootPart r ∈ I := by
  have _ : I.IsNormalClass := ⟨hI⟩
  let rI := descendSquareRootMap r I.quotientMkHom_surjective
  have hrI := hr.isSquareRoot_descendSquareRootMap I.quotientMkHom_surjective
  rw [isStrictSquareIdeal_iff_hasStrictSquareRoot,
    show HasStrictSquareRoot I.Quotient ↔ IsStrictSquareRoot rI from
      ⟨fun ⟨_, hs⟩ ↦ by rwa [hs.isSquareRoot.eq_of_isSquareRoot hrI] at hs, fun h ↦ ⟨rI, h⟩⟩,
    hrI.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero,
    booleanSquareRootPart_descend hr I.quotientMkHom_surjective,
    I.quotientMkHom_apply, I.quotientMk_eq_zero_iff]

/-- Every normal ideal containing a strict square ideal is again a strict square ideal. -/
theorem isStrictSquareIdeal_of_le {I J : PseudoMVIdeal M} (hI : IsStrictSquareIdeal I)
    (hIJ : I ≤ J) (hJ : J.IsNormal) : IsStrictSquareIdeal J := by
  have _ : I.IsNormalClass := ⟨hI.1⟩; have _ : J.IsNormalClass := ⟨hJ⟩
  refine (isStrictSquareIdeal_iff_hasStrictSquareRoot J).mpr
    (((isStrictSquareIdeal_iff_hasStrictSquareRoot I).mp hI).of_surjective
      (f := I.quotientLift J.quotientMkHom (by simpa [J.ker_quotientMkHom] using hIJ)) fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := J.quotientMk_surjective q
  exact ⟨I.quotientMk x, I.quotientLift_quotientMk J.quotientMkHom _ x⟩

/-- In a pseudo MV-algebra with a square root, the infimum of strict square ideals is strict. -/
theorem isStrictSquareIdeal_sInf (hM : HasSquareRoot M) {S : Set (PseudoMVIdeal M)}
    (hS : ∀ I ∈ S, IsStrictSquareIdeal I) : IsStrictSquareIdeal (sInf S) := by
  obtain ⟨r, hr⟩ := hM
  rw [isStrictSquareIdeal_iff_mem hr (PseudoMVIdeal.isNormal_sInf fun I hI ↦ (hS I hI).1),
    PseudoMVIdeal.mem_sInf]
  exact fun I hI ↦ (isStrictSquareIdeal_iff_mem hr (hS I hI).1).mp (hS I hI)

/-- `PseudoMVIdeal.principal (booleanSquareRootPart r)` is the least strict square ideal of `M`. -/
theorem isLeast_principal_booleanSquareRootPart {r : M → M} (hr : IsSquareRoot r) :
    IsLeast {I : PseudoMVIdeal M | IsStrictSquareIdeal I}
      (PseudoMVIdeal.principal (booleanSquareRootPart r)) :=
  ⟨(isStrictSquareIdeal_iff_mem hr (PseudoMVIdeal.isNormal_principal_of_isBooleanElement
      hr.isBooleanElement_booleanSquareRootPart)).mpr (PseudoMVIdeal.mem_principal_self _),
   fun _ hJ ↦ PseudoMVIdeal.principal_le_iff.mpr ((isStrictSquareIdeal_iff_mem hr hJ.1).mp hJ)⟩

/-- If `r` is a strict square root on `M`, then no proper prime normal ideal of `M` is Boolean. -/
theorem not_isBooleanIdeal_of_isStrictSquareRoot {r : M → M} (hr : IsStrictSquareRoot r)
    {P : PseudoMVIdeal M} (hP : P ∈ primeNormalIdeals M) : ¬ IsBooleanIdeal P := fun hbool ↦ by
  have _ : P.IsNormalClass := ⟨hP.2⟩
  have _ : Nontrivial P.Quotient := (P.nontrivial_quotient_iff_isProper).mpr hP.1.isProper
  exact ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P).mp hbool).not_hasStrictSquareRoot
    (HasStrictSquareRoot.of_surjective ⟨r, hr⟩ P.quotientMkHom_surjective)

/-- If `r` is a strict square root on `M`, then `booleanPrimeNormalIdeals M = ∅`. -/
theorem booleanPrimeNormalIdeals_eq_empty_of_isStrictSquareRoot {r : M → M}
    (hr : IsStrictSquareRoot r) : booleanPrimeNormalIdeals M = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hP ↦
    not_isBooleanIdeal_of_isStrictSquareRoot hr ⟨hP.1, hP.2.1⟩ hP.2

private theorem booleanSquareRootPart_mem_of_mem_nonBoolean {r : M → M} (hr : IsSquareRoot r)
    {P : PseudoMVIdeal M} (hP : P ∈ nonBooleanPrimeNormalIdeals M) :
    booleanSquareRootPart r ∈ P := by
  have hPm := (mem_nonBooleanPrimeNormalIdeals (P := P)).mp hP
  have _ : P.IsNormalClass := ⟨hPm.2.1⟩
  have hchain := (P.isPseudoMVChain_quotient_iff_isPrime).mpr hPm.1
  have ⟨q, hq0, hq1⟩ : ∃ q : P.Quotient, q ≠ 0 ∧ q ≠ 1 := by
    by_contra hno; push Not at hno
    exact hPm.2.2 ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P).mpr
      ((isBooleanPseudoMV_iff_eq_zero_or_eq_one_of_chain hchain).mpr fun q ↦
        (em (q = 0)).elim Or.inl (fun h ↦ Or.inr (hno q h))))
  exact (isStrictSquareIdeal_iff_mem hr hPm.2.1).mp <|
    (isStrictSquareIdeal_iff_hasStrictSquareRoot P).mpr ⟨_, hchain.isStrictSquareRoot_of_exists_ne
      (hr.isSquareRoot_descendSquareRootMap P.quotientMkHom_surjective) hq0 hq1⟩

private theorem quotientMk_booleanSquareRootPart_eq_one_of_mem_boolean {r : M → M}
    (hr : IsSquareRoot r) {P : PseudoMVIdeal M} (hP : P ∈ booleanPrimeNormalIdeals M)
    [P.IsNormalClass] : P.quotientMk (booleanSquareRootPart r) = 1 := by
  have hrP := hr.isSquareRoot_descendSquareRootMap P.quotientMkHom_surjective
  have h1 : booleanSquareRootPart (descendSquareRootMap r P.quotientMkHom_surjective) = 1 := by
    rw [booleanSquareRootPart_def, hrP.apply_zero_eq_zero_iff_forall_isBooleanElement.mpr
      ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P).mp hP.2), pNegL_zero, pMul_one]
  rwa [booleanSquareRootPart_descend hr P.quotientMkHom_surjective, P.quotientMkHom_apply] at h1

private theorem pNegL_booleanSquareRootPart_mem_of_mem_boolean {r : M → M} (hr : IsSquareRoot r)
    {P : PseudoMVIdeal M} (hP : P ∈ booleanPrimeNormalIdeals M) :
    pNegL (booleanSquareRootPart r) ∈ P := by
  have _ : P.IsNormalClass := ⟨hP.2.1⟩
  rw [← P.quotientMk_eq_zero_iff, P.quotientMk_pNegL,
    quotientMk_booleanSquareRootPart_eq_one_of_mem_boolean hr hP, pNegL_one_eq_zero]

/-- Quotient-product homomorphism from `IntervalZero M e` (`e` Boolean) into `∏_{P ∈ S} M/P`
when `P.quotientMk e = 1` for every `P ∈ S`. -/
def intervalZeroQuotientPi {e : M} (he : IsBooleanElement e) (S : Set (PseudoMVIdeal M))
    [∀ P : S, P.1.IsNormalClass] (h1 : ∀ P : S, P.1.quotientMk e = 1) :
    PseudoMVHom (IntervalZero M e) (∀ P : S, P.1.Quotient) where
  toFun x P := P.1.quotientMk x.val
  map_zero' := funext fun P ↦ P.1.quotientMk_zero
  map_add' _ _ := funext fun P ↦ by
    rw [IntervalZero.val_add_of_isBooleanElement he, P.1.quotientMk_add]; rfl
  map_pNegL' _ := funext fun P ↦ by
    rw [IntervalZero.val_pNegL, P.1.quotientMk_pMul, h1 P, one_pMul, P.1.quotientMk_pNegL]; rfl
  map_pNegR' _ := funext fun P ↦ by
    rw [IntervalZero.val_pNegR, P.1.quotientMk_pMul, h1 P, pMul_one, P.1.quotientMk_pNegR]; rfl

/-- Evaluation formula for `intervalZeroQuotientPi`. -/
@[simp, grind =]
lemma intervalZeroQuotientPi_apply {e : M} (he : IsBooleanElement e) (S : Set (PseudoMVIdeal M))
    [∀ P : S, P.1.IsNormalClass] (h1 : ∀ P : S, P.1.quotientMk e = 1) (x : IntervalZero M e)
    (P : S) : intervalZeroQuotientPi he S h1 x P = P.1.quotientMk x.val := rfl

private theorem intervalZeroQuotientPi_injective (hrep : IsRepresentablePseudoMV M) {e : M}
    (he : IsBooleanElement e) (S : Set (PseudoMVIdeal M)) [∀ P : S, P.1.IsNormalClass]
    (h1 : ∀ P : S, P.1.quotientMk e = 1) (hcov : ∀ P ∈ primeNormalIdeals M, P ∈ S ∨ e ∈ P) :
    Function.Injective (intervalZeroQuotientPi he S h1) := by
  rw [PseudoMVHom.injective_iff_ker_eq_bot]; ext x
  simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
  refine ⟨fun hx ↦ IntervalZero.ext (PseudoMVIdeal.mem_bot.mp <|
    (isRepresentablePseudoMV_iff M).mp hrep ▸ PseudoMVIdeal.mem_sInf.mpr fun P hP ↦
      (hcov P hP).elim (fun hPS ↦ by
        have _ : P.IsNormalClass := ⟨hP.2⟩
        exact (P.quotientMk_eq_zero_iff).mp (congrFun hx ⟨P, hPS⟩))
      (P.mem_of_le x.val_le)), fun hx ↦ by rw [hx, map_zero]⟩

/-- `IntervalZero M (booleanSquareRootPart r)` embeds into `∏_{P ∈ X₁} M/P`. -/
theorem exists_embed_intervalZero_booleanSquareRootPart (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    ∃ φ : PseudoMVHom (IntervalZero M (booleanSquareRootPart r))
        (∀ P : booleanPrimeNormalIdeals M, P.1.Quotient), Function.Injective φ :=
  ⟨_, intervalZeroQuotientPi_injective hrep hr.isBooleanElement_booleanSquareRootPart _
    (fun P ↦ quotientMk_booleanSquareRootPart_eq_one_of_mem_boolean hr P.2)
    fun P hP ↦ (em (IsBooleanIdeal P)).elim (fun hb ↦ Or.inl ⟨hP.1, hb⟩)
      (fun hnb ↦ Or.inr (booleanSquareRootPart_mem_of_mem_nonBoolean hr
        ((mem_nonBooleanPrimeNormalIdeals (P := P)).mpr ⟨hP.1, hP.2, hnb⟩)))⟩

/-- `IntervalZero M (pNegL (booleanSquareRootPart r))` embeds into `∏_{P ∈ X₂} M/P`. -/
theorem exists_embed_intervalZero_pNegL_booleanSquareRootPart (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    ∃ φ : PseudoMVHom (IntervalZero M (pNegL (booleanSquareRootPart r)))
        (∀ P : nonBooleanPrimeNormalIdeals M, P.1.Quotient), Function.Injective φ :=
  ⟨_, intervalZeroQuotientPi_injective hrep hr.isBooleanElement_booleanSquareRootPart.pNegL _
    (fun P ↦ by
      rw [P.1.quotientMk_pNegL, (P.1.quotientMk_eq_zero_iff).mpr
        (booleanSquareRootPart_mem_of_mem_nonBoolean hr P.2), pNegL_zero])
    fun P hP ↦ (em (IsBooleanIdeal P)).elim
      (fun hb ↦ Or.inr (pNegL_booleanSquareRootPart_mem_of_mem_boolean hr ⟨hP.1, hb⟩))
      (fun hnb ↦ Or.inl ((mem_nonBooleanPrimeNormalIdeals (P := P)).mpr ⟨hP.1, hP.2, hnb⟩))⟩

private theorem mem_of_forall_primeNormal_ge (hrep : IsRepresentablePseudoMV M)
    {I : PseudoMVIdeal M} [I.IsNormalClass] {x : M}
    (hx : ∀ P ∈ primeNormalIdeals M, I ≤ P → x ∈ P) : x ∈ I := by
  rw [← I.quotientMk_eq_zero_iff, ← PseudoMVIdeal.mem_bot,
    ← (isRepresentablePseudoMV_iff I.Quotient).mp
      (PseudoMVIdeal.isRepresentablePseudoMV_quotient hrep I), PseudoMVIdeal.mem_sInf]
  intro Q hQ
  let P := I.quotientIdealOrderIso.symm Q
  have hPQ : I.quotientIdealOrderIso P = Q := I.quotientIdealOrderIso.apply_symm_apply Q
  exact hPQ ▸ (I.quotientMk_mem_quotientIdealOrderIso P x).mpr (hx P.1
    ⟨(I.isPrime_quotientIdealOrderIso_iff P).mp (hPQ.symm ▸ hQ.1),
     (I.isNormal_quotientIdealOrderIso_iff P).mp (hPQ.symm ▸ hQ.2)⟩ P.2)

/-- In any representable `M`, `booleanPrimeNormalInf M` is the least Boolean ideal of `M`. -/
theorem isLeast_booleanIdeal_booleanPrimeNormalInf (hrep : IsRepresentablePseudoMV M) :
    IsLeast {I : PseudoMVIdeal M | IsBooleanIdeal I} (booleanPrimeNormalInf M) :=
  ⟨isBooleanIdeal_booleanPrimeNormalInf M, fun J hJ _ hx ↦ by
    have _ : J.IsNormalClass := ⟨hJ.1⟩
    exact mem_of_forall_primeNormal_ge hrep fun P hP hJP ↦
      (mem_booleanPrimeNormalInf.mp hx) P ⟨hP.1, hJ.of_le hJP hP.2⟩⟩

/-- For representable `M` with square root `r`,
`booleanPrimeNormalInf M = PseudoMVIdeal.principal (pNegL (booleanSquareRootPart r))`. -/
theorem booleanPrimeNormalInf_eq_principal_pNegL (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    booleanPrimeNormalInf M = PseudoMVIdeal.principal (pNegL (booleanSquareRootPart r)) := by
  have hw' := hr.isBooleanElement_booleanSquareRootPart.pNegL
  exact le_antisymm ((isLeast_booleanIdeal_booleanPrimeNormalInf hrep).2
      ⟨PseudoMVIdeal.isNormal_principal_of_isBooleanElement hw', fun x ↦
        (PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement hw').mpr
          ((hr.isWeakSquareRoot.inf_pNegL_le_apply_zero x).trans
            hr.apply_zero_le_pNegL_booleanSquareRootPart)⟩)
    (PseudoMVIdeal.principal_le_iff.mpr (mem_booleanPrimeNormalInf.mpr
      fun _ hP ↦ pNegL_booleanSquareRootPart_mem_of_mem_boolean hr hP))

/-- For representable `M` with square root `r`,
`nonBooleanPrimeNormalInf M = PseudoMVIdeal.principal (booleanSquareRootPart r)`. -/
theorem nonBooleanPrimeNormalInf_eq_principal (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    nonBooleanPrimeNormalInf M = PseudoMVIdeal.principal (booleanSquareRootPart r) := by
  set I := PseudoMVIdeal.principal (booleanSquareRootPart r)
  have _ : I.IsNormalClass := ⟨PseudoMVIdeal.isNormal_principal_of_isBooleanElement
    hr.isBooleanElement_booleanSquareRootPart⟩
  refine le_antisymm (fun _ hx ↦ mem_of_forall_primeNormal_ge hrep fun P hP hIP ↦
      (mem_nonBooleanPrimeNormalInf.mp hx) P ((mem_nonBooleanPrimeNormalIdeals (P := P)).mpr
        ⟨hP.1, hP.2, fun hb ↦ by
          have _ : P.IsNormalClass := ⟨hP.2⟩
          have _ : Nontrivial P.Quotient := (P.nontrivial_quotient_iff_isProper).mpr hP.1.isProper
          exact ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P).mp hb).not_hasStrictSquareRoot
            ((isStrictSquareIdeal_iff_hasStrictSquareRoot P).mp
              ((isStrictSquareIdeal_iff_mem hr hP.2).mpr
                (hIP (PseudoMVIdeal.mem_principal_self _))))⟩))
    (PseudoMVIdeal.principal_le_iff.mpr (mem_nonBooleanPrimeNormalInf.mpr
      fun _ hP ↦ booleanSquareRootPart_mem_of_mem_nonBoolean hr hP))

/-- For representable `M` with square root `r`,
`nonBooleanPrimeNormalInf M` is the least strict square ideal of `M`. -/
theorem isLeast_strictSquareIdeal_nonBooleanPrimeNormalInf (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    IsLeast {I : PseudoMVIdeal M | IsStrictSquareIdeal I} (nonBooleanPrimeNormalInf M) :=
  nonBooleanPrimeNormalInf_eq_principal hrep hr ▸ isLeast_principal_booleanSquareRootPart hr

/-- For representable `M` with square root `r`,
`IsStrictSquareRoot r ↔ nonBooleanPrimeNormalInf M = ⊥`. -/
theorem isStrictSquareRoot_iff_nonBooleanPrimeNormalInf_eq_bot (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    IsStrictSquareRoot r ↔ nonBooleanPrimeNormalInf M = ⊥ := by
  rw [hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero,
    nonBooleanPrimeNormalInf_eq_principal hrep hr]
  exact ⟨fun h ↦ by rw [h, PseudoMVIdeal.principal_zero],
    fun h ↦ PseudoMVIdeal.mem_bot.mp (h ▸ PseudoMVIdeal.mem_principal_self _)⟩

/-- For representable `M` with square root `r`,
`IsStrictSquareRoot r ↔ booleanPrimeNormalIdeals M = ∅`. -/
theorem isStrictSquareRoot_iff_booleanPrimeNormalIdeals_eq_empty (hrep : IsRepresentablePseudoMV M)
    {r : M → M} (hr : IsSquareRoot r) :
    IsStrictSquareRoot r ↔ booleanPrimeNormalIdeals M = ∅ := by
  refine ⟨booleanPrimeNormalIdeals_eq_empty_of_isStrictSquareRoot, fun hEmpty ↦ ?_⟩
  rw [isStrictSquareRoot_iff_nonBooleanPrimeNormalInf_eq_bot hrep hr,
    nonBooleanPrimeNormalInf_def, nonBooleanPrimeNormalIdeals, hEmpty, Set.sdiff_empty]
  exact (isRepresentablePseudoMV_iff M).mp hrep

/-- For representable `M` admitting a square root,
`HasStrictSquareRoot M ↔ booleanPrimeNormalIdeals M = ∅`. -/
theorem hasStrictSquareRoot_iff_booleanPrimeNormalIdeals_eq_empty (hrep : IsRepresentablePseudoMV M)
    (hsq : HasSquareRoot M) : HasStrictSquareRoot M ↔ booleanPrimeNormalIdeals M = ∅ :=
  let ⟨r, hr⟩ := hsq
  ⟨fun ⟨_, hs⟩ ↦ booleanPrimeNormalIdeals_eq_empty_of_isStrictSquareRoot hs,
   fun hEmpty ↦ ⟨r, (isStrictSquareRoot_iff_booleanPrimeNormalIdeals_eq_empty hrep hr).mpr hEmpty⟩⟩

/-- If `M` has a proper Boolean prime normal ideal, then no square root on `M` is strict. -/
theorem not_isStrictSquareRoot_of_nonempty_booleanPrimeNormalIdeals
    (hne : (booleanPrimeNormalIdeals M).Nonempty) {r : M → M} : ¬ IsStrictSquareRoot r :=
  fun hr ↦ hne.ne_empty (booleanPrimeNormalIdeals_eq_empty_of_isStrictSquareRoot hr)

end StrictSquareIdealsAndProp10_5

section BooleanSubdirectlyIrreducible

/-- `f : PseudoMVHom M (∀ i, F i)` is a *subdirect embedding* if injective with surjective
coordinate projections. -/
def IsSubdirectEmbedding {M : Type u} [PseudoMVAlgebra M] {J : Type v} {F : J → Type w}
    [∀ i, PseudoMVAlgebra (F i)] (f : PseudoMVHom M (∀ i, F i)) : Prop :=
  Function.Injective f ∧ ∀ i : J, Function.Surjective ((PseudoMVHom.proj F i).comp f)

/-- Definitional characterization of `IsSubdirectEmbedding`. -/
@[simp, grind =]
theorem isSubdirectEmbedding_iff {M : Type u} [PseudoMVAlgebra M] {J : Type v} {F : J → Type w}
    [∀ i, PseudoMVAlgebra (F i)] (f : PseudoMVHom M (∀ i, F i)) :
    IsSubdirectEmbedding f ↔
      Function.Injective f ∧ ∀ i : J, Function.Surjective ((PseudoMVHom.proj F i).comp f) := Iff.rfl

/-- `M` is *Boolean subdirectly irreducible* if every subdirect embedding `f : M → ∏ i, F i`
reduces to an injective homomorphism into the product of non-Boolean factors. -/
def IsBooleanSubdirectlyIrreducible (M : Type u) [PseudoMVAlgebra M] : Prop :=
  ∀ (J : Type u) (F : J → Type u) [∀ i, PseudoMVAlgebra (F i)] (f : PseudoMVHom M (∀ i, F i)),
    IsSubdirectEmbedding f → Function.Injective (PseudoMVHom.pi
      fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦ (PseudoMVHom.proj F i.1).comp f)

/-- Definitional characterization of `IsBooleanSubdirectlyIrreducible`. -/
@[simp, grind =]
theorem isBooleanSubdirectlyIrreducible_iff (M : Type u) [PseudoMVAlgebra M] :
    IsBooleanSubdirectlyIrreducible M ↔
      ∀ (J : Type u) (F : J → Type u) [∀ i, PseudoMVAlgebra (F i)]
        (f : PseudoMVHom M (∀ i, F i)), IsSubdirectEmbedding f → Function.Injective
          (PseudoMVHom.pi fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦
            (PseudoMVHom.proj F i.1).comp f) := Iff.rfl

/-- Kernel characterization of `IsBooleanSubdirectlyIrreducible`. -/
theorem isBooleanSubdirectlyIrreducible_ker_iff (M : Type u) [PseudoMVAlgebra M] :
    IsBooleanSubdirectlyIrreducible M ↔
      ∀ (J : Type u) (F : J → Type u) [∀ i, PseudoMVAlgebra (F i)]
        (f : PseudoMVHom M (∀ i, F i)), IsSubdirectEmbedding f →
          (PseudoMVHom.pi fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦
            (PseudoMVHom.proj F i.1).comp f).ker = ⊥ := by
  simp only [isBooleanSubdirectlyIrreducible_iff, PseudoMVHom.injective_iff_ker_eq_bot]

/-- Universe-polymorphic binary-product reduction for Boolean subdirectly irreducible algebras. -/
theorem IsBooleanSubdirectlyIrreducible.snd_comp_injective {M : Type u} [PseudoMVAlgebra M]
    (hM : IsBooleanSubdirectlyIrreducible M) {N₁ : Type v} {N₂ : Type w}
    [PseudoMVAlgebra N₁] [PseudoMVAlgebra N₂] (hN₁ : IsBooleanPseudoMV N₁)
    {f : PseudoMVHom M (N₁ × N₂)} (hf : Function.Injective f) :
    Function.Injective ((PseudoMVHom.snd N₁ N₂).comp f) := by
  let f₁ := (PseudoMVHom.fst N₁ N₂).comp f; let f₂ := (PseudoMVHom.snd N₁ N₂).comp f
  let F : ULift.{u} Bool → Type u := fun ⟨b⟩ ↦ match b with
    | false => f₁.ker.Quotient | true => f₂.ker.Quotient
  let instF : ∀ j, PseudoMVAlgebra (F j) := fun ⟨b⟩ ↦ match b with
    | false => f₁.ker.instPseudoMVAlgebraQuotient | true => f₂.ker.instPseudoMVAlgebraQuotient
  let gHom : ∀ j, PseudoMVHom M (F j) := fun ⟨b⟩ ↦ match b with
    | false => f₁.ker.quotientMkHom | true => f₂.ker.quotientMkHom
  have hg_sub : IsSubdirectEmbedding (PseudoMVHom.pi gHom) := by
    refine ⟨(PseudoMVHom.injective_iff_ker_eq_bot _).mpr (by
      ext x; simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
      exact ⟨fun hx ↦ hf ((Prod.ext
          (PseudoMVHom.mem_ker.mp ((f₁.ker.quotientMk_eq_zero_iff).mp (congrFun hx ⟨false⟩)))
          (PseudoMVHom.mem_ker.mp ((f₂.ker.quotientMk_eq_zero_iff).mp (congrFun hx ⟨true⟩)))).trans
          (map_zero f).symm), fun hx ↦ by rw [hx, map_zero]⟩), fun ⟨b⟩ ↦ ?_⟩
    cases b with
    | false => simpa [gHom, PseudoMVHom.proj_comp_pi] using f₁.ker.quotientMkHom_surjective
    | true => simpa [gHom, PseudoMVHom.proj_comp_pi] using f₂.ker.quotientMkHom_surjective
  have hbool0 : IsBooleanPseudoMV (F ⟨false⟩) :=
    (IsBooleanPseudoMV.iff_of_equiv f₁.quotientKerEquivRange).mpr (hN₁.subalgebra f₁.range)
  have hginj := hM (ULift.{u} Bool) F (PseudoMVHom.pi gHom) hg_sub
  rw [PseudoMVHom.injective_iff_ker_eq_bot]; ext x
  simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
  refine ⟨fun hx ↦ hginj (funext fun ⟨⟨b⟩, hb⟩ ↦ ?_), fun hx ↦ by rw [hx, map_zero]⟩
  cases b with
  | false => exact False.elim (hb hbool0)
  | true =>
    change f₂.ker.quotientMk x = f₂.ker.quotientMk 0
    rw [f₂.ker.quotientMk_zero, f₂.ker.quotientMk_eq_zero_iff, PseudoMVHom.mem_ker]; exact hx

private theorem injective_nonBooleanProj_of_prod {M : Type u} [PseudoMVAlgebra M]
    {J : Type v} {F : J → Type w} [∀ i, PseudoMVAlgebra (F i)] {f : PseudoMVHom M (∀ i, F i)}
    (hf : Function.Injective f)
    (hprod : ∀ (N₁ N₂ : Type (max v w)) [PseudoMVAlgebra N₁] [PseudoMVAlgebra N₂],
      IsBooleanPseudoMV N₁ → ∀ g : PseudoMVHom M (N₁ × N₂),
        Function.Injective g → Function.Injective ((PseudoMVHom.snd N₁ N₂).comp g)) :
    Function.Injective (PseudoMVHom.pi fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦
      (PseudoMVHom.proj F i.1).comp f) := by
  let g₁ := PseudoMVHom.pi fun i : {i : J // IsBooleanPseudoMV (F i)} ↦
    (PseudoMVHom.proj F i.1).comp f
  let g₂ := PseudoMVHom.pi fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦
    (PseudoMVHom.proj F i.1).comp f
  simpa [g₂, PseudoMVHom.snd_comp_prod] using hprod _ _ (IsBooleanPseudoMV.pi fun i ↦ i.2)
    (PseudoMVHom.prod g₁ g₂) fun _ _ hxy ↦ hf (funext fun i ↦ (em (IsBooleanPseudoMV (F i))).elim
      (fun hi ↦ congrFun (congrArg Prod.fst hxy) ⟨i, hi⟩)
      (fun hi ↦ congrFun (congrArg Prod.snd hxy) ⟨i, hi⟩))

/-- Binary-product characterization of Boolean subdirect irreducibility. -/
theorem isBooleanSubdirectlyIrreducible_iff_prod_boolean (M : Type u) [PseudoMVAlgebra M] :
    IsBooleanSubdirectlyIrreducible M ↔
      ∀ (N₁ N₂ : Type u) [PseudoMVAlgebra N₁] [PseudoMVAlgebra N₂], IsBooleanPseudoMV N₁ →
        ∀ f : PseudoMVHom M (N₁ × N₂),
          Function.Injective f → Function.Injective ((PseudoMVHom.snd N₁ N₂).comp f) :=
  ⟨fun hM _ _ _ _ hN₁ _ hf ↦ hM.snd_comp_injective hN₁ hf,
   fun hprod _ _ _ _ hf ↦ injective_nonBooleanProj_of_prod hf.1 hprod⟩

variable {M : Type u} [PseudoMVAlgebra M]

/-- Arbitrary-universe reduction of an injective map into a product onto its non-Boolean factors. -/
theorem IsBooleanSubdirectlyIrreducible.subdirect_nonBoolean_injective
    (hM : IsBooleanSubdirectlyIrreducible M) {J : Type v} {F : J → Type w}
    [∀ i, PseudoMVAlgebra (F i)] {f : PseudoMVHom M (∀ i, F i)} (hf : Function.Injective f) :
    Function.Injective (PseudoMVHom.pi fun i : {i : J // ¬ IsBooleanPseudoMV (F i)} ↦
      (PseudoMVHom.proj F i.1).comp f) :=
  injective_nonBooleanProj_of_prod hf fun _ _ _ _ hN₁ _ hg ↦ hM.snd_comp_injective hN₁ hg

private theorem IsBooleanSubdirectlyIrreducible.of_equiv {A : Type u} {B : Type v}
    [PseudoMVAlgebra A] [PseudoMVAlgebra B] (e : PseudoMVEquiv A B)
    (hA : IsBooleanSubdirectlyIrreducible A) : IsBooleanSubdirectlyIrreducible B :=
  (isBooleanSubdirectlyIrreducible_iff_prod_boolean B).mpr fun _ _ _ _ hN₁ f hf x y hxy ↦
    e.symm.injective (hA.snd_comp_injective hN₁ (f := f.comp e.toPseudoMVHom)
      (hf.comp e.injective) (by
        change (f (e (e.symm x))).2 = (f (e (e.symm y))).2
        rwa [e.apply_symm_apply, e.apply_symm_apply]))

/-- Invariance of `IsBooleanSubdirectlyIrreducible` under pseudo MV-algebra isomorphism. -/
theorem IsBooleanSubdirectlyIrreducible.iff_of_equiv {N : Type v} [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) :
    IsBooleanSubdirectlyIrreducible M ↔ IsBooleanSubdirectlyIrreducible N :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every direct factor of a Boolean subdirectly irreducible algebra is Boolean subdirectly
irreducible. -/
theorem IsBooleanSubdirectlyIrreducible.of_prod_left {A : Type u} {B : Type v}
    [PseudoMVAlgebra A] [PseudoMVAlgebra B] (hAB : IsBooleanSubdirectlyIrreducible (A × B)) :
    IsBooleanSubdirectlyIrreducible A :=
  (isBooleanSubdirectlyIrreducible_iff_prod_boolean A).mpr fun N₁ N₂ _ _ hN₁ g hg ↦
    let φ : PseudoMVHom (A × B) (N₁ × (N₂ × B)) :=
      PseudoMVHom.prod (((PseudoMVHom.fst N₁ N₂).comp g).comp (PseudoMVHom.fst A B))
        (PseudoMVHom.prod (((PseudoMVHom.snd N₁ N₂).comp g).comp (PseudoMVHom.fst A B))
          (PseudoMVHom.snd A B))
    fun a₁ a₂ ha ↦ congrArg Prod.fst (hAB.snd_comp_injective hN₁ (f := φ)
      (fun _ _ hpq ↦ Prod.ext (hg (Prod.ext (congrArg (fun r : N₁ × (N₂ × B) ↦ r.1) hpq)
        (congrArg (fun r : N₁ × (N₂ × B) ↦ r.2.1) hpq)))
        (congrArg (fun r : N₁ × (N₂ × B) ↦ r.2.2) hpq))
      (a₁ := (a₁, (0 : B))) (a₂ := (a₂, (0 : B))) (Prod.ext ha rfl))

/-- Restriction of `f : PseudoMVHom M N` to `IntervalZero M e → IntervalZero N (f e)` for Boolean
`e : M`. -/
def intervalZeroMap {N : Type*} [PseudoMVAlgebra N] (f : PseudoMVHom M N) {e : M}
    (he : IsBooleanElement e) : PseudoMVHom (IntervalZero M e) (IntervalZero N (f e)) where
  toFun x := ⟨f x.val, PseudoMVHomClass.monotone f x.val_le⟩
  map_zero' := IntervalZero.ext (map_zero f)
  map_add' x y := IntervalZero.ext <| by
    change f (x + y).val = (⟨f x.val, _⟩ + ⟨f y.val, _⟩ : IntervalZero N (f e)).val
    rw [IntervalZero.val_add_of_isBooleanElement he,
      IntervalZero.val_add_of_isBooleanElement (he.map f), map_add]
  map_pNegL' x := IntervalZero.ext <| by
    change f (pNegL x).val = (pNegL (⟨f x.val, _⟩ : IntervalZero N (f e))).val
    rw [IntervalZero.val_pNegL, IntervalZero.val_pNegL, map_pMul, map_pNegL]
  map_pNegR' x := IntervalZero.ext <| by
    change f (pNegR x).val = (pNegR (⟨f x.val, _⟩ : IntervalZero N (f e))).val
    rw [IntervalZero.val_pNegR, IntervalZero.val_pNegR, map_pMul, map_pNegR]

/-- Underlying value of `intervalZeroMap f he x`. -/
@[simp, grind =]
lemma val_intervalZeroMap {N : Type*} [PseudoMVAlgebra N] (f : PseudoMVHom M N) {e : M}
    (he : IsBooleanElement e) (x : IntervalZero M e) : (intervalZeroMap f he x).val = f x.val := rfl

/-- Underlying function of `intervalZeroMap f he`. -/
lemma intervalZeroMap_def {N : Type*} [PseudoMVAlgebra N] (f : PseudoMVHom M N) {e : M}
    (he : IsBooleanElement e) :
    ⇑(intervalZeroMap f he) = fun x ↦ ⟨f x.val, PseudoMVHomClass.monotone f x.val_le⟩ := rfl

/-- Arbitrary direct products of Boolean subdirectly irreducible pseudo MV-algebras are Boolean
subdirectly irreducible. -/
theorem IsBooleanSubdirectlyIrreducible.pi {ι : Type v} {F : ι → Type u}
    [∀ i, PseudoMVAlgebra (F i)] (hF : ∀ i, IsBooleanSubdirectlyIrreducible (F i)) :
    IsBooleanSubdirectlyIrreducible (∀ i, F i) := by
  classical
  rw [isBooleanSubdirectlyIrreducible_iff_prod_boolean]
  intro N₁ N₂ _ _ hN₁ f hf
  rw [PseudoMVHom.injective_iff_ker_eq_bot]; ext x
  simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot, PseudoMVHom.comp_apply,
    PseudoMVHom.snd_apply]
  refine ⟨fun hx ↦ funext fun j ↦ ?_, fun hx ↦ by rw [hx, map_zero]; rfl⟩
  let ej : ∀ i, F i := fun i ↦ if h : i = j then h ▸ (1 : F j) else 0
  have hej_bool : IsBooleanElement ej := (isBooleanElement_iff ej).mpr <| funext fun i ↦ by
    by_cases h : i = j; · subst h; simp [ej, add_one_eq_one]
    · simp [ej, h]
  let eIso : PseudoMVEquiv (F j) (IntervalZero (∀ i, F i) ej) :=
    { toFun := fun a ↦ ⟨fun i ↦ if h : i = j then h ▸ a else 0, fun i ↦ by
        by_cases h : i = j; · subst h; simp [ej, le_one]
        · simp [ej, h]⟩
      invFun := fun z ↦ z.val j, left_inv := fun _ ↦ by simp
      right_inv := fun z ↦ IntervalZero.ext (funext fun i ↦ by
        by_cases h : i = j; · subst h; simp
        · simp only [dite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
          exact ((le_zero_iff (z.val i)).mp ((z.val_le i).trans_eq (by simp [ej, h]))).symm)
      map_add' := fun _ _ ↦ IntervalZero.ext (funext fun i ↦ by
        rw [IntervalZero.val_add_of_isBooleanElement hej_bool]
        by_cases h : i = j; · subst h; simp
        · simp [h])
      map_pNegL' := fun _ ↦ IntervalZero.ext (funext fun i ↦ by
        rw [IntervalZero.val_pNegL]
        by_cases h : i = j; · subst h; simp [ej, Pi.pMul_apply, Pi.pNegL_apply, one_pMul]
        · simp [ej, h, Pi.pMul_apply])
      map_pNegR' := fun _ ↦ IntervalZero.ext (funext fun i ↦ by
        rw [IntervalZero.val_pNegR]
        by_cases h : i = j; · subst h; simp [ej, Pi.pMul_apply, Pi.pNegR_apply, pMul_one]
        · simp [ej, h, Pi.pMul_apply]) }
  let g₁ := intervalZeroMap ((PseudoMVHom.fst N₁ N₂).comp f) hej_bool
  let g₂ := intervalZeroMap ((PseudoMVHom.snd N₁ N₂).comp f) hej_bool
  have hg₂_inj : Function.Injective g₂ :=
    ((IsBooleanSubdirectlyIrreducible.iff_of_equiv eIso).mp (hF j)).snd_comp_injective
      (fun u ↦ (isBooleanElement_iff u).mpr (IntervalZero.ext <| by
        rw [IntervalZero.val_add_of_isBooleanElement
          (hej_bool.map ((PseudoMVHom.fst N₁ N₂).comp f))]
        exact (isBooleanElement_iff u.val).mp (hN₁ u.val)))
      (f := PseudoMVHom.prod g₁ g₂) fun _ _ huv ↦ IntervalZero.ext <|
        hf <| Prod.ext (congrArg (fun p ↦ p.1.val) huv) (congrArg (fun p ↦ p.2.val) huv)
  have hz : (⟨x ⊓ ej, inf_le_right⟩ : IntervalZero (∀ i, F i) ej) = 0 := hg₂_inj <|
    IntervalZero.ext <| by
      dsimp only [g₂]
      rw [val_intervalZeroMap, val_intervalZeroMap, IntervalZero.val_zero, map_zero]
      exact (le_zero_iff _).mp (((PseudoMVHomClass.monotone ((PseudoMVHom.snd N₁ N₂).comp f))
        (inf_le_left : x ⊓ ej ≤ x)).trans_eq hx)
  simpa [ej] using congrFun (congrArg IntervalZero.val hz) j

/-- Every pseudo MV-chain containing an element distinct from `0` and `1` is Boolean subdirectly
irreducible. -/
theorem IsPseudoMVChain.isBooleanSubdirectlyIrreducible_of_exists_ne (hchain : IsPseudoMVChain M)
    {x₀ : M} (hx₀0 : x₀ ≠ 0) (hx₀1 : x₀ ≠ 1) : IsBooleanSubdirectlyIrreducible M := by
  rw [isBooleanSubdirectlyIrreducible_iff_prod_boolean]
  intro N₁ N₂ _ _ hN₁ f hf
  let f₁ := (PseudoMVHom.fst N₁ N₂).comp f; let f₂ := (PseudoMVHom.snd N₁ N₂).comp f
  rw [PseudoMVHom.injective_iff_ker_eq_bot]; ext a
  simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
  refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha, map_zero]⟩
  rcases hchain.eq_zero_or_eq_one_of_isBooleanElement ((isBooleanElement_iff a).mpr <| hf <|
    Prod.ext (by change f₁ (a + a) = f₁ a; rw [map_add, (isBooleanElement_iff (f₁ a)).mp (hN₁ _)])
      (by change f₂ (a + a) = f₂ a; rw [map_add, ha, add_zero])) with rfl | rfl
  · rfl
  · have hf₂0 : ∀ y : M, f₂ y = 0 := fun y ↦
      (le_zero_iff _).mp ((PseudoMVHomClass.monotone f₂ (le_one y)).trans_eq ha)
    exact (((isBooleanPseudoMV_iff_eq_zero_or_eq_one_of_chain hchain).mp
      (hN₁.of_injective (φ := f₁) fun x y hxy ↦
        hf (Prod.ext hxy ((hf₂0 x).trans (hf₂0 y).symm))) x₀).elim hx₀0 hx₀1).elim

/-- A pseudo MV-algebra `M` with square root `r` is Boolean subdirectly irreducible iff `r` is
strict. -/
theorem isBooleanSubdirectlyIrreducible_iff_isStrictSquareRoot {r : M → M} (hr : IsSquareRoot r) :
    IsBooleanSubdirectlyIrreducible M ↔ IsStrictSquareRoot r := by
  refine ⟨fun hM ↦ hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr <|
      hM.snd_comp_injective hr.isBooleanElement_intervalZero_booleanSquareRootPart
        (f := hr.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv.toPseudoMVHom)
        hr.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv.injective <|
        IntervalZero.ext <| by
          simp only [PseudoMVHom.comp_apply, PseudoMVHom.snd_apply,
            PseudoMVEquiv.toPseudoMVHom_apply, IsBooleanElement.snd_val_prodIntervalZeroEquiv]
          rw [inf_eq_left.mpr (zero_le _)]
          exact (isBooleanElement_iff_inf_pNegL_eq_zero _).mp
            hr.isBooleanElement_booleanSquareRootPart,
    fun hstr ↦ (isBooleanSubdirectlyIrreducible_iff_prod_boolean M).mpr fun N₁ N₂ _ _ hN₁ f hf ↦ ?_⟩
  let f₁ := (PseudoMVHom.fst N₁ N₂).comp f
  have _ : Subsingleton f₁.range := by
    by_contra h; have _ : Nontrivial f₁.range := not_subsingleton_iff_nontrivial.mp h
    exact (hN₁.subalgebra f₁.range).not_hasStrictSquareRoot
      (HasStrictSquareRoot.of_surjective ⟨r, hstr⟩ f₁.surjective_rangeRestrict)
  exact fun x y hxy ↦ hf (Prod.ext
    (congrArg Subtype.val (Subsingleton.elim (f₁.rangeRestrict x) (f₁.rangeRestrict y))) hxy)

/-- A pseudo MV-algebra admitting a square root is Boolean subdirectly irreducible iff it admits a
strict square root. -/
theorem isBooleanSubdirectlyIrreducible_iff_hasStrictSquareRoot (hsq : HasSquareRoot M) :
    IsBooleanSubdirectlyIrreducible M ↔ HasStrictSquareRoot M := by
  obtain ⟨r, hr⟩ := hsq; rw [isBooleanSubdirectlyIrreducible_iff_isStrictSquareRoot hr]
  exact ⟨fun h ↦ ⟨r, h⟩, fun ⟨_, hs⟩ ↦ by rwa [hs.isSquareRoot.eq_of_isSquareRoot hr] at hs⟩

/-- A representable pseudo MV-algebra `M` is Boolean subdirectly irreducible iff
`nonBooleanPrimeNormalInf M = ⊥`. -/
theorem isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot
    (hrep : IsRepresentablePseudoMV M) :
    IsBooleanSubdirectlyIrreducible M ↔ nonBooleanPrimeNormalInf M = ⊥ := by
  constructor
  · intro hM
    have hker := (isBooleanSubdirectlyIrreducible_ker_iff M).mp hM _ _ (primeNormalQuotientPi M)
      ⟨(PseudoMVHom.injective_iff_ker_eq_bot _).mpr
        (by rw [ker_primeNormalQuotientPi]; exact (isRepresentablePseudoMV_iff M).mp hrep),
       fun P ↦ by simpa [primeNormalQuotientPi_def, PseudoMVHom.proj_comp_pi] using
        P.1.quotientMkHom_surjective⟩
    ext x; simp only [PseudoMVIdeal.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ zero_mem _⟩
    rw [← PseudoMVIdeal.mem_bot, ← hker, PseudoMVHom.mem_ker]; funext P
    exact (P.1.1.quotientMk_eq_zero_iff).mpr ((mem_nonBooleanPrimeNormalInf.mp hx) P.1.1
      ((mem_nonBooleanPrimeNormalIdeals (P := P.1.1)).mpr ⟨P.1.2.1, P.1.2.2,
        fun hb ↦ P.2 ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV P.1.1).mp hb)⟩))
  · intro hI₂
    rw [isBooleanSubdirectlyIrreducible_iff_prod_boolean]; intro N₁ N₂ _ _ hN₁ f hf
    let f₁ := (PseudoMVHom.fst N₁ N₂).comp f; let f₂ := (PseudoMVHom.snd N₁ N₂).comp f
    rw [PseudoMVHom.injective_iff_ker_eq_bot]; ext a
    simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
    refine ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha, map_zero]⟩
    rw [← PseudoMVIdeal.mem_bot, ← hI₂, mem_nonBooleanPrimeNormalInf]
    intro P hP; by_contra haP
    have hPm := (mem_nonBooleanPrimeNormalIdeals (P := P)).mp hP
    exact hPm.2.2 ⟨hPm.2.1, fun x ↦ by
      have h0 : a ⊓ (x ⊓ pNegL x) = 0 := hf <| by
        rw [map_inf, map_zero]
        exact Prod.ext (by
            change f₁ a ⊓ f₁ (x ⊓ pNegL x) = 0
            rw [map_inf, map_pNegL, (isBooleanElement_iff_inf_pNegL_eq_zero (f₁ x)).mp (hN₁ _),
              inf_eq_right.mpr (zero_le _)])
          (by change f₂ a ⊓ f₂ (x ⊓ pNegL x) = 0; rw [ha, inf_eq_left.mpr (zero_le _)])
      exact (hPm.1.mem_or_mem (h0.symm ▸ zero_mem P)).elim (False.elim ∘ haP) id⟩

/-- For any representable pseudo MV-algebra `M`, `(nonBooleanPrimeNormalInf M).Quotient` is
Boolean subdirectly irreducible. -/
theorem isBooleanSubdirectlyIrreducible_quotient_nonBooleanPrimeNormalInf
    (hrep : IsRepresentablePseudoMV M) :
    IsBooleanSubdirectlyIrreducible (nonBooleanPrimeNormalInf M).Quotient := by
  let I₂ := nonBooleanPrimeNormalInf M
  rw [isBooleanSubdirectlyIrreducible_iff_nonBooleanPrimeNormalInf_eq_bot
    (PseudoMVIdeal.isRepresentablePseudoMV_quotient hrep I₂)]
  ext q; simp only [PseudoMVIdeal.mem_bot]
  refine ⟨fun hq ↦ I₂.quotient_induction_on q (fun x hx ↦ ?_) hq, fun hq ↦ hq ▸ zero_mem _⟩
  rw [I₂.quotientMk_eq_zero_iff, mem_nonBooleanPrimeNormalInf]; intro P hP
  have hI₂P : I₂ ≤ P := sInf_le hP; let Q := I₂.quotientIdealOrderIso ⟨P, hI₂P⟩
  have hPm := (mem_nonBooleanPrimeNormalIdeals (P := P)).mp hP
  exact (I₂.quotientMk_mem_quotientIdealOrderIso ⟨P, hI₂P⟩ x).mp <|
    (mem_nonBooleanPrimeNormalInf.mp hx) Q ((mem_nonBooleanPrimeNormalIdeals (P := Q)).mpr
      ⟨(I₂.isPrime_quotientIdealOrderIso_iff ⟨P, hI₂P⟩).mpr hPm.1,
       (I₂.isNormal_quotientIdealOrderIso_iff ⟨P, hI₂P⟩).mpr hPm.2.1, fun hQbool ↦ hPm.2.2
        ⟨hPm.2.1, fun y ↦ (I₂.quotientMk_mem_quotientIdealOrderIso ⟨P, hI₂P⟩ (y ⊓ pNegL y)).mp <| by
          rw [I₂.quotientMk_inf, I₂.quotientMk_pNegL]; exact hQbool.2 (I₂.quotientMk y)⟩⟩)

end BooleanSubdirectlyIrreducible

section HomomorphismsAndInjectivePullbacks

section DecompositionHomomorphisms

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Projection homomorphism `IntervalZero M a → IntervalZero M d` for Boolean `d ≤ a`. -/
def intervalZeroProjOfLe {a d : M} (ha : IsBooleanElement a) (hd : IsBooleanElement d)
    (hda : d ≤ a) : PseudoMVHom (IntervalZero M a) (IntervalZero M d) where
  toFun x := ⟨x.val ⊓ d, inf_le_right⟩
  map_zero' := IntervalZero.ext (by simp [IntervalZero.val_zero])
  map_add' x y := IntervalZero.ext <| by
    change (x + y).val ⊓ d = (⟨x.val ⊓ d, _⟩ + ⟨y.val ⊓ d, _⟩ : IntervalZero M d).val
    rw [IntervalZero.val_add_of_isBooleanElement ha, IntervalZero.val_add_of_isBooleanElement hd]
    have h := congrArg (fun p ↦ p.1.val) (map_add hd.prodIntervalZeroEquiv x.val y.val)
    rwa [IsBooleanElement.fst_val_prodIntervalZeroEquiv,
      show (hd.prodIntervalZeroEquiv x.val + hd.prodIntervalZeroEquiv y.val).1.val =
        (hd.prodIntervalZeroEquiv x.val).1.val + (hd.prodIntervalZeroEquiv y.val).1.val from
        IntervalZero.val_add_of_isBooleanElement hd _ _,
      IsBooleanElement.fst_val_prodIntervalZeroEquiv,
      IsBooleanElement.fst_val_prodIntervalZeroEquiv] at h
  map_pNegL' x := IntervalZero.ext <| by
    change (pNegL x).val ⊓ d = (pNegL (⟨x.val ⊓ d, inf_le_right⟩ : IntervalZero M d)).val
    rw [IntervalZero.val_pNegL, ha.pMul_eq_inf_left, inf_right_comm, inf_eq_right.mpr hda, inf_comm]
    have h := congrArg (fun p ↦ p.1.val) (map_pNegL hd.prodIntervalZeroEquiv x.val)
    rwa [IsBooleanElement.fst_val_prodIntervalZeroEquiv, Prod.fst_pNegL] at h
  map_pNegR' x := IntervalZero.ext <| by
    change (pNegR x).val ⊓ d = (pNegR (⟨x.val ⊓ d, inf_le_right⟩ : IntervalZero M d)).val
    rw [IntervalZero.val_pNegR, ha.pMul_eq_inf_right, inf_assoc, inf_eq_right.mpr hda]
    have h := congrArg (fun p ↦ p.1.val) (map_pNegR hd.prodIntervalZeroEquiv x.val)
    rwa [IsBooleanElement.fst_val_prodIntervalZeroEquiv, Prod.fst_pNegR] at h

/-- Canonical splitting isomorphism
`IntervalZero M a ≃ IntervalZero M b × IntervalZero M (a ⊓ b⁻)` for Boolean elements `b ≤ a`. -/
noncomputable def booleanIntervalSplitEquiv {a b : M} (ha : IsBooleanElement a)
    (hb : IsBooleanElement b) (hba : b ≤ a) :
    PseudoMVEquiv (IntervalZero M a) (IntervalZero M b × IntervalZero M (a ⊓ pNegL b)) := by
  let φ := PseudoMVHom.prod (intervalZeroProjOfLe ha hb hba)
    (intervalZeroProjOfLe ha (ha.inf hb.pNegL) inf_le_left)
  let inv : IntervalZero M b × IntervalZero M (a ⊓ pNegL b) → IntervalZero M a := fun p ↦
    ⟨p.1.val + p.2.val, (add_mono (p.1.val_le.trans hba)
      (p.2.val_le.trans inf_le_left)).trans_eq ((isBooleanElement_iff a).mp ha)⟩
  refine
    { toFun := φ, invFun := inv, map_add' := map_add φ, map_pNegL' := map_pNegL φ
      map_pNegR' := map_pNegR φ
      left_inv := fun x ↦ IntervalZero.ext <| by
        have h1 := hb.prodIntervalZeroEquiv.symm_apply_apply x.val
        rw [IsBooleanElement.prodIntervalZeroEquiv_symm_apply,
          IsBooleanElement.fst_val_prodIntervalZeroEquiv,
          IsBooleanElement.snd_val_prodIntervalZeroEquiv] at h1
        change (x.val ⊓ b) + (x.val ⊓ (a ⊓ pNegL b)) = x.val
        rw [← inf_assoc, inf_eq_left.mpr x.val_le]; exact h1
      right_inv := fun p ↦ by
        have hq := hb.prodIntervalZeroEquiv.apply_symm_apply
          (p.1, ⟨p.2.val, p.2.val_le.trans inf_le_right⟩)
        have hq1 := congrArg (fun r ↦ r.1.val) hq; have hq2 := congrArg (fun r ↦ r.2.val) hq
        rw [IsBooleanElement.fst_val_prodIntervalZeroEquiv,
          IsBooleanElement.prodIntervalZeroEquiv_symm_apply] at hq1
        rw [IsBooleanElement.snd_val_prodIntervalZeroEquiv,
          IsBooleanElement.prodIntervalZeroEquiv_symm_apply] at hq2
        refine Prod.ext (IntervalZero.ext hq1) (IntervalZero.ext ?_)
        change (p.1.val + p.2.val) ⊓ (a ⊓ pNegL b) = p.2.val
        rw [← inf_assoc, inf_eq_left.mpr (inv p).val_le]; exact hq2 }

/-- For `f : PseudoMVHom M N` between algebras with square roots `r, s`,
`booleanSquareRootPart s ≤ f (booleanSquareRootPart r)`. -/
theorem booleanSquareRootPart_le_map {r : M → M} {s : N → N} (hr : IsSquareRoot r)
    (hs : IsSquareRoot s) (f : PseudoMVHom M N) :
    booleanSquareRootPart s ≤ f (booleanSquareRootPart r) := by
  have hneg : pNegL (s 0) ≤ f (pNegL (r 0)) := by
    rw [map_pNegL]
    exact (pNegL_le_pNegL_iff (f (r 0)) (s 0)).mpr
      (by simpa [map_zero] using hr.isWeakSquareRoot.map_apply_le hs.isWeakSquareRoot f 0)
  rw [booleanSquareRootPart_def, booleanSquareRootPart_def, map_pMul]; exact pMul_mono hneg hneg

/-- A homomorphism `f : PseudoMVHom M N` between algebras with square roots `r, s` maps the strict
factor `[0, v⁻]` of `M` into `[0, w⁻]` of `N`. -/
theorem map_le_pNegL_booleanSquareRootPart {r : M → M} {s : N → N} (hr : IsSquareRoot r)
    (hs : IsSquareRoot s) (f : PseudoMVHom M N) {x : M}
    (hx : x ≤ pNegL (booleanSquareRootPart r)) : f x ≤ pNegL (booleanSquareRootPart s) :=
  (PseudoMVHomClass.monotone f hx).trans
    (by rw [map_pNegL]; exact (pNegL_le_pNegL_iff _ _).mpr (booleanSquareRootPart_le_map hr hs f))

/-- Decomposition isomorphism
`IntervalZero N (f v) ≃ IntervalZero N w × IntervalZero N (f v ⊓ w⁻)`. -/
noncomputable def intervalZeroBooleanMapEquivProd {r : M → M} {s : N → N} (hr : IsSquareRoot r)
    (hs : IsSquareRoot s) (f : PseudoMVHom M N) :
    PseudoMVEquiv (IntervalZero N (f (booleanSquareRootPart r)))
      (IntervalZero N (booleanSquareRootPart s) ×
        IntervalZero N (f (booleanSquareRootPart r) ⊓ pNegL (booleanSquareRootPart s))) :=
  booleanIntervalSplitEquiv (hr.isBooleanElement_booleanSquareRootPart.map f)
    hs.isBooleanElement_booleanSquareRootPart (booleanSquareRootPart_le_map hr hs f)

/-- The image of `[0, v]` under `f` is isomorphic to a subalgebra of `[0, w] × [0, f v ⊓ w⁻]`. -/
theorem exists_iso_subalgebra_prod_of_map_intervalZero {r : M → M} {s : N → N} (hr : IsSquareRoot r)
    (hs : IsSquareRoot s) (f : PseudoMVHom M N) :
    ∃ S : PseudoMVSubalgebra
        (IntervalZero N (booleanSquareRootPart s) ×
          IntervalZero N (f (booleanSquareRootPart r) ⊓ pNegL (booleanSquareRootPart s))),
      Nonempty (PseudoMVEquiv
        (intervalZeroMap f hr.isBooleanElement_booleanSquareRootPart).range S) :=
  let f₁ := intervalZeroMap f hr.isBooleanElement_booleanSquareRootPart
  let e := intervalZeroBooleanMapEquivProd hr hs f
  ⟨f₁.range.map e.toPseudoMVHom, ⟨PseudoMVEquiv.ofBijective
    { toFun := fun x ↦ ⟨e x.1, PseudoMVSubalgebra.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero e), map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_pNegL' := fun x ↦ Subtype.ext (map_pNegL e x.1)
      map_pNegR' := fun x ↦ Subtype.ext (map_pNegR e x.1) }
    ⟨fun _ _ hxy ↦ Subtype.ext (e.injective (congrArg Subtype.val hxy)), fun y ↦
      let ⟨x, hx, hxy⟩ := PseudoMVSubalgebra.mem_map.mp y.2; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩⟩⟩

end DecompositionHomomorphisms

/-- For `f : PseudoMVHom M N` between algebras with square roots `r, s`, the interval
`IntervalZero N (f v ⊓ w⁻)` is Boolean subdirectly irreducible. -/
theorem isBooleanSubdirectlyIrreducible_intervalZero_inter {M : Type u} {N : Type v}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] {r : M → M} {s : N → N}
    (hr : IsSquareRoot r) (hs : IsSquareRoot s) (f : PseudoMVHom M N) :
    IsBooleanSubdirectlyIrreducible
      (IntervalZero N (f (booleanSquareRootPart r) ⊓ pNegL (booleanSquareRootPart s))) := by
  have hw' := hs.isBooleanElement_booleanSquareRootPart.pNegL
  exact ((IsBooleanSubdirectlyIrreducible.iff_of_equiv (booleanIntervalSplitEquiv hw'
    ((hr.isBooleanElement_booleanSquareRootPart.map f).inf hw') inf_le_right)).mp
    ((isBooleanSubdirectlyIrreducible_iff_isStrictSquareRoot
      hs.isStrictSquareRoot_strictSquareRootIntervalMap.isSquareRoot).mpr
      hs.isStrictSquareRoot_strictSquareRootIntervalMap)).of_prod_left

/-- For an injective homomorphism `f : PseudoMVHom M N` into a commutative pseudo MV-algebra `N`,
every ideal `I` of `M` equals `sInf {Q.comap f | Q ∈ primeNormalIdeals N ∧ I ≤ Q.comap f}`. -/
theorem ideal_eq_sInf_comap_prime_of_injective {M : Type u} {N : Type v}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (hcommN : ∀ x y : N, x + y = y + x)
    {f : PseudoMVHom M N} (hf : Function.Injective f) (I : PseudoMVIdeal M) :
    I = sInf (PseudoMVIdeal.comap f '' {Q : PseudoMVIdeal N |
      Q ∈ primeNormalIdeals N ∧ I ≤ Q.comap f}) := by
  let J := I.map f
  have hJ : J = sInf {Q : PseudoMVIdeal N | Q ∈ primeNormalIdeals N ∧ I ≤ Q.comap f} :=
    ((show {Q : PseudoMVIdeal N | Q.IsPrime ∧ J ≤ Q} =
        {Q : PseudoMVIdeal N | Q ∈ primeNormalIdeals N ∧ I ≤ Q.comap f} by
      ext Q; simp only [Set.mem_ofPred_eq, mem_primeNormalIdeals,
        PseudoMVIdeal.isNormal_of_add_comm hcommN Q, and_true]
      exact and_congr_right fun _ ↦ PseudoMVIdeal.gc_map_comap f I Q) ▸
      PseudoMVIdeal.sInf_isPrime_ge_eq J).symm
  have hcomap_J : J.comap f = I := le_antisymm (fun _ hx ↦ by
    obtain ⟨a, ha, hle⟩ := PseudoMVIdeal.mem_map_iff.mp hx
    exact I.mem_of_le (inf_eq_left.mp (hf (by rw [map_inf, inf_eq_left.mpr hle]))) ha)
    ((PseudoMVIdeal.gc_map_comap f I J).mp le_rfl)
  ext x; conv_lhs => rw [← hcomap_J, hJ]
  rw [PseudoMVIdeal.mem_comap, PseudoMVIdeal.mem_sInf, PseudoMVIdeal.mem_sInf]
  exact ⟨fun hx _ ⟨Q, hQ, hEq⟩ ↦ hEq ▸ hx Q hQ, fun hx Q hQ ↦ hx (Q.comap f) ⟨Q, hQ, rfl⟩⟩

/-- Pullback formula for `booleanPrimeNormalInf M` along an injective homomorphism into a
commutative pseudo MV-algebra `N`: `I₁(M) = (I₁(N) ⊓ ⋂ Y₁).comap f`. -/
theorem booleanPrimeNormalInf_eq_comap_inf_of_injective {M : Type u} {N : Type v}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (hcommN : ∀ x y : N, x + y = y + x)
    {f : PseudoMVHom M N} (hf : Function.Injective f) :
    booleanPrimeNormalInf M =
      (booleanPrimeNormalInf N ⊓
        sInf {Q : PseudoMVIdeal N |
          Q ∈ nonBooleanPrimeNormalIdeals N ∧ Q.comap f ∈ booleanPrimeNormalIdeals M}).comap f := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [PseudoMVIdeal.mem_comap, PseudoMVIdeal.mem_inf, mem_booleanPrimeNormalInf,
      PseudoMVIdeal.mem_sInf]
    exact ⟨fun _ hQ ↦ (mem_booleanPrimeNormalInf.mp hx) _ (comap_mem_booleanPrimeNormalIdeals f hQ),
      fun _ hQ ↦ (mem_booleanPrimeNormalInf.mp hx) _ hQ.2⟩
  · rw [ideal_eq_sInf_comap_prime_of_injective hcommN hf (booleanPrimeNormalInf M),
      PseudoMVIdeal.mem_sInf]
    rintro _ ⟨Q, ⟨hQprime, hI1Q⟩, rfl⟩
    rw [PseudoMVIdeal.mem_comap, PseudoMVIdeal.mem_inf, mem_booleanPrimeNormalInf,
      PseudoMVIdeal.mem_sInf] at hx
    have hQcomap := comap_mem_primeNormalIdeals f hQprime
    exact (em (IsBooleanIdeal Q)).elim (fun hQb ↦ hx.1 Q ⟨hQprime.1, hQb⟩)
      (fun hQb ↦ hx.2 Q ⟨(mem_nonBooleanPrimeNormalIdeals (P := Q)).mpr ⟨hQprime.1, hQprime.2, hQb⟩,
        ⟨hQcomap.1, (isBooleanIdeal_booleanPrimeNormalInf M).of_le hI1Q hQcomap.2⟩⟩)

/-- Pullback formula for `nonBooleanPrimeNormalInf M` along an injective homomorphism into a
commutative pseudo MV-algebra `N`: `I₂(M) = ⋂ {Q.comap f | Q ∈ Y₂}`. -/
theorem nonBooleanPrimeNormalInf_eq_sInf_comap_of_injective {M : Type u} {N : Type v}
    [PseudoMVAlgebra M] [PseudoMVAlgebra N] (hcommN : ∀ x y : N, x + y = y + x)
    {f : PseudoMVHom M N} (hf : Function.Injective f) :
    nonBooleanPrimeNormalInf M =
      sInf (PseudoMVIdeal.comap f '' {Q : PseudoMVIdeal N |
        Q ∈ nonBooleanPrimeNormalIdeals N ∧ Q.comap f ∈ nonBooleanPrimeNormalIdeals M}) := by
  have hcommM : ∀ x y : M, x + y = y + x := fun x y ↦ hf (by rw [map_add, map_add, hcommN])
  let Y₁ := {Q : PseudoMVIdeal N |
    Q ∈ nonBooleanPrimeNormalIdeals N ∧ Q.comap f ∈ booleanPrimeNormalIdeals M}
  let Y₂ := {Q : PseudoMVIdeal N |
    Q ∈ nonBooleanPrimeNormalIdeals N ∧ Q.comap f ∈ nonBooleanPrimeNormalIdeals M}
  let I₂ := nonBooleanPrimeNormalInf M
  refine le_antisymm (le_sInf fun _ ⟨_, hQ, hEq⟩ ↦ hEq ▸ sInf_le hQ.2) ?_
  let A₁ := sInf (PseudoMVIdeal.comap f ''
    {Q : PseudoMVIdeal N | (Q ∈ booleanPrimeNormalIdeals N ∨ Q ∈ Y₁) ∧ I₂ ≤ Q.comap f})
  let A₂ := sInf (PseudoMVIdeal.comap f '' {Q : PseudoMVIdeal N | Q ∈ Y₂ ∧ I₂ ≤ Q.comap f})
  have hI₂A₁ : I₂ ≤ A₁ := le_sInf fun _ ⟨_, hQ, hEq⟩ ↦ hEq ▸ hQ.2
  have hI₂A₂ : I₂ ≤ A₂ := le_sInf fun _ ⟨_, hQ, hEq⟩ ↦ hEq ▸ hQ.2
  have _ : A₁.IsNormalClass := ⟨PseudoMVIdeal.isNormal_of_add_comm hcommM A₁⟩
  have _ : A₂.IsNormalClass := ⟨PseudoMVIdeal.isNormal_of_add_comm hcommM A₂⟩
  have hA₁_bool : IsBooleanIdeal A₁ := isBooleanIdeal_sInf fun _ ⟨_, hQ, hEq⟩ ↦ hEq ▸
    hQ.1.elim (fun h ↦ (comap_mem_booleanPrimeNormalIdeals f h).2) (fun h ↦ h.2.2)
  have hinf_eq : A₁ ⊓ A₂ = I₂ := le_antisymm (fun x ⟨hx1, hx2⟩ ↦ by
    rw [ideal_eq_sInf_comap_prime_of_injective hcommN hf I₂, PseudoMVIdeal.mem_sInf]
    rintro _ ⟨Q, ⟨hQprime, hI₂Q⟩, rfl⟩
    by_cases hQb : IsBooleanIdeal Q
    · exact (PseudoMVIdeal.mem_sInf.mp hx1) _ ⟨Q, ⟨Or.inl ⟨hQprime.1, hQb⟩, hI₂Q⟩, rfl⟩
    · have hQ2 := (mem_nonBooleanPrimeNormalIdeals (P := Q)).mpr ⟨hQprime.1, hQprime.2, hQb⟩
      have hQcomap := comap_mem_primeNormalIdeals f hQprime
      by_cases hQcb : IsBooleanIdeal (Q.comap f)
      · exact (PseudoMVIdeal.mem_sInf.mp hx1) _ ⟨Q, ⟨Or.inr ⟨hQ2, ⟨hQcomap.1, hQcb⟩⟩, hI₂Q⟩, rfl⟩
      · exact (PseudoMVIdeal.mem_sInf.mp hx2) _ ⟨Q, ⟨⟨hQ2, (mem_nonBooleanPrimeNormalIdeals
          (P := Q.comap f)).mpr ⟨hQcomap.1, hQcomap.2, hQcb⟩⟩, hI₂Q⟩, rfl⟩) (le_inf hI₂A₁ hI₂A₂)
  let α₁ := I₂.quotientLift A₁.quotientMkHom (by simpa [A₁.ker_quotientMkHom] using hI₂A₁)
  let α₂ := I₂.quotientLift A₂.quotientMkHom (by simpa [A₂.ker_quotientMkHom] using hI₂A₂)
  have hα₂_inj : Function.Injective α₂ := by
    simpa [PseudoMVHom.snd_comp_prod] using
      (isBooleanSubdirectlyIrreducible_quotient_nonBooleanPrimeNormalInf
        (isRepresentablePseudoMV_of_add_comm hcommM)).snd_comp_injective
        ((isBooleanIdeal_iff_quotient_isBooleanPseudoMV A₁).mp hA₁_bool)
        (f := PseudoMVHom.prod α₁ α₂) ((PseudoMVHom.injective_iff_ker_eq_bot _).mpr <| by
          ext q; simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot]
          refine ⟨fun hq ↦ I₂.quotient_induction_on q (fun x hx ↦ ?_) hq,
            fun hq ↦ by rw [hq, map_zero]⟩
          rw [I₂.quotientMk_eq_zero_iff, ← hinf_eq, PseudoMVIdeal.mem_inf]
          exact ⟨(A₁.quotientMk_eq_zero_iff).mp (congrArg Prod.fst hx),
            (A₂.quotientMk_eq_zero_iff).mp (congrArg Prod.snd hx)⟩)
  have hA₂_le_I₂ : A₂ ≤ I₂ := fun _ hx ↦ (I₂.quotientMk_eq_zero_iff).mp <| hα₂_inj <| by
    rw [map_zero]; exact (A₂.quotientMk_eq_zero_iff).mpr hx
  exact (le_sInf (by rintro _ ⟨Q, hQ, rfl⟩; exact sInf_le ⟨Q, hQ.1, rfl⟩)).trans hA₂_le_I₂

end HomomorphismsAndInjectivePullbacks

end Papers.arxiv_2306_06114
