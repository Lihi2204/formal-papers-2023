module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kylie Bennett, Elizabeth Heil, Jacob
   Laubacher, "Secondary Hochschild cohomology and derivations", arXiv:2302.11620,
   https://arxiv.org/abs/2302.11620. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CyclicCohomology.SecondaryCohomology
public import Papers.arxiv_2302_11620.Derivations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Secondary Hochschild and Cyclic Cohomology in Low Dimension

This file formalizes Sections 2.1, 2.2, and 3.5–3.8 of Kylie Bennett, Elizabeth Heil, and
Jacob Laubacher, *Secondary Hochschild cohomology and derivations* (`arXiv:2302.11620`,
`main.tex`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_11620.SecondaryHochschildCohomology`,
  `Papers.arxiv_2302_11620.SecondaryCyclicCohomology`: paper-level secondary Hochschild and
  cyclic cohomology over a triple `(A, B, ε)` with coefficients in `k`.
* `Papers.arxiv_2302_11620.partialZero_apply`,
  `Papers.arxiv_2302_11620.partialOne_apply`: explicit degree-`0` and degree-`1` coboundary
  formulas matching Section 2.1.
* `Papers.arxiv_2302_11620.connesLES_exact_I_B`,
  `Papers.arxiv_2302_11620.connesLES_exact_B_S`,
  `Papers.arxiv_2302_11620.connesLES_exact_S_I`: Connes' long exact sequence for secondary
  Hochschild and cyclic cohomology over a field `k` of characteristic zero (`Theorem 2.5`).
* `Papers.arxiv_2302_11620.hhZeroEquivTrace`,
  `Papers.arxiv_2302_11620.hhZeroEquivTauCeti`,
  `Papers.arxiv_2302_11620.hcZeroEquivHHZero`: degree-`0` computations (`Example 3.5`).
* `Papers.arxiv_2302_11620.DualModule`: diamond-free wrapper giving `A^* = (A →ₗ[k] k)` the
  canonical `A`-module structure `(a • f) x = f (x * a)`.
* `Papers.arxiv_2302_11620.hhOneEquivSecondaryDerivation`: `k`-linear isomorphism
  `HH^1(A, B, ε) ≃ₗ[k] SecondaryDerivation k A B ε (DualModule k A)` (`Theorem 3.6`).
* `Papers.arxiv_2302_11620.cyclicSecondaryDerivations`,
  `Papers.arxiv_2302_11620.hcOneEquivCyclicSecondaryDerivation`: `k`-linear isomorphism
  `HC^1(A, B, ε) ≃ₗ[k] cyclicSecondaryDerivations k A B ε` (`Corollary 3.7`).
* `Papers.arxiv_2302_11620.tauCetiHHOneEquivDerivation`,
  `Papers.arxiv_2302_11620.tauCetiHCOneEquivCyclicDerivation`: `B = k` reduction (`Remark 3.8`).

## Source correspondence

Corresponds to `main.tex`:

* Section 2: Definition 2.1 (`RingTheory.AlgebraTriple`,
  `RingTheory.AlgebraTriple.ofComm`).
* Section 2.1: Definition 2.2 (`SecondaryHochschildCohomology`), Remark 2.3
  (`hhBaseEquivTauCeti`), and low-dimensional coboundary formulas (`partialZero_apply`,
  `partialOne_apply`).
* Section 2.2: cyclic operator formula (`cyclicOp_one_apply`), Definition 2.4
  (`SecondaryCyclicCohomology`), and Theorem 2.5 (: `connesLES_*`).
* Section 3: Example 3.5 (: `hhZeroEquivTrace`,
  `hhZeroEquivTauCeti`, `hcZeroEquivHHZero`, `coboundary_zero_eq_zero_of_comm`), Theorem 3.6
  (: `hhOneEquivSecondaryDerivation`), Corollary 3.7 (:
  `hcOneEquivCyclicSecondaryDerivation`), and Remark 3.8 (`tauCetiHHOneEquivDerivation`,
  `tauCetiHCOneEquivCyclicDerivation`, compatibility diagrams).

## Formalization Notes

None.
-/

public section

noncomputable section

open TensorProduct CategoryTheory

namespace Papers.arxiv_2302_11620

section TriplesAndCohomology

section

variable (k A B : Type*) [CommRing k] [Semiring A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Secondary Hochschild cohomology `HH^n(A, B, ε)` of an algebra triple
`ε : RingTheory.AlgebraTriple k A B` with coefficients in the base ring `k` (`Definition 2.2`). -/
abbrev SecondaryHochschildCohomology (ε : RingTheory.AlgebraTriple k A B) (n : ℕ) : ModuleCat k :=
  RingTheory.secondaryHochschildCohomology ε k n

/-- Secondary cyclic cohomology `HC^n(A, B, ε)` of an algebra triple
`ε : RingTheory.AlgebraTriple k A B` with coefficients in the base ring `k` (`Definition 2.4`). -/
abbrev SecondaryCyclicCohomology (ε : RingTheory.AlgebraTriple k A B) (n : ℕ) : ModuleCat k :=
  RingTheory.secondaryCyclicCohomology ε k n

variable {k A B}

/-- Explicit degree-`0` coboundary formula from Section 2.1:
`∂^0 f (a ⊗ b ⊗ α) = f(a ε(α) b) - f(b ε(α) a)`. -/
theorem partialZero_apply (ε : RingTheory.AlgebraTriple k A B)
    (f : RingTheory.SecondaryCochain k A B k 0) (a b : A) (α : B) :
    ((RingTheory.secondaryCocyclicComplex ε k).coboundary 0 f)
        ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) =
      f ((⨂ₜ[k] _, a * ε α * b) ⊗ₜ[k] (⨂ₜ[k] _, (1 : B))) -
        f ((⨂ₜ[k] _, b * ε α * a) ⊗ₜ[k] (⨂ₜ[k] _, (1 : B))) :=
  RingTheory.secondaryCoboundary_zero_apply ε k f a b α

end

/-- Canonical helper indexing the `2 × 2` strictly upper-triangular matrix entries
`(0,1) ↦ α`, `(0,2) ↦ β`, `(1,2) ↦ γ` in degree `2`. -/
def upperTriTwo {B : Type*} (α β γ : B) (q : RingTheory.UpperTriIdx 2) : B :=
  if q.1.1 = 0 then (if q.1.2 = 1 then α else β) else γ

@[simp]
theorem upperTriTwo_01 {B : Type*} (α β γ : B) :
    upperTriTwo α β γ ⟨(0, 1), by decide⟩ = α := by
  unfold upperTriTwo
  rfl

@[simp]
theorem upperTriTwo_02 {B : Type*} (α β γ : B) :
    upperTriTwo α β γ ⟨(0, 2), by decide⟩ = β := by
  unfold upperTriTwo
  rfl

@[simp]
theorem upperTriTwo_12 {B : Type*} (α β γ : B) :
    upperTriTwo α β γ ⟨(1, 2), by decide⟩ = γ := by
  unfold upperTriTwo
  rfl

section

variable {k A B : Type*} [CommRing k] [Semiring A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Explicit degree-`1` coboundary formula from Section 2.1:
`∂^1 f (a, b, c; α, β, γ) = f(a ε(α) b, c; βγ) - f(a, b ε(γ) c; αβ) + f(c ε(β) a, b; αγ)`. -/
theorem partialOne_apply (ε : RingTheory.AlgebraTriple k A B)
    (f : RingTheory.SecondaryCochain k A B k 1) (a b c : A) (α β γ : B) :
    ((RingTheory.secondaryCocyclicComplex ε k).coboundary 1 f)
        ((⨂ₜ[k] i, ![a, b, c] i) ⊗ₜ[k] (⨂ₜ[k] q, upperTriTwo α β γ q)) =
      f ((⨂ₜ[k] i, ![a * ε α * b, c] i) ⊗ₜ[k] (⨂ₜ[k] _, β * γ)) -
        f ((⨂ₜ[k] i, ![a, b * ε γ * c] i) ⊗ₜ[k] (⨂ₜ[k] _, α * β)) +
        f ((⨂ₜ[k] i, ![c * ε β * a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α * γ)) :=
  RingTheory.secondaryCoboundary_one_apply ε k f a b c (upperTriTwo α β γ)

/-- In degree `1`, the cyclic operator acts by `λ f (a, b; α) = -f (b, a; α)` (Section 2.2). -/
theorem cyclicOp_one_apply (ε : RingTheory.AlgebraTriple k A B)
    (f : RingTheory.SecondaryCochain k A B k 1) (a b : A) (α : B) :
    ((RingTheory.secondaryCocyclicComplex ε k).cyclicOp 1 f)
        ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) =
      -f ((⨂ₜ[k] i, ![b, a] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) :=
  RingTheory.secondaryCyclicOp_one_apply ε k f a b α

end

section

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- For `B = k`, secondary Hochschild cohomology reduces to ordinary Hochschild cohomology
`TauCeti.hochschildCohomology k A k n` (`Remark 2.3`). -/
def hhBaseEquivTauCeti (n : ℕ) :
    SecondaryHochschildCohomology k A k (RingTheory.AlgebraTriple.ofBase k A) n ≃ₗ[k]
      TauCeti.hochschildCohomology k A k n :=
  RingTheory.secondaryHochschildCohomologyBaseEquiv k A k n

/-- For `B = k`, secondary cyclic cohomology reduces to ordinary cyclic cohomology
`TauCeti.cyclicCohomology k A k n`. -/
def hcBaseEquivTauCeti (n : ℕ) :
    SecondaryCyclicCohomology k A k (RingTheory.AlgebraTriple.ofBase k A) n ≃ₗ[k]
      TauCeti.cyclicCohomology k A k n :=
  RingTheory.secondaryCyclicCohomologyBaseEquiv k A k n

end

end TriplesAndCohomology

section ConnesLongExactSequence

variable {k A B : Type*} [Field k] [Semiring A] [Algebra k A]
  [CommRing B] [Algebra k B] (ε : RingTheory.AlgebraTriple k A B)

/-- Connes' map `I^* : HC^n(A, B, ε) → HH^n(A, B, ε)` (`Theorem 2.5`). -/
def connesI (n : ℕ) :
    SecondaryCyclicCohomology k A B ε n ⟶ SecondaryHochschildCohomology k A B ε n :=
  RingTheory.secondaryToHochschild ε k n

/-- Connes' connecting map `B^* : HH^{n+1}(A, B, ε) → HC^n(A, B, ε)` (`Theorem 2.5`). -/
def connesB (n : ℕ) :
    SecondaryHochschildCohomology k A B ε (n + 1) ⟶ SecondaryCyclicCohomology k A B ε n :=
  RingTheory.secondaryConnesB ε k n

/-- In degree `0`, `I^* : HC^0(A, B, ε) → HH^0(A, B, ε)` is an isomorphism. -/
instance isIso_connesI_zero : IsIso (connesI ε 0) :=
  RingTheory.isIso_secondaryToHochschild_zero ε k

/-- In degree `1`, `I^* : HC^1(A, B, ε) → HH^1(A, B, ε)` is injective. -/
theorem injective_connesI_one : Function.Injective (connesI ε 1) :=
  RingTheory.injective_secondaryToHochschild_one ε k

/-- `B^* ∘ I^* = 0` in Connes' long exact sequence (`Theorem 2.5`). -/
theorem connesLES_I_comp_B (n : ℕ) : connesI ε (n + 1) ≫ connesB ε n = 0 :=
  RingTheory.secondaryToHochschild_comp_secondaryConnesB ε k n

variable [CharZero k]

/-- Connes' periodicity map `S^* : HC^n(A, B, ε) → HC^{n+2}(A, B, ε)` over a field of
characteristic zero (`Theorem 2.5`). -/
def connesS (n : ℕ) :
    SecondaryCyclicCohomology k A B ε n ⟶ SecondaryCyclicCohomology k A B ε (n + 2) :=
  RingTheory.secondaryPeriodicity ε k n fun q _ ↦ RingTheory.isUnit_natCast_succ_of_charZero k q

/-- `S^* ∘ B^* = 0` in Connes' long exact sequence (`Theorem 2.5`). -/
theorem connesLES_B_comp_S (n : ℕ) : connesB ε n ≫ connesS ε n = 0 :=
  RingTheory.secondaryConnesB_comp_secondaryPeriodicity ε k n _

/-- `I^* ∘ S^* = 0` in Connes' long exact sequence (`Theorem 2.5`). -/
theorem connesLES_S_comp_I (n : ℕ) : connesS ε n ≫ connesI ε (n + 2) = 0 :=
  RingTheory.secondaryPeriodicity_comp_secondaryToHochschild ε k n _

/-- Exactness of `HC^{n+1}(A, B, ε) →^{I^*} HH^{n+1}(A, B, ε) →^{B^*} HC^n(A, B, ε)`
(`Theorem 2.5`, ). -/
theorem connesLES_exact_I_B (n : ℕ) :
    Function.Exact (connesI ε (n + 1)) (connesB ε n) :=
  RingTheory.exact_secondaryToHochschild_connesB ε k n fun q _ ↦
    RingTheory.isUnit_natCast_succ_of_charZero k q

/-- Exactness of `HH^{n+1}(A, B, ε) →^{B^*} HC^n(A, B, ε) →^{S^*} HC^{n+2}(A, B, ε)`
(`Theorem 2.5`, ). -/
theorem connesLES_exact_B_S (n : ℕ) :
    Function.Exact (connesB ε n) (connesS ε n) :=
  RingTheory.exact_secondaryConnesB_periodicity ε k n fun q _ ↦
    RingTheory.isUnit_natCast_succ_of_charZero k q

/-- Exactness of `HC^n(A, B, ε) →^{S^*} HC^{n+2}(A, B, ε) →^{I^*} HH^{n+2}(A, B, ε)`
(`Theorem 2.5`, ). -/
theorem connesLES_exact_S_I (n : ℕ) :
    Function.Exact (connesS ε n) (connesI ε (n + 2)) :=
  RingTheory.exact_secondaryPeriodicity_toHochschild ε k n fun q _ ↦
    RingTheory.isUnit_natCast_succ_of_charZero k q

end ConnesLongExactSequence

section DegreeZeroComputations

section

variable {k A B : Type*} [CommRing k] [Semiring A] [Algebra k A]
  [CommRing B] [Algebra k B] (ε : RingTheory.AlgebraTriple k A B)

/-- `Example 3.5`: for any triple `(A, B, ε)`, `HH^0(A, B, ε)` is canonically
isomorphic to the trace submodule `{ f : A →ₗ[k] k | ∀ a b : A, f (a * b) = f (b * a) }`. -/
def hhZeroEquivTrace :
    SecondaryHochschildCohomology k A B ε 0 ≃ₗ[k] RingTheory.secondaryTraceSubmodule k A k :=
  RingTheory.secondaryHochschildCohomologyZeroEquiv ε k

@[simp]
theorem hhZeroEquivTrace_mk (f : RingTheory.secondaryHochschildCocycles ε k 0) :
    (hhZeroEquivTrace ε (RingTheory.secondaryHochschildCohomology.mk ε k 0 f) : A →ₗ[k] k) =
      RingTheory.secondaryCochainZeroEquiv k A B k f.1 :=
  RingTheory.secondaryHochschildCohomologyZeroEquiv_apply ε k f

/-- `Example 3.5`: for any triple `(A, B, ε)`,
`HC^0(A, B, ε) ≃ₗ[k] HH^0(A, B, ε)` via `I^*`. -/
def hcZeroEquivHHZero :
    SecondaryCyclicCohomology k A B ε 0 ≃ₗ[k] SecondaryHochschildCohomology k A B ε 0 :=
  let _ : IsIso (RingTheory.secondaryToHochschild ε k 0) :=
    RingTheory.isIso_secondaryToHochschild_zero ε k
  (asIso (RingTheory.secondaryToHochschild ε k 0)).toLinearEquiv

@[simp]
theorem hcZeroEquivHHZero_apply (x : SecondaryCyclicCohomology k A B ε 0) :
    hcZeroEquivHHZero ε x = RingTheory.secondaryToHochschild ε k 0 x := by
  rfl

end

section

private def tauCetiHHZeroEquivTrace {k A : Type*} [CommRing k] [Ring A] [Algebra k A] :
    TauCeti.hochschildCohomology k A k 0 ≃ₗ[k] RingTheory.secondaryTraceSubmodule k A k :=
  (RingTheory.secondaryHochschildCohomologyBaseEquiv k A k 0).symm.trans
    (RingTheory.secondaryHochschildCohomologyZeroEquiv (RingTheory.AlgebraTriple.ofBase k A) k)

/-- `Example 3.5`: for any triple `(A, B, ε)`,
`HH^0(A, B, ε) ≃ₗ[k] HH^0(A)`. -/
def hhZeroEquivTauCeti {k A B : Type*} [CommRing k] [Ring A] [Algebra k A]
    [CommRing B] [Algebra k B] (ε : RingTheory.AlgebraTriple k A B) :
    SecondaryHochschildCohomology k A B ε 0 ≃ₗ[k] TauCeti.hochschildCohomology k A k 0 :=
  (hhZeroEquivTrace ε).trans (tauCetiHHZeroEquivTrace (k := k) (A := A)).symm

end

section

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] (ε : B →ₐ[k] A)

/-- For a commutative triple `(A, B, ε)`, `∂^0 = 0` (`Example 3.5`). -/
theorem coboundary_zero_eq_zero_of_comm :
    (RingTheory.secondaryCocyclicComplex (RingTheory.AlgebraTriple.ofComm ε) k).coboundary 0 = 0 :=
  RingTheory.secondaryCoboundary_zero_eq_zero_of_comm ε k

/-- For a commutative triple `(A, B, ε)`, `Im(∂^0) = 0` (`Example 3.5`). -/
theorem hochschildCoboundaries_one_eq_bot_of_comm :
    RingTheory.secondaryHochschildCoboundaries (RingTheory.AlgebraTriple.ofComm ε) k 1 = ⊥ :=
  RingTheory.secondaryHochschildCoboundaries_one_of_comm ε k

end

end DegreeZeroComputations

section DualModuleDef

/-- Diamond-free wrapper around the `k`-linear dual `A →ₗ[k] k`, equipped with the canonical
`A`-module action `(a • f) x = f (x * a)` (equal to `f (a * x)` when `A` is commutative). -/
structure DualModule (k A : Type*) [CommRing k] [Semiring A] [Algebra k A] where
  /-- Underlying `k`-linear functional on `A`. -/
  toLinearMap : A →ₗ[k] k

namespace DualModule

section

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]

instance instFunLike : FunLike (DualModule k A) A k where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : DualModule k A} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toLinearMap (f : DualModule k A) : (f.toLinearMap : A → k) = f :=
  rfl

@[simp]
theorem coe_mk (f : A →ₗ[k] k) : (mk f : A → k) = f :=
  rfl

@[simp]
theorem map_zero (f : DualModule k A) : f 0 = 0 :=
  f.toLinearMap.map_zero

theorem map_add (f : DualModule k A) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

theorem map_smul (f : DualModule k A) (c : k) (x : A) : f (c • x) = c * f x := by
  rw [← coe_toLinearMap, f.toLinearMap.map_smul, smul_eq_mul]

instance instZero : Zero (DualModule k A) :=
  ⟨⟨0⟩⟩

instance instAdd : Add (DualModule k A) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap⟩⟩

instance instNeg : Neg (DualModule k A) :=
  ⟨fun f ↦ ⟨-f.toLinearMap⟩⟩

instance instSub : Sub (DualModule k A) :=
  ⟨fun f g ↦ ⟨f.toLinearMap - g.toLinearMap⟩⟩

instance instNSMul : SMul ℕ (DualModule k A) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap⟩⟩

instance instZSMul : SMul ℤ (DualModule k A) :=
  ⟨fun n f ↦ ⟨n • f.toLinearMap⟩⟩

instance instAddCommGroup : AddCommGroup (DualModule k A) :=
  Function.Injective.addCommGroup toLinearMap
    (fun f g h ↦ by cases f; cases g; congr) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem coe_zero : ((0 : DualModule k A) : A → k) = 0 :=
  rfl

@[simp]
theorem coe_add (f g : DualModule k A) : ((f + g : DualModule k A) : A → k) = f + g :=
  rfl

@[simp]
theorem coe_neg (f : DualModule k A) : ((-f : DualModule k A) : A → k) = -f :=
  rfl

@[simp]
theorem coe_sub (f g : DualModule k A) : ((f - g : DualModule k A) : A → k) = f - g :=
  rfl

instance instSMulK : SMul k (DualModule k A) where
  smul c f := ⟨c • f.toLinearMap⟩

@[simp]
theorem k_smul_apply (c : k) (f : DualModule k A) (x : A) : (c • f) x = c * f x :=
  rfl

instance instModuleK : Module k (DualModule k A) where
  one_smul f := by ext x; exact one_mul _
  mul_smul c d f := by ext x; exact mul_assoc _ _ _
  smul_zero c := by ext x; exact mul_zero _
  smul_add c f g := by ext x; exact mul_add _ _ _
  add_smul c d f := by ext x; exact add_mul _ _ _
  zero_smul f := by ext x; exact zero_mul _

instance instSMulA : SMul A (DualModule k A) where
  smul a f := ⟨f.toLinearMap.comp (LinearMap.mulRight k a)⟩

@[simp]
theorem smul_apply' (a : A) (f : DualModule k A) (x : A) : (a • f) x = f (x * a) :=
  rfl

instance instModuleA : Module A (DualModule k A) where
  one_smul f := by ext x; simp
  mul_smul a b f := by ext x; simp [mul_assoc]
  smul_zero a := by ext x; simp
  smul_add a f g := by ext x; simp
  add_smul a b f := by ext x; simp [mul_add, map_add]
  zero_smul f := by ext x; simp

instance instIsScalarTower : IsScalarTower k A (DualModule k A) where
  smul_assoc c a f := by
    ext x
    change f (x * (c • a)) = c * f (x * a)
    rw [mul_smul_comm, f.map_smul]

/-- Canonical `k`-linear equivalence between `DualModule k A` and `A →ₗ[k] k`. -/
def equiv : DualModule k A ≃ₗ[k] (A →ₗ[k] k) where
  toFun := toLinearMap
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (f : DualModule k A) : equiv f = f.toLinearMap := by
  unfold equiv
  rfl

@[simp]
theorem equiv_symm_apply (f : A →ₗ[k] k) : equiv.symm f = mk f := by
  unfold equiv
  rfl

end

section Comm

theorem smul_apply_comm {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : A) (f : DualModule k A) (x : A) :
    (a • f) x = f (a * x) := by
  rw [smul_apply', mul_comm]

end Comm

end DualModule

end DualModuleDef

section TheoremHH1AndCorollaryHC1

section

variable (k A B : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

private def cochainOneToLinearDual (f : RingTheory.SecondaryCochain k A B k 1) :
    (B ⊗[k] A) →ₗ[k] DualModule k A :=
  DualModule.equiv.symm.toLinearMap.comp (RingTheory.secondaryCochainOneCurriedEquiv k A B k f)

private def linearDualToCochainOne (D : (B ⊗[k] A) →ₗ[k] DualModule k A) :
    RingTheory.SecondaryCochain k A B k 1 :=
  (RingTheory.secondaryCochainOneCurriedEquiv k A B k).symm
    (DualModule.equiv.toLinearMap.comp D)

end

section

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (ε : B →ₐ[k] A)

private theorem cochainOneToLinearDual_apply (f : RingTheory.SecondaryCochain k A B k 1)
    (α : B) (a b : A) :
    cochainOneToLinearDual k A B f (α ⊗ₜ[k] b) a =
      f ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) :=
  RingTheory.secondaryCochainOneCurriedEquiv_apply f α a b

private theorem linearDualToCochainOne_apply (D : (B ⊗[k] A) →ₗ[k] DualModule k A)
    (a b : A) (α : B) :
    linearDualToCochainOne k A B D ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) =
      D (α ⊗ₜ[k] b) a := by
  unfold linearDualToCochainOne
  rw [RingTheory.secondaryCochainOneCurriedEquiv_symm_apply]
  rfl

private theorem linearDualToCochainOne_cochainOneToLinearDual
    (f : RingTheory.SecondaryCochain k A B k 1) :
    linearDualToCochainOne k A B (cochainOneToLinearDual k A B f) = f := by
  unfold linearDualToCochainOne cochainOneToLinearDual
  rw [← LinearMap.comp_assoc]
  have hcomp :
      DualModule.equiv.toLinearMap.comp (DualModule.equiv (k := k) (A := A)).symm.toLinearMap =
        LinearMap.id := by
    ext g x; simp
  rw [hcomp, LinearMap.id_comp, LinearEquiv.symm_apply_apply]

private theorem cochainOneToLinearDual_linearDualToCochainOne
    (D : (B ⊗[k] A) →ₗ[k] DualModule k A) :
    cochainOneToLinearDual k A B (linearDualToCochainOne k A B D) = D := by
  unfold cochainOneToLinearDual linearDualToCochainOne
  rw [LinearEquiv.apply_symm_apply, ← LinearMap.comp_assoc]
  ext x a; simp

private lemma hhRel_implies_mul (f : RingTheory.SecondaryCochain k A B k 1)
    (hf : f ∈ RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1)
    (α β : B) (b c a : A) :
    cochainOneToLinearDual k A B f ((α * β) ⊗ₜ[k] (b * c)) a =
      ((b * ε α) • cochainOneToLinearDual k A B f (β ⊗ₜ[k] c) +
        (c * ε β) • cochainOneToLinearDual k A B f (α ⊗ₜ[k] b)) a := by
  have h1 := (RingTheory.mem_secondaryHochschildCocycles_one_iff
    (ε := RingTheory.AlgebraTriple.ofComm ε) (M := k)).1 hf a b c (upperTriTwo α β 1)
  simp only [RingTheory.AlgebraTriple.ofComm_apply, upperTriTwo_01, upperTriTwo_02, upperTriTwo_12,
    map_one, mul_one] at h1
  have hL : cochainOneToLinearDual k A B f ((α * β) ⊗ₜ[k] (b * c)) a =
      f ((⨂ₜ[k] i, ![a, b * c] i) ⊗ₜ[k] (⨂ₜ[k] _, α * β)) :=
    cochainOneToLinearDual_apply f (α * β) a (b * c)
  have hR1 : ((b * ε α) • cochainOneToLinearDual k A B f (β ⊗ₜ[k] c)) a =
      f ((⨂ₜ[k] i, ![a * ε α * b, c] i) ⊗ₜ[k] (⨂ₜ[k] _, β)) := by
    rw [DualModule.smul_apply_comm, cochainOneToLinearDual_apply]
    have hfun : (![b * ε α * a, c] : Fin 2 → A) = ![a * ε α * b, c] := by
      funext i
      fin_cases i
      · simp [mul_comm, mul_left_comm]
      · rfl
    rw [hfun]
  have hR2 : ((c * ε β) • cochainOneToLinearDual k A B f (α ⊗ₜ[k] b)) a =
      f ((⨂ₜ[k] i, ![c * ε β * a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) := by
    rw [DualModule.smul_apply_comm, cochainOneToLinearDual_apply]
  rw [DualModule.coe_add, Pi.add_apply, hL, hR1, hR2]
  rw [sub_add_eq_add_sub, sub_eq_zero] at h1
  exact h1.symm

private lemma hhRel_implies_two (f : RingTheory.SecondaryCochain k A B k 1)
    (hf : f ∈ RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1)
    (γ : B) (a : A) :
    cochainOneToLinearDual k A B f (γ ⊗ₜ[k] 1) a +
        cochainOneToLinearDual k A B f (γ ⊗ₜ[k] 1) a =
      cochainOneToLinearDual k A B f (1 ⊗ₜ[k] ε γ) a := by
  have h1 := (RingTheory.mem_secondaryHochschildCocycles_one_iff
    (ε := RingTheory.AlgebraTriple.ofComm ε) (M := k)).1 hf a 1 1 (upperTriTwo 1 1 γ)
  simp only [RingTheory.AlgebraTriple.ofComm_apply, upperTriTwo_01, upperTriTwo_02, upperTriTwo_12,
    map_one, mul_one, one_mul] at h1
  rw [cochainOneToLinearDual_apply, cochainOneToLinearDual_apply]
  rw [sub_add_eq_add_sub, sub_eq_zero] at h1
  exact h1

private lemma derRel_implies_hhRel (D : SecondaryDerivation k A B ε (DualModule k A)) :
    linearDualToCochainOne k A B D.toLinearMap ∈
      RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1 := by
  refine (RingTheory.mem_secondaryHochschildCocycles_one_iff
    (ε := RingTheory.AlgebraTriple.ofComm ε) (M := k)).2 fun a b c b₃ ↦ ?_
  let α : B := b₃ ⟨(0, 1), by decide⟩
  let β : B := b₃ ⟨(0, 2), by decide⟩
  let γ : B := b₃ ⟨(1, 2), by decide⟩
  simp only [RingTheory.AlgebraTriple.ofComm_apply]
  change linearDualToCochainOne k A B D.toLinearMap
        ((⨂ₜ[k] i, ![a * ε α * b, c] i) ⊗ₜ[k] (⨂ₜ[k] _, β * γ)) -
      linearDualToCochainOne k A B D.toLinearMap
        ((⨂ₜ[k] i, ![a, b * ε γ * c] i) ⊗ₜ[k] (⨂ₜ[k] _, α * β)) +
      linearDualToCochainOne k A B D.toLinearMap
        ((⨂ₜ[k] i, ![c * ε β * a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α * γ)) = 0
  rw [linearDualToCochainOne_apply, linearDualToCochainOne_apply, linearDualToCochainOne_apply]
  simp only [SecondaryDerivation.coe_toLinearMap]
  have hT1 : D ((β * γ) ⊗ₜ[k] c) (a * ε α * b) =
      D (1 ⊗ₜ[k] c) (a * b * ε α * ε β * ε γ) +
        D (γ ⊗ₜ[k] 1) (a * b * c * ε α * ε β) +
        D (β ⊗ₜ[k] 1) (a * b * c * ε α * ε γ) := by
    rw [D.map_tmul, D.map_mul_tmul_one]
    simp only [smul_add, smul_smul, map_mul, DualModule.coe_add, Pi.add_apply,
      DualModule.smul_apply_comm]
    rw [show ε β * ε γ * (a * ε α * b) = a * b * ε α * ε β * ε γ by ring,
      show c * ε β * (a * ε α * b) = a * b * c * ε α * ε β by ring,
      show c * ε γ * (a * ε α * b) = a * b * c * ε α * ε γ by ring, add_assoc]
  have hT2 : D ((α * β) ⊗ₜ[k] (b * ε γ * c)) a =
      D (1 ⊗ₜ[k] c) (a * b * ε α * ε β * ε γ) +
        (D (γ ⊗ₜ[k] 1) (a * b * c * ε α * ε β) + D (γ ⊗ₜ[k] 1) (a * b * c * ε α * ε β)) +
        D (1 ⊗ₜ[k] b) (a * c * ε α * ε β * ε γ) +
        D (β ⊗ₜ[k] 1) (a * b * c * ε α * ε γ) +
        D (α ⊗ₜ[k] 1) (a * b * c * ε β * ε γ) := by
    rw [D.map_tmul, D.map_one_tmul_mul (b * ε γ) c, D.map_one_tmul_mul b (ε γ),
      ← D.map_two_tmul_one γ, D.map_mul_tmul_one]
    simp only [smul_add, smul_smul, map_mul, DualModule.coe_add, Pi.add_apply,
      DualModule.smul_apply_comm]
    rw [show ε α * ε β * (b * ε γ) * a = a * b * ε α * ε β * ε γ by ring,
      show ε α * ε β * (c * b) * a = a * b * c * ε α * ε β by ring,
      show ε α * ε β * (c * ε γ) * a = a * c * ε α * ε β * ε γ by ring,
      show b * ε γ * c * ε α * a = a * b * c * ε α * ε γ by ring,
      show b * ε γ * c * ε β * a = a * b * c * ε β * ε γ by ring]
    abel
  have hT3 : D ((α * γ) ⊗ₜ[k] b) (c * ε β * a) =
      D (1 ⊗ₜ[k] b) (a * c * ε α * ε β * ε γ) +
        D (γ ⊗ₜ[k] 1) (a * b * c * ε α * ε β) +
        D (α ⊗ₜ[k] 1) (a * b * c * ε β * ε γ) := by
    rw [D.map_tmul, D.map_mul_tmul_one]
    simp only [smul_add, smul_smul, map_mul, DualModule.coe_add, Pi.add_apply,
      DualModule.smul_apply_comm]
    rw [show ε α * ε γ * (c * ε β * a) = a * c * ε α * ε β * ε γ by ring,
      show b * ε α * (c * ε β * a) = a * b * c * ε α * ε β by ring,
      show b * ε γ * (c * ε β * a) = a * b * c * ε β * ε γ by ring, add_assoc]
  rw [hT1, hT2, hT3]
  abel

private def cocycleOneToSecondaryDerivation
    (f : RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1) :
    SecondaryDerivation k A B ε (DualModule k A) where
  toLinearMap := cochainOneToLinearDual k A B f.1
  map_mul' α β a b := by
    ext x
    exact hhRel_implies_mul ε f.1 f.2 α β a b x
  map_two_tmul_one' γ := by
    ext x
    exact hhRel_implies_two ε f.1 f.2 γ x

private def cocycleOneEquivSecondaryDerivation :
    RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1 ≃ₗ[k]
      SecondaryDerivation k A B ε (DualModule k A) where
  toFun := cocycleOneToSecondaryDerivation ε
  invFun D := ⟨linearDualToCochainOne k A B D.toLinearMap, derRel_implies_hhRel ε D⟩
  map_add' f g := by
    refine SecondaryDerivation.ext fun x ↦ ?_
    rw [SecondaryDerivation.coe_add, Pi.add_apply]
    change cochainOneToLinearDual k A B (f + g).1 x =
      cochainOneToLinearDual k A B f.1 x + cochainOneToLinearDual k A B g.1 x
    unfold cochainOneToLinearDual
    simp
    rfl
  map_smul' c f := by
    refine SecondaryDerivation.ext fun x ↦ ?_
    rw [RingHom.id_apply, SecondaryDerivation.coe_smul, Pi.smul_apply]
    change cochainOneToLinearDual k A B (c • f).1 x =
      c • cochainOneToLinearDual k A B f.1 x
    unfold cochainOneToLinearDual
    simp
  left_inv f := Subtype.ext (linearDualToCochainOne_cochainOneToLinearDual f.1)
  right_inv D := by
    refine SecondaryDerivation.ext fun x ↦ ?_
    unfold cocycleOneToSecondaryDerivation
    exact DFunLike.congr_fun
      (cochainOneToLinearDual_linearDualToCochainOne D.toLinearMap) x

private theorem cocycleOneEquivSecondaryDerivation_apply
    (f : RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1)
    (α : B) (a b : A) :
    (cocycleOneEquivSecondaryDerivation ε f) (α ⊗ₜ[k] b) a =
      f.1 ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) := by
  unfold cocycleOneEquivSecondaryDerivation cocycleOneToSecondaryDerivation
  exact cochainOneToLinearDual_apply f.1 α a b

private theorem cocycleOneEquivSecondaryDerivation_symm_apply
    (D : SecondaryDerivation k A B ε (DualModule k A)) (α : B) (a b : A) :
    ((cocycleOneEquivSecondaryDerivation ε).symm D).1
        ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) =
      D (α ⊗ₜ[k] b) a := by
  unfold cocycleOneEquivSecondaryDerivation
  exact linearDualToCochainOne_apply D.toLinearMap a b α

/-- `Theorem 3.6`: for a commutative triple `(A, B, ε)`,
`HH^1(A, B, ε)` is `k`-linearly isomorphic to `SecondaryDerivation k A B ε (DualModule k A)`. -/
def hhOneEquivSecondaryDerivation :
    SecondaryHochschildCohomology k A B (RingTheory.AlgebraTriple.ofComm ε) 1 ≃ₗ[k]
      SecondaryDerivation k A B ε (DualModule k A) :=
  (RingTheory.secondaryHochschildCohomologyOneEquivCocycles ε k).trans
    (cocycleOneEquivSecondaryDerivation ε)

@[simp]
theorem hhOneEquivSecondaryDerivation_mk_apply
    (f : RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1)
    (α : B) (a b : A) :
    hhOneEquivSecondaryDerivation ε
        (RingTheory.secondaryHochschildCohomology.mk (RingTheory.AlgebraTriple.ofComm ε) k 1 f)
        (α ⊗ₜ[k] b) a =
      f.1 ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) := by
  unfold hhOneEquivSecondaryDerivation
  rw [LinearEquiv.trans_apply, RingTheory.secondaryHochschildCohomologyOneEquivCocycles_apply_mk]
  exact cocycleOneEquivSecondaryDerivation_apply ε _ α a b

@[simp]
theorem hhOneEquivSecondaryDerivation_symm_apply_tmul
    (D : SecondaryDerivation k A B ε (DualModule k A)) (α : B) (a b : A) :
    (RingTheory.secondaryHochschildCohomologyOneEquivCocycles ε k
        ((hhOneEquivSecondaryDerivation ε).symm D)).1
        ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) =
      D (α ⊗ₜ[k] b) a := by
  unfold hhOneEquivSecondaryDerivation
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  exact cocycleOneEquivSecondaryDerivation_symm_apply ε D α a b

end

section

variable (k A B : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- `k`-submodule `Der_k^1(T, A^*)` of cyclic secondary derivations with values in `A^*`,
satisfying `D(α ⊗ b)(a) = -D(α ⊗ a)(b)` for all `a, b ∈ A` and `α ∈ B` (`Corollary 3.7`). -/
def cyclicSecondaryDerivations (ε : B →ₐ[k] A) :
    Submodule k (SecondaryDerivation k A B ε (DualModule k A)) where
  carrier := { D | ∀ (a b : A) (α : B), D (α ⊗ₜ[k] b) a = -D (α ⊗ₜ[k] a) b }
  add_mem' hD₁ hD₂ a b α := by
    simp only [Set.mem_ofPred_eq] at hD₁ hD₂ ⊢
    simp [hD₁ a b α, hD₂ a b α, add_comm]
  zero_mem' a b α := by simp
  smul_mem' c D hD a b α := by
    simp only [Set.mem_ofPred_eq] at hD ⊢
    simp [hD a b α]

end

section

variable {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (ε : B →ₐ[k] A)

theorem mem_cyclicSecondaryDerivations_iff
    {D : SecondaryDerivation k A B ε (DualModule k A)} :
    D ∈ cyclicSecondaryDerivations k A B ε ↔
      ∀ (a b : A) (α : B), D (α ⊗ₜ[k] b) a = -D (α ⊗ₜ[k] a) b :=
  Iff.rfl

private theorem cocycleOne_mem_cyclic_iff
    (f : RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1) :
    cocycleOneEquivSecondaryDerivation ε f ∈ cyclicSecondaryDerivations k A B ε ↔
      f.1 ∈ RingTheory.secondaryCyclicCochains (RingTheory.AlgebraTriple.ofComm ε) k 1 := by
  rw [mem_cyclicSecondaryDerivations_iff, RingTheory.mem_secondaryCyclicCochains_one_iff]
  simp only [cocycleOneEquivSecondaryDerivation_apply]

private def cyclicCocycleOneEquivCyclicSecondaryDerivation :
    RingTheory.secondaryCyclicCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1 ≃ₗ[k]
      cyclicSecondaryDerivations k A B ε where
  toFun f :=
    ⟨cocycleOneEquivSecondaryDerivation ε ⟨f.1.1,
      Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles f.2⟩,
      (cocycleOne_mem_cyclic_iff ε _).2 f.1.2⟩
  invFun D :=
    let f := (cocycleOneEquivSecondaryDerivation ε).symm D.1
    ⟨⟨f.1, (cocycleOne_mem_cyclic_iff ε f).1 <| by
        change cocycleOneEquivSecondaryDerivation ε
          ((cocycleOneEquivSecondaryDerivation ε).symm D.1) ∈ _
        rw [LinearEquiv.apply_symm_apply]
        exact D.2⟩,
      Homology.CocyclicCochainComplex.mem_cyclicCocycles_iff.2 <|
        Homology.CocyclicCochainComplex.mem_hochschildCocycles_iff.1 f.2⟩
  map_add' x y := Subtype.ext <| by
    have h : (⟨(x + y).1.1,
        Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles
          (x + y).2⟩ :
        RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1) =
        ⟨x.1.1, Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles x.2⟩ +
        ⟨y.1.1,
          Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles y.2⟩ :=
      Subtype.ext rfl
    change cocycleOneEquivSecondaryDerivation ε _ = _
    rw [h, map_add]
    rfl
  map_smul' c x := Subtype.ext <| by
    have h : (⟨(c • x).1.1,
        Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles
          (c • x).2⟩ :
        RingTheory.secondaryHochschildCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1) =
        c • ⟨x.1.1,
          Homology.CocyclicCochainComplex.mem_hochschildCocycles_of_mem_cyclicCocycles x.2⟩ :=
      Subtype.ext rfl
    change cocycleOneEquivSecondaryDerivation ε _ = _
    rw [h, map_smul]
    rfl
  left_inv f := Subtype.ext <| Subtype.ext <|
    linearDualToCochainOne_cochainOneToLinearDual f.1.1
  right_inv D := Subtype.ext <| SecondaryDerivation.ext fun x ↦ by
    change (cocycleOneEquivSecondaryDerivation ε
      ((cocycleOneEquivSecondaryDerivation ε).symm D.1)) x = D.1 x
    rw [LinearEquiv.apply_symm_apply]

/-- `Corollary 3.7`: for a commutative triple `(A, B, ε)`,
`HC^1(A, B, ε)` is `k`-linearly isomorphic to `cyclicSecondaryDerivations k A B ε`. -/
def hcOneEquivCyclicSecondaryDerivation :
    SecondaryCyclicCohomology k A B (RingTheory.AlgebraTriple.ofComm ε) 1 ≃ₗ[k]
      cyclicSecondaryDerivations k A B ε :=
  (RingTheory.secondaryCyclicCohomologyOneEquivCocycles ε k).trans
    (cyclicCocycleOneEquivCyclicSecondaryDerivation ε)

@[simp]
theorem hcOneEquivCyclicSecondaryDerivation_mk_apply
    (f : RingTheory.secondaryCyclicCocycles (RingTheory.AlgebraTriple.ofComm ε) k 1)
    (α : B) (a b : A) :
    (hcOneEquivCyclicSecondaryDerivation ε
        (RingTheory.secondaryCyclicCohomology.mk (RingTheory.AlgebraTriple.ofComm ε) k 1 f) :
        SecondaryDerivation k A B ε (DualModule k A)) (α ⊗ₜ[k] b) a =
      (f.1 : RingTheory.SecondaryCochain k A B k 1) ((⨂ₜ[k] i, ![a, b] i) ⊗ₜ[k] (⨂ₜ[k] _, α)) := by
  unfold hcOneEquivCyclicSecondaryDerivation cyclicCocycleOneEquivCyclicSecondaryDerivation
  rw [LinearEquiv.trans_apply, RingTheory.secondaryCyclicCohomologyOneEquivCocycles_apply_mk]
  exact cocycleOneEquivSecondaryDerivation_apply ε _ α a b

/-- Connes' map `I^* : HC^1(A, B, ε) → HH^1(A, B, ε)` identifies
`hcOneEquivCyclicSecondaryDerivation` with the inclusion
`cyclicSecondaryDerivations k A B ε → SecondaryDerivation k A B ε (DualModule k A)`
(`Corollary 3.7`, ). -/
theorem hhOneEquivSecondaryDerivation_toHochschild
    (x : SecondaryCyclicCohomology k A B (RingTheory.AlgebraTriple.ofComm ε) 1) :
    hhOneEquivSecondaryDerivation ε
        (RingTheory.secondaryToHochschild (RingTheory.AlgebraTriple.ofComm ε) k 1 x) =
      (hcOneEquivCyclicSecondaryDerivation ε x : SecondaryDerivation k A B ε (DualModule k A)) := by
  obtain ⟨f, rfl⟩ := RingTheory.secondaryCyclicCohomology.mk_surjective
    (RingTheory.AlgebraTriple.ofComm ε) k 1 x
  rw [RingTheory.secondaryToHochschild_mk]
  refine SecondaryDerivation.ext fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul α b =>
    ext a
    exact (hhOneEquivSecondaryDerivation_mk_apply ε _ α a b).trans
      (hcOneEquivCyclicSecondaryDerivation_mk_apply ε f α a b).symm
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]

end

end TheoremHH1AndCorollaryHC1

section TheoremHH1ConnesCompat

/-- Compatibility of `hhOneEquivSecondaryDerivation` and `hcOneEquivCyclicSecondaryDerivation`
with Connes' map `connesI` over a field `k` (`Corollary 3.7`). -/
theorem hhOneEquivSecondaryDerivation_connesI {k A B : Type*} [Field k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (ε : B →ₐ[k] A)
    (x : SecondaryCyclicCohomology k A B (RingTheory.AlgebraTriple.ofComm ε) 1) :
    hhOneEquivSecondaryDerivation ε (connesI (RingTheory.AlgebraTriple.ofComm ε) 1 x) =
      (hcOneEquivCyclicSecondaryDerivation ε x : SecondaryDerivation k A B ε (DualModule k A)) :=
  hhOneEquivSecondaryDerivation_toHochschild ε x

end TheoremHH1ConnesCompat

section RemarkBaseReduction

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

private theorem algebraTriple_ofComm_ofId :
    RingTheory.AlgebraTriple.ofComm (Algebra.ofId k A) =
      RingTheory.AlgebraTriple.ofBase k A :=
  RingTheory.AlgebraTriple.ext fun r ↦ by
    rw [RingTheory.AlgebraTriple.ofComm_apply, RingTheory.AlgebraTriple.ofBase_apply]
    rfl

private def hhCastEquiv {ε₁ ε₂ : RingTheory.AlgebraTriple k A k} (h : ε₁ = ε₂) (n : ℕ) :
    SecondaryHochschildCohomology k A k ε₁ n ≃ₗ[k]
      SecondaryHochschildCohomology k A k ε₂ n :=
  h ▸ LinearEquiv.refl k _

private theorem hhCastEquiv_symm_mk {ε₁ ε₂ : RingTheory.AlgebraTriple k A k}
    (h : ε₁ = ε₂) (n : ℕ) (f : RingTheory.secondaryHochschildCocycles ε₂ k n) :
    (hhCastEquiv k A h n).symm (RingTheory.secondaryHochschildCohomology.mk ε₂ k n f) =
      RingTheory.secondaryHochschildCohomology.mk ε₁ k n ⟨f.1, h.symm ▸ f.2⟩ := by
  subst h
  unfold hhCastEquiv
  rfl

private def hcCastEquiv {ε₁ ε₂ : RingTheory.AlgebraTriple k A k} (h : ε₁ = ε₂) (n : ℕ) :
    SecondaryCyclicCohomology k A k ε₁ n ≃ₗ[k]
      SecondaryCyclicCohomology k A k ε₂ n :=
  h ▸ LinearEquiv.refl k _

private theorem hcCastEquiv_symm_mk {ε₁ ε₂ : RingTheory.AlgebraTriple k A k}
    (h : ε₁ = ε₂) (n : ℕ) (f : RingTheory.secondaryCyclicCocycles ε₂ k n) :
    (hcCastEquiv k A h n).symm (RingTheory.secondaryCyclicCohomology.mk ε₂ k n f) =
      RingTheory.secondaryCyclicCohomology.mk ε₁ k n (h.symm ▸ f) := by
  subst h
  unfold hcCastEquiv
  rfl

private theorem coe_cast_secondaryCyclicCocycles {ε₁ ε₂ : RingTheory.AlgebraTriple k A k}
    (h : ε₁ = ε₂) (n : ℕ) (f : RingTheory.secondaryCyclicCocycles ε₁ k n) :
    ((h ▸ f : RingTheory.secondaryCyclicCocycles ε₂ k n).1 :
        RingTheory.SecondaryCochain k A k k n) =
      (f.1 : RingTheory.SecondaryCochain k A k k n) := by
  subst h
  rfl

/-- Classical `k`-submodule of cyclic derivations `Der_k^1(A, A^*)` satisfying `δ b a = -δ a b`
(`Remark 3.8`). -/
def cyclicDerivations : Submodule k (Derivation k A (DualModule k A)) where
  carrier := { δ | ∀ a b : A, δ b a = -δ a b }
  add_mem' h₁ h₂ a b := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply, DualModule.coe_add] at h₁ h₂ ⊢
    rw [h₁ a b, h₂ a b, neg_add]
  zero_mem' a b := by simp
  smul_mem' c δ h a b := by
    simp only [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply,
      DualModule.k_smul_apply] at h ⊢
    rw [h a b, mul_neg]

variable {k A}

theorem mem_cyclicDerivations_iff {δ : Derivation k A (DualModule k A)} :
    δ ∈ cyclicDerivations k A ↔ ∀ a b : A, δ b a = -δ a b :=
  Iff.rfl

private theorem baseEquivDerivation_mem_cyclicDerivations_iff
    (D : SecondaryDerivation k A k (Algebra.ofId k A) (DualModule k A)) :
    SecondaryDerivation.baseEquivDerivation D ∈ cyclicDerivations k A ↔
      D ∈ cyclicSecondaryDerivations k A k (Algebra.ofId k A) := by
  rw [mem_cyclicDerivations_iff, mem_cyclicSecondaryDerivations_iff]
  constructor
  · intro h a b r
    have hr := h a b
    rw [SecondaryDerivation.baseEquivDerivation_apply,
      SecondaryDerivation.baseEquivDerivation_apply] at hr
    calc
      D (r ⊗ₜ[k] b) a = D (r • (1 ⊗ₜ[k] b)) a := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = r * D (1 ⊗ₜ[k] b) a := by rw [D.map_smul]; rfl
      _ = r * (-D (1 ⊗ₜ[k] a) b) := by rw [hr]
      _ = -(r * D (1 ⊗ₜ[k] a) b) := mul_neg r _
      _ = -D (r • (1 ⊗ₜ[k] a)) b := by rw [D.map_smul]; rfl
      _ = -D (r ⊗ₜ[k] a) b := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · intro h a b
    simpa [SecondaryDerivation.baseEquivDerivation_apply] using h a b (1 : k)

/-- Under `B = k`, `SecondaryDerivation.baseEquivDerivation` restricts to a `k`-linear isomorphism
between `cyclicSecondaryDerivations k A k (Algebra.ofId k A)` and `cyclicDerivations k A`. -/
def baseCyclicEquivCyclicDerivation :
    cyclicSecondaryDerivations k A k (Algebra.ofId k A) ≃ₗ[k] cyclicDerivations k A where
  toFun D :=
    ⟨SecondaryDerivation.baseEquivDerivation D.1,
      (baseEquivDerivation_mem_cyclicDerivations_iff D.1).2 D.2⟩
  invFun δ :=
    ⟨SecondaryDerivation.baseEquivDerivation.symm δ.1,
      (baseEquivDerivation_mem_cyclicDerivations_iff _).1 <| by
        rw [LinearEquiv.apply_symm_apply]
        exact δ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c D := Subtype.ext <| by
    change SecondaryDerivation.baseEquivDerivation (c • D.1) =
      c • SecondaryDerivation.baseEquivDerivation D.1
    ext a
    simp [SecondaryDerivation.baseEquivDerivation_apply]
  left_inv D := Subtype.ext (LinearEquiv.symm_apply_apply _ D.1)
  right_inv δ := Subtype.ext (LinearEquiv.apply_symm_apply _ δ.1)

@[simp]
theorem coe_baseCyclicEquivCyclicDerivation_apply
    (D : cyclicSecondaryDerivations k A k (Algebra.ofId k A)) :
    (baseCyclicEquivCyclicDerivation D : Derivation k A (DualModule k A)) =
      SecondaryDerivation.baseEquivDerivation D.1 := by
  unfold baseCyclicEquivCyclicDerivation
  rfl

/-- Under `B = k`, `HH^n(A, k, Algebra.ofId k A)` identifies with ordinary Hochschild cohomology
`TauCeti.hochschildCohomology k A k n` (`Remark 2.3`, `Remark 3.8`). -/
def hhOfCommEquivTauCeti (n : ℕ) :
    SecondaryHochschildCohomology k A k (RingTheory.AlgebraTriple.ofComm (Algebra.ofId k A)) n ≃ₗ[k]
      TauCeti.hochschildCohomology k A k n :=
  (hhCastEquiv k A (algebraTriple_ofComm_ofId k A) n).trans (hhBaseEquivTauCeti n)

/-- Under `B = k`, `HC^n(A, k, Algebra.ofId k A)` identifies with ordinary cyclic cohomology
`TauCeti.cyclicCohomology k A k n` (`Remark 3.8`). -/
def hcOfCommEquivTauCeti (n : ℕ) :
    SecondaryCyclicCohomology k A k (RingTheory.AlgebraTriple.ofComm (Algebra.ofId k A)) n ≃ₗ[k]
      TauCeti.cyclicCohomology k A k n :=
  (hcCastEquiv k A (algebraTriple_ofComm_ofId k A) n).trans (hcBaseEquivTauCeti n)

/-- Classical `B = k` isomorphism `HH^1(A) ≃ₗ[k] Derivation k A (DualModule k A)` obtained by
specializing `Theorem 3.6` (`Remark 3.8`). -/
def tauCetiHHOneEquivDerivation :
    TauCeti.hochschildCohomology k A k 1 ≃ₗ[k] Derivation k A (DualModule k A) :=
  (hhOfCommEquivTauCeti 1).symm.trans
    ((hhOneEquivSecondaryDerivation (Algebra.ofId k A)).trans
      (SecondaryDerivation.baseEquivDerivation.restrictScalars k))

theorem tauCetiHHOneEquivDerivation_mk (φ : TauCeti.hochschildCocycles k A k 1) (a b : A) :
    tauCetiHHOneEquivDerivation (TauCeti.hochschildCohomology.mk k A k 1 φ) b a =
      φ.1 ![a, b] := by
  unfold tauCetiHHOneEquivDerivation hhOfCommEquivTauCeti hhBaseEquivTauCeti
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, SecondaryDerivation.baseEquivDerivation_apply,
    RingTheory.secondaryHochschildCohomologyBaseEquiv_symm_mk, hhCastEquiv_symm_mk,
    hhOneEquivSecondaryDerivation_mk_apply,
    RingTheory.coe_secondaryHochschildCocyclesBaseEquiv_symm_apply,
    RingTheory.secondaryCochainBaseEquiv_symm_apply, Finset.prod_const_one, one_smul]

/-- Commuting `B = k` square relating `hhOneEquivSecondaryDerivation` and
`tauCetiHHOneEquivDerivation` (`Remark 3.8`). -/
theorem baseEquivDerivation_hhOneEquivSecondaryDerivation
    (z : SecondaryHochschildCohomology k A k
      (RingTheory.AlgebraTriple.ofComm (Algebra.ofId k A)) 1) :
    SecondaryDerivation.baseEquivDerivation
        (hhOneEquivSecondaryDerivation (Algebra.ofId k A) z) =
      tauCetiHHOneEquivDerivation (hhOfCommEquivTauCeti 1 z) := by
  unfold tauCetiHHOneEquivDerivation
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- Classical `B = k` isomorphism `HC^1(A) ≃ₗ[k] cyclicDerivations k A` obtained by specializing
`Corollary 3.7` (`Remark 3.8`). -/
def tauCetiHCOneEquivCyclicDerivation :
    TauCeti.cyclicCohomology k A k 1 ≃ₗ[k] cyclicDerivations k A :=
  (hcOfCommEquivTauCeti 1).symm.trans
    ((hcOneEquivCyclicSecondaryDerivation (Algebra.ofId k A)).trans
      baseCyclicEquivCyclicDerivation)

theorem tauCetiHCOneEquivCyclicDerivation_mk (φ : TauCeti.cyclicCocycles k A k 1) (a b : A) :
    (tauCetiHCOneEquivCyclicDerivation (TauCeti.cyclicCohomology.mk k A k 1 φ) :
        Derivation k A (DualModule k A)) b a =
      (φ.1 : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k) ![a, b] := by
  unfold tauCetiHCOneEquivCyclicDerivation hcOfCommEquivTauCeti hcBaseEquivTauCeti
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.trans_apply,
    coe_baseCyclicEquivCyclicDerivation_apply, SecondaryDerivation.baseEquivDerivation_apply,
    RingTheory.secondaryCyclicCohomologyBaseEquiv_symm_mk, hcCastEquiv_symm_mk,
    hcOneEquivCyclicSecondaryDerivation_mk_apply, coe_cast_secondaryCyclicCocycles,
    RingTheory.coe_secondaryCyclicCocyclesBaseEquiv_symm_apply,
    RingTheory.coe_secondaryCyclicCochainBaseEquiv_symm_apply,
    RingTheory.secondaryCochainBaseEquiv_symm_apply, Finset.prod_const_one, one_smul]

/-- Commuting `B = k` square relating `hcOneEquivCyclicSecondaryDerivation` and
`tauCetiHCOneEquivCyclicDerivation` (`Remark 3.8`). -/
theorem baseCyclicEquiv_hcOneEquivCyclicSecondaryDerivation
    (z : SecondaryCyclicCohomology k A k
      (RingTheory.AlgebraTriple.ofComm (Algebra.ofId k A)) 1) :
    baseCyclicEquivCyclicDerivation
        (hcOneEquivCyclicSecondaryDerivation (Algebra.ofId k A) z) =
      tauCetiHCOneEquivCyclicDerivation (hcOfCommEquivTauCeti 1 z) := by
  unfold tauCetiHCOneEquivCyclicDerivation
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end RemarkBaseReduction

end Papers.arxiv_2302_11620
