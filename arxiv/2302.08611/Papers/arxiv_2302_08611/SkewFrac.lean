module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.CrystallineProps
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Subalgebra.Centralizer

import Mathlib.Algebra.Central.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Field
import TauCeti.Algebra.CentralSimple.Centralizer.Simple

/-!
# The Skew Field `L(τ)`, Endomorphism Division Algebra `End_L^0(φ)`, and Cayley–Hamilton

This module constructs the skew field of fractions `L(τ)` (`SkewFrac F L`, `main.tex:350-353`) of
the skew polynomial ring `L{τ}` by tensoring over the central polynomial ring `F[τ^n]` with
`RatFunc F`, and establishes:

* `SkewFrac F L` is a central division algebra of dimension `n^2` over `Z_0 = F(τ^n) ≃ RatFunc F`
  (`instDivisionRingSkewFrac`, `instIsCentralSkewFrac`, `finrank_skewFrac`).
* **Cayley–Hamilton for `crysCharpolyA`** (`eval_crysCharpolyA_eq_zero`, `main.tex:368`):
  `∑_{t=0}^r φ(a_t) u^t = 0` in `L{τ}`.
* The embedded function field `embedK φ : RatFunc F ↪ L(τ)`, the maximal commutative center
  `FSub φ = Z_0(φ_x) = K(τ^n)`, and the endomorphism division algebra `End0 φ = End_L^0(φ)`
  (`main.tex:351-353`), proved to be a central division algebra over `FSub φ` via TauCeti's
  double-centralizer theorem (`Subalgebra.isCentral_centralizer`,
  `TauCeti.finrank_mul_finrank_centralizer_of_isField`).
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped TensorProduct

namespace Papers.arxiv_2302_08611

section Helpers

/-- Any finite-dimensional nontrivial algebra without zero divisors over a field is a division
ring. -/
@[expose, instance_reducible]
def divisionRingOfFiniteDim {K D : Type*} [Field K] [Ring D] [Algebra K D]
    [FiniteDimensional K D] [NoZeroDivisors D] [Nontrivial D] : DivisionRing D := by
  classical
  have hex : ∀ a : D, a ≠ 0 → ∃ b : D, a * b = 1 := by
    intro a ha
    have hinj : Function.Injective (LinearMap.mulLeft K a) := fun x y hxy => by
      have h0 : a * (x - y) = 0 := by rw [mul_sub, sub_eq_zero]; exact hxy
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h ha
      · exact sub_eq_zero.mp h
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    exact hsurj 1
  refine
    { ‹Ring D›, ‹Nontrivial D› with
      inv := fun a => if h : a = 0 then 0 else Classical.choose (hex a h)
      mul_inv_cancel := fun a ha => by
        simp only [ha, ↓reduceDIte]
        exact Classical.choose_spec (hex a ha)
      inv_zero := by simp
      nnqsmul := _
      qsmul := _ }

end Helpers

section SkewFracConstruction

variable (F L : Type*) [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- Wrapper around `SkewRing F L` carrying its central `F[X]`-algebra structure `X ↦ τ^n`,
preventing orphan instances on `TauCeti.OreExtension`. -/
@[ext]
structure SkewAlg where
  /-- The underlying skew polynomial in `L{τ}`. -/
  val : SkewRing F L

instance instRingSkewAlg : Ring (SkewAlg F L) :=
  let e : SkewAlg F L ≃ SkewRing F L := ⟨SkewAlg.val, SkewAlg.mk, fun _ => rfl, fun _ => rfl⟩
  e.ring

/-- Ring isomorphism between `SkewAlg F L` and `SkewRing F L`. -/
def skewAlgRingEquiv : SkewAlg F L ≃+* SkewRing F L where
  toFun := SkewAlg.val
  invFun := SkewAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instNoZeroDivisorsSkewAlg : NoZeroDivisors (SkewAlg F L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hv : a.val * b.val = 0 := congrArg SkewAlg.val h
    rcases mul_eq_zero.mp hv with ha | hb
    · left; exact SkewAlg.ext ha
    · right; exact SkewAlg.ext hb

instance instNontrivialSkewAlg : Nontrivial (SkewAlg F L) where
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg SkewAlg.val h)⟩

instance instAlgebraFSkewAlg : Algebra F (SkewAlg F L) :=
  RingHom.toAlgebra'
    ((skewAlgRingEquiv F L).symm.toRingHom.comp (algebraMap F (SkewRing F L)))
    fun c x => by
      apply SkewAlg.ext
      change algebraMap F (SkewRing F L) c * x.val = x.val * algebraMap F (SkewRing F L) c
      exact Algebra.commutes c x.val

/-- Central embedding `F[X] ↪ L{τ}` sending `X ↦ τ^n`. -/
def tauPowAlgHom : F[X] →ₐ[F] SkewRing F L :=
  Polynomial.aeval (tau (F := F) (L := L) ^ Module.finrank F L)

omit [FiniteDimensional F L] in
/-- `tauPowAlgHom` maps `X` to `τ^n`. -/
theorem tauPowAlgHom_X :
    tauPowAlgHom F L Polynomial.X = tau (F := F) (L := L) ^ Module.finrank F L := by
  simp [tauPowAlgHom]

private theorem tauPowAlgHom_comm (p : F[X]) (f : SkewRing F L) :
    tauPowAlgHom F L p * f = f * tauPowAlgHom F L p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, add_mul, mul_add, ih₁, ih₂]
  | monomial k c =>
    rw [tauPowAlgHom, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    have h1 : algebraMap F (SkewRing F L) c * f = f * algebraMap F (SkewRing F L) c :=
      Algebra.commutes c f
    have h2 : (tau (F := F) (L := L) ^ Module.finrank F L) ^ k * f =
        f * (tau (F := F) (L := L) ^ Module.finrank F L) ^ k :=
      Commute.pow_left (tau_pow_finrank_comm f) k
    calc algebraMap F (SkewRing F L) c * (tau ^ Module.finrank F L) ^ k * f
        = algebraMap F (SkewRing F L) c * ((tau ^ Module.finrank F L) ^ k * f) := by
          simp only [mul_assoc]
      _ = algebraMap F (SkewRing F L) c * (f * (tau ^ Module.finrank F L) ^ k) := by rw [h2]
      _ = (algebraMap F (SkewRing F L) c * f) * (tau ^ Module.finrank F L) ^ k := by
          simp only [mul_assoc]
      _ = f * (algebraMap F (SkewRing F L) c * (tau ^ Module.finrank F L) ^ k) := by
          rw [h1]; simp only [mul_assoc]

instance instAlgebraPolySkewAlg : Algebra F[X] (SkewAlg F L) :=
  RingHom.toAlgebra'
    ((skewAlgRingEquiv F L).symm.toRingHom.comp (tauPowAlgHom F L).toRingHom)
    fun p x => by
      apply SkewAlg.ext
      exact tauPowAlgHom_comm F L p x.val

instance instIsScalarTowerFPolySkewAlg : IsScalarTower F F[X] (SkewAlg F L) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    apply SkewAlg.ext
    change algebraMap F (SkewRing F L) c = tauPowAlgHom F L (algebraMap F F[X] c)
    rw [tauPowAlgHom, Polynomial.algebraMap_eq, Polynomial.aeval_C]

private theorem skewAlg_smul_val (p : F[X]) (x : SkewAlg F L) :
    (p • x).val = tauPowAlgHom F L p * x.val := by
  rfl

private theorem tauPowAlgHom_coeff (p : F[X]) (b : L) (j : Fin (Module.finrank F L)) (q : ℕ)
    (k : Fin (Module.finrank F L)) :
    (tauPowAlgHom F L p * (OreExtension.C b * tau ^ j.1)).coeff
        (q * Module.finrank F L + k.1) =
      if j = k then p.coeff q • b else 0 := by
  have hn : 0 < Module.finrank F L := Module.finrank_pos
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, add_mul, OreExtension.coeff_add, ih₁, ih₂, Polynomial.coeff_add, add_smul]
    split_ifs <;> simp
  | monomial m c =>
    rw [tauPowAlgHom, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X,
      OreExtension.algebraMap_apply (σ := FiniteField.frobeniusAlgHom F L) (δ := 0)]
    have hcomm : (tau (F := F) (L := L) ^ Module.finrank F L) ^ m * OreExtension.C b =
        OreExtension.C b * (tau ^ Module.finrank F L) ^ m :=
      Commute.pow_left (tau_pow_finrank_comm (OreExtension.C b)) m
    have hprod : (OreExtension.C (algebraMap F L c) : SkewRing F L) *
          (tau ^ Module.finrank F L) ^ m * (OreExtension.C b * tau ^ j.1) =
        OreExtension.C (c • b) * tau ^ (m * Module.finrank F L + j.1) := by
      have h1 : (OreExtension.C (algebraMap F L c) : SkewRing F L) *
            (tau ^ Module.finrank F L) ^ m * (OreExtension.C b * tau ^ j.1) =
          (OreExtension.C (algebraMap F L c) : SkewRing F L) *
            ((tau ^ Module.finrank F L) ^ m * OreExtension.C b) * tau ^ j.1 := by
        simp only [mul_assoc]
      rw [h1, hcomm]
      rw [Algebra.smul_def, OreExtension.C_mul, pow_add, ← pow_mul, mul_comm (Module.finrank F L) m]
      simp only [mul_assoc]
    rw [hprod, OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hmq : m = q
    · subst hmq
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        simp [hne, hjk]
    · have hne : m * Module.finrank F L + j.1 ≠ q * Module.finrank F L + k.1 := by
        intro h
        have hmod := congrArg (· % Module.finrank F L) h
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt k.2] at hmod
        have hdiv : m * Module.finrank F L = q * Module.finrank F L := by omega
        exact hmq (Nat.eq_of_mul_eq_mul_right hn hdiv)
      have hqm : q ≠ m := Ne.symm hmq
      simp [hne, Finsupp.single_eq_of_ne hqm]

omit [FiniteDimensional F L] in
private theorem skewAlg_finsetSum_val {ι : Type*} (s : Finset ι) (f : ι → SkewAlg F L) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (skewAlgRingEquiv F L) f s

private def skewAlgBasisVec : Fin (Module.finrank F L) × Fin (Module.finrank F L) → SkewAlg F L :=
  fun ij => ⟨OreExtension.C (Module.finBasis F L ij.1) * tau ^ ij.2.1⟩

/-- `F[X]`-basis `{b_i τ^j}` of `SkewAlg F L` of cardinality `n^2`. -/
private def skewAlgBasis :
    Module.Basis (Fin (Module.finrank F L) × Fin (Module.finrank F L)) F[X] (SkewAlg F L) := by
  have hn : 0 < Module.finrank F L := Module.finrank_pos
  have hli : LinearIndependent F[X] (skewAlgBasisVec F L) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hcoeff : ∀ (q : ℕ) (k : Fin (Module.finrank F L)),
        ∑ i : Fin (Module.finrank F L), (f (i, k)).coeff q • Module.finBasis F L i = 0 := by
      intro q k
      have h0 : (∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
          f ij • skewAlgBasisVec F L ij).val.coeff (q * Module.finrank F L + k.1) = 0 := by
        rw [hf]; exact OreExtension.coeff_zero _
      rw [skewAlg_finsetSum_val, OreExtension.finsetSum_coeff, Fintype.sum_prod_type] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [skewAlg_smul_val, skewAlgBasisVec, tauPowAlgHom_coeff]
        simp
      · intro j _ hjk
        rw [skewAlg_smul_val, skewAlgBasisVec, tauPowAlgHom_coeff]
        simp [hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro ij
    refine AddMonoidAlgebra.ext (Finsupp.ext fun q => ?_)
    exact (Fintype.linearIndependent_iff.mp (Module.finBasis F L).linearIndependent)
      (fun i => (f (i, ij.2)).coeff q) (hcoeff q ij.2) ij.1
  have hsp : ⊤ ≤ Submodule.span F[X] (Set.range (skewAlgBasisVec F L)) := by
    intro g _
    let M := skewNatDegree g.val / Module.finrank F L + 1
    let p : Fin (Module.finrank F L) × Fin (Module.finrank F L) → F[X] := fun ij =>
      ∑ q ∈ Finset.range M, Polynomial.monomial q
        ((Module.finBasis F L).repr (g.val.coeff (q * Module.finrank F L + ij.2.1)) ij.1)
    have hsum_eq : ∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
        p ij • skewAlgBasisVec F L ij = g := by
      apply SkewAlg.ext
      apply OreExtension.ext
      intro m
      let q := m / Module.finrank F L
      let k : Fin (Module.finrank F L) := ⟨m % Module.finrank F L, Nat.mod_lt m hn⟩
      have hm : m = q * Module.finrank F L + k.1 := by
        have hdm := Nat.div_add_mod m (Module.finrank F L)
        change m = (m / Module.finrank F L) * Module.finrank F L + m % Module.finrank F L
        linarith
      rw [hm, skewAlg_finsetSum_val, OreExtension.finsetSum_coeff, Fintype.sum_prod_type]
      have hinner : ∀ i : Fin (Module.finrank F L),
          (∑ j : Fin (Module.finrank F L),
            (p (i, j) • skewAlgBasisVec F L (i, j)).val.coeff (q * Module.finrank F L + k.1)) =
            (p (i, k)).coeff q • Module.finBasis F L i := by
        intro i
        rw [Finset.sum_eq_single k]
        · rw [skewAlg_smul_val, skewAlgBasisVec, tauPowAlgHom_coeff]
          simp
        · intro j _ hjk
          rw [skewAlg_smul_val, skewAlgBasisVec, tauPowAlgHom_coeff]
          simp [hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      by_cases hqM : q < M
      · have hpc : ∀ i : Fin (Module.finrank F L),
            (p (i, k)).coeff q =
              (Module.finBasis F L).repr (g.val.coeff (q * Module.finrank F L + k.1)) i := by
          intro i
          dsimp only [p]
          have hs : (∑ q' ∈ Finset.range M, Polynomial.monomial q'
              ((Module.finBasis F L).repr
                (g.val.coeff (q' * Module.finrank F L + k.1)) i)).coeff q =
              ∑ q' ∈ Finset.range M, (Polynomial.monomial q'
                ((Module.finBasis F L).repr
                  (g.val.coeff (q' * Module.finrank F L + k.1)) i)).coeff q := by
            simpa only [Polynomial.lcoeff_apply] using
              map_sum (Polynomial.lcoeff F q)
                (fun q' => Polynomial.monomial q'
                  ((Module.finBasis F L).repr (g.val.coeff (q' * Module.finrank F L + k.1)) i))
                (Finset.range M)
          rw [hs, Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'
            rw [Polynomial.coeff_monomial]
            exact Finsupp.single_eq_of_ne hq'.symm
          · intro h; exact absurd (Finset.mem_range.mpr hqM) h
        simp_rw [hpc]
        exact (Module.finBasis F L).sum_repr (g.val.coeff (q * Module.finrank F L + k.1))
      · have hgt : skewNatDegree g.val < q * Module.finrank F L + k.1 := by
          have hle : M ≤ q := Nat.le_of_not_lt hqM
          have hdiv : skewNatDegree g.val < M * Module.finrank F L := by
            have h1 := Nat.div_add_mod (skewNatDegree g.val) (Module.finrank F L)
            have h2 := Nat.mod_lt (skewNatDegree g.val) hn
            change skewNatDegree g.val < (skewNatDegree g.val / Module.finrank F L + 1) *
              Module.finrank F L
            nlinarith
          have hmul : M * Module.finrank F L ≤ q * Module.finrank F L :=
            Nat.mul_le_mul_right (Module.finrank F L) hle
          omega
        rw [coeff_eq_zero_of_skewNatDegree_lt hgt]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hpc : (p (i, k)).coeff q = 0 := by
          dsimp only [p]
          have hs : (∑ q' ∈ Finset.range M, Polynomial.monomial q'
              ((Module.finBasis F L).repr
                (g.val.coeff (q' * Module.finrank F L + k.1)) i)).coeff q =
              ∑ q' ∈ Finset.range M, (Polynomial.monomial q'
                ((Module.finBasis F L).repr
                  (g.val.coeff (q' * Module.finrank F L + k.1)) i)).coeff q := by
            simpa only [Polynomial.lcoeff_apply] using
              map_sum (Polynomial.lcoeff F q)
                (fun q' => Polynomial.monomial q'
                  ((Module.finBasis F L).repr (g.val.coeff (q' * Module.finrank F L + k.1)) i))
                (Finset.range M)
          rw [hs]
          refine Finset.sum_eq_zero fun q' hq' => ?_
          rw [Polynomial.coeff_monomial]
          exact Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hq'; omega)
        rw [hpc, zero_smul]
    rw [← hsum_eq]
    exact Submodule.sum_mem _ fun ij _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ij, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- The skew field of fractions `L(τ)` of `L{τ}`, constructed as `RatFunc F ⊗_{F[τ^n]} L{τ}`
(`main.tex:350-353`). -/
@[ext]
structure SkewFrac where
  /-- The underlying tensor product element in `RatFunc F ⊗_{F[τ^n]} L{τ}`. -/
  toTensor : RatFunc F ⊗[F[X]] SkewAlg F L

instance instRingSkewFrac : Ring (SkewFrac F L) :=
  let e : SkewFrac F L ≃ RatFunc F ⊗[F[X]] SkewAlg F L :=
    ⟨SkewFrac.toTensor, SkewFrac.mk, fun _ => rfl, fun _ => rfl⟩
  e.ring

/-- Ring isomorphism `SkewFrac F L ≃+* RatFunc F ⊗_{F[τ^n]} SkewAlg F L`. -/
def skewFracRingEquiv : SkewFrac F L ≃+* RatFunc F ⊗[F[X]] SkewAlg F L where
  toFun := SkewFrac.toTensor
  invFun := SkewFrac.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instAlgebraRatFuncSkewFrac : Algebra (RatFunc F) (SkewFrac F L) :=
  RingHom.toAlgebra'
    ((skewFracRingEquiv F L).symm.toRingHom.comp
      (algebraMap (RatFunc F) (RatFunc F ⊗[F[X]] SkewAlg F L)))
    fun k x => by
      apply SkewFrac.ext
      exact Algebra.commutes k x.toTensor

instance instAlgebraFSkewFrac : Algebra F (SkewFrac F L) :=
  RingHom.toAlgebra'
    ((algebraMap (RatFunc F) (SkewFrac F L)).comp (algebraMap F (RatFunc F)))
    fun c x => Algebra.commutes (algebraMap F (RatFunc F) c) x

instance instIsScalarTowerFRatFuncSkewFrac :
    IsScalarTower F (RatFunc F) (SkewFrac F L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private def skewFracAlgEquiv : SkewFrac F L ≃ₐ[RatFunc F] RatFunc F ⊗[F[X]] SkewAlg F L where
  __ := skewFracRingEquiv F L
  commutes' _ := rfl

/-- Canonical `RatFunc F`-basis of `SkewFrac F L` of size `n^2`. -/
private def skewFracBasis :
    Module.Basis (Fin (Module.finrank F L) × Fin (Module.finrank F L)) (RatFunc F)
      (SkewFrac F L) :=
  ((skewAlgBasis F L).baseChange (RatFunc F)).map (skewFracAlgEquiv F L).symm.toLinearEquiv

instance instFiniteDimensionalSkewFrac : FiniteDimensional (RatFunc F) (SkewFrac F L) :=
  Module.Finite.of_basis (skewFracBasis F L)

/-- `dim_{F(τ^n)} L(τ) = n^2` where `n = [L : F]`. -/
theorem finrank_skewFrac :
    Module.finrank (RatFunc F) (SkewFrac F L) = Module.finrank F L * Module.finrank F L := by
  rw [Module.finrank_eq_card_basis (skewFracBasis F L), Fintype.card_prod, Fintype.card_fin]

/-- Canonical `F`-algebra embedding `L{τ} ↪ L(τ)`. -/
def toSkewFrac : SkewRing F L →ₐ[F] SkewFrac F L where
  toFun g := ⟨(1 : RatFunc F) ⊗ₜ[F[X]] ⟨g⟩⟩
  map_one' := SkewFrac.ext rfl
  map_mul' g h := by
    apply SkewFrac.ext
    change ((1 : RatFunc F) ⊗ₜ[F[X]] (⟨g⟩ * ⟨h⟩ : SkewAlg F L)) =
      ((1 : RatFunc F) ⊗ₜ[F[X]] ⟨g⟩) * ((1 : RatFunc F) ⊗ₜ[F[X]] ⟨h⟩)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  map_zero' := by
    apply SkewFrac.ext
    change ((1 : RatFunc F) ⊗ₜ[F[X]] (0 : SkewAlg F L)) = 0
    rw [TensorProduct.tmul_zero]
  map_add' g h := by
    apply SkewFrac.ext
    change ((1 : RatFunc F) ⊗ₜ[F[X]] (⟨g⟩ + ⟨h⟩ : SkewAlg F L)) =
      ((1 : RatFunc F) ⊗ₜ[F[X]] ⟨g⟩) + ((1 : RatFunc F) ⊗ₜ[F[X]] ⟨h⟩)
    rw [TensorProduct.tmul_add]
  commutes' c := by
    apply SkewFrac.ext
    change ((1 : RatFunc F) ⊗ₜ[F[X]] algebraMap F (SkewAlg F L) c) =
      (algebraMap F (RatFunc F) c) ⊗ₜ[F[X]] (1 : SkewAlg F L)
    rw [IsScalarTower.algebraMap_apply F F[X] (SkewAlg F L),
      Algebra.algebraMap_eq_smul_one (R := F[X]), TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]

theorem toSkewFrac_tauPowAlgHom (p : F[X]) :
    toSkewFrac F L (tauPowAlgHom F L p) =
      algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) p) := by
  apply SkewFrac.ext
  change ((1 : RatFunc F) ⊗ₜ[F[X]] algebraMap F[X] (SkewAlg F L) p) =
    (algebraMap F[X] (RatFunc F) p) ⊗ₜ[F[X]] (1 : SkewAlg F L)
  rw [Algebra.algebraMap_eq_smul_one (R := F[X]), TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

theorem toSkewFrac_injective : Function.Injective (toSkewFrac F L) := by
  intro g₁ g₂ h
  have hrepr : ∀ ij, (skewFracBasis F L).repr (toSkewFrac F L g₁) ij =
      (skewFracBasis F L).repr (toSkewFrac F L g₂) ij := fun ij => by rw [h]
  have hcoord : ∀ (g : SkewRing F L) (ij),
      (skewFracBasis F L).repr (toSkewFrac F L g) ij =
        algebraMap F[X] (RatFunc F) ((skewAlgBasis F L).repr ⟨g⟩ ij) := by
    intro g ij
    rw [skewFracBasis, Module.Basis.map_repr]
    simp only [LinearEquiv.trans_apply]
    change (((skewAlgBasis F L).baseChange (RatFunc F)).repr
      ((1 : RatFunc F) ⊗ₜ[F[X]] (⟨g⟩ : SkewAlg F L))) ij = _
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  have hsame : (⟨g₁⟩ : SkewAlg F L) = ⟨g₂⟩ := by
    apply (skewAlgBasis F L).repr.injective
    refine Finsupp.ext fun ij => ?_
    apply RatFunc.algebraMap_injective F
    rw [← hcoord g₁ ij, ← hcoord g₂ ij, hrepr ij]
  exact congrArg SkewAlg.val hsame

/-- Every element of `SkewFrac F L` can be cleared of `F[τ^n]`-denominators into `L{τ}`. -/
theorem exists_denom_smul_eq_toSkewFrac (z : SkewFrac F L) :
    ∃ d : F[X], d ≠ 0 ∧ ∃ g : SkewRing F L,
      algebraMap F[X] (RatFunc F) d • z = toSkewFrac F L g := by
  let c := (skewFracBasis F L).repr z
  let d : F[X] := ∏ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L), (c ij).denom
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij _ => RatFunc.denom_ne_zero (c ij)
  have hmul : ∀ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L), ∃ p : F[X],
      algebraMap F[X] (RatFunc F) d * c ij = algebraMap F[X] (RatFunc F) p := by
    intro ij
    have hdvd : (c ij).denom ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * (c ij).num, ?_⟩
    rw [hq, map_mul, map_mul]
    have hden_ne : algebraMap F[X] (RatFunc F) (c ij).denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr (RatFunc.denom_ne_zero (c ij))
    have hfrac : algebraMap F[X] (RatFunc F) (c ij).denom * c ij =
        algebraMap F[X] (RatFunc F) (c ij).num := by
      conv_lhs => arg 2; rw [← RatFunc.num_div_denom (c ij)]
      exact mul_div_cancel₀ _ hden_ne
    calc algebraMap F[X] (RatFunc F) (c ij).denom * algebraMap F[X] (RatFunc F) q * c ij
        = algebraMap F[X] (RatFunc F) q *
            (algebraMap F[X] (RatFunc F) (c ij).denom * c ij) := by ring
      _ = algebraMap F[X] (RatFunc F) q * algebraMap F[X] (RatFunc F) (c ij).num := by
          rw [hfrac]
  choose p hp using hmul
  refine ⟨d, hd, (∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
    p ij • skewAlgBasis F L ij).val, ?_⟩
  have h1 : z = ∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
      c ij • skewFracBasis F L ij :=
    ((skewFracBasis F L).sum_repr z).symm
  rw [h1, Finset.smul_sum]
  have h2 : toSkewFrac F L (∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
        p ij • skewAlgBasis F L ij).val =
      ∑ ij : Fin (Module.finrank F L) × Fin (Module.finrank F L),
        algebraMap F[X] (RatFunc F) (p ij) • skewFracBasis F L ij := by
    rw [skewAlg_finsetSum_val, map_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [skewAlg_smul_val, map_mul, toSkewFrac_tauPowAlgHom, ← Algebra.smul_def]
    congr 1
    apply SkewFrac.ext
    change ((1 : RatFunc F) ⊗ₜ[F[X]] skewAlgBasis F L ij) =
      ((skewAlgBasis F L).baseChange (RatFunc F) ij)
    rw [Module.Basis.baseChange_apply]
  rw [h2]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [smul_smul, hp ij]

instance instNoZeroDivisorsSkewFrac : NoZeroDivisors (SkewFrac F L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    obtain ⟨dx, hdx, gx, hgx⟩ := exists_denom_smul_eq_toSkewFrac F L x
    obtain ⟨dy, hdy, gy, hgy⟩ := exists_denom_smul_eq_toSkewFrac F L y
    have hprod : toSkewFrac F L (gx * gy) = 0 := by
      rw [map_mul, ← hgx, ← hgy, smul_mul_smul_comm, hxy, smul_zero]
    have hg0 : gx * gy = 0 := toSkewFrac_injective F L (hprod.trans (map_zero _).symm)
    rcases mul_eq_zero.mp hg0 with h | h
    · left
      rw [h, map_zero] at hgx
      have hdx' : algebraMap F[X] (RatFunc F) dx ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hdx
      exact (smul_eq_zero.mp hgx).resolve_left hdx'
    · right
      rw [h, map_zero] at hgy
      have hdy' : algebraMap F[X] (RatFunc F) dy ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hdy
      exact (smul_eq_zero.mp hgy).resolve_left hdy'

instance instNontrivialSkewFrac : Nontrivial (SkewFrac F L) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (toSkewFrac_injective F L
    (by rw [map_zero, map_one]; exact h))⟩

instance instDivisionRingSkewFrac : DivisionRing (SkewFrac F L) :=
  divisionRingOfFiniteDim (K := RatFunc F) (D := SkewFrac F L)

/-- `L(τ)` is a central simple (division) algebra over `Z_0 = F(τ^n) ≃ RatFunc F`. -/
instance instIsCentralSkewFrac : Algebra.IsCentral (RatFunc F) (SkewFrac F L) where
  out z hz := by
    obtain ⟨d, hd, g, hg⟩ := exists_denom_smul_eq_toSkewFrac F L z
    have hcomm : ∀ f : SkewRing F L, g * f = f * g := by
      intro f
      apply toSkewFrac_injective F L
      rw [map_mul, map_mul, ← hg, smul_mul_assoc, mul_smul_comm,
        (Subalgebra.mem_center_iff.mp hz (toSkewFrac F L f)).symm]
    -- Helper: `(g * τ).coeff (m + 1) = g.coeff m`.
    have hmul_tau : ∀ m : ℕ, (g * tau).coeff (m + 1) = g.coeff m := by
      intro m
      conv_lhs => rw [← OreExtension.sum_monomial_eq g]
      rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
      have hterm : ∀ k : ℕ, (OreExtension.monomial k (g.coeff k) * (tau : SkewRing F L)).coeff
          (m + 1) = if k = m then g.coeff m else 0 := by
        intro k
        rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ,
          OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [hkm]
      simp_rw [hterm]
      by_cases hm : m ∈ g.toFinsupp.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm]
        · intro h; exact absurd hm h
      · have h0 : g.coeff m = 0 := by
          rw [OreExtension.coeff_def]
          exact Finsupp.notMem_support_iff.mp hm
        rw [h0]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkm : k ≠ m := fun h => hm (h ▸ hk)
        simp [hkm]
    -- Commutation with `τ` forces all coefficients of `g` into `F`.
    have hcoeffF : ∀ m : ℕ, g.coeff m ∈ Set.range (algebraMap F L) := by
      intro m
      have htau := congrArg (fun h : SkewRing F L => h.coeff (m + 1)) (hcomm tau)
      rw [OreExtension.coeff_X_mul_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
        hmul_tau] at htau
      exact (frobZPow_eq_self_iff (g.coeff m)).mp (by
        rw [frobZPow_one, frobEquiv_apply]
        exact htau.symm)
    -- Commutation with `L` forces `n ∣ m` whenever `g.coeff m ≠ 0`.
    have hdvd : ∀ m : ℕ, g.coeff m ≠ 0 → Module.finrank F L ∣ m := by
      intro m hm
      have hpow : (frobEquiv F L) ^ m = 1 := by
        ext c
        have hc := congrArg (fun h : SkewRing F L => h.coeff m) (hcomm (OreExtension.C c))
        rw [OreExtension.coeff_C_mul] at hc
        have hrhs : (g * OreExtension.C c).coeff m = g.coeff m * ((frobEquiv F L) ^ m) c := by
          conv_lhs => rw [← OreExtension.sum_monomial_eq g]
          rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
          have hterm : ∀ k : ℕ, (OreExtension.monomial k (g.coeff k) *
              (OreExtension.C c : SkewRing F L)).coeff m =
              if k = m then g.coeff m * ((frobEquiv F L) ^ m) c else 0 := by
            intro k
            rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, tau_pow_mul_C_frob,
              ← mul_assoc, ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial,
              OreExtension.coeff_monomial]
            by_cases hkm : k = m
            · subst hkm
              simp [frobZPow_natCast]
            · simp [hkm]
          simp_rw [hterm]
          have hm' : m ∈ g.toFinsupp.support := by
            rw [Finsupp.mem_support_iff, ← OreExtension.coeff_def]; exact hm
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; simp [hkm]
          · intro h; exact absurd hm' h
        rw [hrhs, mul_comm c] at hc
        exact mul_left_cancel₀ hm hc
      have hord : orderOf (frobEquiv F L) = Module.finrank F L := by
        have : Finite L := Module.finite_of_finite F
        have heq : frobEquiv F L = FiniteField.frobeniusAlgEquivOfAlgebraic F L :=
          AlgEquiv.ext fun c => by
            rw [frobEquiv_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
        rw [heq]
        exact FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F L
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow
    -- Assemble `p ∈ F[X]` such that `tauPowAlgHom F L p = g`.
    have hn : 0 < Module.finrank F L := Module.finrank_pos
    choose a ha using hcoeffF
    let p : F[X] := ∑ q ∈ Finset.range (skewNatDegree g / Module.finrank F L + 1),
      Polynomial.monomial q (a (q * Module.finrank F L))
    have hpg : tauPowAlgHom F L p = g := by
      apply OreExtension.ext; intro m
      let q := m / Module.finrank F L
      let k : Fin (Module.finrank F L) := ⟨m % Module.finrank F L, Nat.mod_lt m hn⟩
      have hm : m = q * Module.finrank F L + k.1 := by
        have hdm := Nat.div_add_mod m (Module.finrank F L)
        change m = (m / Module.finrank F L) * Module.finrank F L + m % Module.finrank F L
        linarith
      have h1 := tauPowAlgHom_coeff F L p 1 ⟨0, hn⟩ q k
      simp only [OreExtension.C_one, pow_zero, mul_one, Algebra.smul_def, mul_one] at h1
      rw [hm, h1]
      by_cases hk : (⟨0, hn⟩ : Fin (Module.finrank F L)) = k
      · have hk0 : k.1 = 0 := congrArg Fin.val hk.symm
        simp only [hk, ↓reduceIte, hk0, add_zero]
        by_cases hq : q < skewNatDegree g / Module.finrank F L + 1
        · have hpc : p.coeff q = a (q * Module.finrank F L) := by
            dsimp only [p]
            have hs : (∑ q' ∈ Finset.range (skewNatDegree g / Module.finrank F L + 1),
                Polynomial.monomial q' (a (q' * Module.finrank F L))).coeff q =
                ∑ q' ∈ Finset.range (skewNatDegree g / Module.finrank F L + 1),
                  (Polynomial.monomial q' (a (q' * Module.finrank F L))).coeff q := by
              simpa only [Polynomial.lcoeff_apply] using
                map_sum (Polynomial.lcoeff F q)
                  (fun q' => Polynomial.monomial q' (a (q' * Module.finrank F L)))
                  (Finset.range (skewNatDegree g / Module.finrank F L + 1))
            rw [hs, Finset.sum_eq_single q]
            · simp
            · intro q' _ hq'
              rw [Polynomial.coeff_monomial]
              exact Finsupp.single_eq_of_ne hq'.symm
            · intro h; exact absurd (Finset.mem_range.mpr hq) h
          rw [hpc, ha (q * Module.finrank F L)]
        · have hgt : skewNatDegree g < q * Module.finrank F L := by
            have hle : skewNatDegree g / Module.finrank F L + 1 ≤ q := Nat.le_of_not_lt hq
            have hdiv : skewNatDegree g <
                (skewNatDegree g / Module.finrank F L + 1) * Module.finrank F L := by
              have h1 := Nat.div_add_mod (skewNatDegree g) (Module.finrank F L)
              have h2 := Nat.mod_lt (skewNatDegree g) hn
              nlinarith
            have hmul := Nat.mul_le_mul_right (Module.finrank F L) hle
            omega
          rw [coeff_eq_zero_of_skewNatDegree_lt hgt]
          have hpc : p.coeff q = 0 := by
            dsimp only [p]
            have hs : (∑ q' ∈ Finset.range (skewNatDegree g / Module.finrank F L + 1),
                Polynomial.monomial q' (a (q' * Module.finrank F L))).coeff q =
                ∑ q' ∈ Finset.range (skewNatDegree g / Module.finrank F L + 1),
                  (Polynomial.monomial q' (a (q' * Module.finrank F L))).coeff q := by
              simpa only [Polynomial.lcoeff_apply] using
                map_sum (Polynomial.lcoeff F q)
                  (fun q' => Polynomial.monomial q' (a (q' * Module.finrank F L)))
                  (Finset.range (skewNatDegree g / Module.finrank F L + 1))
            rw [hs]
            refine Finset.sum_eq_zero fun q' hq' => ?_
            rw [Polynomial.coeff_monomial]
            exact Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hq'; omega)
          rw [hpc, map_zero]
      · simp only [hk, ↓reduceIte]
        symm
        by_contra hne
        have hdiv := hdvd (q * Module.finrank F L + k.1) hne
        have hrem : (q * Module.finrank F L + k.1) % Module.finrank F L = 0 :=
          Nat.mod_eq_zero_of_dvd hdiv
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2] at hrem
        exact hk (Fin.ext hrem.symm)
    rw [Algebra.mem_bot]
    have hd' : algebraMap F[X] (RatFunc F) d ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr hd
    refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) d, ?_⟩
    apply smul_right_injective (SkewFrac F L) hd'
    dsimp only
    rw [hg, ← hpg, toSkewFrac_tauPowAlgHom, Algebra.smul_def, ← map_mul,
      mul_div_cancel₀ _ hd']

end SkewFracConstruction

section CayleyHamiltonAndSubalgebras

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

omit [FiniteDimensional F L] in
/-- Scalar multiplication by `embedAtoLPoly F L a` on `SkewTauMod φ` equals right multiplication by
`φ(a)`. -/
theorem smul_embedAtoLPoly_val (φ : DrinfeldModule F L γ r) (a : F[X]) (v : SkewTauMod φ) :
    (embedAtoLPoly F L a • v).val = v.val * φ.toAlgHom a := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, add_smul, SkewTauMod.val_add, ihp, ihq, map_add, mul_add]
  | monomial k c =>
    have hmap : embedAtoLPoly F L (Polynomial.monomial k c) =
        Polynomial.monomial k (algebraMap F L c) := by
      rw [embedAtoLPoly_apply, Polynomial.map_monomial]
    rw [hmap, SkewTauMod.val_smul_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes, ← φ.phiX_eq,
      ← OreExtension.algebraMap_apply (σ := FiniteField.frobeniusAlgHom F L) (δ := 0)]
    have hc : algebraMap F (SkewRing F L) c * v.val = v.val * algebraMap F (SkewRing F L) c :=
      Algebra.commutes c v.val
    rw [hc, mul_assoc]

omit [FiniteDimensional F L] in
theorem endoSkewMod_pow_apply_val (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (t : ℕ)
    (v : SkewTauMod φ) :
    ((endoSkewMod φ u ^ t) v).val = v.val * u.1 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, endoSkewMod_apply_val, ih, pow_succ, mul_assoc]

/-- **Cayley–Hamilton for `crysCharpolyA`** (`main.tex:368`): every endomorphism `u ∈ End_L(φ)`
satisfies `∑_{t=0}^r φ(a_t) u^t = 0` where `a_t = (crysCharpolyA φ u).coeff t`. -/
theorem eval_crysCharpolyA_eq_zero (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    ∑ t ∈ Finset.range (r + 1),
      φ.toAlgHom ((crysCharpolyA φ u).coeff t) * u.1 ^ t = 0 := by
  have hch : Polynomial.aeval (endoMatrix φ u) (charpolyLPoly φ u) = 0 := by
    rw [charpolyLPoly_eq]
    exact Matrix.aeval_self_charpoly (endoMatrix φ u)
  have hlin : Polynomial.aeval (endoSkewMod φ u) (charpolyLPoly φ u) = 0 := by
    let hbm := LinearMap.toMatrixAlgEquiv (canonicalBasisSkew φ)
    apply hbm.injective
    rw [map_zero]
    change hbm.toAlgHom (Polynomial.aeval (endoSkewMod φ u) (charpolyLPoly φ u)) = 0
    rw [← Polynomial.aeval_algHom_apply hbm.toAlgHom]
    have hmat_eq : hbm.toAlgHom (endoSkewMod φ u) = endoMatrix φ u := by
      apply Matrix.ext; intro i j
      rw [endoMatrix_apply]
      change LinearMap.toMatrix (canonicalBasisSkew φ) (canonicalBasisSkew φ) (endoSkewMod φ u) i j
        = _
      rw [LinearMap.toMatrix_apply, canonicalBasisSkew_apply]
    rw [hmat_eq]
    exact hch
  have htau0 : (Polynomial.aeval (endoSkewMod φ u) (charpolyLPoly φ u)
      (tauBasisElem φ ⟨0, φ.rank_pos⟩)).val = 0 := by
    rw [hlin, LinearMap.zero_apply, SkewTauMod.val_zero]
  have hdeg : (charpolyLPoly φ u).natDegree = r := by
    rw [← map_crysCharpolyA, Polynomial.natDegree_map_eq_of_injective
      (embedAtoLPoly_injective (F := F) (L := L)), crysCharpolyA_natDegree]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le), LinearMap.sum_apply] at htau0
  simp only [LinearMap.smul_apply, SkewTauMod.val_finsetSum] at htau0
  have hterm : ∀ t ∈ Finset.range (r + 1),
      ((charpolyLPoly φ u).coeff t • (endoSkewMod φ u ^ t) (tauBasisElem φ ⟨0, φ.rank_pos⟩)).val =
        tau * (φ.toAlgHom ((crysCharpolyA φ u).coeff t) * u.1 ^ t) := by
    intro t _
    rw [← map_crysCharpolyA φ u, Polynomial.coeff_map]
    change (embedAtoLPoly F L ((crysCharpolyA φ u).coeff t) •
      (endoSkewMod φ u ^ t) (tauBasisElem φ ⟨0, φ.rank_pos⟩)).val = _
    rw [smul_embedAtoLPoly_val, endoSkewMod_pow_apply_val, tauBasisElem_val, zero_add, pow_one]
    have hcomm : u.1 ^ t * φ.toAlgHom ((crysCharpolyA φ u).coeff t) =
        φ.toAlgHom ((crysCharpolyA φ u).coeff t) * u.1 ^ t :=
      Commute.pow_left ((mem_drinfeldEnd_iff φ u.1).mp u.2 ((crysCharpolyA φ u).coeff t)) t
    rw [mul_assoc, hcomm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at htau0
  have htau_ne : (tau : SkewRing F L) ≠ 0 := by
    intro h
    have hd : skewNatDegree (tau : SkewRing F L) = 1 := by
      simpa only [pow_one] using skewNatDegree_tau_pow (F := F) (L := L) 1
    rw [h, skewNatDegree_zero] at hd
    exact Nat.zero_ne_one hd
  exact (mul_eq_zero.mp htau0).resolve_left htau_ne

private theorem embedK_helper_div_eq (φ : DrinfeldModule F L γ r) (a b c d : F[X])
    (hb : b ≠ 0) (hd : d ≠ 0) (heq : a * d = c * b) :
    let f : F[X] →ₐ[F] SkewFrac F L := (toSkewFrac F L).comp φ.toAlgHom
    f a * (f b)⁻¹ = f c * (f d)⁻¹ := by
  intro f
  have hfinj : Function.Injective f := (toSkewFrac_injective F L).comp φ.toAlgHom_injective
  have hfb : f b ≠ 0 := (map_ne_zero_iff f hfinj).mpr hb
  have hfd : f d ≠ 0 := (map_ne_zero_iff f hfinj).mpr hd
  have hcomm : ∀ p q : F[X], f p * f q = f q * f p := fun p q => by
    rw [← map_mul, mul_comm, map_mul]
  have hcomm_inv : ∀ p q : F[X], f p * (f q)⁻¹ = (f q)⁻¹ * f p := fun p q => by
    by_cases hq : q = 0
    · simp [hq]
    · have hfq : f q ≠ 0 := (map_ne_zero_iff f hfinj).mpr hq
      calc f p * (f q)⁻¹ = (f q)⁻¹ * (f q * f p) * (f q)⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel₀ hfq, one_mul]
        _ = (f q)⁻¹ * (f p * f q) * (f q)⁻¹ := by rw [hcomm q p]
        _ = (f q)⁻¹ * f p := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hfq, mul_one]
  have h1 : f a * f d = f c * f b := by rw [← map_mul, ← map_mul, heq]
  calc f a * (f b)⁻¹ = f a * f d * (f d)⁻¹ * (f b)⁻¹ := by
        rw [mul_assoc (f a), mul_inv_cancel₀ hfd, mul_one]
    _ = f c * (f b * (f d)⁻¹) * (f b)⁻¹ := by rw [h1]; simp only [mul_assoc]
    _ = f c * ((f d)⁻¹ * f b) * (f b)⁻¹ := by rw [hcomm_inv b d]
    _ = f c * (f d)⁻¹ := by rw [mul_assoc (f c), mul_assoc (f d)⁻¹, mul_inv_cancel₀ hfb, mul_one]

/-- Embedding `K = RatFunc F ↪ SkewFrac F L` sending `x ↦ φ_x` (`main.tex:349-351`). -/
def embedK (φ : DrinfeldModule F L γ r) : RatFunc F →ₐ[F] SkewFrac F L where
  toFun k := toSkewFrac F L (φ.toAlgHom k.num) * (toSkewFrac F L (φ.toAlgHom k.denom))⁻¹
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    let f : F[X] →ₐ[F] SkewFrac F L := (toSkewFrac F L).comp φ.toAlgHom
    have hfinj : Function.Injective f := (toSkewFrac_injective F L).comp φ.toAlgHom_injective
    have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hdxy : (x + y).denom ≠ 0 := RatFunc.denom_ne_zero (x + y)
    have hfx : f x.denom ≠ 0 := (map_ne_zero_iff f hfinj).mpr hdx
    have hfy : f y.denom ≠ 0 := (map_ne_zero_iff f hfinj).mpr hdy
    have hcomm : ∀ p q : F[X], f p * f q = f q * f p := fun p q => by
      rw [← map_mul, mul_comm, map_mul]
    have hcomm_inv : ∀ p q : F[X], f p * (f q)⁻¹ = (f q)⁻¹ * f p := fun p q => by
      by_cases hq : q = 0
      · simp [hq]
      · have hfq : f q ≠ 0 := (map_ne_zero_iff f hfinj).mpr hq
        calc f p * (f q)⁻¹ = (f q)⁻¹ * (f q * f p) * (f q)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hfq, one_mul]
          _ = (f q)⁻¹ * (f p * f q) * (f q)⁻¹ := by rw [hcomm q p]
          _ = (f q)⁻¹ * f p := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hfq, mul_one]
    change f (x + y).num * (f (x + y).denom)⁻¹ = f x.num * (f x.denom)⁻¹ + f y.num * (f y.denom)⁻¹
    rw [embedK_helper_div_eq φ (x + y).num (x + y).denom
      (x.num * y.denom + x.denom * y.num) (x.denom * y.denom)
      hdxy (mul_ne_zero hdx hdy) (RatFunc.num_denom_add x y)]
    change f (x.num * y.denom + x.denom * y.num) * (f (x.denom * y.denom))⁻¹ = _
    rw [map_add, map_mul, map_mul, map_mul, mul_inv_rev, add_mul]
    congr 1
    · calc f x.num * f y.denom * ((f y.denom)⁻¹ * (f x.denom)⁻¹)
          = f x.num * (f y.denom * (f y.denom)⁻¹) * (f x.denom)⁻¹ := by simp only [mul_assoc]
        _ = f x.num * (f x.denom)⁻¹ := by rw [mul_inv_cancel₀ hfy, mul_one]
    · calc f x.denom * f y.num * ((f y.denom)⁻¹ * (f x.denom)⁻¹)
          = f y.num * (f x.denom * (f y.denom)⁻¹) * (f x.denom)⁻¹ := by
            rw [hcomm x.denom y.num]; simp only [mul_assoc]
        _ = f y.num * ((f y.denom)⁻¹ * f x.denom) * (f x.denom)⁻¹ := by rw [hcomm_inv]
        _ = f y.num * (f y.denom)⁻¹ := by
            rw [mul_assoc (f y.num), mul_assoc (f y.denom)⁻¹, mul_inv_cancel₀ hfx, mul_one]
  map_mul' x y := by
    let f : F[X] →ₐ[F] SkewFrac F L := (toSkewFrac F L).comp φ.toAlgHom
    have hfinj : Function.Injective f := (toSkewFrac_injective F L).comp φ.toAlgHom_injective
    have hdx : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hdy : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hdxy : (x * y).denom ≠ 0 := RatFunc.denom_ne_zero (x * y)
    have hcomm : ∀ p q : F[X], f p * f q = f q * f p := fun p q => by
      rw [← map_mul, mul_comm, map_mul]
    have hcomm_inv : ∀ p q : F[X], f p * (f q)⁻¹ = (f q)⁻¹ * f p := fun p q => by
      by_cases hq : q = 0
      · simp [hq]
      · have hfq : f q ≠ 0 := (map_ne_zero_iff f hfinj).mpr hq
        calc f p * (f q)⁻¹ = (f q)⁻¹ * (f q * f p) * (f q)⁻¹ := by
              rw [← mul_assoc, inv_mul_cancel₀ hfq, one_mul]
          _ = (f q)⁻¹ * (f p * f q) * (f q)⁻¹ := by rw [hcomm q p]
          _ = (f q)⁻¹ * f p := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hfq, mul_one]
    change f (x * y).num * (f (x * y).denom)⁻¹ =
      (f x.num * (f x.denom)⁻¹) * (f y.num * (f y.denom)⁻¹)
    rw [embedK_helper_div_eq φ (x * y).num (x * y).denom
      (x.num * y.num) (x.denom * y.denom)
      hdxy (mul_ne_zero hdx hdy) (RatFunc.num_denom_mul x y)]
    change f (x.num * y.num) * (f (x.denom * y.denom))⁻¹ = _
    rw [map_mul, map_mul, mul_inv_rev]
    calc f x.num * f y.num * ((f y.denom)⁻¹ * (f x.denom)⁻¹)
        = f x.num * (f y.num * ((f y.denom)⁻¹ * (f x.denom)⁻¹)) := by simp only [mul_assoc]
      _ = f x.num * ((f y.num * (f x.denom)⁻¹) * (f y.denom)⁻¹) := by
          rw [← mul_inv_rev, hcomm x.denom y.denom, mul_inv_rev]; simp only [mul_assoc]
      _ = f x.num * (((f x.denom)⁻¹ * f y.num) * (f y.denom)⁻¹) := by rw [hcomm_inv]
      _ = f x.num * (f x.denom)⁻¹ * (f y.num * (f y.denom)⁻¹) := by simp only [mul_assoc]
  commutes' c := by
    change toSkewFrac F L (φ.toAlgHom (RatFunc.C c).num) *
      (toSkewFrac F L (φ.toAlgHom (RatFunc.C c).denom))⁻¹ = _
    rw [RatFunc.num_C, RatFunc.denom_C, map_one, map_one, inv_one, mul_one,
      ← Polynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]

theorem embedK_algebraMap_poly (φ : DrinfeldModule F L γ r) (p : F[X]) :
    embedK φ (algebraMap F[X] (RatFunc F) p) = toSkewFrac F L (φ.toAlgHom p) := by
  change toSkewFrac F L (φ.toAlgHom (algebraMap F[X] (RatFunc F) p).num) *
    (toSkewFrac F L (φ.toAlgHom (algebraMap F[X] (RatFunc F) p).denom))⁻¹ = _
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, map_one, inv_one, mul_one]

theorem embedK_injective (φ : DrinfeldModule F L γ r) : Function.Injective (embedK φ) :=
  (embedK φ).toRingHom.injective

/-- The commutative field `F_sub = Z_0(φ_x) ⊆ L(τ)` generated over `Z_0 = F(τ^n)` by `φ_x`. -/
def FSub (φ : DrinfeldModule F L γ r) : Subalgebra (RatFunc F) (SkewFrac F L) :=
  Algebra.adjoin (RatFunc F) {toSkewFrac F L φ.phiX}

private theorem fSub_mul_comm (φ : DrinfeldModule F L γ r) (x y : FSub φ) : x * y = y * x := by
  apply Subtype.ext
  have h1 : ∀ z ∈ FSub φ, z * toSkewFrac F L φ.phiX = toSkewFrac F L φ.phiX * z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff] at ha; subst ha; rfl
    | algebraMap c =>
      exact Algebra.commutes c _
    | add a b _ _ iha ihb =>
      rw [add_mul, mul_add, iha, ihb]
    | mul a b _ _ iha ihb =>
      calc a * b * toSkewFrac F L φ.phiX = a * (b * toSkewFrac F L φ.phiX) := mul_assoc _ _ _
        _ = a * (toSkewFrac F L φ.phiX * b) := by rw [ihb]
        _ = a * toSkewFrac F L φ.phiX * b := (mul_assoc _ _ _).symm
        _ = toSkewFrac F L φ.phiX * a * b := by rw [iha]
        _ = toSkewFrac F L φ.phiX * (a * b) := mul_assoc _ _ _
  have h2 : ∀ z ∈ FSub φ, x.1 * z = z * x.1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff] at ha; subst ha
      exact h1 x.1 x.2
    | algebraMap c =>
      exact (Algebra.commutes c x.1).symm
    | add a b _ _ iha ihb =>
      rw [mul_add, add_mul, iha, ihb]
    | mul a b _ _ iha ihb =>
      calc x.1 * (a * b) = x.1 * a * b := (mul_assoc _ _ _).symm
        _ = a * x.1 * b := by rw [iha]
        _ = a * (x.1 * b) := mul_assoc _ _ _
        _ = a * (b * x.1) := by rw [ihb]
        _ = a * b * x.1 := (mul_assoc _ _ _).symm
  exact h2 y.1 y.2

instance instIsMulCommutativeFSub (φ : DrinfeldModule F L γ r) :
    IsMulCommutative (FSub φ) :=
  ⟨⟨fSub_mul_comm φ⟩⟩

instance instNoZeroDivisorsFSub (φ : DrinfeldModule F L γ r) : NoZeroDivisors (FSub φ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    rcases mul_eq_zero.mp (congrArg Subtype.val h) with ha | hb
    · left; exact Subtype.ext ha
    · right; exact Subtype.ext hb

/-- `FSub φ` is a field (finite-dimensional commutative domain over `RatFunc F`). -/
theorem isField_fSub (φ : DrinfeldModule F L γ r) : IsField (FSub φ) := by
  let _ : DivisionRing (FSub φ) := divisionRingOfFiniteDim (K := RatFunc F) (D := FSub φ)
  exact
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := fSub_mul_comm φ
      mul_inv_cancel := fun {a} ha => ⟨a⁻¹, mul_inv_cancel₀ ha⟩ }

theorem fSub_inv_mem (φ : DrinfeldModule F L γ r) {x : SkewFrac F L} (hx : x ∈ FSub φ) :
    x⁻¹ ∈ FSub φ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  · let u : FSub φ := ⟨x, hx⟩
    have hu : u ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    obtain ⟨v, hv⟩ := (isField_fSub φ).mul_inv_cancel hu
    have hmul : x * v.1 = 1 := congrArg Subtype.val hv
    have heq : x⁻¹ = v.1 := by
      calc x⁻¹ = x⁻¹ * (x * v.1) := by rw [hmul, mul_one]
        _ = (x⁻¹ * x) * v.1 := (mul_assoc _ _ _).symm
        _ = v.1 := by rw [inv_mul_cancel₀ h0, one_mul]
    rw [heq]
    exact v.2

theorem toSkewFrac_phi_mem_fSub (φ : DrinfeldModule F L γ r) (p : F[X]) :
    toSkewFrac F L (φ.toAlgHom p) ∈ FSub φ := by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [map_add, map_add]
    exact Subalgebra.add_mem _ iha ihb
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      ← Polynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, ← φ.phiX_eq]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ k)
    · rw [IsScalarTower.algebraMap_apply F (RatFunc F) (SkewFrac F L)]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin (Set.mem_singleton _)

theorem embedK_mem_fSub (φ : DrinfeldModule F L γ r) (k : RatFunc F) :
    embedK φ k ∈ FSub φ :=
  Subalgebra.mul_mem _ (toSkewFrac_phi_mem_fSub φ k.num)
    (fSub_inv_mem φ (toSkewFrac_phi_mem_fSub φ k.denom))

/-- The embedding `K = RatFunc F ↪ FSub φ`. -/
def embedKtoFSub (φ : DrinfeldModule F L γ r) : RatFunc F →ₐ[F] FSub φ where
  toFun k := ⟨embedK φ k, embedK_mem_fSub φ k⟩
  map_one' := Subtype.ext (map_one (embedK φ))
  map_mul' x y := Subtype.ext (map_mul (embedK φ) x y)
  map_zero' := Subtype.ext (map_zero (embedK φ))
  map_add' x y := Subtype.ext (map_add (embedK φ) x y)
  commutes' c := Subtype.ext (AlgHom.commutes (embedK φ) c)

/-- Underlying value of `embedKtoFSub φ k` in `L(τ)`. -/
theorem embedKtoFSub_val (φ : DrinfeldModule F L γ r) (k : RatFunc F) :
    (embedKtoFSub φ k).1 = embedK φ k := by rfl

/-- Every `algebraMap F[X] (RatFunc F) d` (`d ≠ 0`) has its inverse in the `K`-span of
`{1, τ^n, …, τ^{(r-1)n}}` inside `SkewFrac F L`. -/
theorem exists_inv_denom_eq_sum_frob_pow (φ : DrinfeldModule F L γ r) {d : F[X]} (hd : d ≠ 0) :
    ∃ c : Fin r → RatFunc F,
      (algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) d))⁻¹ =
        ∑ j : Fin r, toSkewFrac F L (tau ^ (j.1 * Module.finrank F L)) * embedK φ (c j) := by
  let _ : Algebra (RatFunc F) (FSub φ) :=
    RingHom.toAlgebra' (embedKtoFSub φ).toRingHom fun _ _ => fSub_mul_comm φ _ _
  let t₀ : FSub φ := ⟨algebraMap (RatFunc F) (SkewFrac F L) RatFunc.X,
    Subalgebra.algebraMap_mem _ _⟩
  let Kspan : Submodule (RatFunc F) (FSub φ) :=
    Submodule.span (RatFunc F) (Set.range fun j : Fin r => t₀ ^ j.1)
  have ht0_val : ∀ m : ℕ, (t₀ ^ m).1 = toSkewFrac F L (tau ^ (m * Module.finrank F L)) := by
    intro m
    have h1 : t₀.1 = toSkewFrac F L (tau ^ Module.finrank F L) := by
      have hx : tauPowAlgHom F L Polynomial.X = tau ^ Module.finrank F L := by
        simp [tauPowAlgHom]
      have := toSkewFrac_tauPowAlgHom F L Polynomial.X
      rw [hx, RatFunc.algebraMap_X] at this
      exact this.symm
    change t₀.1 ^ m = _
    rw [h1, ← map_pow, ← pow_mul, mul_comm]
  have ht0_r : t₀ ^ r ∈ Kspan := by
    have hch := congrArg (toSkewFrac F L) (eval_crysCharpolyA_eq_zero φ (frobEnd φ))
    rw [map_sum, map_zero, Finset.sum_range_succ] at hch
    have hcoeff_r : (crysCharpolyA φ (frobEnd φ)).coeff r = 1 := by
      have hmon := crysCharpolyA_monic φ (frobEnd φ)
      rw [Polynomial.Monic, Polynomial.leadingCoeff, crysCharpolyA_natDegree] at hmon
      exact hmon
    rw [hcoeff_r, map_one, one_mul, map_pow] at hch
    have hfrob_eq : toSkewFrac F L (frobEnd φ).1 = t₀.1 := by
      rw [frobEnd_val]
      have hx : tauPowAlgHom F L Polynomial.X = tau ^ Module.finrank F L := by
        simp [tauPowAlgHom]
      have := toSkewFrac_tauPowAlgHom F L Polynomial.X
      rw [hx, RatFunc.algebraMap_X] at this
      exact this
    rw [hfrob_eq] at hch
    have heq : t₀ ^ r =
        ∑ j : Fin r,
          (-algebraMap F[X] (RatFunc F) ((crysCharpolyA φ (frobEnd φ)).coeff j.1)) •
            t₀ ^ j.1 := by
      apply Subtype.ext
      have hsub : t₀.1 ^ r = -∑ i ∈ Finset.range r,
          toSkewFrac F L (φ.toAlgHom ((crysCharpolyA φ (frobEnd φ)).coeff i) *
            (frobEnd φ).1 ^ i) := eq_neg_of_add_eq_zero_right hch
      have hsum_val : (∑ j : Fin r,
          (-algebraMap F[X] (RatFunc F) ((crysCharpolyA φ (frobEnd φ)).coeff j.1)) • t₀ ^ j.1).1 =
          ∑ j : Fin r, ((-algebraMap F[X] (RatFunc F)
            ((crysCharpolyA φ (frobEnd φ)).coeff j.1)) • t₀ ^ j.1).1 :=
        map_sum (FSub φ).val _ _
      rw [SubmonoidClass.coe_pow, hsub, ← Fin.sum_univ_eq_sum_range, hsum_val,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change -(toSkewFrac F L (φ.toAlgHom ((crysCharpolyA φ (frobEnd φ)).coeff j.1) *
        (frobEnd φ).1 ^ j.1)) =
        embedK φ (-algebraMap F[X] (RatFunc F) ((crysCharpolyA φ (frobEnd φ)).coeff j.1)) *
          t₀.1 ^ j.1
      rw [map_mul, map_pow, hfrob_eq, map_neg, embedK_algebraMap_poly, neg_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hpow_mem : ∀ m : ℕ, t₀ ^ m ∈ Kspan := by
    intro m
    induction m with
    | zero =>
      have : (1 : FSub φ) = t₀ ^ (⟨0, φ.rank_pos⟩ : Fin r).1 := by simp
      rw [pow_zero, this]
      exact Submodule.subset_span ⟨⟨0, φ.rank_pos⟩, rfl⟩
    | succ m ih =>
      have hmul_t0 : ∀ x ∈ Kspan, x * t₀ ∈ Kspan := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
        rintro _ ⟨j, rfl⟩
        rw [← pow_succ]
        by_cases hj : j.1 + 1 < r
        · exact Submodule.subset_span ⟨⟨j.1 + 1, hj⟩, rfl⟩
        · have hjr : j.1 + 1 = r := by omega
          rw [hjr]
          exact ht0_r
      rw [pow_succ]
      exact hmul_t0 _ ih
  have hmul_mem : ∀ x ∈ Kspan, ∀ y ∈ Kspan, x * y ∈ Kspan := by
    intro x hx y hy
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨j, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨i, rfl⟩
    rw [← pow_add]
    exact hpow_mem _
  let d_el : FSub φ := ⟨algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) d),
    Subalgebra.algebraMap_mem _ _⟩
  have hd_mem : d_el ∈ Kspan := by
    have hp : ∀ p : F[X],
        (⟨algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) p),
          Subalgebra.algebraMap_mem _ _⟩ : FSub φ) ∈ Kspan := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b iha ihb =>
        have : (⟨algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) (a + b)),
            Subalgebra.algebraMap_mem _ _⟩ : FSub φ) =
          ⟨algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) a),
            Subalgebra.algebraMap_mem _ _⟩ +
          ⟨algebraMap (RatFunc F) (SkewFrac F L) (algebraMap F[X] (RatFunc F) b),
            Subalgebra.algebraMap_mem _ _⟩ := Subtype.ext (by simp)
        rw [this]; exact Submodule.add_mem _ iha ihb
      | monomial k c =>
        have : (⟨algebraMap (RatFunc F) (SkewFrac F L)
            (algebraMap F[X] (RatFunc F) (Polynomial.monomial k c)),
            Subalgebra.algebraMap_mem _ _⟩ : FSub φ) =
          (RatFunc.C c) • t₀ ^ k := by
          apply Subtype.ext
          change algebraMap (RatFunc F) (SkewFrac F L)
              (algebraMap F[X] (RatFunc F) (Polynomial.monomial k c)) =
            embedK φ (RatFunc.C c) * t₀.1 ^ k
          rw [RatFunc.algebraMap_monomial, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
            AlgHom.commutes (embedK φ),
            IsScalarTower.algebraMap_apply F (RatFunc F) (SkewFrac F L)]
        rw [this]
        exact Submodule.smul_mem _ _ (hpow_mem k)
    exact hp d
  have hd_ne : d_el ≠ 0 := by
    intro hz
    have hval := congrArg Subtype.val hz
    have h0 : algebraMap F[X] (RatFunc F) d = 0 :=
      (algebraMap (RatFunc F) (SkewFrac F L)).injective (hval.trans (map_zero _).symm)
    exact hd (RatFunc.algebraMap_injective F (h0.trans (map_zero _).symm))
  have hfin : Module.Finite (RatFunc F) Kspan :=
    Module.Finite.span_of_finite (RatFunc F) (Set.finite_range _)
  let mulD : Kspan →ₗ[RatFunc F] Kspan :=
    { toFun := fun x => ⟨d_el * x.1, hmul_mem d_el hd_mem x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add d_el x.1 y.1)
      map_smul' := fun k x => Subtype.ext (mul_smul_comm k d_el x.1) }
  have hinj : Function.Injective mulD := fun x y hxy => by
    apply Subtype.ext
    exact mul_left_cancel₀ hd_ne (congrArg Subtype.val hxy)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have h1mem : (1 : FSub φ) ∈ Kspan := by simpa using hpow_mem 0
  obtain ⟨⟨inv_el, hinv_mem⟩, hinv_eq⟩ := hsurj ⟨1, h1mem⟩
  have hinv_val : inv_el.1 = d_el.1⁻¹ := by
    have hmul : d_el.1 * inv_el.1 = 1 := congrArg (fun x => x.1.1) hinv_eq
    have hd1 : d_el.1 ≠ 0 := fun h => hd_ne (Subtype.ext h)
    calc inv_el.1 = d_el.1⁻¹ * (d_el.1 * inv_el.1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
      _ = d_el.1⁻¹ := by rw [hmul, mul_one]
  rw [Submodule.mem_span_range_iff_exists_fun] at hinv_mem
  obtain ⟨c, hc⟩ := hinv_mem
  refine ⟨c, ?_⟩
  rw [← hinv_val, ← hc]
  have hsum_val : (∑ j : Fin r, c j • t₀ ^ j.1).1 = ∑ j : Fin r, (c j • t₀ ^ j.1).1 :=
    map_sum (FSub φ).val _ _
  rw [hsum_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  change embedK φ (c j) * (t₀ ^ j.1).1 = _
  rw [ht0_val j.1]
  have halg : toSkewFrac F L (tau ^ (j.1 * Module.finrank F L)) =
      algebraMap (RatFunc F) (SkewFrac F L)
        (algebraMap F[X] (RatFunc F) (Polynomial.X ^ j.1)) := by
    rw [← toSkewFrac_tauPowAlgHom, tauPowAlgHom, map_pow (Polynomial.aeval _), Polynomial.aeval_X,
      ← pow_mul, mul_comm]
  rw [halg]
  exact (Algebra.commutes _ _).symm

/-- The endomorphism division algebra `End_L^0(φ) = Cent_{L(τ)}(φ_x)` (`main.tex:351-353`). -/
abbrev End0 (φ : DrinfeldModule F L γ r) : Subalgebra (RatFunc F) (SkewFrac F L) :=
  Subalgebra.centralizer (RatFunc F) (FSub φ : Set (SkewFrac F L))

instance instNoZeroDivisorsEnd0 (φ : DrinfeldModule F L γ r) : NoZeroDivisors (End0 φ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    rcases mul_eq_zero.mp (congrArg Subtype.val h) with ha | hb
    · left; exact Subtype.ext ha
    · right; exact Subtype.ext hb

instance instDivisionRingEnd0 (φ : DrinfeldModule F L γ r) : DivisionRing (End0 φ) :=
  divisionRingOfFiniteDim (K := RatFunc F) (D := End0 φ)

/-- `End0 φ` is literally the centralizer of `φ_x` in `L(τ)`. -/
theorem mem_end0_iff_comm_phiX (φ : DrinfeldModule F L γ r) (z : SkewFrac F L) :
    z ∈ End0 φ ↔ z * toSkewFrac F L φ.phiX = toSkewFrac F L φ.phiX * z := by
  constructor
  · intro hz
    exact (hz (toSkewFrac F L φ.phiX) (Algebra.subset_adjoin (Set.mem_singleton _))).symm
  · intro hcomm a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx; subst hx; exact hcomm.symm
    | algebraMap c =>
      exact Algebra.commutes c z
    | add x y _ _ ihx ihy =>
      rw [add_mul, mul_add, ihx, ihy]
    | mul x y _ _ ihx ihy =>
      calc x * y * z = x * (y * z) := mul_assoc _ _ _
        _ = x * (z * y) := by rw [ihy]
        _ = x * z * y := (mul_assoc _ _ _).symm
        _ = z * x * y := by rw [ihx]
        _ = z * (x * y) := mul_assoc _ _ _

/-- Canonical ring embedding `End_L(φ) ↪ End_L^0(φ)`. -/
def endToEnd0 (φ : DrinfeldModule F L γ r) : DrinfeldEnd φ →+* End0 φ where
  toFun u := ⟨toSkewFrac F L u.1, (mem_end0_iff_comm_phiX φ _).mpr (by
    rw [← map_mul, ← map_mul, (mem_drinfeldEnd_iff_comm_phiX φ u.1).mp u.2])⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Underlying value of `endToEnd0 φ u` in `L(τ)`. -/
theorem endToEnd0_val (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    (endToEnd0 φ u).1 = toSkewFrac F L u.1 := by rfl

open scoped IsMulCommutative in
/-- `End_L^0(φ)` is a central simple (division) algebra over `FSub φ` via TauCeti's double
centralizer theorem (`Subalgebra.isCentral_centralizer`). -/
theorem isCentral_fSub_end0 (φ : DrinfeldModule F L γ r) :
    Algebra.IsCentral (FSub φ) (End0 φ) := by
  have : IsSimpleRing (FSub φ) := (isSimpleRing_iff_isField (FSub φ)).2 (isField_fSub φ)
  exact Subalgebra.isCentral_centralizer (FSub φ)

/-- Centralizer dimension formula: `[FSub φ : Z_0] * [End0 φ : Z_0] = n^2`
(`TauCeti.finrank_mul_finrank_centralizer_of_isField`). -/
theorem finrank_fSub_mul_finrank_end0 (φ : DrinfeldModule F L γ r) :
    Module.finrank (RatFunc F) (FSub φ) * Module.finrank (RatFunc F) (End0 φ) =
      Module.finrank F L * Module.finrank F L := by
  rw [← finrank_skewFrac F L]
  exact TauCeti.finrank_mul_finrank_centralizer_of_isField (FSub φ) (isField_fSub φ)

end CayleyHamiltonAndSubalgebras

end Papers.arxiv_2302_08611
