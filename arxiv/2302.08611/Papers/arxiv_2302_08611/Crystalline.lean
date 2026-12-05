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

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2302_08611.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Crystalline Cohomology of Drinfeld Modules and Gekeler's Canonical Basis

This module formalizes Section 4.1 (`main.tex:662-732`) and the skew-polynomial reformulation in
Section 5 (`main.tex:814-833`) of Musleh and Schost (`arXiv:2302.08611`):

* The ideal `I = (y - γ_x) ⊂ L[y]`, truncated rings `W_k = L[y]/I^k`, `I`-adic completion
  `W = AdicCompletion I L[y]`, and canonical maps `π_k : W → W_k`, `ι_k : F[x] → W_k`, and
  `ι : F[x] → W`.
* **Definition 3** (`main.tex:679-683`): the `L[y]`-module `DrinfeldDerivation φ` (`D(φ, L)`).
* The `L[y]`-module isomorphism `D(φ, L) ≃ₗ[L[y]] L{τ} τ` (`main.tex:817-824`) and Gekeler's
  canonical rank-`r` basis `(τ, …, τ^r)` (`main.tex:701-705`).
* Crystalline cohomology `H_crys(φ, L) = W ⊗_{L[y]} D(φ, L)` and precision-`k` cohomology
  `H_k(φ, L) = W_k ⊗_{L[y]} D(φ, L)`, together with the induced endomorphisms `u^*`, `u_k^*` and
  their characteristic polynomials.
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped TensorProduct

namespace Papers.arxiv_2302_08611

section EmbedAtoLPoly

/-- The canonical inclusion `F[x] → L[y]` sending `x ↦ y`. -/
def embedAtoLPoly (F L : Type*) [Field F] [Field L] [Algebra F L] : F[X] →ₐ[F] L[X] :=
  Polynomial.mapAlgHom (Algebra.ofId F L)

theorem embedAtoLPoly_apply (F L : Type*) [Field F] [Field L] [Algebra F L] (p : F[X]) :
    embedAtoLPoly F L p = p.map (algebraMap F L) := by
  rfl

end EmbedAtoLPoly

section CrysRings

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The ideal `I = (y - γ_x) ⊂ L[y]` (`main.tex:685-686`). -/
def crysIdeal (γ : F[X] →ₐ[F] L) : Ideal L[X] :=
  Ideal.span {Polynomial.X - Polynomial.C (γ Polynomial.X)}

/-- The truncated ring `W_k = L[y] / I^k` (`main.tex:687`). -/
abbrev TruncRing (γ : F[X] →ₐ[F] L) (k : ℕ) :=
  L[X] ⧸ (crysIdeal γ ^ k)

/-- The `I`-adic completion `W = lim← W_k ≅ L[[y - γ_x]]` (`main.tex:687-688`). -/
abbrev CrysRing (γ : F[X] →ₐ[F] L) :=
  AdicCompletion (crysIdeal γ) L[X]

@[simp]
theorem embedAtoLPoly_X : embedAtoLPoly F L Polynomial.X = Polynomial.X := by
  simp [embedAtoLPoly]

@[simp]
theorem embedAtoLPoly_C (a : F) :
    embedAtoLPoly F L (Polynomial.C a) = Polynomial.C (algebraMap F L a) := by
  simp [embedAtoLPoly]

theorem coeff_embedAtoLPoly (p : F[X]) (k : ℕ) :
    (embedAtoLPoly F L p).coeff k = algebraMap F L (p.coeff k) := by
  simp [embedAtoLPoly]

theorem embedAtoLPoly_injective : Function.Injective (embedAtoLPoly F L) := by
  intro p q h
  ext k
  have hk := congrArg (fun f : L[X] => f.coeff k) h
  simp only [coeff_embedAtoLPoly] at hk
  exact (algebraMap F L).injective hk

/-- The truncation projection `π_k : W →ₐ[L[y]] W_k` (`main.tex:689`). -/
def projW (γ : F[X] →ₐ[F] L) (k : ℕ) : CrysRing γ →ₐ[L[X]] TruncRing γ k :=
  AdicCompletion.evalₐ (crysIdeal γ) k

/-- The canonical map `ι_k : F[x] →ₐ[F] W_k` sending `x ↦ y mod I^k` (`main.tex:691-692`). -/
def iotaK (γ : F[X] →ₐ[F] L) (k : ℕ) : F[X] →ₐ[F] TruncRing γ k :=
  ((Ideal.Quotient.mkₐ L (crysIdeal γ ^ k)).restrictScalars F).comp (embedAtoLPoly F L)

/-- The canonical map `L[y] →ₐ[L[y]] W` into the `I`-adic completion. -/
def toCrysRing (γ : F[X] →ₐ[F] L) : L[X] →ₐ[L[X]] CrysRing γ :=
  Algebra.ofId L[X] (CrysRing γ)

/-- The canonical map `ι : F[x] →ₐ[F] W` commuting with every `π_k` (`main.tex:692-694`). -/
def iotaW (γ : F[X] →ₐ[F] L) : F[X] →ₐ[F] CrysRing γ :=
  ((toCrysRing γ).restrictScalars F).comp (embedAtoLPoly F L)

@[simp]
theorem projW_toCrysRing (γ : F[X] →ₐ[F] L) (k : ℕ) (p : L[X]) :
    projW γ k (toCrysRing γ p) = Ideal.Quotient.mk (crysIdeal γ ^ k) p := by
  simp [projW, toCrysRing]

/-- Commutativity `π_k ∘ ι = ι_k` (`main.tex:693, 743-748`). -/
@[simp]
theorem projW_iotaW (γ : F[X] →ₐ[F] L) (k : ℕ) (a : F[X]) :
    projW γ k (iotaW γ a) = iotaK γ k a := by
  simp [iotaW, iotaK]

theorem crysIdeal_pow_eq_span (γ : F[X] →ₐ[F] L) (k : ℕ) :
    crysIdeal γ ^ k = Ideal.span {(Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ k} := by
  rw [crysIdeal, Ideal.span_singleton_pow]

/-- The canonical map `L[y] → W` is injective (`I`-adic separatedness of `L[y]`). -/
theorem toCrysRing_injective (γ : F[X] →ₐ[F] L) : Function.Injective (toCrysRing γ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hmem : p ∈ crysIdeal γ ^ (p.natDegree + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← projW_toCrysRing γ (p.natDegree + 1) p, hp, map_zero]
  rw [crysIdeal_pow_eq_span, Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hlin : (Polynomial.X - Polynomial.C (γ Polynomial.X)).Monic :=
    Polynomial.monic_X_sub_C _
  have hpow_monic : ((Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ (p.natDegree + 1)).Monic :=
    hlin.pow _
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact hp0 hq
  have hdeg : p.natDegree =
      ((Polynomial.X - Polynomial.C (γ Polynomial.X)) ^ (p.natDegree + 1)).natDegree +
        q.natDegree := by
    conv_lhs => rw [hq]
    exact hpow_monic.natDegree_mul' hq0
  rw [hlin.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  omega

/-- The canonical homomorphism `ι : F[x] → W` is an inclusion (`main.tex:693`). -/
theorem iotaW_injective (γ : F[X] →ₐ[F] L) : Function.Injective (iotaW γ) :=
  (toCrysRing_injective γ).comp embedAtoLPoly_injective

theorem iotaW_toRingHom (γ : F[X] →ₐ[F] L) :
    (iotaW γ).toRingHom = (toCrysRing γ).toRingHom.comp (embedAtoLPoly F L).toRingHom := by
  rfl

theorem iotaK_toRingHom (γ : F[X] →ₐ[F] L) (k : ℕ) :
    (iotaK γ k).toRingHom =
      (Ideal.Quotient.mk (crysIdeal γ ^ k)).comp (embedAtoLPoly F L).toRingHom := by
  rfl

end CrysRings

section DerivationsAndBasis

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
variable {γ : F[X] →ₐ[F] L} {r : ℕ}

/-- Multiplication of a skew polynomial with zero constant term on the right preserves zero
constant term. -/
theorem coeff_zero_mul_of_coeff_zero {v w : SkewRing F L} (hv : v.coeff 0 = 0) :
    (v * w).coeff 0 = 0 := by
  rw [← OreExtension.sum_monomial_eq v, Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi0 : i ≠ 0 := by
    intro h
    subst h
    have hmem : v.coeff 0 ≠ 0 := by
      simpa only [OreExtension.coeff_def] using Finsupp.mem_support_iff.mp hi
    exact hmem hv
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
    coeff_tau_pow_mul_of_lt i w (Nat.pos_of_ne_zero hi0), mul_zero]

/-- The `L[y]`-module `L{τ} τ` associated to a Drinfeld module `φ` (`main.tex:818-824`), with
action `(c y^i) • v = c v φ_x^i`. -/
@[ext]
structure SkewTauMod (φ : DrinfeldModule F L γ r) where
  /-- The underlying skew polynomial in `L{τ}`. -/
  val : SkewRing F L
  /-- Vanishing of the constant coefficient (membership in `L{τ} τ`). -/
  coeff_zero : val.coeff 0 = 0

namespace SkewTauMod

variable {φ : DrinfeldModule F L γ r}

instance : Zero (SkewTauMod φ) :=
  ⟨⟨0, OreExtension.coeff_zero 0⟩⟩

instance : Add (SkewTauMod φ) :=
  ⟨fun v w => ⟨v.val + w.val, by rw [OreExtension.coeff_add, v.coeff_zero, w.coeff_zero, add_zero]⟩⟩

instance : Neg (SkewTauMod φ) :=
  ⟨fun v => ⟨-v.val, by rw [OreExtension.coeff_neg, v.coeff_zero, neg_zero]⟩⟩

instance : Sub (SkewTauMod φ) :=
  ⟨fun v w => ⟨v.val - w.val, by rw [OreExtension.coeff_sub, v.coeff_zero, w.coeff_zero, sub_zero]⟩⟩

instance : SMul ℕ (SkewTauMod φ) :=
  ⟨fun n v => ⟨n • v.val, by
    have h : (n • v.val).coeff 0 = n • v.val.coeff 0 := by
      rw [OreExtension.coeff_def, OreExtension.toFinsupp_nsmul, Finsupp.coe_smul, Pi.smul_apply,
        OreExtension.coeff_def]
    rw [h, v.coeff_zero, smul_zero]⟩⟩

instance : SMul ℤ (SkewTauMod φ) :=
  ⟨fun n v => ⟨n • v.val, by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [add_smul, one_smul, OreExtension.coeff_add, ih, v.coeff_zero, add_zero]
    | pred n ih =>
      rw [sub_smul, one_smul, OreExtension.coeff_sub, ih, v.coeff_zero, sub_zero]⟩⟩

@[simp] theorem val_zero : (0 : SkewTauMod φ).val = 0 := by rfl
@[simp] theorem val_add (v w : SkewTauMod φ) : (v + w).val = v.val + w.val := by rfl
@[simp] theorem val_neg (v : SkewTauMod φ) : (-v).val = -v.val := by rfl
@[simp] theorem val_sub (v w : SkewTauMod φ) : (v - w).val = v.val - w.val := by rfl

theorem val_injective : Function.Injective (val : SkewTauMod φ → SkewRing F L) :=
  fun _ _ h => SkewTauMod.ext h

instance : AddCommGroup (SkewTauMod φ) :=
  val_injective.addCommGroup val val_zero val_add val_neg val_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Action of `f ∈ L[y]` on `v ∈ L{τ} τ`: `(∑ c_i y^i) • v = ∑ c_i v φ_x^i`. -/
def smulPoly (f : L[X]) (v : SkewTauMod φ) : SkewTauMod φ where
  val := f.sum fun i c => OreExtension.C c * v.val * φ.phiX ^ i
  coeff_zero := by
    rw [Polynomial.sum_def, OreExtension.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc, OreExtension.coeff_C_mul, coeff_zero_mul_of_coeff_zero v.coeff_zero, mul_zero]

instance : SMul L[X] (SkewTauMod φ) := ⟨smulPoly⟩

theorem val_smul (f : L[X]) (v : SkewTauMod φ) :
    (f • v).val = f.sum fun i c => OreExtension.C c * v.val * φ.phiX ^ i := by
  rfl

@[simp]
theorem val_smul_C (c : L) (v : SkewTauMod φ) :
    (Polynomial.C c • v).val = OreExtension.C c * v.val := by
  rw [val_smul, Polynomial.sum_C_index (by simp), pow_zero, mul_one]

@[simp]
theorem val_smul_X (v : SkewTauMod φ) :
    ((Polynomial.X : L[X]) • v).val = v.val * φ.phiX := by
  rw [val_smul, Polynomial.sum_X_index (by simp), OreExtension.C_one, one_mul, pow_one]

@[simp]
theorem val_smul_monomial (i : ℕ) (c : L) (v : SkewTauMod φ) :
    (Polynomial.monomial i c • v).val = OreExtension.C c * v.val * φ.phiX ^ i := by
  rw [val_smul, Polynomial.sum_monomial_index]
  rw [map_zero, zero_mul, zero_mul]

theorem smul_add_left (f g : L[X]) (v : SkewTauMod φ) : (f + g) • v = f • v + g • v := by
  apply SkewTauMod.ext
  rw [val_smul, val_add, val_smul, val_smul]
  exact Polynomial.sum_add_index f g _ (fun _ => by rw [map_zero, zero_mul, zero_mul])
    (fun i c₁ c₂ => by rw [map_add, add_mul, add_mul])

theorem smul_add_right (f : L[X]) (v w : SkewTauMod φ) : f • (v + w) = f • v + f • w := by
  apply SkewTauMod.ext
  rw [val_smul, val_add, val_add, val_smul, val_smul, Polynomial.sum_def, Polynomial.sum_def,
    Polynomial.sum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, add_mul]

theorem mul_smul_aux (f g : L[X]) (v : SkewTauMod φ) : (f * g) • v = f • (g • v) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, smul_add_left, smul_add_left, ih₁, ih₂]
  | monomial i c =>
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [mul_add, smul_add_left, smul_add_left, smul_add_right, ih₁, ih₂]
    | monomial j d =>
      apply SkewTauMod.ext
      rw [Polynomial.monomial_mul_monomial, val_smul_monomial, val_smul_monomial,
        val_smul_monomial, OreExtension.C_mul, pow_add]
      have hcomm : φ.phiX ^ j * φ.phiX ^ i = φ.phiX ^ i * φ.phiX ^ j := by
        rw [← pow_add, add_comm, pow_add]
      calc OreExtension.C c * OreExtension.C d * v.val * (φ.phiX ^ i * φ.phiX ^ j)
          = OreExtension.C c * (OreExtension.C d * v.val * (φ.phiX ^ j * φ.phiX ^ i)) := by
              rw [hcomm]; simp only [mul_assoc]
        _ = OreExtension.C c * (OreExtension.C d * v.val * φ.phiX ^ j) * φ.phiX ^ i := by
              simp only [mul_assoc]

instance : Module L[X] (SkewTauMod φ) where
  one_smul v := by
    apply SkewTauMod.ext
    rw [← Polynomial.C_1, val_smul_C, OreExtension.C_one, one_mul]
  mul_smul := mul_smul_aux
  smul_zero f := by
    apply SkewTauMod.ext
    rw [val_smul, val_zero, Polynomial.sum_def]
    exact Finset.sum_eq_zero fun _ _ => by simp
  smul_add := smul_add_right
  add_smul := smul_add_left
  zero_smul v := by
    apply SkewTauMod.ext
    rw [val_smul, val_zero, Polynomial.sum_zero_index]

theorem val_finsetSum {ι : Type*} (s : Finset ι) (f : ι → SkewTauMod φ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  let g : SkewTauMod φ →+ SkewRing F L := ⟨⟨val, val_zero⟩, val_add⟩
  exact map_sum g f s

theorem val_smul_embedA (a : F[X]) (v : SkewTauMod φ) :
    (embedAtoLPoly F L a • v).val = v.val * φ.toAlgHom a := by
  induction a using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, add_smul, val_add, ihp, ihq, map_add, mul_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, embedAtoLPoly_C,
      embedAtoLPoly_X, Polynomial.C_mul_X_pow_eq_monomial, val_smul_monomial,
      map_mul, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes]
    have hc : OreExtension.C (algebraMap F L c) * v.val =
        v.val * OreExtension.C (algebraMap F L c) := by
      rw [← OreExtension.algebraMap_apply]
      exact Algebra.commutes c v.val
    rw [hc, mul_assoc, ← OreExtension.algebraMap_apply, φ.phiX_eq]

end SkewTauMod

/-- **Definition 3** (`main.tex:666-683`): A derivation of a Drinfeld module `φ` over `L` is an
`F`-linear map `η : F[x] → L{τ} τ` satisfying `η_{ab} = γ_a η_b + η_a φ_b`. -/
@[ext]
structure DrinfeldDerivation (φ : DrinfeldModule F L γ r) where
  /-- The underlying `F`-linear map `η : F[x] → L{τ}`. -/
  toLinearMap : F[X] →ₗ[F] SkewRing F L
  /-- Every image `η_a` lies in `L{τ} τ`. -/
  coeff_zero_apply : ∀ a : F[X], (toLinearMap a).coeff 0 = 0
  /-- The `(γ, φ)`-derivation Leibniz rule `η_{ab} = γ_a η_b + η_a φ_b`. -/
  leibniz : ∀ a b : F[X],
    toLinearMap (a * b) = OreExtension.C (γ a) * toLinearMap b + toLinearMap a * φ.toAlgHom b

namespace DrinfeldDerivation

variable {φ : DrinfeldModule F L γ r}

instance : Zero (DrinfeldDerivation φ) where
  zero :=
    { toLinearMap := 0
      coeff_zero_apply := fun _ => OreExtension.coeff_zero 0
      leibniz := fun _ _ => by simp }

instance : Add (DrinfeldDerivation φ) where
  add η₁ η₂ :=
    { toLinearMap := η₁.toLinearMap + η₂.toLinearMap
      coeff_zero_apply := fun a => by
        simp [OreExtension.coeff_add, η₁.coeff_zero_apply, η₂.coeff_zero_apply]
      leibniz := fun a b => by
        simp only [LinearMap.add_apply, η₁.leibniz, η₂.leibniz, mul_add, add_mul]
        abel }

instance : Neg (DrinfeldDerivation φ) where
  neg η :=
    { toLinearMap := -η.toLinearMap
      coeff_zero_apply := fun a => by simp [OreExtension.coeff_neg, η.coeff_zero_apply]
      leibniz := fun a b => by
        simp only [LinearMap.neg_apply, η.leibniz, mul_neg, neg_mul, neg_add] }

instance : Sub (DrinfeldDerivation φ) where
  sub η₁ η₂ :=
    { toLinearMap := η₁.toLinearMap - η₂.toLinearMap
      coeff_zero_apply := fun a => by
        simp [OreExtension.coeff_sub, η₁.coeff_zero_apply, η₂.coeff_zero_apply]
      leibniz := fun a b => by
        simp only [LinearMap.sub_apply, η₁.leibniz, η₂.leibniz, mul_sub, sub_mul]
        abel }

instance : SMul ℕ (DrinfeldDerivation φ) where
  smul n η :=
    { toLinearMap := n • η.toLinearMap
      coeff_zero_apply := fun a => by
        have h : (n • η.toLinearMap a).coeff 0 = n • (η.toLinearMap a).coeff 0 := by
          rw [OreExtension.coeff_def, OreExtension.toFinsupp_nsmul, Finsupp.coe_smul, Pi.smul_apply,
            OreExtension.coeff_def]
        rw [LinearMap.smul_apply, h, η.coeff_zero_apply, smul_zero]
      leibniz := fun a b => by
        simp only [LinearMap.smul_apply, η.leibniz, smul_add, mul_smul_comm, smul_mul_assoc] }

instance : SMul ℤ (DrinfeldDerivation φ) where
  smul n η :=
    { toLinearMap := n • η.toLinearMap
      coeff_zero_apply := fun a => by
        rw [LinearMap.smul_apply]
        induction n with
        | zero => simp
        | succ k ih =>
          rw [add_smul, one_smul, OreExtension.coeff_add, ih, η.coeff_zero_apply, add_zero]
        | pred k ih =>
          rw [sub_smul, one_smul, OreExtension.coeff_sub, ih, η.coeff_zero_apply, sub_zero]
      leibniz := fun a b => by
        simp only [LinearMap.smul_apply, η.leibniz, smul_add, mul_smul_comm, smul_mul_assoc] }

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : DrinfeldDerivation φ → (F[X] →ₗ[F] SkewRing F L)) :=
  fun _ _ h => DrinfeldDerivation.ext h

instance : AddCommGroup (DrinfeldDerivation φ) :=
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The `L[y]`-module scalar multiplication on `D(φ, L)`: `(c y^i * η)_a = c η_a φ_{x^i}`
(Definition 3, `main.tex:679-683`). -/
def smulPoly (f : L[X]) (η : DrinfeldDerivation φ) : DrinfeldDerivation φ where
  toLinearMap :=
    { toFun := fun a => (f • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ)).val
      map_add' := fun a b => by
        have h : (⟨η.toLinearMap (a + b), η.coeff_zero_apply (a + b)⟩ : SkewTauMod φ) =
            ⟨η.toLinearMap a, η.coeff_zero_apply a⟩ + ⟨η.toLinearMap b, η.coeff_zero_apply b⟩ := by
          apply SkewTauMod.ext; exact map_add η.toLinearMap a b
        rw [h, smul_add, SkewTauMod.val_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [SkewTauMod.val_smul, SkewTauMod.val_smul, Polynomial.sum_def, Polynomial.sum_def,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlin : η.toLinearMap (c • a) = c • η.toLinearMap a := map_smul η.toLinearMap c a
        change OreExtension.C (f.coeff i) * η.toLinearMap (c • a) * φ.phiX ^ i =
          c • (OreExtension.C (f.coeff i) * η.toLinearMap a * φ.phiX ^ i)
        have halg : (algebraMap F (SkewRing F L)) c =
            (OreExtension.C (algebraMap F L c) : SkewRing F L) :=
          OreExtension.algebraMap_apply c
        rw [hlin, Algebra.smul_def, Algebra.smul_def, halg]
        have hcomm : (OreExtension.C (algebraMap F L c) : SkewRing F L) *
            OreExtension.C (f.coeff i) =
            OreExtension.C (f.coeff i) * OreExtension.C (algebraMap F L c) := by
          rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
        calc OreExtension.C (f.coeff i) * (OreExtension.C (algebraMap F L c) * η.toLinearMap a) *
              φ.phiX ^ i
            = (OreExtension.C (f.coeff i) * OreExtension.C (algebraMap F L c)) * η.toLinearMap a *
                φ.phiX ^ i := by simp only [mul_assoc]
          _ = OreExtension.C (algebraMap F L c) *
                (OreExtension.C (f.coeff i) * η.toLinearMap a * φ.phiX ^ i) := by
              rw [← hcomm]; simp only [mul_assoc] }
  coeff_zero_apply := fun a =>
    (f • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ)).coeff_zero
  leibniz := fun a b => by
    change (f • (⟨η.toLinearMap (a * b), η.coeff_zero_apply (a * b)⟩ : SkewTauMod φ)).val =
      OreExtension.C (γ a) *
        (f • (⟨η.toLinearMap b, η.coeff_zero_apply b⟩ : SkewTauMod φ)).val +
      (f • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ)).val * φ.toAlgHom b
    rw [SkewTauMod.val_smul, SkewTauMod.val_smul, SkewTauMod.val_smul,
      Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change OreExtension.C (f.coeff i) * η.toLinearMap (a * b) * φ.phiX ^ i =
      OreExtension.C (γ a) * (OreExtension.C (f.coeff i) * η.toLinearMap b * φ.phiX ^ i) +
      OreExtension.C (f.coeff i) * η.toLinearMap a * φ.phiX ^ i * φ.toAlgHom b
    rw [η.leibniz a b, mul_add, add_mul]
    congr 1
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← OreExtension.C_mul, mul_comm (f.coeff i),
        OreExtension.C_mul, mul_assoc, mul_assoc]
    · have hcomm_phi : φ.toAlgHom b * φ.phiX ^ i = φ.phiX ^ i * φ.toAlgHom b := by
        have hxb : b * Polynomial.X ^ i = Polynomial.X ^ i * b := mul_comm _ _
        have := congrArg φ.toAlgHom hxb
        simpa only [map_mul, map_pow, ← φ.phiX_eq] using this
      calc OreExtension.C (f.coeff i) * (η.toLinearMap a * φ.toAlgHom b) * φ.phiX ^ i
          = OreExtension.C (f.coeff i) * η.toLinearMap a * (φ.toAlgHom b * φ.phiX ^ i) := by
              simp only [mul_assoc]
        _ = OreExtension.C (f.coeff i) * η.toLinearMap a * φ.phiX ^ i * φ.toAlgHom b := by
              rw [hcomm_phi]; simp only [mul_assoc]

instance : SMul L[X] (DrinfeldDerivation φ) := ⟨smulPoly⟩

theorem smul_apply (f : L[X]) (η : DrinfeldDerivation φ) (a : F[X]) :
    (f • η).toLinearMap a =
      (f • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ)).val := by
  rfl

/-- Verifies the defining action `(c y^i * η)_a = c η_a φ_{x^i}` of Definition 3
(`main.tex:680-682`). -/
theorem smul_monomial_apply (c : L) (i : ℕ) (η : DrinfeldDerivation φ) (a : F[X]) :
    (Polynomial.monomial i c • η).toLinearMap a =
      OreExtension.C c * η.toLinearMap a * φ.toAlgHom (Polynomial.X ^ i) := by
  rw [smul_apply, SkewTauMod.val_smul_monomial, map_pow, ← φ.phiX_eq]

instance : Module L[X] (DrinfeldDerivation φ) where
  one_smul η := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    rw [smul_apply, one_smul]
  mul_smul f g η := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    change ((f * g) • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ)).val =
      (f • (g • (⟨η.toLinearMap a, η.coeff_zero_apply a⟩ : SkewTauMod φ))).val
    rw [mul_smul]
  smul_zero f := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    change (f • (0 : SkewTauMod φ)).val = 0
    rw [smul_zero, SkewTauMod.val_zero]
  smul_add f η₁ η₂ := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    have h : (⟨(η₁ + η₂).toLinearMap a, (η₁ + η₂).coeff_zero_apply a⟩ : SkewTauMod φ) =
        ⟨η₁.toLinearMap a, η₁.coeff_zero_apply a⟩ + ⟨η₂.toLinearMap a, η₂.coeff_zero_apply a⟩ :=
      rfl
    rw [smul_apply, h, smul_add, SkewTauMod.val_add]
    rfl
  add_smul f g η := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    rw [smul_apply, add_smul, SkewTauMod.val_add]
    rfl
  zero_smul η := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    rw [smul_apply, zero_smul, SkewTauMod.val_zero]
    rfl

theorem apply_C (η : DrinfeldDerivation φ) (c : F) :
    η.toLinearMap (Polynomial.C c) = 0 := by
  have h1 : η.toLinearMap 1 = 0 := by
    have h := η.leibniz 1 1
    rw [mul_one, map_one γ, map_one φ.toAlgHom, OreExtension.C_one, one_mul, mul_one] at h
    exact left_eq_add.mp h
  rw [← mul_one (Polynomial.C c), ← Polynomial.smul_eq_C_mul, map_smul, h1, smul_zero]

theorem apply_X_pow (η : DrinfeldDerivation φ) (k : ℕ) :
    η.toLinearMap (Polynomial.X ^ k) =
      ∑ j ∈ Finset.range k,
        OreExtension.C (γ Polynomial.X ^ j) * η.toLinearMap Polynomial.X *
          φ.phiX ^ (k - 1 - j) := by
  induction k with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty]
    simpa only [Polynomial.C_1] using η.apply_C 1
  | succ k ih =>
    rw [pow_succ, η.leibniz, ih, Finset.sum_mul, Finset.sum_range_succ, map_pow,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hexp : k - 1 - j + 1 = k - j := by omega
    rw [← φ.phiX_eq, mul_assoc, ← pow_succ, hexp, mul_assoc]

private def derivOfSkewAux (v : SkewTauMod φ) (a : F[X]) : SkewRing F L :=
  a.sum fun k c =>
    c • ∑ j ∈ Finset.range k,
      OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j)

private theorem derivOfSkewAux_add (v : SkewTauMod φ) (a b : F[X]) :
    derivOfSkewAux v (a + b) = derivOfSkewAux v a + derivOfSkewAux v b :=
  Polynomial.sum_add_index a b _ (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- Evaluation `η ↦ η_x` as an `L[y]`-linear isomorphism `D(φ, L) ≃ₗ[L[y]] L{τ} τ`
(`main.tex:817-824`). -/
def evalXEquiv (φ : DrinfeldModule F L γ r) :
    DrinfeldDerivation φ ≃ₗ[L[X]] SkewTauMod φ where
  toFun η := ⟨η.toLinearMap Polynomial.X, η.coeff_zero_apply Polynomial.X⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toLinearMap :=
        { toFun := derivOfSkewAux v
          map_add' := derivOfSkewAux_add v
          map_smul' := fun c a => by
            simp only [RingHom.id_apply, derivOfSkewAux, Polynomial.sum_def]
            rw [Finset.smul_sum]
            have hsub : (c • a).support ⊆ a.support := Polynomial.support_smul c a
            rw [Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, mul_smul]
            · intro k _ hk
              rw [Polynomial.notMem_support_iff.mp hk, zero_smul] }
      coeff_zero_apply := fun a => by
        change (derivOfSkewAux v a).coeff 0 = 0
        rw [derivOfSkewAux, Polynomial.sum_def, OreExtension.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [Algebra.smul_def, OreExtension.algebraMap_apply (k := F),
          OreExtension.coeff_C_mul, OreExtension.finsetSum_coeff]
        have hzero : (∑ j ∈ Finset.range k,
            (OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j)).coeff 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [mul_assoc, OreExtension.coeff_C_mul, coeff_zero_mul_of_coeff_zero v.coeff_zero,
              mul_zero]
        rw [hzero, mul_zero]
      leibniz := fun a b => by
        have hpow : ∀ m k : ℕ,
            (∑ j ∈ Finset.range (m + k),
                OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m + k - 1 - j)) =
              OreExtension.C (γ Polynomial.X ^ m) *
                (∑ j ∈ Finset.range k,
                  OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j)) +
              (∑ j ∈ Finset.range m,
                OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j)) *
                φ.phiX ^ k := by
          intro m k
          rw [Finset.sum_range_add, add_comm, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjk : j < k := Finset.mem_range.mp hj
            have hexp : m + k - 1 - (m + j) = k - 1 - j := by omega
            rw [pow_add, OreExtension.C_mul, hexp]
            simp only [mul_assoc]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j < m := Finset.mem_range.mp hj
            have hexp : m + k - 1 - j = m - 1 - j + k := by omega
            rw [hexp, pow_add]
            simp only [mul_assoc]
        change derivOfSkewAux v (a * b) =
          OreExtension.C (γ a) * derivOfSkewAux v b + derivOfSkewAux v a * φ.toAlgHom b
        induction a using Polynomial.induction_on' with
        | add a₁ a₂ ih₁ ih₂ =>
          rw [add_mul, derivOfSkewAux_add, ih₁, ih₂, map_add, map_add, add_mul,
            derivOfSkewAux_add, add_mul]
          abel
        | monomial m c =>
          induction b using Polynomial.induction_on' with
          | add b₁ b₂ ih₁ ih₂ =>
            rw [mul_add, derivOfSkewAux_add, ih₁, ih₂, derivOfSkewAux_add, map_add, mul_add,
              mul_add]
            abel
          | monomial k d =>
            have hmon : ∀ (n : ℕ) (r₀ : F),
                derivOfSkewAux v (Polynomial.monomial n r₀) =
                  r₀ • ∑ j ∈ Finset.range n,
                    OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (n - 1 - j) := by
              intro n r₀
              rw [derivOfSkewAux, Polynomial.sum_monomial_index]
              exact zero_smul _ _
            rw [Polynomial.monomial_mul_monomial, hmon, hmon, hmon,
              hpow m k, smul_add, ← Polynomial.C_mul_X_pow_eq_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, map_mul γ, map_pow γ,
              map_mul φ.toAlgHom, map_pow φ.toAlgHom,
              ← Polynomial.algebraMap_eq,
              AlgHom.commutes, AlgHom.commutes, OreExtension.C_mul]
            have halg : ∀ x : F,
                (algebraMap F (SkewRing F L)) x =
                  (OreExtension.C (algebraMap F L x) : SkewRing F L) := fun x =>
              OreExtension.algebraMap_apply x
            simp only [← φ.phiX_eq, Algebra.smul_def, map_mul, halg, ← OreExtension.C_mul]
            congr 1
            · have hc : (OreExtension.C (algebraMap F L d) : SkewRing F L) *
                  OreExtension.C (γ Polynomial.X ^ m) =
                  OreExtension.C (γ Polynomial.X ^ m) * OreExtension.C (algebraMap F L d) := by
                rw [← OreExtension.C_mul, ← OreExtension.C_mul, mul_comm]
              calc OreExtension.C (algebraMap F L c * algebraMap F L d) *
                    (OreExtension.C (γ Polynomial.X ^ m) *
                      ∑ j ∈ Finset.range k,
                        OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j))
                  = OreExtension.C (algebraMap F L c) *
                      (OreExtension.C (algebraMap F L d) * OreExtension.C (γ Polynomial.X ^ m)) *
                      (∑ j ∈ Finset.range k,
                        OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j)) := by
                    rw [OreExtension.C_mul]; simp only [mul_assoc]
                _ = OreExtension.C (algebraMap F L c) * OreExtension.C (γ Polynomial.X ^ m) *
                      (OreExtension.C (algebraMap F L d) *
                        ∑ j ∈ Finset.range k,
                          OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (k - 1 - j)) := by
                    rw [hc]; simp only [mul_assoc]
                _ = _ := by rw [← OreExtension.C_mul]
            · have hcomm : OreExtension.C (algebraMap F L d) *
                  (∑ j ∈ Finset.range m,
                    OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j)) =
                  (∑ j ∈ Finset.range m,
                    OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j)) *
                    OreExtension.C (algebraMap F L d) := by
                rw [← halg]
                exact Algebra.commutes d _
              calc OreExtension.C (algebraMap F L c * algebraMap F L d) *
                    ((∑ j ∈ Finset.range m,
                      OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j)) *
                      φ.phiX ^ k)
                  = OreExtension.C (algebraMap F L c) *
                      (OreExtension.C (algebraMap F L d) *
                        (∑ j ∈ Finset.range m,
                          OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j))) *
                      φ.phiX ^ k := by rw [OreExtension.C_mul]; simp only [mul_assoc]
                _ = OreExtension.C (algebraMap F L c) *
                      (∑ j ∈ Finset.range m,
                        OreExtension.C (γ Polynomial.X ^ j) * v.val * φ.phiX ^ (m - 1 - j)) *
                      (OreExtension.C (algebraMap F L d) * φ.phiX ^ k) := by
                    rw [hcomm]; simp only [mul_assoc] }
  left_inv η := by
    apply DrinfeldDerivation.ext; apply LinearMap.ext; intro a
    change derivOfSkewAux ⟨η.toLinearMap Polynomial.X, η.coeff_zero_apply Polynomial.X⟩ a =
      η.toLinearMap a
    induction a using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [derivOfSkewAux_add, ihp, ihq, map_add]
    | monomial k c =>
      rw [derivOfSkewAux, Polynomial.sum_monomial_index,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
        η.apply_X_pow]
      exact zero_smul _ _
  right_inv v := by
    apply SkewTauMod.ext
    change derivOfSkewAux v Polynomial.X = v.val
    rw [derivOfSkewAux, Polynomial.sum_X_index]
    · simp
    · exact zero_smul _ _

@[simp]
theorem evalXEquiv_apply (φ : DrinfeldModule F L γ r) (η : DrinfeldDerivation φ) :
    (evalXEquiv φ η).val = η.toLinearMap Polynomial.X := by
  rfl

end DrinfeldDerivation

/-! ### Gekeler's Canonical Basis `(τ, …, τ^r)` of `L{τ} τ` and `D(φ, L)` -/

/-- The `i`-th canonical basis element `τ^{i+1} ∈ L{τ} τ` (`main.tex:703, 823`). -/
def tauBasisElem (φ : DrinfeldModule F L γ r) (i : Fin r) : SkewTauMod φ where
  val := tau ^ (i.1 + 1)
  coeff_zero := by
    have h : (tau ^ (i.1 + 1) * (1 : SkewRing F L)).coeff 0 = 0 :=
      coeff_tau_pow_mul_of_lt (i.1 + 1) 1 (Nat.succ_pos i.1)
    simpa only [mul_one] using h

@[simp]
theorem tauBasisElem_val (φ : DrinfeldModule F L γ r) (i : Fin r) :
    (tauBasisElem φ i).val = tau ^ (i.1 + 1) := by
  rfl

theorem skewNatDegree_tau_pow (k : ℕ) :
    skewNatDegree ((tau : SkewRing F L) ^ k) = k := by
  rw [OreExtension.X_pow_eq_monomial, skewNatDegree_monomial k one_ne_zero]

theorem tau_pow_ne_zero (k : ℕ) : (tau : SkewRing F L) ^ k ≠ 0 := by
  intro h
  have h1 : ((tau : SkewRing F L) ^ k).coeff k = 1 := by
    rw [OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial]
    simp
  rw [h, OreExtension.coeff_zero] at h1
  exact zero_ne_one h1

theorem skewNatDegree_smul_tauBasisElem (φ : DrinfeldModule F L γ r) (i : Fin r)
    {f : L[X]} (hf : f ≠ 0) :
    skewNatDegree (f • tauBasisElem φ i).val = i.1 + 1 + f.natDegree * r := by
  have hsum : (f • tauBasisElem φ i).val =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        (OreExtension.C (f.coeff j) : SkewRing F L) * tau ^ (i.1 + 1) * φ.phiX ^ j := by
    rw [SkewTauMod.val_smul, Polynomial.sum_def, tauBasisElem_val]
    refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) ?_
    intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul, zero_mul]
  have hterm_deg : ∀ j : ℕ, f.coeff j ≠ 0 →
      skewNatDegree ((OreExtension.C (f.coeff j) : SkewRing F L) * tau ^ (i.1 + 1) * φ.phiX ^ j) =
        i.1 + 1 + j * r := by
    intro j hcj
    have h1 : (OreExtension.C (f.coeff j) : SkewRing F L) * tau ^ (i.1 + 1) ≠ 0 := by
      rw [OreExtension.C_mul_X_pow_eq_monomial]
      intro hz
      have h0 := congrArg (fun p : SkewRing F L => p.coeff (i.1 + 1)) hz
      simp only [OreExtension.coeff_monomial, ↓reduceIte, OreExtension.coeff_zero] at h0
      exact hcj h0
    rw [skew_natDegree_mul h1 (pow_ne_zero j φ.phiX_ne_zero),
      OreExtension.C_mul_X_pow_eq_monomial, skewNatDegree_monomial (i.1 + 1) hcj,
      skew_natDegree_pow φ.phiX_ne_zero, φ.phiX_natDegree]
  have hterm_le : ∀ j : ℕ,
      skewNatDegree ((OreExtension.C (f.coeff j) : SkewRing F L) * tau ^ (i.1 + 1) * φ.phiX ^ j) ≤
        i.1 + 1 + j * r := by
    intro j
    by_cases hcj : f.coeff j = 0
    · simp [hcj]
    · exact (hterm_deg j hcj).le
  refine le_antisymm ?_ ?_
  · rw [hsum]
    refine skewNatDegree_le_iff.mpr fun k hk => ?_
    rw [OreExtension.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : skewNatDegree ((OreExtension.C (f.coeff j) : SkewRing F L) *
        tau ^ (i.1 + 1) * φ.phiX ^ j) < k :=
      lt_of_le_of_lt (hterm_le j) (lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right r hjle) _) hk)
    exact coeff_eq_zero_of_skewNatDegree_lt hlt
  · refine le_skewNatDegree_of_ne_zero ?_
    rw [hsum, OreExtension.finsetSum_coeff, Finset.sum_eq_single f.natDegree]
    · have hlc : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      have hne : (OreExtension.C (f.coeff f.natDegree) : SkewRing F L) * tau ^ (i.1 + 1) *
          φ.phiX ^ f.natDegree ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero _ φ.phiX_ne_zero)
        rw [OreExtension.C_mul_X_pow_eq_monomial]
        intro hz
        have h0 := congrArg (fun p : SkewRing F L => p.coeff (i.1 + 1)) hz
        simp only [OreExtension.coeff_monomial, ↓reduceIte, OreExtension.coeff_zero] at h0
        exact hlc h0
      rw [← hterm_deg f.natDegree hlc, ← skewLeadingCoeff_eq]
      exact skewLeadingCoeff_eq_zero.not.mpr hne
    · intro j hj hne
      have hjlt : j < f.natDegree := lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      have hlt : skewNatDegree ((OreExtension.C (f.coeff j) : SkewRing F L) *
          tau ^ (i.1 + 1) * φ.phiX ^ j) < i.1 + 1 + f.natDegree * r :=
        lt_of_le_of_lt (hterm_le j)
          (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hjlt φ.rank_pos) _)
      exact coeff_eq_zero_of_skewNatDegree_lt hlt
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem linearIndependent_tauBasisElem (φ : DrinfeldModule F L γ r) :
    LinearIndependent L[X] (tauBasisElem φ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hne
  push Not at hne
  classical
  set S : Finset (Fin r) := Finset.univ.filter (fun i => g i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set degFn : Fin r → ℕ := fun i => i.1 + 1 + (g i).natDegree * r
  obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S degFn hS
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hdeg_strict : ∀ i ∈ S, i ≠ i₀ → degFn i < degFn i₀ := by
    intro i hi hne_i
    refine lt_of_le_of_ne (hi₀max i hi) fun heq => hne_i ?_
    have hsub : i.1 + (g i).natDegree * r = i₀.1 + (g i₀).natDegree * r := by
      dsimp [degFn] at heq; omega
    have hmod := congrArg (· % r) hsub
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i₀.2] at hmod
    exact Fin.ext hmod
  have hcoeff : (∑ i : Fin r, g i • tauBasisElem φ i).val.coeff (degFn i₀) ≠ 0 := by
    rw [SkewTauMod.val_finsetSum, OreExtension.finsetSum_coeff, Finset.sum_eq_single i₀]
    · have hne0 : (g i₀ • tauBasisElem φ i₀).val ≠ 0 := by
        intro hz
        have hd := skewNatDegree_smul_tauBasisElem φ i₀ hgi₀
        rw [hz, skewNatDegree_zero] at hd
        omega
      have hdeg0 : skewNatDegree (g i₀ • tauBasisElem φ i₀).val = degFn i₀ :=
        skewNatDegree_smul_tauBasisElem φ i₀ hgi₀
      rw [← hdeg0, ← skewLeadingCoeff_eq]
      exact skewLeadingCoeff_eq_zero.not.mpr hne0
    · intro i _ hne_i
      by_cases hgi : g i = 0
      · simp [hgi]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩
        have hlt : skewNatDegree (g i • tauBasisElem φ i).val < degFn i₀ := by
          rw [skewNatDegree_smul_tauBasisElem φ i hgi]
          exact hdeg_strict i hiS hne_i
        exact coeff_eq_zero_of_skewNatDegree_lt hlt
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, SkewTauMod.val_zero, OreExtension.coeff_zero] at hcoeff
  exact hcoeff rfl

theorem span_tauBasisElem (φ : DrinfeldModule F L γ r) :
    Submodule.span L[X] (Set.range (tauBasisElem φ)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  suffices h : ∀ d : ℕ, ∀ w : SkewTauMod φ, skewNatDegree w.val ≤ d →
      w ∈ Submodule.span L[X] (Set.range (tauBasisElem φ)) from h (skewNatDegree v.val) v le_rfl
  intro d
  induction d with
  | zero =>
    intro w hw
    have hw0 : w = 0 := by
      apply SkewTauMod.ext
      rw [SkewTauMod.val_zero]
      ext k
      cases k with
      | zero => rw [w.coeff_zero, OreExtension.coeff_zero]
      | succ k =>
        rw [OreExtension.coeff_zero]
        exact coeff_eq_zero_of_skewNatDegree_lt (by omega)
    rw [hw0]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro w hw
    by_cases hw0 : w.val = 0
    · have : w = 0 := SkewTauMod.ext hw0
      rw [this]
      exact Submodule.zero_mem _
    · by_cases hle : skewNatDegree w.val ≤ d
      · exact ih w hle
      · have hdeg : skewNatDegree w.val = d + 1 := by omega
        set q := d / r
        set rem := d % r
        have hrem_lt : rem < r := Nat.mod_lt d φ.rank_pos
        have hdecomp : rem + 1 + q * r = d + 1 := by
          have h1 := Nat.div_add_mod d r
          have h2 := mul_comm r q
          dsimp [q, rem] at h2 ⊢
          omega
        set i : Fin r := ⟨rem, hrem_lt⟩
        set base : SkewRing F L := tau ^ (i.1 + 1) * φ.phiX ^ q
        have hbase_ne : base ≠ 0 := mul_ne_zero (tau_pow_ne_zero _) (pow_ne_zero _ φ.phiX_ne_zero)
        have hbase_deg : skewNatDegree base = d + 1 := by
          rw [skew_natDegree_mul (tau_pow_ne_zero _) (pow_ne_zero _ φ.phiX_ne_zero),
            skewNatDegree_tau_pow, skew_natDegree_pow φ.phiX_ne_zero, φ.phiX_natDegree]
          exact hdecomp
        have hbase_lc : skewLeadingCoeff base ≠ 0 := skewLeadingCoeff_eq_zero.not.mpr hbase_ne
        set c : L := skewLeadingCoeff w.val * (skewLeadingCoeff base)⁻¹
        set term : SkewTauMod φ := Polynomial.monomial q c • tauBasisElem φ i
        have hterm_val : term.val = OreExtension.C c * base := by
          simp only [term, SkewTauMod.val_smul_monomial, tauBasisElem_val, base, mul_assoc]
        have hterm_deg : skewNatDegree term.val ≤ d + 1 := by
          rw [hterm_val]
          refine skewNatDegree_le_iff.mpr fun k hk => ?_
          rw [OreExtension.coeff_C_mul, coeff_eq_zero_of_skewNatDegree_lt (by omega), mul_zero]
        have htop : term.val.coeff (d + 1) = skewLeadingCoeff w.val := by
          rw [hterm_val, OreExtension.coeff_C_mul, ← hbase_deg, ← skewLeadingCoeff_eq]
          simp only [c, mul_assoc, inv_mul_cancel₀ hbase_lc, mul_one]
        have hsub_deg : skewNatDegree (w - term).val ≤ d := by
          refine skewNatDegree_le_iff.mpr fun k hk => ?_
          rw [SkewTauMod.val_sub, OreExtension.coeff_sub]
          by_cases hk1 : k = d + 1
          · subst hk1
            rw [htop, skewLeadingCoeff_eq, hdeg, sub_self]
          · have hgt : d + 1 < k := by omega
            rw [coeff_eq_zero_of_skewNatDegree_lt (by omega),
              coeff_eq_zero_of_skewNatDegree_lt (by omega), sub_self]
        have hmem_sub : w - term ∈ Submodule.span L[X] (Set.range (tauBasisElem φ)) :=
          ih (w - term) hsub_deg
        have hmem_term : term ∈ Submodule.span L[X] (Set.range (tauBasisElem φ)) :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hsum : w = (w - term) + term := (sub_add_cancel w term).symm
        rw [hsum]
        exact Submodule.add_mem _ hmem_sub hmem_term

/-- **Gekeler's Canonical Basis** of `L{τ} τ` over `L[y]`: `ℬ = (τ, …, τ^r)`
(`main.tex:701-705, 823-824`). -/
def canonicalBasisSkew (φ : DrinfeldModule F L γ r) :
    Module.Basis (Fin r) L[X] (SkewTauMod φ) :=
  Module.Basis.mk (linearIndependent_tauBasisElem φ) (span_tauBasisElem φ).ge

@[simp]
theorem canonicalBasisSkew_apply (φ : DrinfeldModule F L γ r) (i : Fin r) :
    canonicalBasisSkew φ i = tauBasisElem φ i := by
  simp [canonicalBasisSkew]

instance instModuleFreeSkewTauMod (φ : DrinfeldModule F L γ r) :
    Module.Free L[X] (SkewTauMod φ) :=
  Module.Free.of_basis (canonicalBasisSkew φ)

instance instModuleFiniteSkewTauMod (φ : DrinfeldModule F L γ r) :
    Module.Finite L[X] (SkewTauMod φ) :=
  Module.Finite.of_basis (canonicalBasisSkew φ)

/-- **Gekeler's Canonical Basis** of `D(φ, L)` over `L[y]`, with `(η̂^{(i)})_x = τ^i`
(`main.tex:701-705`). -/
def canonicalBasisDeriv (φ : DrinfeldModule F L γ r) :
    Module.Basis (Fin r) L[X] (DrinfeldDerivation φ) :=
  (canonicalBasisSkew φ).map (DrinfeldDerivation.evalXEquiv φ).symm

@[simp]
theorem canonicalBasisDeriv_apply_X (φ : DrinfeldModule F L γ r) (i : Fin r) :
    (canonicalBasisDeriv φ i).toLinearMap Polynomial.X = tau ^ (i.1 + 1) := by
  rw [← DrinfeldDerivation.evalXEquiv_apply φ]
  simp [canonicalBasisDeriv]

/-! ### Induced Endomorphisms, Crystalline Cohomology `H^*_crys`, and Truncated `H^*_k` -/

/-- The `L[y]`-linear endomorphism `u^⋆(v) = v u` on `L{τ} τ` induced by `u ∈ End_L(φ)`
(`main.tex:826-829`). -/
def endoSkewMod (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    SkewTauMod φ →ₗ[L[X]] SkewTauMod φ where
  toFun v := ⟨v.val * u.1, coeff_zero_mul_of_coeff_zero v.coeff_zero⟩
  map_add' v w := by apply SkewTauMod.ext; exact add_mul v.val w.val u.1
  map_smul' f v := by
    apply SkewTauMod.ext
    simp only [RingHom.id_apply, SkewTauMod.val_smul, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomm : φ.phiX ^ i * u.1 = u.1 * φ.phiX ^ i := by
      have hu : u.1 * φ.phiX = φ.phiX * u.1 :=
        (mem_drinfeldEnd_iff_comm_phiX φ u.1).mp u.2
      exact (Commute.pow_right hu i).symm
    calc OreExtension.C (f.coeff i) * v.val * φ.phiX ^ i * u.1
        = OreExtension.C (f.coeff i) * v.val * (φ.phiX ^ i * u.1) := by simp only [mul_assoc]
      _ = OreExtension.C (f.coeff i) * (v.val * u.1) * φ.phiX ^ i := by
          rw [hcomm]; simp only [mul_assoc]

@[simp]
theorem endoSkewMod_apply_val (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (v : SkewTauMod φ) : (endoSkewMod φ u v).val = v.val * u.1 := by
  rfl

/-- The `L[y]`-linear endomorphism `u^*` on `D(φ, L)` induced by `u ∈ End_L(φ)`, characterized by
`(u^* η)_x = η_x u` (`main.tex:716-718`). -/
def endoDeriv (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    DrinfeldDerivation φ →ₗ[L[X]] DrinfeldDerivation φ :=
  ((DrinfeldDerivation.evalXEquiv φ).symm.toLinearMap.comp (endoSkewMod φ u)).comp
    (DrinfeldDerivation.evalXEquiv φ).toLinearMap

@[simp]
theorem endoDeriv_apply_X (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ)
    (η : DrinfeldDerivation φ) :
    (endoDeriv φ u η).toLinearMap Polynomial.X = η.toLinearMap Polynomial.X * u.1 := by
  rw [← DrinfeldDerivation.evalXEquiv_apply φ]
  simp [endoDeriv]

/-- Matrix of `u^*` on Gekeler's canonical basis `ℬ = (τ, …, τ^r)` over `L[y]`. -/
def endoMatrix (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    Matrix (Fin r) (Fin r) L[X] :=
  LinearMap.toMatrix (canonicalBasisSkew φ) (canonicalBasisSkew φ) (endoSkewMod φ u)

/-- Characteristic polynomial of `u^*` on `D(φ, L)` over `L[y]`. -/
def charpolyLPoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) : L[X][X] :=
  (endoMatrix φ u).charpoly

theorem charpolyLPoly_eq_linearMap_charpoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    charpolyLPoly φ u = (endoSkewMod φ u).charpoly := by
  rw [charpolyLPoly, endoMatrix, LinearMap.charpoly_toMatrix]

theorem endoMatrix_deriv_eq (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    LinearMap.toMatrix (canonicalBasisDeriv φ) (canonicalBasisDeriv φ) (endoDeriv φ u) =
      endoMatrix φ u := by
  ext i j
  simp only [LinearMap.toMatrix_apply, endoMatrix, canonicalBasisDeriv, Module.Basis.map_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, endoDeriv,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- **Crystalline cohomology** `H^*_crys(φ, L) = W ⊗_{L[y]} D(φ, L)` (`main.tex:696-699`). -/
abbrev CrysCohom (φ : DrinfeldModule F L γ r) :=
  CrysRing γ ⊗[L[X]] DrinfeldDerivation φ

/-- `H^*_crys(φ, L)` is free of rank `r` over `W` (`main.tex:704-705`). -/
def crysBasis (φ : DrinfeldModule F L γ r) :
    Module.Basis (Fin r) (CrysRing γ) (CrysCohom φ) :=
  (canonicalBasisDeriv φ).baseChange (CrysRing γ)

/-- The `W`-linear endomorphism `u^*` on `H^*_crys(φ, L)` (`main.tex:718-721`). -/
def endoCrys (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    CrysCohom φ →ₗ[CrysRing γ] CrysCohom φ :=
  (endoDeriv φ u).baseChange (CrysRing γ)

/-- The characteristic polynomial `CharPoly_W(u^*) ∈ W[Z]` (`main.tex:721`). -/
def charpolyW (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) : (CrysRing γ)[X] :=
  (LinearMap.toMatrix (crysBasis φ) (crysBasis φ) (endoCrys φ u)).charpoly

theorem endoMatrix_crys_eq_map (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    LinearMap.toMatrix (crysBasis φ) (crysBasis φ) (endoCrys φ u) =
      (endoMatrix φ u).map (toCrysRing γ) := by
  rw [← endoMatrix_deriv_eq]
  ext i j
  simp only [LinearMap.toMatrix_apply, crysBasis, endoCrys, Matrix.map_apply,
    Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one, toCrysRing, Algebra.ofId_apply]

/-- `CharPoly_W(u^*)` is the image of `charpolyLPoly φ u` under `L[y] → W`. -/
theorem charpolyW_eq_map_charpolyLPoly (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    charpolyW φ u = (charpolyLPoly φ u).map (toCrysRing γ).toRingHom := by
  rw [charpolyW, endoMatrix_crys_eq_map, charpolyLPoly, ← Matrix.charpoly_map]
  rfl

/-- **Precision-`k` truncated cohomology** `H^*_k(φ, L) = W_k ⊗_{L[y]} D(φ, L)`
(`main.tex:770-775`). -/
abbrev TruncCohom (φ : DrinfeldModule F L γ r) (k : ℕ) :=
  TruncRing γ k ⊗[L[X]] DrinfeldDerivation φ

/-- `H^*_k(φ, L)` is free of rank `r` over `W_k` (`main.tex:773`). -/
def truncBasis (φ : DrinfeldModule F L γ r) (k : ℕ) :
    Module.Basis (Fin r) (TruncRing γ k) (TruncCohom φ k) :=
  (canonicalBasisDeriv φ).baseChange (TruncRing γ k)

/-- The `W_k`-linear endomorphism `u^*_k` on `H^*_k(φ, L)` (`main.tex:773-774`). -/
def endoTrunc (φ : DrinfeldModule F L γ r) (k : ℕ) (u : DrinfeldEnd φ) :
    TruncCohom φ k →ₗ[TruncRing γ k] TruncCohom φ k :=
  (endoDeriv φ u).baseChange (TruncRing γ k)

/-- The characteristic polynomial `CharPoly_{W_k}(u^*_k) ∈ W_k[Z]` (`main.tex:789`). -/
def charpolyWk (φ : DrinfeldModule F L γ r) (k : ℕ) (u : DrinfeldEnd φ) : (TruncRing γ k)[X] :=
  (LinearMap.toMatrix (truncBasis φ k) (truncBasis φ k) (endoTrunc φ k u)).charpoly

theorem endoMatrix_trunc_eq_map (φ : DrinfeldModule F L γ r) (k : ℕ) (u : DrinfeldEnd φ) :
    LinearMap.toMatrix (truncBasis φ k) (truncBasis φ k) (endoTrunc φ k u) =
      (endoMatrix φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  rw [← endoMatrix_deriv_eq]
  ext i j
  simp only [LinearMap.toMatrix_apply, truncBasis, endoTrunc, Matrix.map_apply,
    Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

/-- `CharPoly_{W_k}(u^*_k)` is the reduction of `charpolyLPoly φ u` modulo `I^k`. -/
theorem charpolyWk_eq_map_charpolyLPoly (φ : DrinfeldModule F L γ r) (k : ℕ) (u : DrinfeldEnd φ) :
    charpolyWk φ k u = (charpolyLPoly φ u).map (Ideal.Quotient.mk (crysIdeal γ ^ k)) := by
  rw [charpolyWk, endoMatrix_trunc_eq_map, charpolyLPoly, Matrix.charpoly_map]

/-- `CharPoly_{W_k}(u^*_k)` is the image of `CharPoly_W(u^*)` under `π_k : W → W_k`. -/
theorem charpolyWk_eq_map_charpolyW (φ : DrinfeldModule F L γ r) (k : ℕ) (u : DrinfeldEnd φ) :
    charpolyWk φ k u = (charpolyW φ u).map (projW γ k).toRingHom := by
  rw [charpolyWk_eq_map_charpolyLPoly, charpolyW_eq_map_charpolyLPoly, Polynomial.map_map]
  rfl

theorem endoMatrix_apply (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) (i j : Fin r) :
    endoMatrix φ u i j =
      (canonicalBasisSkew φ).repr (endoSkewMod φ u (tauBasisElem φ j)) i := by
  simp [endoMatrix, LinearMap.toMatrix_apply]

theorem charpolyLPoly_eq (φ : DrinfeldModule F L γ r) (u : DrinfeldEnd φ) :
    charpolyLPoly φ u = (endoMatrix φ u).charpoly := by
  rfl

end DerivationsAndBasis

end Papers.arxiv_2302_08611
