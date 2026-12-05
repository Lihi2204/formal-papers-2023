module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.QuditCodes
public import Papers.arxiv_2311_13680.OrbifoldGraph
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.RankTwo.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Pi
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import TauCeti.LinearAlgebra.FiniteBilinearModule.Decomposition
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Classification
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Classification
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The CFT-to-Qudit Stabilizer Code Map and Self-Dual Surface Graph Embedding

Formalization of Sections 3 and 5.1 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 765–1005 and
1231–1268) of Matthew Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and
Topological Surfaces* (`arXiv:2311.13680v1`), proved from standard Lean axioms.
-/

public section

open TauCeti

universe u

namespace Papers.arxiv_2311_13680

/-! ### 1. Prime Abelian Chern-Simons Blocks and the $L$-Matrix -/

/-- Prime Abelian Chern-Simons blocks classifying nondegenerate finite quadratic modules:
dyadic cyclic $A, B, C, D$ ($L = 1, -1, 5, -5$), rank-two dyadic $E, F$, and odd cyclic
$q_\theta^{(p)}(p^{r+1})$. -/
inductive PrimeBlock : Type
  | dyadicA (k : ℕ) | dyadicB (k : ℕ) | dyadicC (k : ℕ) | dyadicD (k : ℕ)
  | dyadicE (k : ℕ) | dyadicF (k : ℕ)
  | odd (p r : ℕ) (hp : Odd p) (θ : ℤ) (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ)

/-- Underlying `TauCeti.FiniteQuadraticModule` realized by a `PrimeBlock`. -/
@[expose] noncomputable def PrimeBlock.toModule : PrimeBlock → FiniteQuadraticModule.{0}
  | .dyadicA k => FiniteQuadraticModule.dyadicCyclic (k + 1) 1
  | .dyadicB k => FiniteQuadraticModule.dyadicCyclic (k + 1) (-1)
  | .dyadicC k => FiniteQuadraticModule.dyadicCyclic (k + 1) 5
  | .dyadicD k => FiniteQuadraticModule.dyadicCyclic (k + 1) (-5)
  | .dyadicE k => FiniteQuadraticModule.dyadicU (k + 1)
  | .dyadicF k => FiniteQuadraticModule.dyadicV (k + 1)
  | .odd p r hp θ _ => FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp.pow θ

@[simp] theorem PrimeBlock.toModule_dyadicA (k : ℕ) :
    (PrimeBlock.dyadicA k).toModule = FiniteQuadraticModule.dyadicCyclic (k + 1) 1 := by rfl
@[simp] theorem PrimeBlock.toModule_dyadicB (k : ℕ) :
    (PrimeBlock.dyadicB k).toModule = FiniteQuadraticModule.dyadicCyclic (k + 1) (-1) := by rfl
@[simp] theorem PrimeBlock.toModule_dyadicC (k : ℕ) :
    (PrimeBlock.dyadicC k).toModule = FiniteQuadraticModule.dyadicCyclic (k + 1) 5 := by rfl
@[simp] theorem PrimeBlock.toModule_dyadicD (k : ℕ) :
    (PrimeBlock.dyadicD k).toModule = FiniteQuadraticModule.dyadicCyclic (k + 1) (-5) := by rfl
@[simp] theorem PrimeBlock.toModule_dyadicE (k : ℕ) :
    (PrimeBlock.dyadicE k).toModule = FiniteQuadraticModule.dyadicU (k + 1) := by rfl
@[simp] theorem PrimeBlock.toModule_dyadicF (k : ℕ) :
    (PrimeBlock.dyadicF k).toModule = FiniteQuadraticModule.dyadicV (k + 1) := by rfl
@[simp] theorem PrimeBlock.toModule_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) :
    (PrimeBlock.odd p r hp θ hθ).toModule =
      FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp.pow θ := by rfl

theorem PrimeBlock.isNondegenerate (b : PrimeBlock) : b.toModule.IsNondegenerate := by
  cases b with
  | dyadicE _ => exact FiniteQuadraticModule.isNondegenerate_dyadicU _
  | dyadicF _ => exact FiniteQuadraticModule.isNondegenerate_dyadicV _
  | odd p r hp θ hθ =>
    exact (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff (p ^ (r + 1)) hp.pow θ).mpr hθ
  | _ => exact (FiniteQuadraticModule.isNondegenerate_dyadicCyclic_iff _ _).mpr (by decide)

/-- Primality predicate enforcing `Nat.Prime p` on `PrimeBlock.odd` constructors. -/
def PrimeBlock.IsPrime : PrimeBlock → Prop
  | .odd p _ _ _ _ => Nat.Prime p
  | _ => True

theorem PrimeBlock.isPrime_def (b : PrimeBlock) :
    b.IsPrime = match b with | .odd p _ _ _ _ => Nat.Prime p | _ => True := by rfl

@[simp] theorem PrimeBlock.isPrime_dyadicA (k : ℕ) : (PrimeBlock.dyadicA k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_dyadicB (k : ℕ) : (PrimeBlock.dyadicB k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_dyadicC (k : ℕ) : (PrimeBlock.dyadicC k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_dyadicD (k : ℕ) : (PrimeBlock.dyadicD k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_dyadicE (k : ℕ) : (PrimeBlock.dyadicE k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_dyadicF (k : ℕ) : (PrimeBlock.dyadicF k).IsPrime ↔ True :=
  Iff.rfl
@[simp] theorem PrimeBlock.isPrime_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) :
    (PrimeBlock.odd p r hp θ hθ).IsPrime ↔ Nat.Prime p := Iff.rfl

/-- Qudit site index type for a single `PrimeBlock` (`Fin 2` for rank-two blocks, `Unit` else). -/
abbrev PrimeBlock.quditIdx : PrimeBlock → Type
  | .dyadicE _ | .dyadicF _ => Fin 2
  | _ => Unit

instance PrimeBlock.instFintypeQuditIdx (b : PrimeBlock) : Fintype b.quditIdx := by
  cases b <;> dsimp [PrimeBlock.quditIdx] <;> infer_instance

instance PrimeBlock.instDecidableEqQuditIdx (b : PrimeBlock) : DecidableEq b.quditIdx := by
  cases b <;> dsimp [PrimeBlock.quditIdx] <;> infer_instance

/-- Local Hilbert-space dimension at each qudit site of a `PrimeBlock`. -/
abbrev PrimeBlock.quditDims : (b : PrimeBlock) → b.quditIdx → ℕ
  | .odd p r _ _ _, _ => p ^ (r + 1)
  | .dyadicA k, _ | .dyadicB k, _ | .dyadicC k, _ | .dyadicD k, _
  | .dyadicE k, _ | .dyadicF k, _ => 2 ^ (k + 1)

instance PrimeBlock.instNeZeroQuditDims (b : PrimeBlock) (j : b.quditIdx) :
    NeZero (b.quditDims j) := by
  cases b with
  | odd p r hp _ _ => dsimp [PrimeBlock.quditDims]; exact ⟨hp.pow.pos.ne'⟩
  | _ => dsimp [PrimeBlock.quditDims]; infer_instance

theorem PrimeBlock.natCard_toModule_eq_prod_quditDims (b : PrimeBlock) :
    Nat.card b.toModule = ∏ j : b.quditIdx, b.quditDims j := by
  cases b <;> simp [PrimeBlock.toModule, PrimeBlock.quditIdx, sq]

private def unitPiAddEquiv (d : ℕ) : ZMod d ≃+ (Unit → ZMod d) :=
  { toFun := fun x _ ↦ x, invFun := (· ()), left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

private def fin2PiAddEquiv (d : ℕ) : (ZMod d × ZMod d) ≃+ (Fin 2 → ZMod d) :=
  { toFun := fun x j ↦ if j = 0 then x.1 else x.2, invFun := fun v ↦ (v 0, v 1)
    left_inv := fun _ ↦ rfl, right_inv := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
    map_add' := fun _ _ ↦ funext fun j ↦ by simp only [Pi.add_apply]; split_ifs <;> rfl }

private noncomputable def applyLCyclic (d : ℕ) (θ : ℤ) (hθ : IsCoprime (d : ℤ) θ) :
    ZMod d ≃+ (Unit → ZMod d) :=
  let hu := (ZMod.isUnit_intCast_iff_isCoprime θ d).mpr hθ
  let inv : ZMod d := (hu.unit⁻¹ : (ZMod d)ˣ)
  have hl : inv * (θ : ZMod d) = 1 := by simp [inv]
  have hr : (θ : ZMod d) * inv = 1 := by simp [inv]
  { toFun := fun x _ ↦ (θ : ZMod d) * x, invFun := fun v ↦ inv * v ()
    left_inv := fun x ↦ by linear_combination x * hl
    right_inv := fun v ↦ funext fun () ↦ by linear_combination v () * hr
    map_add' := fun x y ↦ funext fun () ↦ mul_add _ x y }

private def applyLDyadicE (d : ℕ) : (ZMod d × ZMod d) ≃+ (Fin 2 → ZMod d) :=
  { toFun := fun x j ↦ if j = 0 then x.2 else x.1, invFun := fun v ↦ (v 1, v 0)
    left_inv := fun _ ↦ rfl, right_inv := fun v ↦ funext fun j ↦ by fin_cases j <;> rfl
    map_add' := fun _ _ ↦ funext fun j ↦ by simp only [Pi.add_apply]; split_ifs <;> rfl }

private noncomputable def applyLDyadicF (k : ℕ) :
    (ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) ≃+ (Fin 2 → ZMod (2 ^ (k + 1))) :=
  let d := 2 ^ (k + 1)
  let h3 : IsUnit (3 : ZMod d) := by
    have := (ZMod.isUnit_iff_coprime 3 d).2 (Nat.Coprime.pow_right _ (by norm_num))
    exact_mod_cast this
  let inv3 : ZMod d := (h3.unit⁻¹ : (ZMod d)ˣ)
  have hmul : inv3 * (3 : ZMod d) = 1 := by simp [inv3]
  { toFun := fun x j ↦ if j = 0 then 2 * x.1 + x.2 else x.1 + 2 * x.2
    invFun := fun v ↦ (inv3 * (2 * v 0 - v 1), inv3 * (2 * v 1 - v 0))
    left_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext
      (by dsimp; linear_combination x₁ * hmul) (by dsimp; linear_combination x₂ * hmul)
    right_inv := fun v ↦ funext fun j ↦ by
      fin_cases j <;> dsimp <;> [linear_combination v 0 * hmul; linear_combination v 1 * hmul]
    map_add' := fun _ _ ↦ funext fun j ↦ by
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> ring }

private theorem isCoprime_two_pow_of_odd (m : ℕ) {θ : ℤ} (hθ : Odd θ) :
    IsCoprime ((2 ^ m : ℕ) : ℤ) θ := by
  have h2 : IsCoprime (2 : ℤ) θ := by obtain ⟨t, rfl⟩ := hθ; exact ⟨-t, 1, by ring⟩
  exact_mod_cast h2.pow_left (m := m)

/-- Canonical additive equivalence identifying `b.toModule` with `∀ j, ZMod (b.quditDims j)`. -/
noncomputable def PrimeBlock.carrierEquiv :
    (b : PrimeBlock) → b.toModule ≃+ (∀ j : b.quditIdx, ZMod (b.quditDims j))
  | .dyadicA k | .dyadicB k | .dyadicC k | .dyadicD k => unitPiAddEquiv (2 ^ (k + 1))
  | .dyadicE k | .dyadicF k => fin2PiAddEquiv (2 ^ (k + 1))
  | .odd p r _ _ _ => unitPiAddEquiv (p ^ (r + 1))

/-- Explicit invertible $L$-matrix action `x ↦ L x` on a `PrimeBlock`. -/
noncomputable def PrimeBlock.applyL :
    (b : PrimeBlock) → b.toModule ≃+ (∀ j : b.quditIdx, ZMod (b.quditDims j))
  | .dyadicA k => applyLCyclic (2 ^ (k + 1)) 1 (isCoprime_two_pow_of_odd _ (by decide))
  | .dyadicB k => applyLCyclic (2 ^ (k + 1)) (-1) (isCoprime_two_pow_of_odd _ (by decide))
  | .dyadicC k => applyLCyclic (2 ^ (k + 1)) 5 (isCoprime_two_pow_of_odd _ (by decide))
  | .dyadicD k => applyLCyclic (2 ^ (k + 1)) (-5) (isCoprime_two_pow_of_odd _ (by decide))
  | .dyadicE k => applyLDyadicE (2 ^ (k + 1))
  | .dyadicF k => applyLDyadicF k
  | .odd p r _ θ hθ => applyLCyclic (p ^ (r + 1)) θ hθ

theorem PrimeBlock.carrierEquiv_dyadicA (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicA k).carrierEquiv x j = x := by rfl
theorem PrimeBlock.carrierEquiv_dyadicB (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicB k).carrierEquiv x j = x := by rfl
theorem PrimeBlock.carrierEquiv_dyadicC (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicC k).carrierEquiv x j = x := by rfl
theorem PrimeBlock.carrierEquiv_dyadicD (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicD k).carrierEquiv x j = x := by rfl
theorem PrimeBlock.carrierEquiv_dyadicE (k : ℕ)
    (x : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (j : Fin 2) :
    (PrimeBlock.dyadicE k).carrierEquiv x j = if j = 0 then x.1 else x.2 := by rfl
theorem PrimeBlock.carrierEquiv_dyadicF (k : ℕ)
    (x : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (j : Fin 2) :
    (PrimeBlock.dyadicF k).carrierEquiv x j = if j = 0 then x.1 else x.2 := by rfl
theorem PrimeBlock.carrierEquiv_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) (x : ZMod (p ^ (r + 1))) (j : Unit) :
    (PrimeBlock.odd p r hp θ hθ).carrierEquiv x j = x := by rfl

theorem PrimeBlock.carrierEquiv_symm_dyadicA (k : ℕ) (v : Unit → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicA k).carrierEquiv.symm v = v () := by rfl
theorem PrimeBlock.carrierEquiv_symm_dyadicB (k : ℕ) (v : Unit → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicB k).carrierEquiv.symm v = v () := by rfl
theorem PrimeBlock.carrierEquiv_symm_dyadicE (k : ℕ) (v : Fin 2 → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicE k).carrierEquiv.symm v = (v 0, v 1) := by rfl
theorem PrimeBlock.carrierEquiv_symm_dyadicF (k : ℕ) (v : Fin 2 → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicF k).carrierEquiv.symm v = (v 0, v 1) := by rfl
theorem PrimeBlock.carrierEquiv_symm_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) (v : Unit → ZMod (p ^ (r + 1))) :
    (PrimeBlock.odd p r hp θ hθ).carrierEquiv.symm v = v () := by rfl

theorem PrimeBlock.applyL_dyadicA (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicA k).applyL x j = x := by
  change ((1 : ℤ) : ZMod (2 ^ (k + 1))) * x = x; simp
theorem PrimeBlock.applyL_dyadicB (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicB k).applyL x j = -x := by
  change ((-1 : ℤ) : ZMod (2 ^ (k + 1))) * x = -x; simp
theorem PrimeBlock.applyL_dyadicC (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicC k).applyL x j = 5 * x := by
  change ((5 : ℤ) : ZMod (2 ^ (k + 1))) * x = 5 * x; push_cast; rfl
theorem PrimeBlock.applyL_dyadicD (k : ℕ) (x : ZMod (2 ^ (k + 1))) (j : Unit) :
    (PrimeBlock.dyadicD k).applyL x j = -5 * x := by
  change ((-5 : ℤ) : ZMod (2 ^ (k + 1))) * x = -5 * x; push_cast; rfl
theorem PrimeBlock.applyL_dyadicE (k : ℕ)
    (x : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (j : Fin 2) :
    (PrimeBlock.dyadicE k).applyL x j = if j = 0 then x.2 else x.1 := by rfl
theorem PrimeBlock.applyL_dyadicF (k : ℕ)
    (x : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) (j : Fin 2) :
    (PrimeBlock.dyadicF k).applyL x j = if j = 0 then 2 * x.1 + x.2 else x.1 + 2 * x.2 := by
  rfl
theorem PrimeBlock.applyL_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) (x : ZMod (p ^ (r + 1))) (j : Unit) :
    (PrimeBlock.odd p r hp θ hθ).applyL x j = (θ : ZMod (p ^ (r + 1))) * x := by rfl

theorem PrimeBlock.applyL_symm_dyadicA (k : ℕ) (v : Unit → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicA k).applyL.symm v = v () :=
  (PrimeBlock.dyadicA k).applyL.symm_apply_eq.mpr <| funext fun () ↦
    (PrimeBlock.applyL_dyadicA k (v ()) ()).symm
theorem PrimeBlock.applyL_symm_dyadicB (k : ℕ) (v : Unit → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicB k).applyL.symm v = -v () :=
  (PrimeBlock.dyadicB k).applyL.symm_apply_eq.mpr <| funext fun () ↦ by
    have h := PrimeBlock.applyL_dyadicB k (-v ()) ()
    rw [neg_neg] at h
    exact h.symm
theorem PrimeBlock.applyL_symm_dyadicE (k : ℕ) (v : Fin 2 → ZMod (2 ^ (k + 1))) :
    (PrimeBlock.dyadicE k).applyL.symm v = (v 1, v 0) := by rfl
theorem PrimeBlock.applyL_symm_dyadicF_zero (v : Fin 2 → ZMod 2) :
    (PrimeBlock.dyadicF 0).applyL.symm v = (v 1, v 0) := by
  refine (PrimeBlock.dyadicF 0).applyL.symm_apply_eq.mpr (funext fun j ↦ ?_)
  have h0 := PrimeBlock.applyL_dyadicF 0 (v 1, v 0) j
  have h2 : (2 : ZMod 2) = 0 := by decide
  fin_cases j
  · refine Eq.trans ?_ h0.symm
    change v 0 = 2 * v 1 + v 0; rw [h2, zero_mul, zero_add]
  · refine Eq.trans ?_ h0.symm
    change v 1 = v 1 + 2 * v 0; rw [h2, zero_mul, add_zero]

private theorem dyadicCyclic_sum_pairing (k : ℕ) (θ : ℤ) (hθ : IsCoprime ((2 ^ (k + 1) : ℕ) : ℤ) θ)
    (x y : ZMod (2 ^ (k + 1))) :
    ∑ j : Unit, ZMod.toRatAddCircle (2 ^ (k + 1))
        (applyLCyclic (2 ^ (k + 1)) θ hθ x j * unitPiAddEquiv (2 ^ (k + 1)) y j) =
      (FiniteQuadraticModule.dyadicCyclic (k + 1) θ).toFiniteBilinearModule.pairing y x := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x; obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  have hmul_eq :
      applyLCyclic (2 ^ (k + 1)) θ hθ (i : ZMod _) () *
        unitPiAddEquiv (2 ^ (k + 1)) (j : ZMod _) () = ((θ * j * i : ℤ) : ZMod _) := by
    dsimp [applyLCyclic, unitPiAddEquiv]; push_cast; ring
  rw [FiniteQuadraticModule.dyadicCyclic_pairing_intCast, hmul_eq, ZMod.toRatAddCircle_intCast]
  push_cast; rfl

private theorem dyadicE_sum_pairing (k : ℕ) (x y : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) :
    ∑ j : Fin 2, ZMod.toRatAddCircle (2 ^ (k + 1))
        (applyLDyadicE (2 ^ (k + 1)) x j * fin2PiAddEquiv (2 ^ (k + 1)) y j) =
      (FiniteQuadraticModule.dyadicU (k + 1)).toFiniteBilinearModule.pairing y x := by
  rw [Fin.sum_univ_two, FiniteQuadraticModule.dyadicU_pairing]
  dsimp [applyLDyadicE, fin2PiAddEquiv]; rw [← map_add]; congr 1; ring

private theorem dyadicF_sum_pairing (k : ℕ) (x y : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1))) :
    ∑ j : Fin 2, ZMod.toRatAddCircle (2 ^ (k + 1))
        (applyLDyadicF k x j * fin2PiAddEquiv (2 ^ (k + 1)) y j) =
      (FiniteQuadraticModule.dyadicV (k + 1)).toFiniteBilinearModule.pairing y x := by
  rw [Fin.sum_univ_two, FiniteQuadraticModule.dyadicV_pairing]
  dsimp [applyLDyadicF, fin2PiAddEquiv]; rw [← map_add]; congr 1; ring

private theorem oddCyclic_sum_pairing (m : ℕ) (hm : Odd m) (θ : ℤ) (hθ : IsCoprime (m : ℤ) θ)
    (x y : ZMod m) :
    ∑ j : Unit, ZMod.toRatAddCircle m (applyLCyclic m θ hθ x j * unitPiAddEquiv m y j) =
      (FiniteQuadraticModule.oddCyclic m hm θ).toFiniteBilinearModule.pairing y x := by
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [FiniteQuadraticModule.oddCyclic_pairing]; dsimp [applyLCyclic, unitPiAddEquiv]; congr 1; ring

/-- Compatibility between the $L$-matrix pairing and the modular pairing on each `PrimeBlock`. -/
theorem PrimeBlock.sum_toRatAddCircle_applyL_mul_carrierEquiv (b : PrimeBlock) (x y : b.toModule) :
    ∑ j : b.quditIdx, ZMod.toRatAddCircle (b.quditDims j) (b.applyL x j * b.carrierEquiv y j) =
      b.toModule.toFiniteBilinearModule.pairing y x := by
  cases b with
  | dyadicA k => exact dyadicCyclic_sum_pairing k 1 (isCoprime_two_pow_of_odd _ (by decide)) x y
  | dyadicB k => exact dyadicCyclic_sum_pairing k (-1) (isCoprime_two_pow_of_odd _ (by decide)) x y
  | dyadicC k => exact dyadicCyclic_sum_pairing k 5 (isCoprime_two_pow_of_odd _ (by decide)) x y
  | dyadicD k => exact dyadicCyclic_sum_pairing k (-5) (isCoprime_two_pow_of_odd _ (by decide)) x y
  | dyadicE k => exact dyadicE_sum_pairing k x y
  | dyadicF k => exact dyadicF_sum_pairing k x y
  | odd p r hp θ hθ => exact oddCyclic_sum_pairing (p ^ (r + 1)) hp.pow θ hθ x y

/-! ### 2. Nikulin Generator Factorization (`MTCDecomposition`) -/

/-- Prime Chern-Simons block decomposition of a nondegenerate Abelian MTC. -/
structure MTCDecomposition : Type where
  /-- Number of prime Chern-Simons factors in the decomposition. -/
  len : ℕ
  /-- Prime Chern-Simons blocks indexed by `Fin len`. -/
  blocks : Fin len → PrimeBlock

/-- Orthogonal sum of the prime Chern-Simons blocks in `β`. -/
noncomputable abbrev MTCDecomposition.toModule (β : MTCDecomposition) : FiniteQuadraticModule.{0} :=
  FiniteQuadraticModule.pi (fun i ↦ (β.blocks i).toModule)
theorem MTCDecomposition.toModule_def (β : MTCDecomposition) :
    β.toModule = FiniteQuadraticModule.pi (fun i ↦ (β.blocks i).toModule) := by rfl
theorem MTCDecomposition.isNondegenerate (β : MTCDecomposition) : β.toModule.IsNondegenerate :=
  (FiniteQuadraticModule.isNondegenerate_pi_iff _).mpr fun i ↦ (β.blocks i).isNondegenerate

/-- Flattened qudit index type across all prime blocks of `β`. -/
abbrev MTCDecomposition.quditIdx (β : MTCDecomposition) : Type :=
  Σ i : Fin β.len, (β.blocks i).quditIdx

/-- Local qudit dimension at each site of `β.quditIdx`. -/
abbrev MTCDecomposition.quditDims (β : MTCDecomposition) : β.quditIdx → ℕ :=
  fun j ↦ (β.blocks j.1).quditDims j.2

instance MTCDecomposition.instNeZeroQuditDims (β : MTCDecomposition) (j : β.quditIdx) :
    NeZero (β.quditDims j) := (β.blocks j.1).instNeZeroQuditDims j.2

private def piSigmaAddEquiv {ι : Type*} {κ : ι → Type*} {A : ι → Type*} {B : ∀ i, κ i → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i j, AddCommGroup (B i j)]
    (e : ∀ i, A i ≃+ (∀ j : κ i, B i j)) : (∀ i, A i) ≃+ (∀ p : Σ i, κ i, B p.1 p.2) where
  toFun x p := e p.1 (x p.1) p.2
  invFun v i := (e i).symm (fun j ↦ v ⟨i, j⟩)
  left_inv x := funext fun i ↦ (e i).symm_apply_apply (x i)
  right_inv v := funext fun ⟨i, j⟩ ↦ congrFun ((e i).apply_symm_apply fun k ↦ v ⟨i, k⟩) j
  map_add' _ _ := funext fun ⟨i, j⟩ ↦ by simp

/-- Coordinate isomorphism `β.toModule ≃+ (∀ j : β.quditIdx, ZMod (β.quditDims j))`. -/
noncomputable def MTCDecomposition.carrierEquiv (β : MTCDecomposition) :
    β.toModule ≃+ (∀ j : β.quditIdx, ZMod (β.quditDims j)) :=
  piSigmaAddEquiv fun i ↦ (β.blocks i).carrierEquiv
@[simp] theorem MTCDecomposition.carrierEquiv_apply (β : MTCDecomposition) (x : β.toModule)
    (j : β.quditIdx) : β.carrierEquiv x j = (β.blocks j.1).carrierEquiv (x j.1) j.2 := by rfl
@[simp] theorem MTCDecomposition.carrierEquiv_symm_apply (β : MTCDecomposition)
    (v : ∀ j : β.quditIdx, ZMod (β.quditDims j)) (i : Fin β.len) :
    β.carrierEquiv.symm v i = (β.blocks i).carrierEquiv.symm (fun j ↦ v ⟨i, j⟩) := by rfl

/-- Block-diagonal invertible $L$-matrix action on `β.toModule`. -/
noncomputable def MTCDecomposition.applyL (β : MTCDecomposition) :
    β.toModule ≃+ (∀ j : β.quditIdx, ZMod (β.quditDims j)) :=
  piSigmaAddEquiv fun i ↦ (β.blocks i).applyL
@[simp] theorem MTCDecomposition.applyL_apply (β : MTCDecomposition) (x : β.toModule)
    (j : β.quditIdx) : β.applyL x j = (β.blocks j.1).applyL (x j.1) j.2 := by rfl
@[simp] theorem MTCDecomposition.applyL_symm_apply (β : MTCDecomposition)
    (v : ∀ j : β.quditIdx, ZMod (β.quditDims j)) (i : Fin β.len) :
    β.applyL.symm v i = (β.blocks i).applyL.symm (fun j ↦ v ⟨i, j⟩) := by rfl

theorem MTCDecomposition.natCard_toModule (β : MTCDecomposition) :
    Nat.card β.toModule = ∏ j : β.quditIdx, β.quditDims j := by
  change Nat.card (∀ i : Fin β.len, (β.blocks i).toModule) = _
  rw [Nat.card_pi]; simp_rw [PrimeBlock.natCard_toModule_eq_prod_quditDims]
  exact (Fintype.prod_sigma (fun p : β.quditIdx ↦ β.quditDims p)).symm

/-- Global compatibility between `β.applyL` and the bilinear pairing on `β.toModule`. -/
theorem MTCDecomposition.sum_toRatAddCircle_applyL_mul_carrierEquiv (β : MTCDecomposition)
    (x y : β.toModule) :
    ∑ j : β.quditIdx, ZMod.toRatAddCircle (β.quditDims j) (β.applyL x j * β.carrierEquiv y j) =
      β.toModule.toFiniteBilinearModule.pairing y x := by
  rw [Fintype.sum_sigma]
  have hterm : ∀ i : Fin β.len,
      ∑ j : (β.blocks i).quditIdx, ZMod.toRatAddCircle (β.quditDims ⟨i, j⟩)
          (β.applyL x ⟨i, j⟩ * β.carrierEquiv y ⟨i, j⟩) =
        (β.blocks i).toModule.toFiniteBilinearModule.pairing (y i) (x i) := fun i ↦
    (β.blocks i).sum_toRatAddCircle_applyL_mul_carrierEquiv (x i) (y i)
  simp_rw [hterm]
  exact (FiniteQuadraticModule.pi_pairing (fun i ↦ (β.blocks i).toModule) y x).symm

private noncomputable def piSumProdIsometry {α γ : Type*} [Fintype α] [Fintype γ]
    (A : α ⊕ γ → FiniteQuadraticModule.{0}) :
    FiniteQuadraticModule.Isometry (FiniteQuadraticModule.pi A)
      ((FiniteQuadraticModule.pi fun i ↦ A (.inl i)).prod
        (FiniteQuadraticModule.pi fun j ↦ A (.inr j))) where
  toLinearEquiv :=
    { toFun := fun f ↦ (fun i ↦ f (.inl i), fun j ↦ f (.inr j)),
      invFun := fun xy ↦ Sum.rec xy.1 xy.2
      left_inv := fun f ↦ funext fun s ↦ by cases s <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' f := by
    change (FiniteQuadraticModule.pi fun i ↦ A (.inl i)).quadratic _ +
        (FiniteQuadraticModule.pi fun j ↦ A (.inr j)).quadratic _ = _
    rw [FiniteQuadraticModule.pi_quadratic, FiniteQuadraticModule.pi_quadratic,
      FiniteQuadraticModule.pi_quadratic, Fintype.sum_sum_type]; rfl

private noncomputable def piCongrLeftIsometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : κ → FiniteQuadraticModule.{0}) :
    FiniteQuadraticModule.Isometry (FiniteQuadraticModule.pi (fun i ↦ A (e i)))
      (FiniteQuadraticModule.pi A) where
  toLinearEquiv := LinearEquiv.piCongrLeft ℤ (fun j ↦ (A j : Type)) e
  map_app' f := by
    change (FiniteQuadraticModule.pi A).quadratic _ = _
    rw [FiniteQuadraticModule.pi_quadratic, FiniteQuadraticModule.pi_quadratic]
    exact (Fintype.sum_equiv e _ _ fun i ↦ congrArg (A (e i)).quadratic
      (Equiv.piCongrLeft_apply_apply (fun j ↦ (A j : Type)) e f i).symm).symm

private noncomputable def piCongrRightIsometry {ι : Type*} [Fintype ι]
    {A B : ι → FiniteQuadraticModule.{0}} (e : ∀ i, FiniteQuadraticModule.Isometry (A i) (B i)) :
    FiniteQuadraticModule.Isometry (FiniteQuadraticModule.pi A) (FiniteQuadraticModule.pi B) where
  toLinearEquiv :=
    { toFun := fun f i ↦ e i (f i), invFun := fun g i ↦ (e i).symm (g i)
      left_inv := fun f ↦ funext fun i ↦ (e i).symm_apply_apply (f i)
      right_inv := fun g ↦ funext fun i ↦ (e i).apply_symm_apply (g i)
      map_add' := fun _ _ ↦ funext fun i ↦ map_add (e i) _ _
      map_smul' := fun c _ ↦ funext fun i ↦ map_smul (e i) c _ }
  map_app' f := by
    change (FiniteQuadraticModule.pi B).quadratic (fun i ↦ e i (f i)) = _
    rw [FiniteQuadraticModule.pi_quadratic, FiniteQuadraticModule.pi_quadratic]
    exact Finset.sum_congr rfl fun i _ ↦ (e i).map_app (f i)

private def chooseDyadicBlock (k : ℕ) (η : ℤ) : PrimeBlock :=
  if η % 8 = 1 then .dyadicA k else if η % 8 = 7 then .dyadicB k
  else if η % 8 = 5 then .dyadicC k else .dyadicD k

private theorem nonempty_dyadicBlockIsometry (k : ℕ) {η : ℤ} (hη : Odd η) :
    Nonempty (FiniteQuadraticModule.Isometry (chooseDyadicBlock k η).toModule
      (FiniteQuadraticModule.dyadicCyclic (k + 1) η)) := by
  obtain ⟨t, rfl⟩ := hη; dsimp only [chooseDyadicBlock]
  split_ifs <;> exact ⟨FiniteQuadraticModule.dyadicCyclicIsometryOfModEqEight (k + 1) (by decide)
    (by change _ % 8 = _ % 8; omega)⟩

/-- **Nikulin Prime-Block Factorization**: every nondegenerate `FiniteQuadraticModule` is
isometric to `β.toModule` for an explicit `MTCDecomposition` with prime odd-block bases. -/
theorem exists_decomposition_isometry (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    ∃ β : MTCDecomposition, (∀ i, (β.blocks i).IsPrime) ∧
      Nonempty (FiniteQuadraticModule.Isometry β.toModule A) := by
  obtain ⟨a, m, hm, θ, b, k, η, c, ku, d, kv, hmθ, hη, ⟨f⟩⟩ :=
    FiniteQuadraticModule.exists_isometry_prod_pi_generators A hA
  have hoddBlock : ∀ i : Fin a, ∃ blk : PrimeBlock, blk.IsPrime ∧
      Nonempty (FiniteQuadraticModule.Isometry blk.toModule
        (FiniteQuadraticModule.oddCyclic (m i) (hm i) (θ i))) := fun i ↦ by
    obtain ⟨p, e, hp_prime, he_pos, hpe⟩ := (isPrimePow_nat_iff (m i)).mp (hmθ i).1
    have hp_odd : Odd p := hp_prime.eq_two_or_odd.elim
      (fun h ↦ absurd (hpe ▸ h ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 he_pos.ne'))
        (Nat.not_even_iff_odd.mpr (hm i))) Nat.odd_iff.mpr
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero he_pos.ne'
    refine ⟨.odd p r hp_odd (θ i) ((hr ▸ hpe) ▸ (hmθ i).2), hp_prime,
      ⟨FiniteQuadraticModule.Isometry.ofEq ?_⟩⟩
    simp only [PrimeBlock.toModule_odd]; congr 1; exact hr ▸ hpe
  choose blkA hblkA using hoddBlock
  let eSum : Fin (a + (b + (c + d))) ≃ Fin a ⊕ (Fin b ⊕ (Fin c ⊕ Fin d)) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))
  let allBlocks := Sum.elim blkA (Sum.elim (fun i ↦ chooseDyadicBlock (k i) (η i))
    (Sum.elim (fun i ↦ PrimeBlock.dyadicE (ku i)) (fun i ↦ PrimeBlock.dyadicF (kv i))))
  have hall_prime : ∀ s, (allBlocks s).IsPrime := by
    rintro (i | (i | (i | i)))
    · exact (hblkA i).1
    · dsimp only [allBlocks, chooseDyadicBlock, Sum.elim]; split_ifs <;> trivial
    · trivial
    · trivial
  refine ⟨⟨a + (b + (c + d)), fun i ↦ allBlocks (eSum i)⟩, fun i ↦ hall_prime (eSum i), ⟨?_⟩⟩
  let allMod := fun s ↦ (allBlocks s).toModule
  have eAll := (piCongrLeftIsometry eSum allMod).trans
    ((piSumProdIsometry allMod).trans ((QuadraticMap.IsometryEquiv.refl _).prod
      ((piSumProdIsometry fun s ↦ allMod (.inr s)).trans ((QuadraticMap.IsometryEquiv.refl _).prod
        (piSumProdIsometry fun s ↦ allMod (.inr (.inr s)))))))
  exact eAll.trans (((piCongrRightIsometry fun i ↦ Classical.choice (hblkA i).2).prod
    ((piCongrRightIsometry fun i ↦
      Classical.choice (nonempty_dyadicBlockIsometry (k i) (hη i))).prod
      ((QuadraticMap.IsometryEquiv.refl _).prod (QuadraticMap.IsometryEquiv.refl _)))).trans f)

/-! ### 3. Explicit CFT-to-Qudit Map $\mu$, Self-Duality, and Graph Embedding -/

section CodeMap

variable (β : MTCDecomposition)

/-- Explicit CFT-to-qudit additive isomorphism $\mu : A \times \overline{A} \xrightarrow{\sim}
\mathrm{AbelianPauli}$ sending $(p, q) \mapsto (q - p, L p)$. -/
noncomputable def foldedCodeEquiv : foldedBulk β.toModule ≃+ AbelianPauli β.quditDims where
  toFun pq := (β.carrierEquiv (pq.2 - pq.1), β.applyL pq.1)
  invFun uv := (β.applyL.symm uv.2, β.applyL.symm uv.2 + β.carrierEquiv.symm uv.1)
  left_inv pq := Prod.ext (by dsimp; exact β.applyL.symm_apply_apply pq.1) <| by
    dsimp; rw [β.applyL.symm_apply_apply, β.carrierEquiv.symm_apply_apply]
    change pq.1 + (pq.2 - pq.1) = pq.2; abel
  right_inv uv := Prod.ext (by
      dsimp; rw [show (β.applyL.symm uv.2 + β.carrierEquiv.symm uv.1) - β.applyL.symm uv.2 =
        β.carrierEquiv.symm uv.1 by abel, β.carrierEquiv.apply_symm_apply])
    (by dsimp; exact β.applyL.apply_symm_apply uv.2)
  map_add' x y := Prod.ext (by
      change β.carrierEquiv ((x.2 + y.2) - (x.1 + y.1)) = _
      rw [show (x.2 + y.2) - (x.1 + y.1) = (x.2 - x.1) + (y.2 - y.1) by abel, map_add]; rfl)
    (map_add β.applyL x.1 y.1)
theorem foldedCodeEquiv_def :
    (foldedCodeEquiv β : foldedBulk β.toModule → AbelianPauli β.quditDims) =
      fun pq ↦ (β.carrierEquiv (pq.2 - pq.1), β.applyL pq.1) := by rfl
@[simp] theorem foldedCodeEquiv_apply (pq : foldedBulk β.toModule) :
    foldedCodeEquiv β pq = (β.carrierEquiv (pq.2 - pq.1), β.applyL pq.1) := by rfl
@[simp] theorem foldedCodeEquiv_symm_apply (uv : AbelianPauli β.quditDims) :
    (foldedCodeEquiv β).symm uv =
      (β.applyL.symm uv.2, β.applyL.symm uv.2 + β.carrierEquiv.symm uv.1) := by rfl

/-- Symplectic pairing of two CFT images under `foldedCodeEquiv β`. -/
theorem symplecticPairing_foldedCodeEquiv (p₁ q₁ p₂ q₂ : β.toModule) :
    symplecticPairing β.quditDims (foldedCodeEquiv β (p₁, q₁)) (foldedCodeEquiv β (p₂, q₂)) =
      β.toModule.toFiniteBilinearModule.pairing (q₂ - p₂) p₁ -
        β.toModule.toFiniteBilinearModule.pairing (q₁ - p₁) p₂ := by
  rw [symplecticPairing_apply, foldedCodeEquiv_apply, foldedCodeEquiv_apply]
  simp_rw [AddMonoidHom.map_sub, Finset.sum_sub_distrib, mul_comm (β.carrierEquiv (q₁ - p₁) _)]
  rw [β.sum_toRatAddCircle_applyL_mul_carrierEquiv p₁ (q₂ - p₂),
    β.sum_toRatAddCircle_applyL_mul_carrierEquiv p₂ (q₁ - p₁)]

/-- Image of a folded subgroup `L ≤ foldedBulk β.toModule` in `AbelianPauli β.quditDims`. -/
noncomputable def codeMapSubgroup (L : AddSubgroup (foldedBulk β.toModule)) :
    AddSubgroup (AbelianPauli β.quditDims) := L.map (foldedCodeEquiv β).toAddMonoidHom
theorem codeMapSubgroup_def (L : AddSubgroup (foldedBulk β.toModule)) :
    codeMapSubgroup β L = L.map (foldedCodeEquiv β).toAddMonoidHom := by rfl
@[simp] theorem mem_codeMapSubgroup_iff (L : AddSubgroup (foldedBulk β.toModule))
    (v : AbelianPauli β.quditDims) : v ∈ codeMapSubgroup β L ↔ (foldedCodeEquiv β).symm v ∈ L :=
  AddSubgroup.mem_map_equiv (f := foldedCodeEquiv β)
theorem foldedCodeEquiv_mem_codeMapSubgroup_iff (L : AddSubgroup (foldedBulk β.toModule))
    (x : foldedBulk β.toModule) : foldedCodeEquiv β x ∈ codeMapSubgroup β L ↔ x ∈ L := by simp
theorem natCard_codeMapSubgroup (L : AddSubgroup (foldedBulk β.toModule)) :
    Nat.card (codeMapSubgroup β L) = Nat.card L :=
  (Nat.card_congr (L.equivMapOfInjective (foldedCodeEquiv β).toAddMonoidHom
    (foldedCodeEquiv β).injective).toEquiv).symm
theorem codeMapSubgroup_injective : Function.Injective (codeMapSubgroup β) := fun L₁ L₂ h ↦ by
  ext x; rw [← foldedCodeEquiv_mem_codeMapSubgroup_iff β L₁ x, h,
    foldedCodeEquiv_mem_codeMapSubgroup_iff]
theorem codeMapSubgroup_inf (L₁ L₂ : AddSubgroup (foldedBulk β.toModule)) :
    codeMapSubgroup β (L₁ ⊓ L₂) = codeMapSubgroup β L₁ ⊓ codeMapSubgroup β L₂ := by
  ext v; simp [AddSubgroup.mem_inf]

/-- Additive pairing formula on `orbifoldSubgroup D` in terms of `D.ξ`. -/
theorem symplecticPairing_foldedCodeEquiv_orbifoldSubgroup (D : HigherGauging β.toModule)
    {p₁ q₁ p₂ q₂ : β.toModule} (hq₁ : q₁ - p₁ ∈ D.Q) (hp₁ : p₁ ∈ orbifoldSector D ⟨q₁ - p₁, hq₁⟩)
    (hq₂ : q₂ - p₂ ∈ D.Q) (hp₂ : p₂ ∈ orbifoldSector D ⟨q₂ - p₂, hq₂⟩) :
    symplecticPairing β.quditDims (foldedCodeEquiv β (p₁, q₁)) (foldedCodeEquiv β (p₂, q₂)) =
      D.ξ ⟨q₁ - p₁, hq₁⟩ ⟨q₂ - p₂, hq₂⟩ - D.ξ ⟨q₂ - p₂, hq₂⟩ ⟨q₁ - p₁, hq₁⟩ := by
  have h1 := (mem_orbifoldSector_iff_pairing D ⟨q₁ - p₁, hq₁⟩ p₁).mp hp₁ ⟨q₂ - p₂, hq₂⟩
  have h2 := (mem_orbifoldSector_iff_pairing D ⟨q₂ - p₂, hq₂⟩ p₂).mp hp₂ ⟨q₁ - p₁, hq₁⟩
  rw [symplecticPairing_foldedCodeEquiv, eq_neg_of_add_eq_zero_left h1,
    eq_neg_of_add_eq_zero_left h2, sub_neg_eq_add, neg_add_eq_sub]

/-- Complex commutator phase `(D.xiComplex g₂ g₁)⁻¹ * D.xiComplex g₁ g₂` for `orbifoldSubgroup D`
elements (noting that the printed formula in `eq:stabCond` wrote its reciprocal). -/
theorem expCircle_symplecticPairing_orbifoldSubgroup (D : HigherGauging β.toModule)
    {p₁ q₁ p₂ q₂ : β.toModule} (hq₁ : q₁ - p₁ ∈ D.Q) (hp₁ : p₁ ∈ orbifoldSector D ⟨q₁ - p₁, hq₁⟩)
    (hq₂ : q₂ - p₂ ∈ D.Q) (hp₂ : p₂ ∈ orbifoldSector D ⟨q₂ - p₂, hq₂⟩) :
    expCircle (symplecticPairing β.quditDims
        (foldedCodeEquiv β (p₁, q₁)) (foldedCodeEquiv β (p₂, q₂))) =
      (D.xiComplex ⟨q₂ - p₂, hq₂⟩ ⟨q₁ - p₁, hq₁⟩)⁻¹ *
        D.xiComplex ⟨q₁ - p₁, hq₁⟩ ⟨q₂ - p₂, hq₂⟩ := by
  rw [symplecticPairing_foldedCodeEquiv_orbifoldSubgroup β D hq₁ hp₁ hq₂ hp₂, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_comm, HigherGauging.xiComplex_apply,
    HigherGauging.xiComplex_apply]

theorem expCircle_symplecticPairing_orbifoldSubgroup_sMatrix (p₁ q₁ p₂ q₂ : β.toModule) :
    expCircle (symplecticPairing β.quditDims
        (foldedCodeEquiv β (p₁, q₁)) (foldedCodeEquiv β (p₂, q₂))) =
      sMatrix β.toModule (q₂ - p₂) p₁ * (sMatrix β.toModule (q₁ - p₁) p₂)⁻¹ := by
  rw [symplecticPairing_foldedCodeEquiv, sub_eq_add_neg, AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_inv, sMatrix_apply, sMatrix_apply]

/-- **Self-dual surface iff isotropic code**: `codeMapSubgroup β (orbifoldSubgroup D)` is
symplectic isotropic iff the bulk surface operator `D` is self-dual. -/
theorem isSymplecticIsotropic_codeMapSubgroup_iff (D : HigherGauging β.toModule) :
    IsSymplecticIsotropic β.quditDims (codeMapSubgroup β (orbifoldSubgroup D)) ↔
      IsSelfDualSurface D := by
  rw [isSelfDualSurface_iff_xi_symm β.isNondegenerate D, isSymplecticIsotropic_def]
  constructor
  · intro hiso g₁ g₂
    have hm : ∀ g : D.Q, ∃ p, ∃ hq : p + g.1 - p ∈ D.Q,
        foldedCodeEquiv β (p, p + g.1) ∈ codeMapSubgroup β (orbifoldSubgroup D) ∧
        (⟨p + g.1 - p, hq⟩ : D.Q) = g ∧ p ∈ orbifoldSector D ⟨p + g.1 - p, hq⟩ := fun g ↦ by
      obtain ⟨p, hp⟩ := orbifoldSector_nonempty β.isNondegenerate D g
      have hg : p + g.1 - p ∈ D.Q := by rw [add_sub_cancel_left]; exact g.2
      have hp' : p ∈ orbifoldSector D ⟨p + g.1 - p, hg⟩ := by
        convert hp using 2; exact Subtype.ext (add_sub_cancel_left p g.1)
      exact ⟨p, hg, (foldedCodeEquiv_mem_codeMapSubgroup_iff β _ _).mpr
        ((mem_orbifoldSubgroup_iff D _).mpr ⟨hg, hp'⟩), Subtype.ext (add_sub_cancel_left _ _), hp'⟩
    obtain ⟨p₁, hg₁, hm₁, he₁, hp₁⟩ := hm g₁; obtain ⟨p₂, hg₂, hm₂, he₂, hp₂⟩ := hm g₂
    have hzero := hiso _ hm₁ _ hm₂
    rw [symplecticPairing_foldedCodeEquiv_orbifoldSubgroup β D hg₁ hp₁ hg₂ hp₂,
      sub_eq_zero] at hzero
    rwa [he₁, he₂] at hzero
  · intro hsym u hu v hv
    rw [mem_codeMapSubgroup_iff, mem_orbifoldSubgroup_iff] at hu hv
    obtain ⟨hq₁, hp₁⟩ := hu; obtain ⟨hq₂, hp₂⟩ := hv
    rw [← (foldedCodeEquiv β).apply_symm_apply u, ← (foldedCodeEquiv β).apply_symm_apply v]
    exact (symplecticPairing_foldedCodeEquiv_orbifoldSubgroup β D hq₁ hp₁ hq₂ hp₂).trans
      (by rw [hsym _ _, sub_self])

/-- **Self-dual surface iff self-dual stabilizer code**: `codeMapSubgroup β (orbifoldSubgroup D)`
is symplectic Lagrangian iff `D` is self-dual. -/
theorem isSymplecticLagrangian_codeMapSubgroup_iff (D : HigherGauging β.toModule) :
    IsSymplecticLagrangian β.quditDims (codeMapSubgroup β (orbifoldSubgroup D)) ↔
      IsSelfDualSurface D := by
  rw [isSymplecticLagrangian_iff_card, isSymplecticIsotropic_codeMapSubgroup_iff,
    natCard_codeMapSubgroup, card_orbifoldSubgroup β.isNondegenerate D, β.natCard_toModule]
  exact ⟨And.left, fun h ↦ ⟨h, rfl⟩⟩

theorem exists_selfDualStabilizer_of_isSelfDualSurface {D : HigherGauging β.toModule}
    (hD : IsSelfDualSurface D) :
    ∃ S : Subgroup (pauliGroup β.quditDims), IsSelfDualStabilizer β.quditDims S ∧
      stabilizerAbelianSubgroup β.quditDims S = codeMapSubgroup β (orbifoldSubgroup D) := by
  have hLag := (isSymplecticLagrangian_codeMapSubgroup_iff β D).mpr hD
  obtain ⟨S, hS, hSab⟩ := exists_stabilizerSubgroup_lift β.quditDims _ hLag.isSymplecticIsotropic
  exact ⟨S, (isSelfDualStabilizer_iff_isSymplecticLagrangian β.quditDims S).mpr ⟨hS, hSab ▸ hLag⟩,
    hSab⟩

theorem isSelfDualSurface_cardyGauging (A : FiniteQuadraticModule.{u}) :
    IsSelfDualSurface (cardyGauging A) := by
  rw [isSelfDualSurface_iff, orbifoldSubgroup_dualGauging]; ext ⟨p, q⟩
  rw [mem_dualSubgroup_iff, mem_orbifoldSubgroup_cardyGauging_iff,
    mem_orbifoldSubgroup_cardyGauging_iff, eq_comm]

/-- For the charge-conjugation (Cardy) CFT, every image Pauli vector has vanishing $X$-part. -/
theorem cardy_codeMap_pure_Z :
    ∀ v ∈ codeMapSubgroup β (orbifoldSubgroup (cardyGauging β.toModule)), v.1 = 0 := by
  intro v hv; rw [mem_codeMapSubgroup_iff, mem_orbifoldSubgroup_cardyGauging_iff] at hv
  have hfv : v = foldedCodeEquiv β ((foldedCodeEquiv β).symm v) :=
    ((foldedCodeEquiv β).apply_symm_apply v).symm
  rw [hfv, foldedCodeEquiv_apply, hv, sub_self, map_zero]

theorem isSymplecticLagrangian_codeMap_cardy :
    IsSymplecticLagrangian β.quditDims
      (codeMapSubgroup β (orbifoldSubgroup (cardyGauging β.toModule))) :=
  (isSymplecticLagrangian_codeMapSubgroup_iff β (cardyGauging β.toModule)).mpr
    (isSelfDualSurface_cardyGauging β.toModule)

/-- Predicate selecting Lagrangian subgroups of `foldedBulk A` realized by a self-dual surface. -/
def IsSelfDualLagrangian {A : FiniteQuadraticModule.{u}}
    (L : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) : Prop :=
  ∃ D : HigherGauging A, IsSelfDualSurface D ∧ orbifoldSubgroup D = L.1
@[simp] theorem isSelfDualLagrangian_iff {A : FiniteQuadraticModule.{u}}
    (L : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    IsSelfDualLagrangian L ↔
      ∃ D : HigherGauging A, IsSelfDualSurface D ∧ orbifoldSubgroup D = L.1 := by rfl

/-- Vertex set of the self-dual orbifold subgraph. -/
abbrev SelfDualOrbifold (A : FiniteQuadraticModule.{u}) : Type u :=
  {L : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} // IsSelfDualLagrangian L}

/-- Induced subgraph of `orbifoldGraph A` on self-dual surface operators. -/
def selfDualOrbifoldGraph (A : FiniteQuadraticModule.{u}) : SimpleGraph (SelfDualOrbifold A) :=
  (orbifoldGraph A).induce {L | IsSelfDualLagrangian L}
@[simp] theorem selfDualOrbifoldGraph_adj_iff (A : FiniteQuadraticModule.{u})
    (L₁ L₂ : SelfDualOrbifold A) :
    (selfDualOrbifoldGraph A).Adj L₁ L₂ ↔ (orbifoldGraph A).Adj L₁.1 L₂.1 := by rfl

/-- Map sending each self-dual orbifold vertex to its Lagrangian Pauli subgroup in `codeGraph`. -/
noncomputable def codeMapGraphVertex (L : SelfDualOrbifold β.toModule) :
    {W : AddSubgroup (AbelianPauli β.quditDims) // IsSymplecticLagrangian β.quditDims W} :=
  ⟨codeMapSubgroup β L.1.1, by
    obtain ⟨D, hSD, hEq⟩ := L.2; rw [← hEq]
    exact (isSymplecticLagrangian_codeMapSubgroup_iff β D).mpr hSD⟩
@[simp] theorem codeMapGraphVertex_coe (L : SelfDualOrbifold β.toModule) :
    (codeMapGraphVertex β L).1 = codeMapSubgroup β L.1.1 := by rfl
theorem codeMapGraphVertex_injective : Function.Injective (codeMapGraphVertex β) := fun _ _ h ↦
  Subtype.ext (Subtype.ext (codeMapSubgroup_injective β (congrArg Subtype.val h)))

theorem codeMapGraph_adj_iff (L₁ L₂ : SelfDualOrbifold β.toModule) :
    (codeGraph β.quditDims).Adj (codeMapGraphVertex β L₁) (codeMapGraphVertex β L₂) ↔
      (selfDualOrbifoldGraph β.toModule).Adj L₁ L₂ := by
  rw [codeGraph_adj, selfDualOrbifoldGraph_adj_iff, orbifoldGraph_adj_iff, codeMapGraphVertex_coe,
    codeMapGraphVertex_coe, ← codeMapSubgroup_inf, natCard_codeMapSubgroup]
  exact ⟨fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (congrArg (codeMapGraphVertex β) (Subtype.ext h)), hc⟩,
    fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val (codeMapGraphVertex_injective β h)), hc⟩⟩

/-- **Graph Embedding Theorem**: $\mu$ embeds the self-dual orbifold subgraph into `codeGraph`. -/
noncomputable def codeMapGraphEmbedding :
    selfDualOrbifoldGraph β.toModule ↪g codeGraph β.quditDims where
  toFun := codeMapGraphVertex β; inj' := codeMapGraphVertex_injective β
  map_rel_iff' := codeMapGraph_adj_iff β _ _
@[simp] theorem codeMapGraphEmbedding_apply (L : SelfDualOrbifold β.toModule) :
    codeMapGraphEmbedding β L = codeMapGraphVertex β L := by rfl

/-- Isomorphism preserving edge intersection labels between `orbifoldGraph` and `codeGraph`. -/
noncomputable def codeMapEdgeLabelEquiv (L₁ L₂ : SelfDualOrbifold β.toModule) :
    orbifoldEdgeLabel L₁.1 L₂.1 ≃+
      codeEdgeLabel (codeMapGraphVertex β L₁) (codeMapGraphVertex β L₂) :=
  (AddEquiv.addSubgroupCongr (orbifoldEdgeLabel_apply L₁.1 L₂.1)).trans
    (((L₁.1.1 ⊓ L₂.1.1).equivMapOfInjective (foldedCodeEquiv β).toAddMonoidHom
      (foldedCodeEquiv β).injective).trans
      (AddEquiv.addSubgroupCongr ((codeMapSubgroup_inf β L₁.1.1 L₂.1.1).trans
        (codeEdgeLabel_apply (codeMapGraphVertex β L₁) (codeMapGraphVertex β L₂)).symm)))

/-! ### 4. Gapped Interfaces and Non-Self-Dual Subcodes (Section 5.1) -/

/-- Pullback $\mu^{-1}(A) \le A_{\mathrm{bulk}} \times \overline{A_{\mathrm{bulk}}}$ of condensed
bosonic Wilson lines defining the gapped interface $\mathcal{W}$. -/
noncomputable def interfaceCondensedLines (A : AddSubgroup (AbelianPauli β.quditDims)) :
    AddSubgroup (foldedBulk β.toModule) := A.comap (foldedCodeEquiv β).toAddMonoidHom
@[simp] theorem mem_interfaceCondensedLines_iff (A : AddSubgroup (AbelianPauli β.quditDims))
    (x : foldedBulk β.toModule) : x ∈ interfaceCondensedLines β A ↔ foldedCodeEquiv β x ∈ A :=
  by rfl

section Interfaces

variable {D : HigherGauging β.toModule} {A : AddSubgroup (AbelianPauli β.quditDims)}
  (hA : A ≤ codeMapSubgroup β (orbifoldSubgroup D))
include hA

theorem interfaceCondensedLines_le_orbifoldSubgroup :
    interfaceCondensedLines β A ≤ orbifoldSubgroup D := fun x hx ↦
  (foldedCodeEquiv_mem_codeMapSubgroup_iff β (orbifoldSubgroup D) x).mp (hA hx)

theorem isIsotropic_interfaceCondensedLines :
    (foldedBulk β.toModule).IsIsotropic (interfaceCondensedLines β A) :=
  FiniteQuadraticModule.IsIsotropic.mono _ (isIsotropic_orbifoldSubgroup D)
    (interfaceCondensedLines_le_orbifoldSubgroup β hA)

theorem isNondegenerate_orthogonalQuotient_interfaceCondensedLines :
    ((foldedBulk β.toModule).orthogonalQuotient (interfaceCondensedLines β A)
      (isIsotropic_interfaceCondensedLines β hA)).IsNondegenerate :=
  FiniteQuadraticModule.IsNondegenerate.isNondegenerate_orthogonalQuotient _
    ((isNondegenerate_foldedBulk _).mpr β.isNondegenerate)
    (isIsotropic_interfaceCondensedLines β hA)

theorem natCard_orthogonalQuotient_interfaceCondensedLines_mul_sq :
    Nat.card ((foldedBulk β.toModule).orthogonalQuotient (interfaceCondensedLines β A)
        (isIsotropic_interfaceCondensedLines β hA)) * Nat.card A ^ 2 =
      Nat.card β.toModule ^ 2 := by
  have heq : Nat.card (interfaceCondensedLines β A) = Nat.card A := Nat.card_congr
    { toFun := fun x ↦ ⟨foldedCodeEquiv β x.1, x.2⟩
      invFun := fun y ↦ ⟨(foldedCodeEquiv β).symm y.1, (mem_interfaceCondensedLines_iff β A _).mpr
        (by rw [(foldedCodeEquiv β).apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext ((foldedCodeEquiv β).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((foldedCodeEquiv β).apply_symm_apply y.1) }
  have hmul := FiniteQuadraticModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq
    (foldedBulk β.toModule) ((isNondegenerate_foldedBulk β.toModule).mpr β.isNondegenerate)
    (isIsotropic_interfaceCondensedLines β hA)
  have hcard : Nat.card (foldedBulk β.toModule) = Nat.card β.toModule ^ 2 := by
    rw [foldedBulk_def, Nat.card_prod]; exact (pow_two (Nat.card β.toModule)).symm
  rwa [heq, hcard] at hmul

/-- **Gapped Interface Nontriviality Theorem (Sec 5.1)**: the condensed bulk theory
$(\mathcal{I} \times \overline{\mathcal{I}}) / \mu^{-1}(A)$ is nontrivial iff $A$ is a proper
subgroup of $\mu(K_{(Q,[\sigma])})$. -/
theorem one_lt_card_orthogonalQuotient_interfaceCondensedLines_iff :
    1 < Nat.card ((foldedBulk β.toModule).orthogonalQuotient (interfaceCondensedLines β A)
        (isIsotropic_interfaceCondensedLines β hA)) ↔
      A < codeMapSubgroup β (orbifoldSubgroup D) := by
  let H := interfaceCondensedLines β A; let hH := isIsotropic_interfaceCondensedLines β hA
  let Q := (foldedBulk β.toModule).orthogonalQuotient H hH
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hne_one : 1 < Nat.card Q ↔ Nat.card Q ≠ 1 := by omega
  have hcard_eq : Nat.card Q =
      Nat.card ((foldedBulk β.toModule).toFiniteBilinearModule.orthogonalQuotient H) :=
    Nat.card_congr ((foldedBulk β.toModule).orthogonalQuotientUnderlyingEquiv H hH).toEquiv
  rw [hne_one, ne_eq, hcard_eq,
    (foldedBulk β.toModule).toFiniteBilinearModule.card_orthogonalQuotient_eq_one_iff_isLagrangian
      hH.toFiniteBilinearModule]
  constructor
  · intro hnotLag; refine lt_of_le_of_ne hA fun heq ↦ hnotLag ?_
    have hHD : interfaceCondensedLines β A = orbifoldSubgroup D := by
      ext x; rw [mem_interfaceCondensedLines_iff, heq, foldedCodeEquiv_mem_codeMapSubgroup_iff]
    rw [hHD]; exact (isLagrangian_orbifoldSubgroup β.isNondegenerate D).toFiniteBilinearModule
  · intro hlt hLag
    have hmul := natCard_orthogonalQuotient_interfaceCondensedLines_mul_sq β hA
    have h1 : Nat.card Q = 1 := hcard_eq.trans (((foldedBulk β.toModule).toFiniteBilinearModule
      |>.card_orthogonalQuotient_eq_one_iff_isLagrangian hH.toFiniteBilinearModule).mpr hLag)
    rw [show Nat.card ((foldedBulk β.toModule).orthogonalQuotient H hH) = 1 from h1, one_mul,
      ← card_orbifoldSubgroup β.isNondegenerate D,
      ← natCard_codeMapSubgroup β (orbifoldSubgroup D)] at hmul
    exact hlt.ne (AddSubgroup.eq_of_le_of_card_ge hA
      ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hmul).symm.le)

theorem isSymplecticIsotropic_of_le_codeMapSubgroup (hD : IsSelfDualSurface D) :
    IsSymplecticIsotropic β.quditDims A := by
  have hiso := (isSymplecticIsotropic_codeMapSubgroup_iff β D).mpr hD
  rw [isSymplecticIsotropic_def] at hiso ⊢; exact fun _ hu _ hv ↦ hiso _ (hA hu) _ (hA hv)

theorem not_isSymplecticLagrangian_iff_one_lt_card_interfaceQuotient (hD : IsSelfDualSurface D) :
    ¬ IsSymplecticLagrangian β.quditDims A ↔
      1 < Nat.card ((foldedBulk β.toModule).orthogonalQuotient (interfaceCondensedLines β A)
        (isIsotropic_interfaceCondensedLines β hA)) := by
  rw [one_lt_card_orthogonalQuotient_interfaceCondensedLines_iff β hA, lt_iff_le_and_ne]
  have hLagD := (isSymplecticLagrangian_codeMapSubgroup_iff β D).mpr hD
  refine ⟨fun hnot ↦ ⟨hA, fun heq ↦ hnot (heq ▸ hLagD)⟩, fun ⟨_, hne⟩ hLagA ↦ hne ?_⟩
  rw [isSymplecticLagrangian_iff_card, ← β.natCard_toModule,
    ← card_orbifoldSubgroup β.isNondegenerate D, ← natCard_codeMapSubgroup] at hLagA
  exact AddSubgroup.eq_of_le_of_card_ge hA hLagA.2.symm.le

theorem card_interfaceQuotient_eq_finrank_codeSubspace_sq {S : Subgroup (pauliGroup β.quditDims)}
    (hS : IsStabilizerSubgroup β.quditDims S) (hSab : stabilizerAbelianSubgroup β.quditDims S = A) :
    Nat.card ((foldedBulk β.toModule).orthogonalQuotient (interfaceCondensedLines β A)
        (isIsotropic_interfaceCondensedLines β hA)) =
      Module.finrank ℂ (codeSubspace β.quditDims S) ^ 2 := by
  have hmul := natCard_mul_finrank_codeSubspace β.quditDims hS
  rw [← β.natCard_toModule, hS.natCard_eq, hSab] at hmul
  have hq := natCard_orthogonalQuotient_interfaceCondensedLines_mul_sq β hA
  rw [← hmul, mul_pow, mul_comm (Nat.card A ^ 2)] at hq
  exact Nat.mul_right_cancel (pow_pos Nat.card_pos 2) hq

end Interfaces

end CodeMap

/-! ### 5. Erratum 1: Odd Prime-Power $L$-Matrix Classification Gap -/

/-- The paper's printed odd prime-power $L$-coefficients (`L_{B_{p^r}} = 2`, `L_{A_{p^r}} = 4`). -/
def paperOddL (isB : Bool) : ℤ := if isB then 2 else 4
theorem paperOddL_def (isB : Bool) : paperOddL isB = if isB then 2 else 4 := by rfl
@[simp] theorem paperOddL_true : paperOddL true = 2 := by rfl
@[simp] theorem paperOddL_false : paperOddL false = 4 := by rfl

/-- When `(2 / p) = -1`, `L = 4` and `L = 2` represent distinct isometry classes. -/
theorem not_nonempty_isometry_oddCyclic_four_two {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) (r : ℕ)
    (hleg : legendreSym p 2 = -1) :
    ¬ Nonempty (FiniteQuadraticModule.Isometry
      (FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp_odd.pow 4)
      (FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp_odd.pow 2)) := by
  intro ⟨f⟩; have hp_prime : Nat.Prime p := Fact.out
  obtain ⟨u, hu⟩ := (FiniteQuadraticModule.nonempty_isometry_oddCyclic_iff _ _ _ _).mp ⟨f⟩
  have hcast := congrArg (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p)) hu
  simp only [map_intCast, map_mul, map_pow] at hcast
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hp_odd even_two
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h)
  have hsq : IsSquare ((2 : ℤ) : ZMod p) :=
    ⟨ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r)) (ZMod p) (u : ZMod (p ^ (r + 1))), by
      rw [← sq, Int.cast_ofNat]; refine mul_left_cancel₀ h2ne ?_
      have hcast' : (4 : ZMod p) = 2 * (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero r))
          (ZMod p) (u : ZMod (p ^ (r + 1)))) ^ 2 := by simpa using hcast
      linear_combination hcast'⟩
  have h1 := (legendreSym.eq_one_iff p (by simpa only [Int.cast_ofNat] using h2ne)).mpr hsq
  rw [hleg] at h1; exact absurd h1 (by decide)

/-- When `(2 / p) = -1`, `paperOddL false = 4` and `paperOddL true = 2` exhaust all
nondegenerate odd cyclic modules of order `p ^ (r + 1)`. -/
theorem exists_isometry_paperOddL_of_legendreSym_two_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) (r : ℕ) (hleg : legendreSym p 2 = -1) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) :
    ∃ isB : Bool, Nonempty (FiniteQuadraticModule.Isometry
      (FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp_odd.pow θ)
      (FiniteQuadraticModule.oddCyclic (p ^ (r + 1)) hp_odd.pow (paperOddL isB))) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hcop : IsCoprime (p : ℤ) θ :=
    (show IsCoprime ((p : ℤ) * (p ^ r : ℕ)) θ by convert hθ using 1; push_cast; rw [pow_succ'])
      |>.of_mul_left_left
  have hθ0 : (θ : ZMod p) ≠ 0 := ((ZMod.isUnit_intCast_iff_isCoprime θ p).mpr hcop).ne_zero
  rcases legendreSym.eq_one_or_neg_one p hθ0 with h1 | hm1
  · have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hp_odd even_two
    have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h)
    have h4 : legendreSym p 4 = 1 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact legendreSym.sq_one' p h2ne
    exact ⟨false, FiniteQuadraticModule.nonempty_isometry_oddCyclic_of_legendreSym_eq hp_odd
      (r + 1) hcop (h1.trans h4.symm)⟩
  · exact ⟨true, FiniteQuadraticModule.nonempty_isometry_oddCyclic_of_legendreSym_eq hp_odd
      (r + 1) hcop (hm1.trans hleg.symm)⟩

theorem not_nonempty_isometry_oddCyclic_three_four_two (r : ℕ) :
    ¬ Nonempty (FiniteQuadraticModule.Isometry
      (FiniteQuadraticModule.oddCyclic (3 ^ (r + 1)) (by decide : Odd 3).pow 4)
      (FiniteQuadraticModule.oddCyclic (3 ^ (r + 1)) (by decide : Odd 3).pow 2)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact not_nonempty_isometry_oddCyclic_four_two (by decide) r
    (by rw [legendreSym.at_two (by decide)]; decide)

/-- Erratum 1 counterexample (`p = 7`): `oddCyclic 7 _ 4` and `oddCyclic 7 _ 2` are isometric. -/
theorem nonempty_isometry_oddCyclic_seven_four_two :
    Nonempty (FiniteQuadraticModule.Isometry
      (FiniteQuadraticModule.oddCyclic 7 (by decide) 4)
      (FiniteQuadraticModule.oddCyclic 7 (by decide) 2)) :=
  (FiniteQuadraticModule.nonempty_isometry_oddCyclic_iff 7 (by decide) 4 2).mpr
    ⟨⟨(3 : ZMod 7), (5 : ZMod 7), by decide, by decide⟩, by decide⟩

theorem isNondegenerate_oddCyclic_seven_six :
    (FiniteQuadraticModule.oddCyclic 7 (by decide) 6).IsNondegenerate :=
  (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 7 (by decide) 6).mpr ⟨1, -1, by ring⟩

/-- Erratum 1 missing class (`p = 7`): `oddCyclic 7 _ 6` is not isometric to either of `2, 4`. -/
theorem not_nonempty_isometry_oddCyclic_seven_six_paperOddL (isB : Bool) :
    ¬ Nonempty (FiniteQuadraticModule.Isometry
      (FiniteQuadraticModule.oddCyclic 7 (by decide) 6)
      (FiniteQuadraticModule.oddCyclic 7 (by decide) (paperOddL isB))) := by
  rw [FiniteQuadraticModule.nonempty_isometry_oddCyclic_iff]; cases isB <;> decide

end Papers.arxiv_2311_13680
