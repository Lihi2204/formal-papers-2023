module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Nijenhuis
   operators on Leibniz algebras", arXiv:2306.06428, https://arxiv.org/abs/2306.06428, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105057. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06428.Representations
public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Cohomology

import TauCeti.Data.Fin.Tuple.Basic

/-!
# Nijenhuis Operator Cochain Complex and Cartan Calculus

This module formalizes the Nijenhuis operator cochain complex and cohomology theory of a Nijenhuis
left Leibniz `R`-algebra `(L, N)` with coefficients in a Nijenhuis Leibniz bimodule `B` over an
arbitrary commutative ring `R` (`arXiv:2306.06428v1`, Section 4, first part):

- Defines both the unadjusted deformed Loday–Pirashvili coboundary `unadjustedOpCoboundary` and the
  sharp Nijenhuis operator coboundary `opCoboundary = unadjustedOpCoboundary - δ^n ∘ compOp`.
- Establishes the Nijenhuis operator Cartan calculus (`opLieDeriv`, Cartan magic homotopy formula,
  commutator identity, and coboundary equivariance) to prove `opCoboundary² = 0` in all degrees.
- Constructs the concrete cohomology modules `opCohomology`, the categorical cochain complex
  `opCochainComplex` in `ModuleCat R`, and the `R`-linear equivalence
  `opCohomologyEquivModuleCatHomology`.

## Main declarations

- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.unadjustedOpCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.compOp`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCoboundary`: unadjusted and sharp Nijenhuis
  operator coboundary maps on multilinear cochains.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opLieDeriv`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCartan_magic`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opLieDeriv_commutator`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opLieDeriv_opCoboundary`: Cartan calculus on
  the Nijenhuis operator cochain complex.
- `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCoboundary_comp_opCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCocycles`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCoboundaries`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCohomology`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCochainComplex`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCohomologyEquivModuleCatHomology`:
  square-zero law, operator cohomology modules, and categorical homology equivalence.

## Source correspondence

- `main.tex`, `\label{chap4}` (lines 422–440):
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.unadjustedOpCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCoboundary_comp_opCoboundary`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCohomology`,
  `Papers.arxiv_2306_06428.NijenhuisLeibnizBimodule.opCochainComplex`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06428

open CategoryTheory

namespace NijenhuisLeibnizBimodule

universe u v w

section OpCochainComplex

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]
variable {N : L →ₗ[R] L}

private lemma compLinearMap_ofVal_valLinearEquiv (hN : IsNijenhuisOp N)
    {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    (f.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap).compLinearMap
      (fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) = f := by ext v; simp

private lemma compLinearMap_valLinearEquiv_ofVal (hN : IsNijenhuisOp N)
    {n : ℕ} (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ DeformedNijenhuisLeibniz hN) V) :
    (f.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap).compLinearMap
      (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) = f := by ext v; simp

private lemma compLinearMap_valLinearEquiv_leibnizInterior
    (hN : IsNijenhuisOp N) {n : ℕ} (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    (LeibnizBimodule.leibnizInterior R x f).compLinearMap
        (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) =
      LeibnizBimodule.leibnizInterior R (DeformedNijenhuisLeibniz.ofVal hN x)
        (f.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) := by
  ext v; simp only [MultilinearMap.compLinearMap_apply, LeibnizBimodule.leibnizInterior_apply,
    LinearEquiv.coe_coe, DeformedNijenhuisLeibniz.valLinearEquiv_apply]
  congr 1; ext k; cases k using Fin.cases <;> simp

private lemma leibnizInterior_compLinearMap_ofVal (hN : IsNijenhuisOp N)
    {n : ℕ} (x : L)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ DeformedNijenhuisLeibniz hN) V) :
    LeibnizBimodule.leibnizInterior R x
        (f.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) =
      (LeibnizBimodule.leibnizInterior R (DeformedNijenhuisLeibniz.ofVal hN x) f).compLinearMap
        fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap := by
  ext v; simp only [MultilinearMap.compLinearMap_apply, LeibnizBimodule.leibnizInterior_apply]
  congr 1; ext k; cases k using Fin.cases <;> rfl

/-- Unadjusted degree-`n` Nijenhuis operator coboundary on `MultilinearMap R (fun _ : Fin n ↦ L) V`,
obtained by transporting the Loday–Pirashvili coboundary of `(B.deformed hN).toLeibnizBimodule`
along `DeformedNijenhuisLeibniz.valLinearEquiv hN`. -/
def unadjustedOpCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V where
  toFun g :=
    ((B.deformed hN).toLeibnizBimodule.coboundary n
      (g.compLinearMap fun _ ↦
        (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)).compLinearMap
      fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap
  map_add' g₁ g₂ := by
    rw [show (g₁ + g₂).compLinearMap
        (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) =
        g₁.compLinearMap _ + g₂.compLinearMap _ from rfl, map_add]; rfl
  map_smul' r g := by
    rw [show (r • g).compLinearMap
        (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) =
        r • g.compLinearMap _ from rfl, map_smul]; rfl

/-- Definitional characterization of `B.unadjustedOpCoboundary`. -/
theorem unadjustedOpCoboundary_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    B.unadjustedOpCoboundary hN n g =
      ((B.deformed hN).toLeibnizBimodule.coboundary n
        (g.compLinearMap fun _ ↦
          (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)).compLinearMap
        fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap := rfl

/-- Pointwise evaluation formula for `B.unadjustedOpCoboundary`. -/
theorem unadjustedOpCoboundary_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) (x : Fin (n + 1) → L) :
    B.unadjustedOpCoboundary hN n g x =
      (∑ i : Fin n, (-1 : ℤ) ^ i.val •
        B.deformedLact (x i.castSucc) (g (i.castSucc.removeNth x))) +
      (-1 : ℤ) ^ (n + 1) • B.deformedRact (g (Fin.init x)) (x (Fin.last n)) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          g (Function.update (i.castSucc.removeNth x) j
            (nijenhuisBracket N (x i.castSucc) (x j.succ))) := by
  rw [unadjustedOpCoboundary_def, MultilinearMap.compLinearMap_apply,
    LeibnizBimodule.coboundary_apply]
  simp only [LinearEquiv.coe_coe, MultilinearMap.compLinearMap_apply,
    DeformedNijenhuisLeibniz.valLinearEquiv_apply, DeformedNijenhuisLeibniz.lie_ofVal]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) rfl)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 2; ext l
  rcases eq_or_ne l j with rfl | hne <;> simp [Function.update_of_ne, Fin.removeNth_apply, *]

/-- The unadjusted operator coboundary itself satisfies `∂_{unadj}^{n+1} ∘ ∂_{unadj}^n = 0` as a
transported Loday–Pirashvili differential of `B.deformed hN`. -/
@[simp] theorem unadjustedOpCoboundary_unadjustedOpCoboundary_apply
    (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    B.unadjustedOpCoboundary hN (n + 1) (B.unadjustedOpCoboundary hN n g) = 0 := by
  rw [unadjustedOpCoboundary_def, unadjustedOpCoboundary_def,
    compLinearMap_valLinearEquiv_ofVal,
    (B.deformed hN).toLeibnizBimodule.coboundary_coboundary_apply]
  ext x; simp

/-- Post-composition `g ↦ B.op ∘ g` on degree-`n` multilinear cochains. -/
def compOp (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V where
  toFun g := B.op.compMultilinearMap g
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

/-- Definitional characterization of `B.compOp`. -/
theorem compOp_def (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    B.compOp n g = B.op.compMultilinearMap g := rfl

@[simp] theorem compOp_apply (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) (v : Fin n → L) :
    B.compOp n g v = B.op (g v) := rfl

@[simp] theorem leibnizInterior_compOp (B : NijenhuisLeibnizBimodule R L V N) (n : ℕ) (x : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    LeibnizBimodule.leibnizInterior R x (B.compOp (n + 1) g) =
      B.compOp n (LeibnizBimodule.leibnizInterior R x g) := rfl

/-- Sharp degree-`n` Nijenhuis operator coboundary
`∂^n = unadjustedOpCoboundary hN n - δ^n ∘ compOp n`. -/
def opCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V :=
  B.unadjustedOpCoboundary hN n - (B.toLeibnizBimodule.coboundary n).comp (B.compOp n)

/-- Definitional characterization of `B.opCoboundary`. -/
theorem opCoboundary_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCoboundary hN n =
      B.unadjustedOpCoboundary hN n - (B.toLeibnizBimodule.coboundary n).comp (B.compOp n) :=
  rfl

/-- Pointwise evaluation formula for the Nijenhuis operator coboundary `B.opCoboundary hN n`. -/
@[simp, grind =]
theorem opCoboundary_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) (x : Fin (n + 1) → L) :
    B.opCoboundary hN n g x =
      (∑ i : Fin n, (-1 : ℤ) ^ i.val •
        (B.lact (N (x i.castSucc)) (g (i.castSucc.removeNth x)) -
          B.op (B.lact (x i.castSucc) (g (i.castSucc.removeNth x))))) +
      (-1 : ℤ) ^ (n + 1) •
        (B.ract (g (Fin.init x)) (N (x (Fin.last n))) -
          B.op (B.ract (g (Fin.init x)) (x (Fin.last n)))) +
      ∑ i : Fin n, ∑ j ∈ Finset.Ici i,
        (-1 : ℤ) ^ (i.val + 1) •
          (g (Function.update (i.castSucc.removeNth x) j
            (nijenhuisBracket N (x i.castSucc) (x j.succ))) -
            B.op (g (Function.update (i.castSucc.removeNth x) j ⁅x i.castSucc, x j.succ⁆))) := by
  rw [opCoboundary_def, LinearMap.sub_apply, sub_apply, LinearMap.comp_apply,
    unadjustedOpCoboundary_apply, LeibnizBimodule.coboundary_apply]
  simp only [deformedLact_apply, deformedRact_apply, compOp_apply, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-- Explicit degree-`0` evaluation formula for `B.opCoboundary`. -/
theorem opCoboundary_zero_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) (x : Fin 1 → L) :
    B.opCoboundary hN 0 g x = -B.ract (g 0) (N (x 0)) + B.op (B.ract (g 0) (x 0)) := by
  rw [opCoboundary_apply]
  have hinit : Fin.init x = (0 : Fin 0 → L) := Subsingleton.elim _ _
  simp [hinit]; abel

/-- Explicit degree-`1` evaluation formula for `B.opCoboundary`. -/
theorem opCoboundary_one_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) V) (x : Fin 2 → L) :
    B.opCoboundary hN 1 g x =
      B.lact (N (x 0)) (g ![x 1]) + B.ract (g ![x 0]) (N (x 1)) -
        B.op (B.lact (x 0) (g ![x 1]) + B.ract (g ![x 0]) (x 1) - g ![⁅x 0, x 1⁆]) -
        g ![nijenhuisBracket N (x 0) (x 1)] := by
  rw [opCoboundary_apply]
  have h1 : (0 : Fin 2).removeNth x = ![x 1] := by ext i; fin_cases i; rfl
  have h2 : Fin.init x = ![x 0] := by ext i; fin_cases i; rfl
  have h3 : Finset.Ici (0 : Fin 1) = {0} := by ext i; fin_cases i; simp
  have h4 : Function.update ![x 1] (0 : Fin 1) (nijenhuisBracket N (x 0) (x 1)) =
      ![nijenhuisBracket N (x 0) (x 1)] := by ext i; fin_cases i; rfl
  have h5 : Function.update ![x 1] (0 : Fin 1) ⁅x 0, x 1⁆ = ![⁅x 0, x 1⁆] := by
    ext i; fin_cases i; rfl
  simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.val_zero, Fin.last, h1, h2, h3,
    Finset.sum_singleton, Fin.succ_zero_eq_one, h4, h5, map_sub, map_add]
  norm_num; abel

/-- Post-composing with `B.op` commutes with `B.opCoboundary hN n`. -/
theorem opCoboundary_compOp (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    B.op.compMultilinearMap (B.opCoboundary hN n g) =
      B.opCoboundary hN n (B.op.compMultilinearMap g) := by
  ext x
  simp only [LinearMap.compMultilinearMap_apply, opCoboundary_apply, map_add, map_sum,
    map_zsmul, map_sub]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· • ·) rfl ?_
    rw [B.lact_op (x i.castSucc) (g (i.castSucc.removeNth x)), map_sub, map_add]; abel
  · refine congrArg₂ (· • ·) rfl ?_
    rw [B.ract_op (g (Fin.init x)) (x (Fin.last n)), map_sub, map_add]; abel

/-- Coadjoint Lie derivative on the Nijenhuis operator cochain complex. -/
def opLieDeriv (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (x : L) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V :=
  { toFun := fun g ↦
      ((B.deformed hN).toLeibnizBimodule.coadjointLieDeriv n (DeformedNijenhuisLeibniz.ofVal hN x)
        (g.compLinearMap fun _ ↦
          (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)).compLinearMap
        fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap
    map_add' := fun g₁ g₂ ↦ by
      rw [show (g₁ + g₂).compLinearMap
          (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) =
          g₁.compLinearMap _ + g₂.compLinearMap _ from rfl, map_add]; rfl
    map_smul' := fun r g ↦ by
      rw [show (r • g).compLinearMap
          (fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap) =
          r • g.compLinearMap _ from rfl, map_smul]; rfl } -
    (B.toLeibnizBimodule.coadjointLieDeriv n x).comp (B.compOp n)

/-- Pointwise evaluation formula for `B.opLieDeriv hN n x g`. -/
@[simp, grind =]
theorem opLieDeriv_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (x : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) (v : Fin n → L) :
    B.opLieDeriv hN n x g v =
      B.lact (N x) (g v) - B.op (B.lact x (g v)) -
        ∑ k : Fin n,
          (g (Function.update v k (nijenhuisBracket N x (v k))) -
            B.op (g (Function.update v k ⁅x, v k⁆))) := by
  change ((B.deformed hN).toLeibnizBimodule.coadjointLieDeriv n
      (DeformedNijenhuisLeibniz.ofVal hN x)
      (g.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap))
        (fun i ↦ DeformedNijenhuisLeibniz.ofVal hN (v i)) -
      B.toLeibnizBimodule.coadjointLieDeriv n x (B.compOp n g) v = _
  rw [LeibnizBimodule.coadjointLieDeriv_apply, LeibnizBimodule.coadjointLieDeriv_apply]
  change B.deformedLact (DeformedNijenhuisLeibniz.ofVal hN x).val _ - _ -
      (B.lact x (B.op (g v)) - ∑ k : Fin n, B.op (g (Function.update v k ⁅x, v k⁆))) = _
  have h1 : (g.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)
      (fun i ↦ DeformedNijenhuisLeibniz.ofVal hN (v i)) = g v := by simp
  have h2 : (∑ k : Fin n, (g.compLinearMap fun _ ↦
        (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)
          (Function.update (fun i ↦ DeformedNijenhuisLeibniz.ofVal hN (v i)) k
            ⁅DeformedNijenhuisLeibniz.ofVal hN x, DeformedNijenhuisLeibniz.ofVal hN (v k)⁆)) =
      ∑ k : Fin n, g (Function.update v k (nijenhuisBracket N x (v k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MultilinearMap.compLinearMap_apply]; congr 1; ext l
    rcases eq_or_ne l k with rfl | hne <;> simp [Function.update_of_ne, *]
  rw [DeformedNijenhuisLeibniz.val_ofVal, h1, h2, deformedLact_apply, Finset.sum_sub_distrib]; abel

/-- In degree `0`, `B.opLieDeriv` acts solely through `B.lact (N x)` and `B.op ∘ B.lact x`. -/
theorem opLieDeriv_zero_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) (v : Fin 0 → L) :
    B.opLieDeriv hN 0 x g v = B.lact (N x) (g v) - B.op (B.lact x (g v)) := by
  simp [opLieDeriv_apply]

/-- Cartan magic homotopy formula `ι_x (∂^{n+1} g) + ∂^n (ι_x g) = θ^{op}_x g`. -/
theorem opCartan_magic
    (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N)
    (n : ℕ) (x : L) (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    LeibnizBimodule.leibnizInterior R x (B.opCoboundary hN (n + 1) g) +
      B.opCoboundary hN n (LeibnizBimodule.leibnizInterior R x g) =
      B.opLieDeriv hN (n + 1) x g := by
  have hdef :=
    (B.deformed hN).toLeibnizBimodule.leibnizInterior_coboundary_add_coboundary_leibnizInterior
      n (DeformedNijenhuisLeibniz.ofVal hN x)
      (g.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)
  have hdef' := congrArg
    (fun h : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ DeformedNijenhuisLeibniz hN) V ↦
      h.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) hdef
  rw [show ∀ a b : MultilinearMap (RingHom.id R)
        (fun _ : Fin (n + 1) ↦ DeformedNijenhuisLeibniz hN) V,
      (a + b).compLinearMap (fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) =
        a.compLinearMap _ + b.compLinearMap _ from fun _ _ ↦ rfl,
    ← leibnizInterior_compLinearMap_ofVal, ← compLinearMap_valLinearEquiv_leibnizInterior] at hdef'
  have horig := B.toLeibnizBimodule.leibnizInterior_coboundary_add_coboundary_leibnizInterior
    n x (B.compOp (n + 1) g)
  rw [leibnizInterior_compOp] at horig
  have hsub := congrArg₂ (· - ·) hdef' horig
  change
    (LeibnizBimodule.leibnizInterior R x (B.unadjustedOpCoboundary hN (n + 1) g) +
        B.unadjustedOpCoboundary hN n (LeibnizBimodule.leibnizInterior R x g)) -
      (LeibnizBimodule.leibnizInterior R x
          (B.toLeibnizBimodule.coboundary (n + 1) (B.compOp (n + 1) g)) +
        B.toLeibnizBimodule.coboundary n (B.compOp n (LeibnizBimodule.leibnizInterior R x g))) =
      B.opLieDeriv hN (n + 1) x g at hsub
  rw [← hsub]; simp only [opCoboundary_def, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  abel

/-- Rearranged Cartan homotopy formula `ι_x (∂^{n+1} g) = θ^{op}_x g - ∂^n (ι_x g)`. -/
theorem leibnizInterior_opCoboundary_succ (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (x : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    LeibnizBimodule.leibnizInterior R x (B.opCoboundary hN (n + 1) g) =
      B.opLieDeriv hN (n + 1) x g -
        B.opCoboundary hN n (LeibnizBimodule.leibnizInterior R x g) :=
  eq_sub_of_add_eq (B.opCartan_magic hN n x g)

/-- Post-composing with `B.op` commutes with `B.opLieDeriv`. -/
theorem opLieDeriv_compOp (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (x : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    B.opLieDeriv hN n x (B.op.compMultilinearMap g) =
      B.op.compMultilinearMap (B.opLieDeriv hN n x g) := by
  ext v; simp only [opLieDeriv_apply, LinearMap.compMultilinearMap_apply, map_sub, map_sum,
    B.lact_op, map_add]; abel

/-- Lie–insertion commutator identity for `B.opLieDeriv`. -/
theorem leibnizInterior_opLieDeriv (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (x y : L)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    LeibnizBimodule.leibnizInterior R y (B.opLieDeriv hN (n + 1) x g) =
      B.opLieDeriv hN n x (LeibnizBimodule.leibnizInterior R y g) -
        LeibnizBimodule.leibnizInterior R (nijenhuisBracket N x y) g +
        B.op.compMultilinearMap (LeibnizBimodule.leibnizInterior R ⁅x, y⁆ g) := by
  have hdef := (B.deformed hN).toLeibnizBimodule.leibnizInterior_coadjointLieDeriv n
    (DeformedNijenhuisLeibniz.ofVal hN x) (DeformedNijenhuisLeibniz.ofVal hN y)
    (g.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)
  have hdef' := congrArg
    (fun h : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ DeformedNijenhuisLeibniz hN) V ↦
      h.compLinearMap fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) hdef
  rw [show ∀ a b : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ DeformedNijenhuisLeibniz hN) V,
      (a - b).compLinearMap (fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap) =
        a.compLinearMap _ - b.compLinearMap _ from fun _ _ ↦ rfl,
    ← leibnizInterior_compLinearMap_ofVal, ← compLinearMap_valLinearEquiv_leibnizInterior,
    DeformedNijenhuisLeibniz.lie_ofVal, ← compLinearMap_valLinearEquiv_leibnizInterior,
    compLinearMap_ofVal_valLinearEquiv] at hdef'
  have horig := B.toLeibnizBimodule.leibnizInterior_coadjointLieDeriv n x y (B.compOp (n + 1) g)
  rw [leibnizInterior_compOp] at horig
  have hsub := congrArg₂ (· - ·) hdef' horig
  let U := fun (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) ↦
    ((B.deformed hN).toLeibnizBimodule.coadjointLieDeriv k (DeformedNijenhuisLeibniz.ofVal hN x)
      (h.compLinearMap fun _ ↦
        (DeformedNijenhuisLeibniz.valLinearEquiv hN).toLinearMap)).compLinearMap
      fun _ ↦ (DeformedNijenhuisLeibniz.ofVal hN).toLinearMap
  have hu : ∀ (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
      U k h = B.opLieDeriv hN k x h + B.toLeibnizBimodule.coadjointLieDeriv k x (B.compOp k h) :=
    fun _ _ ↦ (sub_add_cancel _ _).symm
  change LeibnizBimodule.leibnizInterior R y (U (n + 1) g) - _ =
      (U n (LeibnizBimodule.leibnizInterior R y g) - _) - _ at hsub
  rw [hu, hu, map_add, add_sub_cancel_right] at hsub
  rw [hsub, leibnizInterior_compOp, compOp_def]; abel

/-- Coadjoint commutator identity for `B.opLieDeriv` in every degree `n ≥ 0`. -/
theorem opLieDeriv_commutator (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    ∀ (x y : L) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V),
      B.opLieDeriv hN n x (B.opLieDeriv hN n y g) -
        B.opLieDeriv hN n y (B.opLieDeriv hN n x g) =
        B.opLieDeriv hN n (nijenhuisBracket N x y) g -
          B.op.compMultilinearMap (B.opLieDeriv hN n ⁅x, y⁆ g) := by
  induction n with
  | zero =>
    intro x y g; ext v
    have hcomp (a b : L) : B.opLieDeriv hN 0 a (B.opLieDeriv hN 0 b g) v =
        B.lact (N a) (B.lact (N b) (g v)) -
          B.op (B.lact (N a) (B.lact b (g v)) + B.lact a (B.lact (N b) (g v))) +
          B.op (B.op (B.lact a (B.lact b (g v)))) := by
      simp only [opLieDeriv_zero_apply, map_sub, B.lact_op a (B.lact b (g v)), map_add]; abel
    rw [sub_apply, hcomp x y, hcomp y x, sub_apply,
      opLieDeriv_zero_apply, LinearMap.compMultilinearMap_apply, opLieDeriv_zero_apply,
      hN.map_nijenhuisBracket x y, nijenhuisBracket_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      B.lact_lact (N x) (N y) (g v), B.lact_lact (N x) y (g v),
      B.lact_lact x (N y) (g v), B.lact_lact x y (g v)]; abel
  | succ n ih =>
    intro x y g; refine LeibnizBimodule.ext_of_leibnizInterior fun z ↦ ?_
    let ι := LeibnizBimodule.leibnizInterior R (L := L) (M := V) (n := n)
    let br := nijenhuisBracket N
    have hleib1 : ι (br (br x y) z) g = ι (br x (br y z)) g - ι (br y (br x z)) g := by
      rw [← LeibnizBimodule.leibnizInterior_sub]
      exact congrArg (fun u ↦ ι u g) (eq_sub_of_add_eq (hN.leibniz_nijenhuisBracket x y z).symm)
    have hleib2 : ι ⁅⁅x, y⁆, z⁆ g = ι ⁅x, ⁅y, z⁆⁆ g - ι ⁅y, ⁅x, z⁆⁆ g := by
      rw [← LeibnizBimodule.leibnizInterior_sub]
      exact congrArg (fun u ↦ ι u g) (eq_sub_of_add_eq (leibniz_lie x y z).symm)
    have hleib3 : B.compOp n (ι ⁅x, br y z⁆ g + ι (br x ⁅y, z⁆) g -
          (ι ⁅y, br x z⁆ g + ι (br y ⁅x, z⁆) g)) =
        B.compOp n (ι ⁅br x y, z⁆ g + ι (br ⁅x, y⁆ z) g) := by
      refine congrArg (B.compOp n) ?_
      dsimp only [ι]
      simp only [← LeibnizBimodule.leibnizInterior_add, ← LeibnizBimodule.leibnizInterior_sub]
      refine congrArg (fun u ↦ LeibnizBimodule.leibnizInterior R u g) ?_
      simp only [br, nijenhuisBracket_apply, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_sub,
        LeftLeibnizRing.add_lie, LeftLeibnizRing.sub_lie, map_add,
        leibniz_lie x (N y) z, leibniz_lie (N x) y z, leibniz_lie x y (N z), leibniz_lie x y z]
      abel
    simp only [map_add, map_sub] at hleib3
    have hcomp_eq : ∀ (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
        B.op.compMultilinearMap h = B.compOp k h := fun _ _ ↦ rfl
    have hcommOp : ∀ (a : L) (h : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V),
        B.opLieDeriv hN n a (B.compOp n h) = B.compOp n (B.opLieDeriv hN n a h) :=
      fun a h ↦ B.opLieDeriv_compOp hN n a h
    have hih := ih x y (ι z g)
    rw [hcomp_eq] at hih
    have hih' : B.opLieDeriv hN n x (B.opLieDeriv hN n y (ι z g)) =
        B.opLieDeriv hN n y (B.opLieDeriv hN n x (ι z g)) +
          B.opLieDeriv hN n (br x y) (ι z g) - B.compOp n (B.opLieDeriv hN n ⁅x, y⁆ (ι z g)) := by
      rw [eq_add_of_sub_eq hih]; abel
    dsimp only [ι, br] at hleib1 hleib2 hleib3 hih'
    simp only [hcomp_eq, leibnizInterior_compOp, map_sub, map_add, leibnizInterior_opLieDeriv,
      hcommOp]
    rw [hih', hleib1, hleib2]; simp only [map_sub]; rw [← sub_eq_zero]
    calc
      _ = (B.compOp n (ι ⁅x, br y z⁆ g) + B.compOp n (ι (br x ⁅y, z⁆) g) -
            (B.compOp n (ι ⁅y, br x z⁆ g) + B.compOp n (ι (br y ⁅x, z⁆) g))) -
          (B.compOp n (ι ⁅br x y, z⁆ g) + B.compOp n (ι (br ⁅x, y⁆ z) g)) := by abel
      _ = 0 := by rw [hleib3, sub_self]

private lemma opLieDeriv_one_opCoboundary_zero_expand (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x : L)
    (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) (v : Fin 1 → L) :
    B.opLieDeriv hN 1 x (B.opCoboundary hN 0 f₀) v =
      (-B.lact (N x) (B.ract (f₀ 0) (N (v 0))) + B.ract (f₀ 0) ⁅N x, N (v 0)⁆) +
        B.op (B.lact (N x) (B.ract (f₀ 0) (v 0)) - B.ract (f₀ 0) ⁅N x, v 0⁆ +
          B.lact x (B.ract (f₀ 0) (N (v 0))) - B.ract (f₀ 0) ⁅x, N (v 0)⁆) -
        B.op (B.op (B.lact x (B.ract (f₀ 0) (v 0)) - B.ract (f₀ 0) ⁅x, v 0⁆)) := by
  rw [opLieDeriv_apply, opCoboundary_zero_apply, Fin.sum_univ_one]
  have hup1 : Function.update v (0 : Fin 1) (nijenhuisBracket N x (v 0)) 0 =
      nijenhuisBracket N x (v 0) := rfl
  have hup2 : Function.update v (0 : Fin 1) ⁅x, v 0⁆ 0 = ⁅x, v 0⁆ := rfl
  rw [opCoboundary_zero_apply, opCoboundary_zero_apply, hup1, hup2,
    hN.map_nijenhuisBracket x (v 0), nijenhuisBracket_apply]
  simp only [map_add, map_sub, map_neg, B.lact_op x (B.ract (f₀ 0) (v 0))]; abel

/-- Degree-`0` Cartan identity `θ^{op}_x (∂^0 f_0) = ∂^0 (ι_x (∂^0 f_0))`. -/
theorem opLieDeriv_one_opCoboundary_zero (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (x : L)
    (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) :
    B.opLieDeriv hN 1 x (B.opCoboundary hN 0 f₀) =
      B.opCoboundary hN 0 (LeibnizBimodule.leibnizInterior R x (B.opCoboundary hN 0 f₀)) := by
  ext v
  rw [opLieDeriv_one_opCoboundary_zero_expand, opCoboundary_zero_apply,
    LeibnizBimodule.leibnizInterior_apply, opCoboundary_zero_apply, Fin.cons_zero]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    B.ract_op (B.ract (f₀ 0) x) (v 0), B.ract_lie (N x) (N (v 0)) (f₀ 0),
    B.ract_lie (N x) (v 0) (f₀ 0), B.ract_lie x (N (v 0)) (f₀ 0),
    B.ract_lie x (v 0) (f₀ 0), map_sub]; abel

private theorem opLieDeriv_one_opCoboundary_zero_eq_opCoboundary_zero_opLieDeriv
    (B : NijenhuisLeibnizBimodule R L V N) (hN : IsNijenhuisOp N)
    (x : L) (f₀ : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) V) :
    B.opLieDeriv hN 1 x (B.opCoboundary hN 0 f₀) =
      B.opCoboundary hN 0 (B.opLieDeriv hN 0 x f₀) := by
  ext v
  rw [opLieDeriv_one_opCoboundary_zero_expand, opCoboundary_zero_apply, opLieDeriv_zero_apply]
  simp only [map_sub, LinearMap.sub_apply, B.ract_op (B.lact x (f₀ 0)) (v 0),
    B.lact_ract (N x) (N (v 0)) (f₀ 0), B.lact_ract (N x) (v 0) (f₀ 0),
    B.lact_ract x (N (v 0)) (f₀ 0), B.lact_ract x (v 0) (f₀ 0), map_add]; abel

/-- Equivariance of the Nijenhuis operator coboundary under `B.opLieDeriv`:
`θ^{op}_x (∂^n g) = ∂^n (θ^{op}_x g)` in every degree `n ≥ 0`. -/
theorem opLieDeriv_opCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    ∀ (x : L) (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V),
      B.opLieDeriv hN (n + 1) x (B.opCoboundary hN n g) =
        B.opCoboundary hN n (B.opLieDeriv hN n x g) := by
  induction n with
  | zero =>
    intro x f₀; exact B.opLieDeriv_one_opCoboundary_zero_eq_opCoboundary_zero_opLieDeriv hN x f₀
  | succ n ih =>
    intro x g; refine LeibnizBimodule.ext_of_leibnizInterior fun y ↦ ?_
    have hcomp_eq : ∀ (k : ℕ) (h : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
        B.op.compMultilinearMap h = B.compOp k h := fun _ _ ↦ rfl
    have hcomm := B.opLieDeriv_commutator hN (n + 1) x y g
    have hco := B.opCoboundary_compOp hN n (LeibnizBimodule.leibnizInterior R ⁅x, y⁆ g)
    rw [leibnizInterior_opLieDeriv,
      B.leibnizInterior_opCoboundary_succ hN n y (B.opLieDeriv hN (n + 1) x g),
      B.leibnizInterior_opCoboundary_succ hN n y g,
      B.leibnizInterior_opCoboundary_succ hN n (nijenhuisBracket N x y) g,
      B.leibnizInterior_opCoboundary_succ hN n ⁅x, y⁆ g,
      B.leibnizInterior_opLieDeriv hN n x y g,
      map_sub, ih x, hcomp_eq (n + 1), map_sub, ← hcomp_eq (n + 1), ← hcomp_eq (n + 1), hco,
      hcomp_eq n]
    simp only [map_sub, map_add]
    have hcomm' : B.opLieDeriv hN (n + 1) x (B.opLieDeriv hN (n + 1) y g) -
          B.opLieDeriv hN (n + 1) (nijenhuisBracket N x y) g +
          B.op.compMultilinearMap (B.opLieDeriv hN (n + 1) ⁅x, y⁆ g) =
          B.opLieDeriv hN (n + 1) y (B.opLieDeriv hN (n + 1) x g) := by
      rw [eq_add_of_sub_eq hcomm]; abel
    rw [← hcomm']; abel

/-- Pointwise square-zero identity `∂^{n+1} (∂^n g) = 0` for the Nijenhuis operator coboundary. -/
@[simp] theorem opCoboundary_opCoboundary_apply (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    ∀ g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V,
      B.opCoboundary hN (n + 1) (B.opCoboundary hN n g) = 0 := by
  induction n with
  | zero => intro f₀; refine LeibnizBimodule.ext_of_leibnizInterior fun x ↦ ?_; rw [map_zero,
      B.leibnizInterior_opCoboundary_succ hN 0 x (B.opCoboundary hN 0 f₀),
      B.opLieDeriv_one_opCoboundary_zero hN x f₀, sub_self]
  | succ n ih => intro g; refine LeibnizBimodule.ext_of_leibnizInterior fun x ↦ ?_; rw [map_zero,
      B.leibnizInterior_opCoboundary_succ hN (n + 1) x (B.opCoboundary hN (n + 1) g),
      B.opLieDeriv_opCoboundary hN (n + 1) x g, B.leibnizInterior_opCoboundary_succ hN n x g,
      map_sub, sub_sub_cancel, ih (LeibnizBimodule.leibnizInterior R x g)]

/-- Operator square-zero identity `(B.opCoboundary hN (n + 1)).comp (B.opCoboundary hN n) = 0`. -/
@[simp] theorem opCoboundary_comp_opCoboundary (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.opCoboundary hN (n + 1)).comp (B.opCoboundary hN n) = 0 :=
  LinearMap.ext (B.opCoboundary_opCoboundary_apply hN n)

/-- Degree-`n` Nijenhuis operator cocycles `Z^n_{NO}(L, V) := ker (B.opCoboundary hN n)`. -/
def opCocycles (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :=
  LinearMap.ker (B.opCoboundary hN n)

theorem opCocycles_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCocycles hN n = LinearMap.ker (B.opCoboundary hN n) := rfl

@[simp, grind =] theorem mem_opCocycles_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) {n : ℕ}
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) :
    g ∈ B.opCocycles hN n ↔ B.opCoboundary hN n g = 0 := LinearMap.mem_ker

/-- Degree-`n` Nijenhuis operator coboundaries `B^0_{NO}(L, V) := ⊥` and
`B^{n+1}_{NO}(L, V) := range (B.opCoboundary hN n)`. -/
def opCoboundaries (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V)
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.opCoboundary hN n)

@[simp] theorem opCoboundaries_zero (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : B.opCoboundaries hN 0 = ⊥ := rfl

@[simp] theorem opCoboundaries_succ (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCoboundaries hN (n + 1) = LinearMap.range (B.opCoboundary hN n) := rfl

theorem mem_opCoboundaries_succ_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) V) :
    g ∈ B.opCoboundaries hN (n + 1) ↔
      ∃ h : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V, B.opCoboundary hN n h = g :=
  LinearMap.mem_range

/-- Every operator coboundary is an operator cocycle (`B^n_{NO}(L, V) ≤ Z^n_{NO}(L, V)`). -/
theorem opCoboundaries_le_opCocycles (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCoboundaries hN n ≤ B.opCocycles hN n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.mpr (B.opCoboundary_comp_opCoboundary hN n)

/-- Concrete degree-`n` Nijenhuis operator cohomology `R`-module
`H^n_{NO}(L, V) := Z^n_{NO}(L, V) / B^n_{NO}(L, V)`. -/
def opCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) : Type (max v w) :=
  B.opCocycles hN n ⧸ (B.opCoboundaries hN n).comap (B.opCocycles hN n).subtype

/-- Additive commutative group structure on `B.opCohomology hN n`. -/
instance instAddCommGroupOpCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    AddCommGroup (B.opCohomology hN n) := Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `B.opCohomology hN n`. -/
instance instModuleOpCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    Module R (B.opCohomology hN n) := Submodule.Quotient.module _

/-- Quotient projection `Z^n_{NO}(L, V) →ₗ[R] H^n_{NO}(L, V)`. -/
def mkOpCohomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCocycles hN n →ₗ[R] B.opCohomology hN n :=
  Submodule.mkQ ((B.opCoboundaries hN n).comap (B.opCocycles hN n).subtype)

theorem mkOpCohomology_def (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.mkOpCohomology hN n =
      Submodule.mkQ ((B.opCoboundaries hN n).comap (B.opCocycles hN n).subtype) := rfl

/-- Every operator cohomology class is represented by an operator cocycle. -/
theorem mkOpCohomology_surjective (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    Function.Surjective (B.mkOpCohomology hN n) := Submodule.mkQ_surjective _

@[simp, grind =] theorem mkOpCohomology_eq_zero_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (z : B.opCocycles hN n) :
    B.mkOpCohomology hN n z = 0 ↔ z.1 ∈ B.opCoboundaries hN n := Submodule.Quotient.mk_eq_zero _

/-- Two operator cocycles represent the same class iff their difference is a coboundary. -/
theorem mkOpCohomology_eq_iff (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) (z w : B.opCocycles hN n) :
    B.mkOpCohomology hN n z = B.mkOpCohomology hN n w ↔ (z - w).1 ∈ B.opCoboundaries hN n := by
  rw [← sub_eq_zero, ← map_sub, mkOpCohomology_eq_zero_iff]

/-- The nonnegatively graded Nijenhuis operator cochain complex in `ModuleCat R`. -/
noncomputable def opCochainComplex (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V))
    (fun n ↦ ModuleCat.ofHom (B.opCoboundary hN n))
    (fun n ↦ ModuleCat.hom_ext (B.opCoboundary_comp_opCoboundary hN n))

/-- Canonical degree-`n` term isomorphism for `B.opCochainComplex hN`. -/
noncomputable def opCochainComplexXIso (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.opCochainComplex hN).X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) V) := by
  unfold opCochainComplex; exact Iso.refl _

/-- Under `B.opCochainComplexXIso hN`, the differential is `B.opCoboundary hN n`. -/
@[reassoc] theorem opCochainComplex_d (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    (B.opCochainComplex hN).d n (n + 1) ≫ (B.opCochainComplexXIso hN (n + 1)).hom =
      (B.opCochainComplexXIso hN n).hom ≫ ModuleCat.ofHom (B.opCoboundary hN n) := by
  dsimp +instances [opCochainComplexXIso, opCochainComplex]; simp

/-- Canonical `R`-linear equivalence between concrete Nijenhuis operator cohomology
`B.opCohomology hN n` and categorical homology `(B.opCochainComplex hN).homology n`. -/
noncomputable def opCohomologyEquivModuleCatHomology (B : NijenhuisLeibnizBimodule R L V N)
    (hN : IsNijenhuisOp N) (n : ℕ) :
    B.opCohomology hN n ≃ₗ[R] (B.opCochainComplex hN).homology n := by
  have hZ : ∀ (k : ℕ) (z : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V),
      z ∈ B.opCocycles hN k ↔
        (B.opCochainComplex hN).d k (k + 1) ((B.opCochainComplexXIso hN k).inv z) = 0 :=
    fun k z ↦ by
      rw [mem_opCocycles_iff, (B.opCochainComplex hN).moduleCat_d_inv_eq_zero_iff
        (B.opCoboundary hN) (B.opCochainComplex_d hN) z]
  have hB := (B.opCochainComplex hN).moduleCat_mem_iff_exists_d_eq_inv (B.opCoboundaries hN)
    (B.opCoboundary hN) (B.opCochainComplex_d hN) (B.opCoboundaries_zero hN)
    (B.opCoboundaries_succ hN)
  let π := (B.opCochainComplex hN).moduleCatCohomologyClassOfIso
    (fun k ↦ MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) (B.opCocycles hN)
    (B.opCochainComplexXIso hN) hZ n
  have hker : (B.opCoboundaries hN n).comap (B.opCocycles hN n).subtype = LinearMap.ker π := by
    ext z; exact ((B.opCochainComplex hN).moduleCatCohomologyClassOfIso_eq_zero_iff
      (fun k ↦ MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) (B.opCocycles hN)
      (B.opCoboundaries hN) (B.opCochainComplexXIso hN) hZ hB n z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective
    ((B.opCochainComplex hN).moduleCatCohomologyClassOfIso_surjective _ _ _ hZ n))

end OpCochainComplex

end NijenhuisLeibnizBimodule

end Papers.arxiv_2306_06428
