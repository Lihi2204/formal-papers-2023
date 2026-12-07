module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Papers.arxiv_2301_13203.CriticalPoints
public import Papers.arxiv_2301_13203.LeibnizVarieties
public import Papers.arxiv_2301_13203.MomentMap

import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.LinearAlgebra.RootSystem.GeckConstruction.ChevalleyInvolution

/-!
# Compact Real Forms and Minimal Moment Norm for Semisimple Lie Algebras

Formalization of the semisimple existence direction cited in Theorem 4.3 (`\label{x}`,
`main.tex:469`, citing Lauret 2003, Theorem 4.3) of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v3`), proved in Lean with
standard Lean axioms via compact real forms of complex semisimple Lie algebras.

## Main declarations

- `hasTrivialRadical_bracketAlg_of_leibnizRadical_eq_bot`,
  `isKilling_bracketAlg_of_leibnizRadical_eq_bot`,
  `isSemisimple_bracketAlg_of_leibnizRadical_eq_bot`:
  bridge from trivial Leibniz radical on a Lie algebra `BracketAlg μ` to Lie-algebraic
  semisimplicity and nondegenerate Killing form.
- `exists_compactRealFormBasis_of_isSimple`, `exists_compactRealFormBasis_of_isKilling`:
  every finite-dimensional complex simple (respectively Killing / semisimple) Lie algebra admits a
  `ℂ`-basis with real structure constants and `-killingForm ℂ L (b i) (b j) = δ_{ij}`.
- `exists_gl_smul_momentOp_eq_neg_two_id_of_isKilling`,
  `exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple`,
  `exists_gl_smul_isCriticalPoint_of_isSemisimple`:
  every nonzero finite-dimensional complex semisimple Lie algebra `μ : AlgSpace n` has a point
  `g • μ` in its `GL(n, ℂ)`-orbit with `momentOp (g • μ) = -2 • 1`, `momentNormSq [g • μ] = 4 / n`,
  and `IsCriticalPoint [g • μ]`.

## Source correspondence

- `main.tex` (`\label{x}`, line 469):
  `exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple`,
  `exists_gl_smul_isCriticalPoint_of_isSemisimple`.

## Formalization Notes

None.
-/

open scoped DirectSum InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

public section

/-! ### 1. Radical Bridge for Lie Algebras in `BracketAlg` -/

section RadicalBridge

variable {n : ℕ}

/-- A complex Lie algebra `BracketAlg μ` with trivial `leibnizRadical` has trivial Lie radical. -/
theorem hasTrivialRadical_bracketAlg_of_leibnizRadical_eq_bot {μ : AlgSpace n} (hlie : IsLieAlg μ)
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg μ) = ⊥) :
    let _ := BracketAlg.toLieRing hlie
    let _ := BracketAlg.toLieAlgebra hlie
    LieAlgebra.HasTrivialRadical ℂ (BracketAlg μ) := by
  let _instLR := BracketAlg.toLieRing hlie
  let _instLA := BracketAlg.toLieAlgebra hlie
  dsimp only
  refine LieAlgebra.hasTrivialRadical_of_no_solvable_ideals fun I hI ↦ ?_
  let _instLLR := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
  let _instLLA := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
  have hI_id : IsLeibnizIdeal ℂ I.toSubmodule := by
    intro x y hy
    refine ⟨I.lie_mem hy, ?_⟩
    change ⁅y, x⁆ ∈ I
    rw [← lie_skew y x]
    exact I.neg_mem (I.lie_mem hy)
  have hds : ∀ k : ℕ,
      idealDerivedSeries ℂ I.toSubmodule k ≤
        (LieAlgebra.derivedSeriesOfIdeal ℂ (BracketAlg μ) k I).toSubmodule := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [idealDerivedSeries_succ, leibnizProduct_le_iff]
      intro a ha b hb
      rw [LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie (ih ha) (ih hb)
  obtain ⟨k, hk⟩ := hI.solvable (R := ℂ)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  have hI_solv : IsSolvableIdeal ℂ I.toSubmodule := by
    refine ⟨k, le_bot_iff.mp ((hds k).trans ?_)⟩
    rw [hk, LieSubmodule.bot_toSubmodule]
  have hle : I.toSubmodule ≤ leibnizRadical ℂ (BracketAlg μ) := le_leibnizRadical hI_id hI_solv
  rw [hss, le_bot_iff] at hle
  exact (LieSubmodule.toSubmodule_eq_bot I).mp hle

/-- A complex Lie algebra `BracketAlg μ` with trivial `leibnizRadical` has nondegenerate Killing
form (`LieAlgebra.IsKilling`). -/
theorem isKilling_bracketAlg_of_leibnizRadical_eq_bot {μ : AlgSpace n} (hlie : IsLieAlg μ)
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg μ) = ⊥) :
    let _ := BracketAlg.toLieRing hlie
    let _ := BracketAlg.toLieAlgebra hlie
    LieAlgebra.IsKilling ℂ (BracketAlg μ) := by
  let _ := BracketAlg.toLieRing hlie
  let _ := BracketAlg.toLieAlgebra hlie
  have _ : LieAlgebra.HasTrivialRadical ℂ (BracketAlg μ) :=
    hasTrivialRadical_bracketAlg_of_leibnizRadical_eq_bot hlie hss
  exact LieAlgebra.HasTrivialRadical.instIsKilling ℂ (BracketAlg μ)

/-- A complex Lie algebra `BracketAlg μ` with trivial `leibnizRadical` is semisimple. -/
theorem isSemisimple_bracketAlg_of_leibnizRadical_eq_bot {μ : AlgSpace n} (hlie : IsLieAlg μ)
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg μ) = ⊥) :
    let _ := BracketAlg.toLieRing hlie
    let _ := BracketAlg.toLieAlgebra hlie
    LieAlgebra.IsSemisimple ℂ (BracketAlg μ) := by
  let _ := BracketAlg.toLieRing hlie
  let _ := BracketAlg.toLieAlgebra hlie
  have _ : LieAlgebra.IsKilling ℂ (BracketAlg μ) :=
    isKilling_bracketAlg_of_leibnizRadical_eq_bot hlie hss
  exact LieAlgebra.IsKilling.instSemisimple ℂ (BracketAlg μ)

end RadicalBridge

/-! ### 2. From a Compact Real Form Basis to `momentOp = -2 • 1` and `F_n = 4 / n` -/

section CompactBasisToMomentOp

private def HasCompactRealBasis (L : Type*) [LieRing L] [LieAlgebra ℂ L] (n : ℕ) : Prop :=
  ∃ b : Module.Basis (Fin n) ℂ L,
    (∀ i j k : Fin n, (b.repr ⁅b i, b j⁆ k).im = 0) ∧
    (∀ i j : Fin n, -killingForm ℂ L (b i) (b j) = if i = j then 1 else 0)

private theorem hasCompactRealBasis_of_lieEquiv {L₁ L₂ : Type*} {n : ℕ}
    [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
    (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (h : HasCompactRealBasis L₁ n) :
    HasCompactRealBasis L₂ n := by
  rcases h with ⟨b, hreal, hkill⟩
  refine ⟨b.map e.toLinearEquiv, fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · have hbr : ⁅(b.map e.toLinearEquiv) i, (b.map e.toLinearEquiv) j⁆ = e ⁅b i, b j⁆ := by
      simp [e.map_lie]
    rw [hbr, Module.Basis.map_repr]
    change (b.repr (e.toLinearEquiv.symm (e.toLinearEquiv ⁅b i, b j⁆)) k).im = 0
    rw [LinearEquiv.symm_apply_apply]
    exact hreal i j k
  · simpa [LieAlgebra.killingForm_of_equiv_apply] using hkill i j

private theorem killingForm_basis_eq_sum {L : Type*} {n : ℕ} [LieRing L] [LieAlgebra ℂ L]
    (b : Module.Basis (Fin n) ℂ L) (p q : Fin n) :
    killingForm ℂ L (b p) (b q) =
      ∑ j : Fin n, ∑ i : Fin n, b.repr ⁅b q, b j⁆ i * b.repr ⁅b p, b i⁆ j := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply]
  have hexp : ⁅b q, b j⁆ = ∑ i : Fin n, b.repr ⁅b q, b j⁆ i • b i := (b.sum_repr ⁅b q, b j⁆).symm
  change b.coord j ⁅b p, ⁅b q, b j⁆⁆ = _
  conv_lhs => rw [hexp, lie_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_smul, map_smul, smul_eq_mul]
  rfl

private theorem momentOp_eq_neg_two_of_compactRealBasis {n : ℕ} {μ : AlgSpace n}
    (hlie : IsLieAlg μ)
    (hcb :
      let _ := BracketAlg.toLieRing hlie
      let _ := BracketAlg.toLieAlgebra hlie
      HasCompactRealBasis (BracketAlg μ) n) :
    ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
      momentOp (g • μ) = (-2 : ℂ) • (1 : Module.End ℂ (Cn n)) := by
  let _ := BracketAlg.toLieRing hlie
  let _ := BracketAlg.toLieAlgebra hlie
  rcases hcb with ⟨b, hreal, hkill⟩
  let φ : BracketAlg μ ≃ₗ[ℂ] Cn n := b.equiv (stdBasis n).toBasis (Equiv.refl (Fin n))
  let gEquiv : Cn n ≃ₗ[ℂ] Cn n := (BracketAlg.linearEquiv (μ := μ)).symm.trans φ
  let g : LinearMap.GeneralLinearGroup ℂ (Cn n) := LinearMap.GeneralLinearGroup.ofLinearEquiv gEquiv
  refine ⟨g, ?_⟩
  let c : Fin n → Fin n → Fin n → ℂ := fun i j k ↦ b.repr ⁅b i, b j⁆ k
  have hc_star (i j k : Fin n) : starRingEnd ℂ (c i j k) = c i j k :=
    Complex.conj_eq_iff_im.mpr (hreal i j k)
  have hc_kill (i j k : Fin n) : -killingForm ℂ (BracketAlg μ) ⁅b i, b j⁆ (b k) = c i j k := by
    have hexp : ⁅b i, b j⁆ = ∑ m : Fin n, c i j m • b m := (b.sum_repr ⁅b i, b j⁆).symm
    rw [hexp, map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg, hkill, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hc_swap12 (i j k : Fin n) : c j i k = -c i j k := by
    change b.repr ⁅b j, b i⁆ k = -b.repr ⁅b i, b j⁆ k
    rw [← lie_skew (b j) (b i), map_neg, Finsupp.neg_apply]
  have hc_swap23 (i j k : Fin n) : c i k j = -c i j k := by
    rw [← hc_kill i k j, ← hc_kill i j k,
      LieModule.traceForm_apply_lie_apply ℂ (BracketAlg μ) (BracketAlg μ),
      ← lie_skew (b k) (b j), map_neg,
      ← LieModule.traceForm_apply_lie_apply ℂ (BracketAlg μ) (BracketAlg μ)]
  have hc_cyc (i j k : Fin n) : c k i j = c i j k := by
    rw [hc_swap12 i k j, hc_swap23 i j k, neg_neg]
  have hsum_c (p q : Fin n) :
      ∑ i : Fin n, ∑ j : Fin n, c i j p * c i j q = if p = q then 1 else 0 := by
    rw [← hkill p q, killingForm_basis_eq_sum b p q, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change c j i p * c j i q = -(c q i j * c p j i)
    have h1 : c q i j = c i j q := hc_cyc i j q
    have h2 : c p j i = -c i j p := by rw [hc_swap23 p i j, hc_cyc i j p]
    have h3 : c j i p = -c i j p := hc_swap12 i j p
    have h4 : c j i q = -c i j q := hc_swap12 i j q
    rw [h1, h2, h3, h4]
    ring
  have hφ_b (i : Fin n) : φ (b i) = stdBasis n i := by simp [φ]
  have hg_symm (i : Fin n) : g.toLinearEquiv.symm (stdBasis n i) = (b i).val := by
    change gEquiv.symm (stdBasis n i) = (b i).val
    simp [gEquiv, ← hφ_b i]
  have horth_std (p q : Fin n) : ⟪stdBasis n p, stdBasis n q⟫_ℂ = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp (stdBasis n).orthonormal p q
  have hinner (i j k : Fin n) :
      ⟪(g • μ) (stdBasis n i) (stdBasis n j), stdBasis n k⟫_ℂ = c i j k := by
    have hval : (g • μ) (stdBasis n i) (stdBasis n j) = φ ⁅b i, b j⁆ := by
      rw [gl_smul_algSpace_apply, hg_symm i, hg_symm j]
      simp [g, gEquiv]
      rfl
    have hcoeff : ⟪stdBasis n k, φ ⁅b i, b j⁆⟫_ℂ = c i j k := by
      have hexp : ⁅b i, b j⁆ = ∑ m : Fin n, c i j m • b m := (b.sum_repr ⁅b i, b j⁆).symm
      rw [hexp, map_sum, inner_sum]
      simp only [map_smul, hφ_b, inner_smul_right, horth_std, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hval, ← inner_conj_symm, hcoeff, hc_star]
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  have hbasis (p q : Fin n) :
      ⟪momentOp (g • μ) (stdBasis n p), stdBasis n q⟫_ℂ =
        ⟪((-2 : ℂ) • (1 : Module.End ℂ (Cn n))) (stdBasis n p), stdBasis n q⟫_ℂ := by
    rw [inner_momentOp_apply (stdBasis n) (g • μ) (stdBasis n p) (stdBasis n q)]
    simp_rw [hinner, hc_star]
    have t2 : ∑ i : Fin n, ∑ j : Fin n, c i p j * c i q j =
        ∑ i : Fin n, ∑ j : Fin n, c i j p * c i j q := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc_swap23 i j p, hc_swap23 i j q, neg_mul_neg]
    have t3 : ∑ i : Fin n, ∑ j : Fin n, c p i j * c q i j =
        ∑ i : Fin n, ∑ j : Fin n, c i j p * c i j q := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc_cyc i j p, hc_cyc i j q]
    rw [t2, t3, hsum_c p q]
    simp only [LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, horth_std, map_neg,
      Complex.conj_ofNat]
    ring
  rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun q _ ↦ congrArg _ (hbasis q p)

private theorem momentNormSq_eq_four_div_of_momentOp_eq_neg_two {n : ℕ} (hn : 0 < n)
    {ν : AlgSpace n} (hmom : momentOp ν = (-2 : ℂ) • (1 : Module.End ℂ (Cn n))) :
    ∃ hν : ν ≠ 0, momentNormSq n (Projectivization.mk ℂ ν hν) = 4 / (n : ℝ) := by
  have htr1 : LinearMap.trace ℂ (Cn n) (momentOp ν) = (-2 : ℂ) * (n : ℂ) := by
    rw [hmom, map_smul, smul_eq_mul,
      show (1 : Module.End ℂ (Cn n)) = LinearMap.id from rfl,
      LinearMap.trace_id, finrank_euclideanSpace_fin]
  have hnorm_sq : ‖ν‖ ^ 2 = (n : ℝ) := by
    have h := congrArg Complex.re (htr1.symm.trans (trace_momentOp ν))
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.neg_im, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero,
      Complex.ofReal_re] at h
    linarith
  have hν : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm_sq
    exact (Nat.cast_pos.mpr hn).ne hnorm_sq
  refine ⟨hν, ?_⟩
  have hsub := norm_sq_momentMap_sub_trace_id hν
  have hre : (LinearMap.trace ℂ (Cn n) (momentMap n (Projectivization.mk ℂ ν hν)).1).re = -2 := by
    rw [trace_momentMap_mk hν]
    simp
  have hmap : momentMap n (Projectivization.mk ℂ ν hν) =
      (-2 / (n : ℝ)) • (⟨1, LinearMap.adjoint_one⟩ : HermitianEnd n) := by
    apply HermitianEnd.ext
    rw [momentMap_mk hν, HermitianEnd.smul_val, HermitianEnd.smul_val, momentOpHerm_val, hmom,
      hnorm_sq, smul_smul]
    congr 1
    push_cast
    ring
  rw [hre, hmap, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsub
  linarith

end CompactBasisToMomentOp

/-! ### 3. Compact Real Form Basis for Simple Complex Lie Algebras -/

end

section GeckCartan

variable {ι M N : Type*}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [P.IsCrystallographic] (b : P.Base)

attribute [local instance 100] LieRing.ofAssociativeRing
local instance instGeckDecEq : DecidableEq ι := Classical.decEq ι

private theorem matConj_lie {J : Type*} [Fintype J] [DecidableEq J] (A B : Matrix J J ℂ) :
    (⁅A, B⁆).map (starRingEnd ℂ) = ⁅A.map (starRingEnd ℂ), B.map (starRingEnd ℂ)⁆ := by
  change (A * B - B * A).map (starRingEnd ℂ) =
    A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) -
      B.map (starRingEnd ℂ) * A.map (starRingEnd ℂ)
  ext i j
  simp [Matrix.mul_apply]

private theorem matConj_geck_h (i : b.support) :
    (RootPairing.GeckConstruction.h (b := b) i).map (starRingEnd ℂ) =
      RootPairing.GeckConstruction.h (b := b) i := by
  rw [RootPairing.GeckConstruction.h_eq_diagonal]
  ext j k
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with hjk
  · cases j with | inl _ => simp | inr _ => simp
  · simp

private theorem matConj_geck_e [Finite ι] (i : b.support) :
    (RootPairing.GeckConstruction.e (b := b) i).map (starRingEnd ℂ) =
      RootPairing.GeckConstruction.e (b := b) i := by
  let _ := P.indexNeg
  ext (j | j) (k | k) <;>
    simp only [Matrix.map_apply, RootPairing.GeckConstruction.e, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply]
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp

private theorem matConj_geck_f [Finite ι] (i : b.support) :
    (RootPairing.GeckConstruction.f (b := b) i).map (starRingEnd ℂ) =
      RootPairing.GeckConstruction.f (b := b) i := by
  let _ := P.indexNeg
  ext (j | j) (k | k) <;>
    simp only [Matrix.map_apply, RootPairing.GeckConstruction.f, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply]
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp

variable [Fintype ι]

private theorem matConj_mem_geck {A : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ}
    (hA : A ∈ RootPairing.GeckConstruction.lieAlgebra b) :
    A.map (starRingEnd ℂ) ∈ RootPairing.GeckConstruction.lieAlgebra b := by
  induction hA using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ :
        (∃ i, RootPairing.GeckConstruction.h (b := b) i = x) ∨
        (∃ i, RootPairing.GeckConstruction.e (b := b) i = x) ∨
        (∃ i, RootPairing.GeckConstruction.f (b := b) i = x) := by
      simpa only [Set.mem_union, Set.mem_range, or_assoc] using hx
    · rw [matConj_geck_h]; exact RootPairing.GeckConstruction.h_mem_lieAlgebra i
    · rw [matConj_geck_e]; exact RootPairing.GeckConstruction.e_mem_lieAlgebra i
    · rw [matConj_geck_f]; exact RootPairing.GeckConstruction.f_mem_lieAlgebra i
  | zero =>
    have : (0 : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ).map (starRingEnd ℂ) = 0 := by
      ext j k; simp
    rw [this]; exact (RootPairing.GeckConstruction.lieAlgebra b).zero_mem
  | add x y _ _ hx hy =>
    have : (x + y).map (starRingEnd ℂ) = x.map (starRingEnd ℂ) + y.map (starRingEnd ℂ) := by
      ext j k; simp
    rw [this]; exact (RootPairing.GeckConstruction.lieAlgebra b).add_mem hx hy
  | smul c x _ hx =>
    have : (c • x).map (starRingEnd ℂ) = starRingEnd ℂ c • x.map (starRingEnd ℂ) := by
      ext j k; simp
    rw [this]; exact (RootPairing.GeckConstruction.lieAlgebra b).smul_mem (starRingEnd ℂ c) hx
  | lie x y _ _ hx hy =>
    rw [matConj_lie]; exact (RootPairing.GeckConstruction.lieAlgebra b).lie_mem hx hy

/-- Entrywise complex conjugation on `RootPairing.GeckConstruction.lieAlgebra b`. -/
private def geckConj :
    RootPairing.GeckConstruction.lieAlgebra b ≃ₗ[ℝ] RootPairing.GeckConstruction.lieAlgebra b where
  toFun x := ⟨x.1.map (starRingEnd ℂ), matConj_mem_geck b x.2⟩
  invFun x := ⟨x.1.map (starRingEnd ℂ), matConj_mem_geck b x.2⟩
  map_add' x y := Subtype.ext <| by ext j k; simp
  map_smul' r x := Subtype.ext <| by ext j k; simp
  left_inv x := Subtype.ext <| by ext j k; simp
  right_inv x := Subtype.ext <| by ext j k; simp

private theorem geckConj_smul_complex (c : ℂ) (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckConj b (c • x) = starRingEnd ℂ c • geckConj b x :=
  Subtype.ext <| by ext j k; simp [geckConj]

private theorem geckConj_lie (x y : RootPairing.GeckConstruction.lieAlgebra b) :
    geckConj b ⁅x, y⁆ = ⁅geckConj b x, geckConj b y⁆ :=
  Subtype.ext (matConj_lie x.1 y.1)

private theorem geckConj_invol (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckConj b (geckConj b x) = x := (geckConj b).left_inv x

variable [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem]

private theorem geckConj_h (i : b.support) :
    geckConj b ((RootPairing.GeckConstruction.basis b).h i) =
      (RootPairing.GeckConstruction.basis b).h i := Subtype.ext (matConj_geck_h b i)

private theorem geckConj_e (i : b.support) :
    geckConj b ((RootPairing.GeckConstruction.basis b).e i) =
      (RootPairing.GeckConstruction.basis b).e i := Subtype.ext (matConj_geck_e b i)

private theorem geckConj_f (i : b.support) :
    geckConj b ((RootPairing.GeckConstruction.basis b).f i) =
      (RootPairing.GeckConstruction.basis b).f i := Subtype.ext (matConj_geck_f b i)

private theorem geckConj_chevalley_comm (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckConj b (TauCeti.geckChevalleyInvolution b (geckConj b x)) =
      TauCeti.geckChevalleyInvolution b x := by
  let θ := TauCeti.geckChevalleyInvolution b
  let g : RootPairing.GeckConstruction.lieAlgebra b →ₗ⁅ℂ⁆
      RootPairing.GeckConstruction.lieAlgebra b :=
    { toFun := fun y ↦ geckConj b (θ (geckConj b y))
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]
        rw [geckConj_smul_complex, map_smul, geckConj_smul_complex, starRingEnd_self_apply]
      map_lie' := fun {u v} ↦ by rw [geckConj_lie, θ.map_lie, geckConj_lie] }
  have hg : g = θ.toLieHom :=
    TauCeti.eq_geckChevalleyInvolution b
      (fun i ↦ by
        change geckConj b (TauCeti.geckChevalleyInvolution b
          (geckConj b ⟨RootPairing.GeckConstruction.h i,
            RootPairing.GeckConstruction.h_mem_lieAlgebra i⟩)) = _
        have h1 : geckConj b ⟨RootPairing.GeckConstruction.h i,
            RootPairing.GeckConstruction.h_mem_lieAlgebra i⟩ =
            ⟨RootPairing.GeckConstruction.h i,
              RootPairing.GeckConstruction.h_mem_lieAlgebra i⟩ := geckConj_h b i
        rw [h1, TauCeti.geckChevalleyInvolution_h, map_neg, h1])
      (fun i ↦ by
        change geckConj b (TauCeti.geckChevalleyInvolution b
          (geckConj b ⟨RootPairing.GeckConstruction.e i,
            RootPairing.GeckConstruction.e_mem_lieAlgebra i⟩)) = _
        have h1 : geckConj b ⟨RootPairing.GeckConstruction.e i,
            RootPairing.GeckConstruction.e_mem_lieAlgebra i⟩ =
            ⟨RootPairing.GeckConstruction.e i,
              RootPairing.GeckConstruction.e_mem_lieAlgebra i⟩ := geckConj_e b i
        have h2 : geckConj b ⟨RootPairing.GeckConstruction.f i,
            RootPairing.GeckConstruction.f_mem_lieAlgebra i⟩ =
            ⟨RootPairing.GeckConstruction.f i,
              RootPairing.GeckConstruction.f_mem_lieAlgebra i⟩ := geckConj_f b i
        rw [h1, TauCeti.geckChevalleyInvolution_e, map_neg, h2])
      (fun i ↦ by
        change geckConj b (TauCeti.geckChevalleyInvolution b
          (geckConj b ⟨RootPairing.GeckConstruction.f i,
            RootPairing.GeckConstruction.f_mem_lieAlgebra i⟩)) = _
        have h1 : geckConj b ⟨RootPairing.GeckConstruction.f i,
            RootPairing.GeckConstruction.f_mem_lieAlgebra i⟩ =
            ⟨RootPairing.GeckConstruction.f i,
              RootPairing.GeckConstruction.f_mem_lieAlgebra i⟩ := geckConj_f b i
        have h2 : geckConj b ⟨RootPairing.GeckConstruction.e i,
            RootPairing.GeckConstruction.e_mem_lieAlgebra i⟩ =
            ⟨RootPairing.GeckConstruction.e i,
              RootPairing.GeckConstruction.e_mem_lieAlgebra i⟩ := geckConj_e b i
        rw [h1, TauCeti.geckChevalleyInvolution_f, map_neg, h2])
  exact DFunLike.congr_fun hg x

/-- Conjugate-linear Cartan involution `τ = θ ∘ σ` on `GeckConstruction.lieAlgebra b`. -/
private def geckCartanInv :
    RootPairing.GeckConstruction.lieAlgebra b ≃ₗ[ℝ] RootPairing.GeckConstruction.lieAlgebra b :=
  (geckConj b).trans ((TauCeti.geckChevalleyInvolution b).toLinearEquiv.restrictScalars ℝ)

omit [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] in
private theorem geckCartanInv_apply (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckCartanInv b x = TauCeti.geckChevalleyInvolution b (geckConj b x) := rfl

omit [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] in
private theorem geckCartanInv_smul_complex (c : ℂ)
    (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckCartanInv b (c • x) = starRingEnd ℂ c • geckCartanInv b x := by
  rw [geckCartanInv_apply, geckConj_smul_complex, map_smul, geckCartanInv_apply]

omit [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] in
private theorem geckCartanInv_lie (x y : RootPairing.GeckConstruction.lieAlgebra b) :
    geckCartanInv b ⁅x, y⁆ = ⁅geckCartanInv b x, geckCartanInv b y⁆ := by
  rw [geckCartanInv_apply, geckConj_lie, (TauCeti.geckChevalleyInvolution b).map_lie,
    geckCartanInv_apply, geckCartanInv_apply]

private theorem geckCartanInv_invol (x : RootPairing.GeckConstruction.lieAlgebra b) :
    geckCartanInv b (geckCartanInv b x) = x := by
  rw [geckCartanInv_apply, geckCartanInv_apply, geckConj_chevalley_comm,
    TauCeti.geckChevalleyInvolution_geckChevalleyInvolution]

/-- Real fixed-point subspace `U = {x | τ x = x}` of the Cartan involution on Geck's algebra. -/
private def geckCompactSubmodule :
    Submodule ℝ (RootPairing.GeckConstruction.lieAlgebra b) where
  carrier := {x | geckCartanInv b x = x}
  add_mem' hx hy := by change geckCartanInv b _ = _; rw [map_add, hx, hy]
  zero_mem' := map_zero (geckCartanInv b)
  smul_mem' r _ hx := by change geckCartanInv b _ = _; rw [map_smul, hx]

private theorem geckCompactSubmodule_decomp (x : RootPairing.GeckConstruction.lieAlgebra b) :
    ∃ u v : geckCompactSubmodule b, x = (u : RootPairing.GeckConstruction.lieAlgebra b) +
      Complex.I • (v : RootPairing.GeckConstruction.lieAlgebra b) := by
  let τ := geckCartanInv b
  let u0 := ((2 : ℂ)⁻¹) • (x + τ x)
  let v0 := ((-Complex.I) * (2 : ℂ)⁻¹) • (x - τ x)
  have hu0 : u0 ∈ geckCompactSubmodule b := by
    change τ u0 = u0
    simp only [u0, τ, geckCartanInv_smul_complex, map_add, geckCartanInv_invol, map_inv₀,
      Complex.conj_ofNat]
    rw [add_comm]
  have hv0 : v0 ∈ geckCompactSubmodule b := by
    change τ v0 = v0
    simp only [v0, τ, geckCartanInv_smul_complex, map_sub, geckCartanInv_invol, map_mul, map_neg,
      Complex.conj_I, neg_neg, map_inv₀, Complex.conj_ofNat]
    rw [show (Complex.I * (2 : ℂ)⁻¹) = -((-Complex.I) * (2 : ℂ)⁻¹) by ring, neg_smul, ← smul_neg,
      neg_sub]
  refine ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩, ?_⟩
  simp only [u0, v0, smul_smul]
  have hI : Complex.I * (-Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

omit [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] in
private theorem geckCompactSubmodule_linInd {ι' : Type} [Finite ι']
    {v : ι' → geckCompactSubmodule b} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun k ↦ (v k : RootPairing.GeckConstruction.lieAlgebra b)) := by
  have _ := Fintype.ofFinite ι'
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  have hg_conj :
      ∑ k, starRingEnd ℂ (g k) • (v k : RootPairing.GeckConstruction.lieAlgebra b) = 0 := by
    have hτsum : geckCartanInv b (∑ k, g k • (v k : RootPairing.GeckConstruction.lieAlgebra b)) =
        ∑ k, starRingEnd ℂ (g k) • (v k : RootPairing.GeckConstruction.lieAlgebra b) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [geckCartanInv_smul_complex, (v k).2]
    rw [← hτsum, hg, map_zero]
  have hre_sum : ∑ k, (g k).re • v k = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ k, ((g k).re : ℂ) • (v k : RootPairing.GeckConstruction.lieAlgebra b) = 0
    have hadd := congrArg₂ (· + ·) hg hg_conj
    rw [add_zero, ← Finset.sum_add_distrib] at hadd
    have hstep :
        ∑ k, (g k • (v k : RootPairing.GeckConstruction.lieAlgebra b) +
          starRingEnd ℂ (g k) • (v k : RootPairing.GeckConstruction.lieAlgebra b)) =
          (2 : ℂ) • ∑ k, ((g k).re : ℂ) • (v k : RootPairing.GeckConstruction.lieAlgebra b) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, smul_smul, Complex.add_conj]
      push_cast; rfl
    rw [hstep, smul_eq_zero] at hadd
    exact hadd.resolve_left (by norm_num)
  have him_sum : ∑ k, (g k).im • v k = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ k, ((g k).im : ℂ) • (v k : RootPairing.GeckConstruction.lieAlgebra b) = 0
    have hsub := congrArg₂ (· - ·) hg hg_conj
    rw [sub_zero, ← Finset.sum_sub_distrib] at hsub
    have hstep :
        ∑ k, (g k • (v k : RootPairing.GeckConstruction.lieAlgebra b) -
          starRingEnd ℂ (g k) • (v k : RootPairing.GeckConstruction.lieAlgebra b)) =
          ((2 : ℂ) * Complex.I) •
            ∑ k, ((g k).im : ℂ) • (v k : RootPairing.GeckConstruction.lieAlgebra b) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← sub_smul, smul_smul, Complex.sub_conj]
      congr 1; push_cast; ring
    rw [hstep, smul_eq_zero] at hsub
    exact hsub.resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  intro k
  exact Complex.ext (hv _ hre_sum k) (hv _ him_sum k)

private theorem geckCompactSubmodule_span {ι' : Type} [Finite ι']
    (v : Module.Basis ι' ℝ (geckCompactSubmodule b)) :
    Submodule.span ℂ
      (Set.range (fun k ↦ (v k : RootPairing.GeckConstruction.lieAlgebra b))) = ⊤ := by
  have _ := Fintype.ofFinite ι'
  rw [eq_top_iff]
  intro x _
  obtain ⟨u, w, rfl⟩ := geckCompactSubmodule_decomp b x
  have hmem (z : geckCompactSubmodule b) :
      (z : RootPairing.GeckConstruction.lieAlgebra b) ∈
        Submodule.span ℂ
          (Set.range (fun k ↦ (v k : RootPairing.GeckConstruction.lieAlgebra b))) := by
    have hz : (z : RootPairing.GeckConstruction.lieAlgebra b) =
        ∑ k, ((v.repr z k : ℝ) : ℂ) • (v k : RootPairing.GeckConstruction.lieAlgebra b) := by
      have h1 := congrArg Subtype.val (v.sum_repr z).symm
      rw [Submodule.coe_sum] at h1
      exact h1
    rw [hz]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Submodule.add_mem _ (hmem u) (Submodule.smul_mem _ Complex.I (hmem w))

private theorem killingForm_geckCartanInv (x y : RootPairing.GeckConstruction.lieAlgebra b) :
    killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
        (geckCartanInv b x) (geckCartanInv b y) =
      starRingEnd ℂ (killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b) x y) := by
  have _ : FiniteDimensional ℝ (RootPairing.GeckConstruction.lieAlgebra b) :=
    Module.Finite.trans ℂ _
  have _ : FiniteDimensional ℝ (geckCompactSubmodule b) := inferInstance
  let bU0 := Module.finBasis ℝ (geckCompactSubmodule b)
  let bU : Module.Basis (Fin (Module.finrank ℝ (geckCompactSubmodule b))) ℂ
      (RootPairing.GeckConstruction.lieAlgebra b) :=
    Module.Basis.mk (geckCompactSubmodule_linInd b bU0.linearIndependent)
      (geckCompactSubmodule_span b bU0).ge
  have hbU_τ (k : Fin (Module.finrank ℝ (geckCompactSubmodule b))) :
      geckCartanInv b (bU k) = bU k := by
    simp only [bU, Module.Basis.mk_apply]
    exact (bU0 k).2
  have hbU_repr (w : RootPairing.GeckConstruction.lieAlgebra b)
      (k : Fin (Module.finrank ℝ (geckCompactSubmodule b))) :
      bU.repr (geckCartanInv b w) k = starRingEnd ℂ (bU.repr w k) := by
    have hw : w = ∑ m, bU.repr w m • bU m := (bU.sum_repr w).symm
    have hτw : geckCartanInv b w = ∑ m, starRingEnd ℂ (bU.repr w m) • bU m := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [geckCartanInv_smul_complex, hbU_τ]
    change bU.coord k (geckCartanInv b w) = _
    rw [hτw, map_sum]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  rw [killingForm_apply_apply, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℂ bU, LinearMap.trace_eq_matrix_trace ℂ bU,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  conv_lhs =>
    rw [← hbU_τ j, ← geckCartanInv_lie b y (bU j), ← geckCartanInv_lie b x ⁅y, bU j⁆, hbU_repr]

private theorem geckCartanInv_h (i : b.support) :
    geckCartanInv b ((RootPairing.GeckConstruction.basis b).h i) =
      -(RootPairing.GeckConstruction.basis b).h i := by
  rw [geckCartanInv_apply, geckConj_h]
  exact TauCeti.geckChevalleyInvolution_h b i

private theorem geckCartanInv_e (i : b.support) :
    geckCartanInv b ((RootPairing.GeckConstruction.basis b).e i) =
      -(RootPairing.GeckConstruction.basis b).f i := by
  rw [geckCartanInv_apply, geckConj_e]
  exact TauCeti.geckChevalleyInvolution_e b i

private theorem geckCartanInv_mem_cartan
    (h : RootPairing.GeckConstruction.cartanSubalgebra' b) :
    geckCartanInv b (h : RootPairing.GeckConstruction.lieAlgebra b) ∈
      RootPairing.GeckConstruction.cartanSubalgebra' b := by
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  have hh : h ∈ Submodule.span ℂ (Set.range (RootPairing.GeckConstruction.h' (b := b))) := by
    rw [RootPairing.GeckConstruction.span_range_h'_eq_top]; trivial
  induction hh using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩
    exact (geckCartanInv_h b i).symm ▸ HG.neg_mem ((RootPairing.GeckConstruction.basis b).h' i).2
  | zero => simp
  | add u v _ _ hu hv => simpa using HG.add_mem hu hv
  | smul c u _ hu =>
    simpa [geckCartanInv_smul_complex] using HG.smul_mem (starRingEnd ℂ c) hu

private theorem geckCartanInv_weight_apply
    (α : LieModule.Weight ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b)
      (RootPairing.GeckConstruction.lieAlgebra b))
    (h : RootPairing.GeckConstruction.cartanSubalgebra' b) :
    α ⟨geckCartanInv b (h : RootPairing.GeckConstruction.lieAlgebra b),
        geckCartanInv_mem_cartan b h⟩ = -starRingEnd ℂ (α h) := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  let B := RootPairing.GeckConstruction.basis b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  have hα_real (i : b.support) : starRingEnd ℂ (α (B.h' i)) = α (B.h' i) := by
    by_cases hα : α.IsZero
    · rw [hα.eq]; simp
    · let r : HG.root := ⟨α, by simpa using hα⟩
      let s : HG.root := B.baseSupportEquiv i
      have hcor : LieAlgebra.IsKilling.coroot (s : LieModule.Weight ℂ HG LG) = B.h' i :=
        B.coroot_eq_h' i
      have hpair1 : α (B.h' i) = (LieAlgebra.IsKilling.rootSystem HG).pairing r s := by
        rw [← hcor]
        exact (LieAlgebra.IsKilling.rootSystem_pairing_apply HG s r).symm
      have hpair2 : (LieAlgebra.IsKilling.rootSystem HG).pairing r s =
          ((LieAlgebra.IsKilling.rootSystem HG).pairingIn ℤ r s : ℂ) := by
        simpa using ((LieAlgebra.IsKilling.rootSystem HG).algebraMap_pairingIn ℤ r s).symm
      rw [hpair1, hpair2]
      simp
  have hh : h ∈ Submodule.span ℂ (Set.range (RootPairing.GeckConstruction.h' (b := b))) := by
    rw [RootPairing.GeckConstruction.span_range_h'_eq_top]; trivial
  induction hh using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩
    change α ⟨geckCartanInv b (B.h' i : LG), geckCartanInv_mem_cartan b (B.h' i)⟩ =
      -starRingEnd ℂ (α (B.h' i))
    have heq : (⟨geckCartanInv b (B.h' i : LG), geckCartanInv_mem_cartan b (B.h' i)⟩ : HG) =
        -B.h' i := Subtype.ext (geckCartanInv_h b i)
    rw [heq, map_neg, hα_real i]
  | zero =>
    have heq : (⟨geckCartanInv b ((0 : HG) : LG), geckCartanInv_mem_cartan b 0⟩ : HG) = 0 :=
      Subtype.ext (map_zero (geckCartanInv b))
    rw [heq]; simp
  | add u v _ _ hu hv =>
    have heq : (⟨geckCartanInv b ((u + v : HG) : LG), geckCartanInv_mem_cartan b (u + v)⟩ : HG) =
        ⟨geckCartanInv b (u : LG), geckCartanInv_mem_cartan b u⟩ +
          ⟨geckCartanInv b (v : LG), geckCartanInv_mem_cartan b v⟩ :=
      Subtype.ext (map_add (geckCartanInv b) u.1 v.1)
    rw [heq, map_add, hu, hv, map_add, map_add, neg_add]
  | smul c u _ hu =>
    have heq : (⟨geckCartanInv b ((c • u : HG) : LG), geckCartanInv_mem_cartan b (c • u)⟩ : HG) =
        starRingEnd ℂ c • ⟨geckCartanInv b (u : LG), geckCartanInv_mem_cartan b u⟩ :=
      Subtype.ext (geckCartanInv_smul_complex b c u.1)
    rw [heq, map_smul, hu, map_smul, smul_eq_mul, smul_eq_mul, map_mul, mul_neg]

private theorem geckCartanInv_mem_rootSpace
    {α : LieModule.Weight ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b)
      (RootPairing.GeckConstruction.lieAlgebra b)}
    {z : RootPairing.GeckConstruction.lieAlgebra b}
    (hz : z ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) α) :
    geckCartanInv b z ∈
      LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) (-α) := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  refine LieModule.weightSpace_le_genWeightSpace (M := LG) _
    ((LieModule.mem_weightSpace _ _).mpr fun h ↦ ?_)
  have h1 : ⁅(⟨geckCartanInv b (h : LG), geckCartanInv_mem_cartan b h⟩ : HG), z⁆ =
      α ⟨geckCartanInv b (h : LG), geckCartanInv_mem_cartan b h⟩ • z :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hz _
  have h2 : ⁅(h : LG), geckCartanInv b z⁆ = geckCartanInv b ⁅geckCartanInv b (h : LG), z⁆ := by
    rw [geckCartanInv_lie, geckCartanInv_invol]
  rw [HG.coe_bracket_of_module, h2]
  change geckCartanInv b ⁅(⟨geckCartanInv b (h : LG), geckCartanInv_mem_cartan b h⟩ : HG), z⁆ =
    (-α) h • geckCartanInv b z
  rw [h1, geckCartanInv_smul_complex, geckCartanInv_weight_apply, map_neg, starRingEnd_self_apply]
  simp [LieModule.Weight.coe_neg]

private theorem geckCartanInv_pos_of_mem_cartan
    {h : RootPairing.GeckConstruction.cartanSubalgebra' b} (hh : h ≠ 0) :
    0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
      (geckCartanInv b (h : RootPairing.GeckConstruction.lieAlgebra b))
      (h : RootPairing.GeckConstruction.lieAlgebra b)).re := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  have hHG : -killingForm ℂ LG (geckCartanInv b (h : LG)) (h : LG) =
      ∑ α ∈ HG.root, ((‖α h‖ ^ 2 : ℝ) : ℂ) := by
    have hres := LieAlgebra.IsKilling.restrict_killingForm_eq_sum (K := ℂ) (L := LG) (H := HG)
    have hval := congrArg
      (fun F ↦ F ⟨geckCartanInv b (h : LG), geckCartanInv_mem_cartan b h⟩ h) hres
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.BilinForm.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul] at hval
    rw [hval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change -(α ⟨geckCartanInv b (h : LG), geckCartanInv_mem_cartan b h⟩ * α h) =
      ((‖α h‖ ^ 2 : ℝ) : ℂ)
    rw [geckCartanInv_weight_apply, neg_mul, neg_neg, Complex.conj_mul']
    push_cast
    rfl
  rw [hHG, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hne : ∃ α : LieModule.Weight ℂ HG LG, α h ≠ 0 := by
    by_contra hall; push Not at hall
    have hmem : h ∈ ⨅ α : LieModule.Weight ℂ HG LG, α.ker :=
      (Submodule.mem_iInf _).mpr fun α ↦ hall α
    rw [LieAlgebra.IsKilling.iInf_ker_weight_eq_bot] at hmem
    exact hh ((Submodule.mem_bot ℂ).mp hmem)
  rcases hne with ⟨α, hαh⟩
  have hα_nz : α.IsNonZero := fun h0 ↦ hαh (by rw [h0.eq]; rfl)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨α, by simpa using hα_nz, sq_pos_of_pos (norm_pos_iff.mpr hαh)⟩

private theorem geck_e_mem_rootSpace (i : b.support) :
    (RootPairing.GeckConstruction.basis b).e i ∈
      LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b)
        ((RootPairing.GeckConstruction.basis b).baseSupportEquiv i :
          (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let B := RootPairing.GeckConstruction.basis b
  refine LieModule.weightSpace_le_genWeightSpace (M := LG) _
    ((LieModule.mem_weightSpace _ _).mpr fun h ↦ ?_)
  have h1 : ((B.baseSupportEquiv i :
      (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val :
      RootPairing.GeckConstruction.cartanSubalgebra' b → ℂ) h = B.baseSupp i h :=
    DFunLike.congr_fun (B.coe_baseSupportEquiv_apply i) h
  change ⁅h, B.e i⁆ = ((B.baseSupportEquiv i :
      (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val :
      RootPairing.GeckConstruction.cartanSubalgebra' b → ℂ) h • B.e i
  rw [h1, B.baseSupp_apply_smul_e]

private theorem geck_f_mem_rootSpace (i : b.support) :
    (RootPairing.GeckConstruction.basis b).f i ∈
      LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b)
        (-((RootPairing.GeckConstruction.basis b).baseSupportEquiv i :
          (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val) := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let B := RootPairing.GeckConstruction.basis b
  refine LieModule.weightSpace_le_genWeightSpace (M := LG) _
    ((LieModule.mem_weightSpace _ _).mpr fun h ↦ ?_)
  have h1 : ((B.baseSupportEquiv i :
      (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val :
      RootPairing.GeckConstruction.cartanSubalgebra' b → ℂ) h = B.baseSupp i h :=
    DFunLike.congr_fun (B.coe_baseSupportEquiv_apply i) h
  change ⁅h, B.f i⁆ = (-((B.baseSupportEquiv i :
      (RootPairing.GeckConstruction.cartanSubalgebra' b).root).val :
      RootPairing.GeckConstruction.cartanSubalgebra' b → ℂ) h) • B.f i
  rw [h1, neg_smul, B.baseSupp_apply_smul_f, neg_neg]

omit [P.IsReduced] [P.IsIrreducible] [P.IsRootSystem] in
private theorem geckConj_expAd
    {u : RootPairing.GeckConstruction.lieAlgebra b} (hu_fix : geckConj b u = u)
    (hu : ∀ y, ∃ k, ((LieAlgebra.ad ℂ (RootPairing.GeckConstruction.lieAlgebra b) u) ^ k) y = 0)
    (y : RootPairing.GeckConstruction.lieAlgebra b) :
    let _ : LieAlgebra ℚ (RootPairing.GeckConstruction.lieAlgebra b) :=
      TauCeti.ratLieAlgebra ℂ (RootPairing.GeckConstruction.lieAlgebra b)
    geckConj b (TauCeti.expAd u hu y) = TauCeti.expAd u hu (geckConj b y) := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let _instQ : LieAlgebra ℚ LG := TauCeti.ratLieAlgebra ℂ LG
  change geckConj b (TauCeti.expAd u hu y) = TauCeti.expAd u hu (geckConj b y)
  have hpow : ∀ k : ℕ, geckConj b (((LieAlgebra.ad ℂ LG u) ^ k) y) =
      ((LieAlgebra.ad ℂ LG u) ^ k) (geckConj b y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, geckConj_lie, hu_fix, ih]
  obtain ⟨k, hk⟩ := hu y
  have hk' : ((LieAlgebra.ad ℂ LG u) ^ k) (geckConj b y) = 0 := by
    rw [← hpow k, hk, map_zero]
  rw [TauCeti.expAd_apply_eq_sum hu hk, TauCeti.expAd_apply_eq_sum hu hk', map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [@map_rat_smul LG LG _ _ _instQ.toModule _instQ.toModule _ _ _ (geckConj b), hpow m]

private theorem rootSystem_reflectionPerm_coe {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (α β : H.root) :
    ⇑((LieAlgebra.IsKilling.rootSystem H).reflectionPerm β α).val =
      ⇑α.val - α.val (LieAlgebra.IsKilling.coroot β.val) • ⇑β.val := by
  ext h
  have hr (γ : H.root) : γ.val h = (LieAlgebra.IsKilling.rootSystem H).root γ h :=
    (DFunLike.congr_fun (LieAlgebra.IsKilling.rootSystem_root_apply (H := H) γ) h).symm
  rw [hr ((LieAlgebra.IsKilling.rootSystem H).reflectionPerm β α),
    RootPairing.root_reflectionPerm]
  simp only [RootPairing.reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
  rw [← hr α, ← hr β]
  change α.val h - (LieAlgebra.IsKilling.rootSystem H).pairing α β * β.val h = _
  rw [LieAlgebra.IsKilling.rootSystem_pairing_apply]

private theorem geckCartanInv_reflect_pos
    {α β : (RootPairing.GeckConstruction.cartanSubalgebra' b).root}
    {z : RootPairing.GeckConstruction.lieAlgebra b}
    (hz : z ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) α.val)
    (hpos : 0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
      (geckCartanInv b z) z).re)
    (hβ : β ∈ (RootPairing.GeckConstruction.basis b).base.support) :
    ∃ z' ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b)
        ((LieAlgebra.IsKilling.rootSystem
          (RootPairing.GeckConstruction.cartanSubalgebra' b)).reflectionPerm β α).val,
      0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
        (geckCartanInv b z') z').re := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  let B := RootPairing.GeckConstruction.basis b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  let _ : LieAlgebra ℚ LG := TauCeti.ratLieAlgebra ℂ LG
  let j : b.support := B.baseSupportEquiv.symm ⟨β, hβ⟩
  have hj_eq : (B.baseSupportEquiv j : HG.root) = β := by simp [j]
  have hβ_nz : β.val.IsNonZero := HG.isNonZero_coe_root β
  have he_mem : B.e j ∈ LieAlgebra.rootSpace HG β.val := hj_eq ▸ geck_e_mem_rootSpace b j
  have hf_mem : B.f j ∈ LieAlgebra.rootSpace HG (-β.val) := hj_eq ▸ geck_f_mem_rootSpace b j
  let he := (LieAlgebra.isNilpotent_ad_of_mem_rootSpace HG (χ := ⇑β.val) hβ_nz
    he_mem).exists_pow_apply_eq_zero
  let hf := (LieAlgebra.isNilpotent_ad_of_mem_rootSpace HG (χ := ⇑(-β.val)) hβ_nz.neg
    hf_mem).exists_pow_apply_eq_zero
  let w : LG ≃ₗ⁅ℂ⁆ LG := TauCeti.weylAut (B.sl2 j) he hf
  have hw_θ (y : LG) : TauCeti.geckChevalleyInvolution b (w y) =
      w (TauCeti.geckChevalleyInvolution b y) :=
    LieHom.map_weylAut (TauCeti.geckChevalleyInvolution b).toLieHom (B.sl2 j) he hf
      (TauCeti.geckChevalleyInvolution_e b j) (TauCeti.geckChevalleyInvolution_f b j) y
  have hw_σ (y : LG) : geckConj b (w y) = w (geckConj b y) := by
    dsimp only [w]
    rw [TauCeti.weylAut_apply, TauCeti.weylAut_apply,
      geckConj_expAd b (geckConj_e b j),
      geckConj_expAd b (by rw [map_neg, geckConj_f]),
      geckConj_expAd b (geckConj_e b j)]
  have hw_τ (y : LG) : geckCartanInv b (w y) = w (geckCartanInv b y) := by
    rw [geckCartanInv_apply, geckCartanInv_apply, hw_σ, hw_θ]
  have hw_mem : w z ∈ LieAlgebra.rootSpace HG
      ((LieAlgebra.IsKilling.rootSystem HG).reflectionPerm β α).val := by
    have hmem1 := TauCeti.weylAut_mem_rootSpace (B.sl2 j) he_mem hf_mem hβ_nz hz
    rwa [rootSystem_reflectionPerm_coe HG α β]
  have hw_Hform : -killingForm ℂ LG (geckCartanInv b (w z)) (w z) =
      -killingForm ℂ LG (geckCartanInv b z) z := by
    rw [hw_τ, LieAlgebra.killingForm_of_equiv_apply]
  exact ⟨w z, hw_mem, hw_Hform ▸ hpos⟩

private theorem geckCartanInv_exists_pos_in_rootSpace
    (r : (RootPairing.GeckConstruction.cartanSubalgebra' b).root) :
    ∃ z ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) r.val,
      0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
        (geckCartanInv b z) z).re := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  let B := RootPairing.GeckConstruction.basis b
  let τ := geckCartanInv b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  refine B.base.induction_reflect
    (p := fun r : HG.root ↦ ∃ z ∈ LieAlgebra.rootSpace HG r.val,
      0 < (-killingForm ℂ LG (τ z) z).re) r ?_ ?_ ?_
  · rintro α ⟨z, hz, hpos⟩
    rw [LieAlgebra.IsKilling.rootSystem_reflectionPerm_self_eq_neg (H := HG) α]
    refine ⟨τ z,
      by simpa [LieAlgebra.IsKilling.val_neg_root] using geckCartanInv_mem_rootSpace b hz, ?_⟩
    have heq : -killingForm ℂ LG (τ (τ z)) (τ z) = -killingForm ℂ LG (τ z) z := by
      rw [geckCartanInv_invol, LieModule.traceForm_comm]
    rwa [heq]
  · intro α hα
    let i : b.support := B.baseSupportEquiv.symm ⟨α, hα⟩
    have hi_eq : (B.baseSupportEquiv i : HG.root) = α := by simp [i]
    have he_mem : B.e i ∈ LieAlgebra.rootSpace HG α.val := hi_eq ▸ geck_e_mem_rootSpace b i
    have hH_ef : -killingForm ℂ LG (τ (B.e i)) (B.e i) =
        (2 : ℂ)⁻¹ * (-killingForm ℂ LG (τ (B.h i)) (B.h i)) := by
      have hhh : killingForm ℂ LG (B.h i) (B.h i) = 2 * killingForm ℂ LG (B.e i) (B.f i) := by
        have hhe : ⁅B.h i, B.e i⁆ = (2 : ℂ) • B.e i := by
          rw [(B.sl2 i).lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ 2 (B.e i)]
          norm_num
        calc
          killingForm ℂ LG (B.h i) (B.h i)
              = killingForm ℂ LG (B.h i) ⁅B.e i, B.f i⁆ := by rw [(B.sl2 i).lie_e_f]
          _ = killingForm ℂ LG ⁅B.h i, B.e i⁆ (B.f i) := by
                rw [LieModule.traceForm_apply_lie_apply]
          _ = 2 * killingForm ℂ LG (B.e i) (B.f i) := by
                rw [hhe, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [geckCartanInv_e, geckCartanInv_h, map_neg, map_neg, LinearMap.neg_apply,
        LinearMap.neg_apply, neg_neg, neg_neg, LieModule.traceForm_comm ℂ LG LG (B.f i) (B.e i),
        hhh]
      ring
    refine ⟨B.e i, he_mem, ?_⟩
    rw [hH_ef, show (2 : ℂ)⁻¹ * (-killingForm ℂ LG (τ (B.h i)) (B.h i)) =
        ((2⁻¹ : ℝ) : ℂ) * (-killingForm ℂ LG (τ (B.h i)) (B.h i)) by norm_num,
      Complex.re_ofReal_mul]
    exact mul_pos (by norm_num)
      (geckCartanInv_pos_of_mem_cartan b (h := B.h' i)
        (fun h0 ↦ (B.sl2 i).h_ne_zero (congrArg Subtype.val h0)))
  · rintro α β ⟨z, hz, hpos⟩ hβ
    exact geckCartanInv_reflect_pos b hz hpos hβ

private theorem biadditive_diag_sum {ι M : Type*} [AddCommMonoid M]
    (F : M → M → ℂ) (h0l : ∀ v, F 0 v = 0) (h0r : ∀ u, F u 0 = 0)
    (hal : ∀ u₁ u₂ v, F (u₁ + u₂) v = F u₁ v + F u₂ v)
    (har : ∀ u v₁ v₂, F u (v₁ + v₂) = F u v₁ + F u v₂)
    (s : Finset ι) (g : ι → M) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F (g i) (g j) = 0) :
    F (∑ i ∈ s, g i) (∑ i ∈ s, g i) = ∑ i ∈ s, F (g i) (g i) := by
  classical
  have hsum_r (u : M) (t : Finset ι) : F u (∑ j ∈ t, g j) = ∑ j ∈ t, F u (g j) := by
    induction t using Finset.induction_on with
    | empty => simp [h0r]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, har, ih]
  have hsum_l (t : Finset ι) (v : M) : F (∑ i ∈ t, g i) v = ∑ i ∈ t, F (g i) v := by
    induction t using Finset.induction_on with
    | empty => simp [h0l]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hal, ih]
  rw [hsum_l]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hsum_r, Finset.sum_eq_single i]
  · intro j hj hne; exact horth i hi j hj hne.symm
  · intro h; exact absurd hi h

private theorem geckCartanInv_orth
    {χ₁ χ₂ : LieModule.Weight ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b)
      (RootPairing.GeckConstruction.lieAlgebra b)} (hne : χ₁ ≠ χ₂)
    {u v : RootPairing.GeckConstruction.lieAlgebra b}
    (hu : u ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) χ₁)
    (hv : v ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) χ₂) :
    -killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b) (geckCartanInv b u) v = 0 := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  have hadd : (⇑(-χ₁) : HG → ℂ) + ⇑χ₂ ≠ 0 := by
    intro h0
    apply hne
    apply LieModule.Weight.ext
    intro h
    have h' := congrFun h0 h
    simp only [Pi.add_apply, LieModule.Weight.coe_neg, Pi.neg_apply, Pi.zero_apply] at h'
    linear_combination -h'
  rw [LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ LG HG
    (geckCartanInv_mem_rootSpace b hu) hv hadd, neg_zero]

private theorem geckCartanInv_weight_pos
    (χ : LieModule.Weight ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b)
      (RootPairing.GeckConstruction.lieAlgebra b))
    {z : RootPairing.GeckConstruction.lieAlgebra b}
    (hz : z ∈ LieAlgebra.rootSpace (RootPairing.GeckConstruction.cartanSubalgebra' b) χ)
    (hz0 : z ≠ 0) :
    0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b)
      (geckCartanInv b z) z).re := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  let τ := geckCartanInv b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  by_cases hχ : χ.IsZero
  · have hzH : z ∈ HG := by
      have h0 : LieAlgebra.rootSpace HG χ = HG.toLieSubmodule := by
        rw [hχ.eq]; exact LieAlgebra.rootSpace_zero_eq ℂ LG HG
      rwa [h0] at hz
    exact geckCartanInv_pos_of_mem_cartan b (h := ⟨z, hzH⟩)
      (fun h0 ↦ hz0 (congrArg Subtype.val h0))
  · obtain ⟨z0, hz0_mem, hz0_pos⟩ :=
      geckCartanInv_exists_pos_in_rootSpace b ⟨χ, by simpa using hχ⟩
    have hz0_ne : z0 ≠ 0 := fun h0 ↦ by simp [h0] at hz0_pos
    have hz_span : z ∈ Submodule.span ℂ {z0} := by
      rw [← LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span χ (by simpa using hχ)
        z0 hz0_ne hz0_mem]
      exact hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz_span
    have hc0 : c ≠ 0 := fun h0 ↦ hz0 (by simp [h0])
    have hscale : -killingForm ℂ LG (τ (c • z0)) (c • z0) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (-killingForm ℂ LG (τ z0) z0) := by
      rw [geckCartanInv_smul_complex, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]
      have hmul : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; rfl
      calc
        -(c * (starRingEnd ℂ c * killingForm ℂ LG (τ z0) z0))
            = (c * starRingEnd ℂ c) * (-killingForm ℂ LG (τ z0) z0) := by ring
        _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (-killingForm ℂ LG (τ z0) z0) := by rw [hmul]
    rw [hscale, Complex.re_ofReal_mul]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc0)) hz0_pos

private theorem geckCartanInv_pos {x : RootPairing.GeckConstruction.lieAlgebra b} (hx0 : x ≠ 0) :
    0 < (-killingForm ℂ (RootPairing.GeckConstruction.lieAlgebra b) (geckCartanInv b x) x).re := by
  classical
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let HG := RootPairing.GeckConstruction.cartanSubalgebra' b
  have _ : LieAlgebra.IsKilling ℂ LG := LieAlgebra.HasTrivialRadical.instIsKilling ℂ LG
  let Hform : LG → LG → ℂ := fun u v ↦ -killingForm ℂ LG (geckCartanInv b u) v
  have htop : ⨆ χ : LieModule.Weight ℂ HG LG, (LieAlgebra.rootSpace HG χ).toSubmodule = ⊤ := by
    have h1 := LieModule.iSup_genWeightSpace_eq_top' (K := ℂ) (L := HG) (M := LG)
    simpa [LieSubmodule.iSup_toSubmodule] using congrArg LieSubmodule.toSubmodule h1
  have hmem_range : x ∈ LinearMap.range
      (DirectSum.coeLinearMap (fun χ : LieModule.Weight ℂ HG LG ↦
        (LieAlgebra.rootSpace HG χ).toSubmodule)) := by
    rw [DirectSum.range_coeLinearMap, htop]; trivial
  rcases hmem_range with ⟨f, hf⟩
  have hx_sum : x = ∑ χ ∈ f.support, (f χ : LG) := by
    rw [← hf, DirectSum.coeLinearMap_eq_dfinsuppSum]; rfl
  have hH_sum : Hform x x = ∑ χ ∈ f.support, Hform (f χ : LG) (f χ : LG) := by
    rw [hx_sum]
    exact biadditive_diag_sum Hform (fun _ ↦ by simp [Hform]) (fun _ ↦ by simp [Hform])
      (fun _ _ _ ↦ by simp only [Hform, map_add, LinearMap.add_apply, neg_add])
      (fun _ _ _ ↦ by simp only [Hform, map_add, neg_add])
      f.support (fun χ ↦ (f χ : LG))
      (fun _ _ _ _ hne ↦ geckCartanInv_orth b hne (f _).2 (f _).2)
  change 0 < (Hform x x).re
  rw [hH_sum, Complex.re_sum]
  have hne : ∃ χ ∈ f.support, (f χ : LG) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx0 (by rw [hx_sum]; exact Finset.sum_eq_zero hall)
  rcases hne with ⟨χ₀, hχ₀_mem, hχ₀⟩
  refine Finset.sum_pos' (fun χ _ ↦ ?_) ⟨χ₀, hχ₀_mem, geckCartanInv_weight_pos b χ₀ (f χ₀).2 hχ₀⟩
  by_cases h0 : (f χ : LG) = 0
  · simp [Hform, h0]
  · exact (geckCartanInv_weight_pos b χ (f χ).2 h0).le

private theorem exists_compactRealFormBasis_of_geck :
    HasCompactRealBasis (RootPairing.GeckConstruction.lieAlgebra b)
      (Module.finrank ℂ (RootPairing.GeckConstruction.lieAlgebra b)) := by
  let LG := RootPairing.GeckConstruction.lieAlgebra b
  let U := geckCompactSubmodule b
  have _ : FiniteDimensional ℝ LG := Module.Finite.trans ℂ LG
  have _ : FiniteDimensional ℝ U := inferInstance
  have hU_lie {x y : LG} (hx : x ∈ U) (hy : y ∈ U) : ⁅x, y⁆ ∈ U := by
    change geckCartanInv b ⁅x, y⁆ = ⁅x, y⁆
    rw [geckCartanInv_lie, hx, hy]
  have hU_kill_im (u v : U) : (-killingForm ℂ LG (u : LG) (v : LG)).im = 0 := by
    have h : starRingEnd ℂ (-killingForm ℂ LG (u : LG) (v : LG)) =
        -killingForm ℂ LG (u : LG) (v : LG) := by
      rw [map_neg, ← killingForm_geckCartanInv b, u.2, v.2]
    exact Complex.conj_eq_iff_im.mp h
  let uCore : InnerProductSpace.Core ℝ U :=
    { inner := fun u v ↦ (-killingForm ℂ LG (u : LG) (v : LG)).re
      conj_inner_symm := fun u v ↦ by simp [LieModule.traceForm_comm]
      re_inner_nonneg := fun u ↦ by
        change 0 ≤ (-killingForm ℂ LG (u : LG) (u : LG)).re
        by_cases hu : (u : LG) = 0
        · simp [hu]
        · have hu' : (-killingForm ℂ LG (u : LG) (u : LG)).re =
              (-killingForm ℂ LG (geckCartanInv b (u : LG)) (u : LG)).re := by rw [u.2]
          rw [hu']
          exact (geckCartanInv_pos b hu).le
      definite := fun u hu ↦ by
        apply Subtype.ext
        by_contra hu0
        have hpos := geckCartanInv_pos b hu0
        have heq : (-killingForm ℂ LG (u : LG) (u : LG)).re =
            (-killingForm ℂ LG (geckCartanInv b (u : LG)) (u : LG)).re := by rw [u.2]
        rw [heq] at hu
        linarith
      add_left := fun u v w ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, neg_add, Complex.add_re]
      smul_left := fun u v r ↦ by
        change (-killingForm ℂ LG ((r : ℂ) • (u : LG)) (v : LG)).re =
          r * (-killingForm ℂ LG (u : LG) (v : LG)).re
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_neg, Complex.re_ofReal_mul] }
  let _instNACG : NormedAddCommGroup U := uCore.toNormedAddCommGroup
  let _instIPS : InnerProductSpace ℝ U := InnerProductSpace.ofCore uCore.toCore
  let obU : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U := stdOrthonormalBasis ℝ U
  have hob_li : LinearIndependent ℂ (fun k ↦ (obU k : LG)) :=
    geckCompactSubmodule_linInd b (v := fun k ↦ obU k)
      (by simpa using obU.toBasis.linearIndependent)
  have hob_sp : Submodule.span ℂ (Set.range (fun k ↦ (obU k : LG))) = ⊤ := by
    simpa using geckCompactSubmodule_span b obU.toBasis
  let bC0 : Module.Basis (Fin (Module.finrank ℝ U)) ℂ LG := Module.Basis.mk hob_li hob_sp.ge
  have hdim : Module.finrank ℝ U = Module.finrank ℂ LG := by
    have := Module.finrank_eq_card_basis bC0
    simpa using this.symm
  let bC : Module.Basis (Fin (Module.finrank ℂ LG)) ℂ LG := bC0.reindex (finCongr hdim)
  refine ⟨bC, fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · let i' : Fin (Module.finrank ℝ U) := (finCongr hdim).symm i
    let j' : Fin (Module.finrank ℝ U) := (finCongr hdim).symm j
    let k' : Fin (Module.finrank ℝ U) := (finCongr hdim).symm k
    have hi : bC i = (obU i' : LG) := by simp [bC, bC0, i']
    have hj : bC j = (obU j' : LG) := by simp [bC, bC0, j']
    have hbr_mem : ⁅bC i, bC j⁆ ∈ U := by
      rw [hi, hj]
      exact hU_lie (obU i').2 (obU j').2
    let w : U := ⟨⁅bC i, bC j⁆, hbr_mem⟩
    have hw : ⁅bC i, bC j⁆ = ∑ m : Fin (Module.finrank ℝ U),
        ((obU.toBasis.repr w m : ℝ) : ℂ) • bC0 m := by
      have h1 := congrArg Subtype.val (obU.toBasis.sum_repr w).symm
      rw [Submodule.coe_sum] at h1
      simpa [w, bC0] using h1
    have hcoeff : bC.repr ⁅bC i, bC j⁆ k = ((obU.toBasis.repr w k' : ℝ) : ℂ) := by
      change bC0.coord k' ⁅bC i, bC j⁆ = _
      rw [hw, map_sum]
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
    rw [hcoeff]
    exact Complex.ofReal_im _
  · let i' : Fin (Module.finrank ℝ U) := (finCongr hdim).symm i
    let j' : Fin (Module.finrank ℝ U) := (finCongr hdim).symm j
    have hi : bC i = (obU i' : LG) := by simp [bC, bC0, i']
    have hj : bC j = (obU j' : LG) := by simp [bC, bC0, j']
    change -killingForm ℂ LG (bC i) (bC j) = if i = j then 1 else 0
    rw [hi, hj]
    have hre_eq : (-killingForm ℂ LG (obU i' : LG) (obU j' : LG)).re =
        if i = j then 1 else 0 := by
      have horth : (-killingForm ℂ LG (obU i' : LG) (obU j' : LG)).re =
          if i' = j' then 1 else 0 := orthonormal_iff_ite.mp obU.orthonormal i' j'
      have hij : (i' = j') ↔ (i = j) := (finCongr hdim).symm.injective.eq_iff
      simpa [hij] using horth
    apply Complex.ext
    · rw [hre_eq]; split_ifs <;> simp
    · rw [hU_kill_im (obU i') (obU j')]; split_ifs <;> simp

end GeckCartan

public section

/-- Every finite-dimensional simple complex Lie algebra admits a `ℂ`-basis with real structure
constants and `-killingForm ℂ L (b i) (b j) = δ_{ij}` (a compact real form orthonormal basis). -/
theorem exists_compactRealFormBasis_of_isSimple (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L,
      (∀ i j k, (b.repr ⁅b i, b j⁆ k).im = 0) ∧
      (∀ i j, -killingForm ℂ L (b i) (b j) = if i = j then 1 else 0) := by
  classical
  have _ : LieAlgebra.IsKilling ℂ L := LieAlgebra.HasTrivialRadical.instIsKilling ℂ L
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  let H := LieSubalgebra.engel ℂ x
  have _ : H.IsCartanSubalgebra := hx
  obtain ⟨b⟩ := (LieAlgebra.IsKilling.rootSystem H).nonempty_base
  let _ := LieRing.ofAssociativeRing
    (A := Matrix (b.support ⊕ H.root) (b.support ⊕ H.root) ℂ)
  let _ := LieAlgebra.ofAssociativeAlgebra (R := ℂ)
    (A := Matrix (b.support ⊕ H.root) (b.support ⊕ H.root) ℂ)
  let e := RootPairing.GeckConstruction.equivLieAlgebra H b
  have hfin : Module.finrank ℂ (RootPairing.GeckConstruction.lieAlgebra b) = Module.finrank ℂ L :=
    e.toLinearEquiv.finrank_eq.symm
  have hcb : HasCompactRealBasis (RootPairing.GeckConstruction.lieAlgebra b) (Module.finrank ℂ L) :=
    hfin ▸ exists_compactRealFormBasis_of_geck b
  exact hasCompactRealBasis_of_lieEquiv e.symm hcb

/-! ### 4. Direct-Sum Reduction to Finite-Dimensional Killing / Semisimple Lie Algebras -/

section SemisimpleCompactRealForm

private theorem killingForm_prod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [FiniteDimensional ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂] [FiniteDimensional ℂ L₂]
    (x y : L₁ × L₂) :
    killingForm ℂ (L₁ × L₂) x y = killingForm ℂ L₁ x.1 y.1 + killingForm ℂ L₂ x.2 y.2 := by
  have hcomp :
      (LieAlgebra.ad ℂ (L₁ × L₂) x).comp (LieAlgebra.ad ℂ (L₁ × L₂) y) =
        LinearMap.prodMap ((LieAlgebra.ad ℂ L₁ x.1).comp (LieAlgebra.ad ℂ L₁ y.1))
          ((LieAlgebra.ad ℂ L₂ x.2).comp (LieAlgebra.ad ℂ L₂ y.2)) :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  rw [killingForm_apply_apply, killingForm_apply_apply, killingForm_apply_apply, hcomp,
    LinearMap.trace_prodMap']

private theorem hasCompactRealBasis_prod {L₁ L₂ : Type*} {n₁ n₂ : ℕ}
    [LieRing L₁] [LieAlgebra ℂ L₁] [FiniteDimensional ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [FiniteDimensional ℂ L₂]
    (h₁ : HasCompactRealBasis L₁ n₁) (h₂ : HasCompactRealBasis L₂ n₂) :
    HasCompactRealBasis (L₁ × L₂) (n₁ + n₂) := by
  rcases h₁ with ⟨b₁, hreal₁, hkill₁⟩
  rcases h₂ with ⟨b₂, hreal₂, hkill₂⟩
  let b : Module.Basis (Fin (n₁ + n₂)) ℂ (L₁ × L₂) := (b₁.prod b₂).reindex finSumFinEquiv
  refine ⟨b, fun i j k ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    cases i' with
    | inl i₁ =>
      cases j' with
      | inl j₁ =>
        cases k' with
        | inl k₁ =>
          simpa [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inl] using hreal₁ i₁ j₁ k₁
        | inr k₂ =>
          simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
      | inr j₂ =>
        cases k' with
        | inl k₁ => simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        | inr k₂ => simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    | inr i₂ =>
      cases j' with
      | inl j₁ =>
        cases k' with
        | inl k₁ => simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        | inr k₂ => simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
      | inr j₂ =>
        cases k' with
        | inl k₁ => simp [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        | inr k₂ =>
          simpa [b, Module.Basis.prod_apply, Module.Basis.prod_repr_inr] using hreal₂ i₂ j₂ k₂
  · obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    have hij : (finSumFinEquiv i' = finSumFinEquiv j') ↔ (i' = j') :=
      finSumFinEquiv.injective.eq_iff
    simp only [hij]
    cases i' with
    | inl i₁ =>
      cases j' with
      | inl j₁ =>
        simpa [b, killingForm_prod, Module.Basis.prod_apply] using hkill₁ i₁ j₁
      | inr j₂ =>
        simp [b, killingForm_prod, Module.Basis.prod_apply]
    | inr i₂ =>
      cases j' with
      | inl j₁ =>
        simp [b, killingForm_prod, Module.Basis.prod_apply]
      | inr j₂ =>
        simpa [b, killingForm_prod, Module.Basis.prod_apply] using hkill₂ i₂ j₂

private theorem hasCompactRealBasis_of_isKilling_aux :
    ∀ (d : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
      [LieAlgebra.IsKilling ℂ L], Module.finrank ℂ L = d → HasCompactRealBasis L d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L _ _ _ _ hd
    classical
    by_cases hd0 : d = 0
    · subst hd0
      have _ : Subsingleton L := (Module.finrank_zero_iff (R := ℂ) (M := L)).mp hd
      let b0 : Module.Basis (Fin 0) ℂ L :=
        Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) (by
          intro x _
          rw [Subsingleton.elim x 0]
          exact Submodule.zero_mem _)
      exact ⟨b0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have htop_ne : (⊤ : LieIdeal ℂ L) ≠ ⊥ := by
        intro hbot
        have hsub : Subsingleton L :=
          (LieSubmodule.subsingleton_iff ℂ L L).mp (subsingleton_of_top_eq_bot hbot)
        exact hd0 (hd.symm.trans Module.finrank_zero_of_subsingleton)
      let S : Set ℕ := {k : ℕ | ∃ I : LieIdeal ℂ L, I ≠ ⊥ ∧ Module.finrank ℂ I = k}
      have hS : S.Nonempty := by
        refine ⟨d, ⊤, htop_ne, ?_⟩
        rw [show Module.finrank ℂ (⊤ : LieIdeal ℂ L) = Module.finrank ℂ (⊤ : Submodule ℂ L)
            from rfl,
          LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℂ) (M := L)), hd]
      obtain ⟨I, hI_ne, hI_dim⟩ := Nat.find_spec hS
      have hI_atom : IsAtom I := by
        refine ⟨hI_ne, fun J hJlt ↦ ?_⟩
        by_contra hJne
        have hJdim_lt : Module.finrank ℂ J < Module.finrank ℂ I :=
          Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (show J.toSubmodule ≤ I.toSubmodule from hJlt.le)
              (fun h ↦ hJlt.ne (SetLike.ext fun x ↦ by
                simpa using SetLike.ext_iff.mp h x)))
        rw [hI_dim] at hJdim_lt
        exact Nat.find_min hS hJdim_lt ⟨J, hJne, rfl⟩
      have _ : LieAlgebra.IsSemisimple ℂ L := LieAlgebra.IsKilling.instSemisimple ℂ L
      have _ : LieAlgebra.IsSimple ℂ I := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI_atom
      let J : LieIdeal ℂ L := I.killingCompl
      have hcompl : IsCompl I J := LieIdeal.isCompl_killingCompl I
      have hIJ_zero (x : I) (y : J) : ⁅(x : L), (y : L)⁆ = 0 := by
        have hmem : ⁅(x : L), (y : L)⁆ ∈ I ⊓ J :=
          ⟨by rw [← lie_skew (x : L) (y : L)]; exact I.neg_mem (I.lie_mem x.2), J.lie_mem y.2⟩
        rw [hcompl.inf_eq_bot] at hmem
        exact (LieSubmodule.mem_bot _).mp hmem
      let eLin : (I × J) ≃ₗ[ℂ] L :=
        Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule
          (LieSubmodule.isCompl_toSubmodule.mpr hcompl)
      let e : (I × J) ≃ₗ⁅ℂ⁆ L :=
        { eLin with
          map_lie' := fun {p q} ↦ by
            change (⁅p.1, q.1⁆ : L) + (⁅p.2, q.2⁆ : L) =
              ⁅(p.1 : L) + (p.2 : L), (q.1 : L) + (q.2 : L)⁆
            rw [add_lie, lie_add, lie_add, hIJ_zero p.1 q.2, ← lie_skew (p.2 : L) (q.1 : L),
              hIJ_zero q.1 p.2, neg_zero, add_zero, zero_add]
            rfl }
      have _ : LieAlgebra.IsKilling ℂ (I × J) := LieAlgebra.isKilling_of_equiv e.symm
      have _ : LieAlgebra.IsKilling ℂ J := by
        constructor
        rw [eq_bot_iff]
        intro y hy
        have hker : ((0 : I), y) ∈ LinearMap.ker (killingForm ℂ (I × J)) := by
          rw [LinearMap.mem_ker]
          refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
          rw [killingForm_prod]
          simp only [LinearMap.zero_apply, map_zero, zero_add]
          rw [LieIdeal.mem_killingCompl] at hy
          rw [LieModule.traceForm_comm]
          exact hy v (by trivial)
        rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
        have h0 : y = 0 := congrArg Prod.snd ((Submodule.mem_bot ℂ).mp hker)
        rw [h0]
        exact LieSubmodule.zero_mem _
      have hdim_sum : Module.finrank ℂ I + Module.finrank ℂ J = d := by
        have := eLin.finrank_eq
        rw [Module.finrank_prod, hd] at this
        exact this
      have hI_pos : 0 < Module.finrank ℂ I := by
        have _ : Nontrivial I := LieAlgebra.IsSimple.nontrivial ℂ I
        exact Module.finrank_pos
      have hJ_lt : Module.finrank ℂ J < d := by omega
      have hcbI : HasCompactRealBasis I (Module.finrank ℂ I) :=
        exists_compactRealFormBasis_of_isSimple I
      have hcbJ : HasCompactRealBasis J (Module.finrank ℂ J) :=
        ih (Module.finrank ℂ J) hJ_lt J rfl
      have hcbProd := hasCompactRealBasis_prod hcbI hcbJ
      rw [hdim_sum] at hcbProd
      exact hasCompactRealBasis_of_lieEquiv e hcbProd

/-- Every finite-dimensional complex Lie algebra with nondegenerate Killing form (equivalently,
semisimple over `ℂ`) admits a `ℂ`-basis with real structure constants and
`-killingForm ℂ L (b i) (b j) = δ_{ij}`. -/
theorem exists_compactRealFormBasis_of_isKilling (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ L)) ℂ L,
      (∀ i j k, (b.repr ⁅b i, b j⁆ k).im = 0) ∧
      (∀ i j, -killingForm ℂ L (b i) (b j) = if i = j then 1 else 0) :=
  hasCompactRealBasis_of_isKilling_aux (Module.finrank ℂ L) L rfl

end SemisimpleCompactRealForm

/-! ### 5. Main Theorems (`[Lauret03, Theorem 4.3]`, cited in `main.tex:469`) -/

section MainSemisimpleTheorems

variable {n : ℕ}

/-- Every complex Lie algebra `μ : AlgSpace n` with nondegenerate Killing form admits a point
`g • μ` in its `GL(n, ℂ)`-orbit whose moment operator satisfies `momentOp (g • μ) = -2 • 1`. -/
theorem exists_gl_smul_momentOp_eq_neg_two_id_of_isKilling {μ : AlgSpace n} (hlie : IsLieAlg μ)
    (hk :
      let _ := BracketAlg.toLieRing hlie
      let _ := BracketAlg.toLieAlgebra hlie
      LieAlgebra.IsKilling ℂ (BracketAlg μ)) :
    ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
      momentOp (g • μ) = (-2 : ℂ) • (1 : Module.End ℂ (Cn n)) := by
  let _ := BracketAlg.toLieRing hlie
  let _ := BracketAlg.toLieAlgebra hlie
  have _ : LieAlgebra.IsKilling ℂ (BracketAlg μ) := hk
  have hcb : HasCompactRealBasis (BracketAlg μ) n := by
    have h := exists_compactRealFormBasis_of_isKilling (BracketAlg μ)
    rwa [BracketAlg.finrank_eq] at h
  exact momentOp_eq_neg_two_of_compactRealBasis hlie hcb

/-- **Lauret (2003), Theorem 4.3** (cited in `main.tex:469`): every complex semisimple Lie algebra
`μ : AlgSpace n` (`0 < n`, `IsLieAlg μ`, trivial `leibnizRadical`) admits a point `g • μ` in its
`GL(n, ℂ)`-orbit with `momentOp (g • μ) = -2 • 1`, `g • μ ≠ 0`, and
`momentNormSq n [g • μ] = 4 / n`. -/
theorem exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple (hn : 0 < n) {μ : AlgSpace n}
    (hlie : IsLieAlg μ)
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg μ) = ⊥) :
    ∃ (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (hg : g • μ ≠ 0),
      momentOp (g • μ) = (-2 : ℂ) • (1 : Module.End ℂ (Cn n)) ∧
      momentNormSq n (Projectivization.mk ℂ (g • μ) hg) = 4 / (n : ℝ) := by
  have hk := isKilling_bracketAlg_of_leibnizRadical_eq_bot hlie hss
  obtain ⟨g, hmom⟩ := exists_gl_smul_momentOp_eq_neg_two_id_of_isKilling hlie hk
  obtain ⟨hg, hval⟩ := momentNormSq_eq_four_div_of_momentOp_eq_neg_two hn hmom
  exact ⟨g, hg, hmom, hval⟩

/-- Every complex semisimple Lie algebra `μ : AlgSpace n` (`0 < n`) admits a critical point
`[g • μ]` in its `GL(n, ℂ)`-orbit attaining the minimal value `F_n([g • μ]) = 4 / n` with
`M_{g • μ} = -2 I`. -/
theorem exists_gl_smul_isCriticalPoint_of_isSemisimple (hn : 0 < n) {μ : AlgSpace n}
    (hlie : IsLieAlg μ)
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing hlie.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hlie.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg μ) = ⊥) :
    ∃ (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (hg : g • μ ≠ 0),
      momentOp (g • μ) = (-2 : ℂ) • (1 : Module.End ℂ (Cn n)) ∧
      momentNormSq n (Projectivization.mk ℂ (g • μ) hg) = 4 / (n : ℝ) ∧
      IsCriticalPoint (Projectivization.mk ℂ (g • μ) hg) := by
  obtain ⟨g, hg, hmom, hval⟩ :=
    exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple hn hlie hss
  refine ⟨g, hg, hmom, hval, ?_⟩
  rw [isCriticalPoint_mk_iff_exists_derivation hg]
  exact ⟨-2, 0, zero_mem (derivationSubalgebra (g • μ)), by simpa using hmom⟩

end MainSemisimpleTheorems

end

end

end Papers.arxiv_2301_13203
