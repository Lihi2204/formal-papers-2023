module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NilfactorGowers.MalcevCoords
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2302_00145.SolvableQuotient

import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Covering
import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.IntegralCurve
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Image
import TauCeti.Geometry.Lie.UniversalCover.Existence
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Topology.Homotopy.Covering

/-!
# Global Nilpotent Lie Exponential Theory
Section 4 (`main.tex:998, 1065-1067, 1075-1081`, `arXiv:2302.00145v6`): Malcev bases, BCH law,
global exponential diffeomorphism, subgroups, compactness, center, and quotients
(standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

section NilpotentExp

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Structure Constants and Strict Malcev Bases -/

private lemma basis_repr_sum_smul {ι R M : Type*} [Fintype ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (B : Module.Basis ι R M) (f : ι → R) (r : ι) :
    B.repr (∑ i : ι, f i • B i) r = f r := by
  classical
  have hsum : ∀ (s : Finset ι) (g : ι → ι →₀ R), (∑ i ∈ s, g i) r = ∑ i ∈ s, g i r :=
    fun s g ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [map_sum, hsum, Finset.sum_eq_single r] <;> simp +contextual [map_smul, B.repr_self]

/-- Lie-bracket structure constants `c i j r = X.repr ⁅X i, X j⁆ r` of a finite basis `X`. -/
noncomputable def malcevStructConstFin {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (X : Module.Basis (Fin d) ℝ L) (i j r : Fin d) : ℝ := (X.repr ⁅X i, X j⁆) r

/-- Definitional identity for `malcevStructConstFin`. -/
theorem malcevStructConstFin_def {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (X : Module.Basis (Fin d) ℝ L) (i j r : Fin d) :
    malcevStructConstFin X i j r = (X.repr ⁅X i, X j⁆) r := by simp [malcevStructConstFin]

/-- Skew-symmetry of `malcevStructConstFin`. -/
theorem malcevStructConstFin_skew {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (X : Module.Basis (Fin d) ℝ L) (i j r : Fin d) :
    malcevStructConstFin X i j r = -malcevStructConstFin X j i r := by
  rw [malcevStructConstFin_def, malcevStructConstFin_def, ← lie_skew (X j) (X i), map_neg,
    Finsupp.neg_apply, neg_neg]

private lemma exists_strictMalcevBasis_aux :
    ∀ (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℝ L] [LieRing.IsNilpotent L]
      [FiniteDimensional ℝ L], Module.finrank ℝ L = n → ∃ X : Module.Basis (Fin n) ℝ L,
        ∀ i j r : Fin n, r ≤ max i j → malcevStructConstFin X i j r = 0
  | 0, L, _, _, _, _, hn => by
    have _ : Subsingleton L := Module.finrank_zero_iff.mp hn
    exact ⟨Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _, fun i ↦ Fin.elim0 i⟩
  | n + 1, L, _, _, _, _, hn => by
    have hpos : 0 < Module.finrank ℝ L := by omega
    have _ : Nontrivial L := Module.nontrivial_of_finrank_pos hpos
    have _ : Nontrivial (LieAlgebra.center ℝ L) := LieAlgebra.non_trivial_center_of_isNilpotent
    obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (0 : LieAlgebra.center ℝ L)
    have hz0 : z ≠ 0 := fun h ↦ hzne (Subtype.ext h)
    have hz_cent : ∀ x : L, ⁅x, z⁆ = 0 := fun x ↦
      (LieModule.mem_maxTrivSubmodule (R := ℝ) (L := L) (M := L) z).mp hz x
    have hcent_z (x : L) : ⁅z, x⁆ = 0 := by rw [← lie_skew, hz_cent x, neg_zero]
    let I : LieIdeal ℝ L := ⟨Submodule.span ℝ {z}, fun {x _} hy ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, hz_cent x, smul_zero]; exact Submodule.zero_mem _⟩
    have hI_fin : Module.finrank ℝ I = 1 := finrank_span_singleton hz0
    have hQ_fin : Module.finrank ℝ (L ⧸ I) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank I.toSubmodule
      change Module.finrank ℝ (L ⧸ I) + Module.finrank ℝ I = Module.finrank ℝ L at hadd; omega
    have _ : LieRing.IsNilpotent (L ⧸ I) := I.surjective_mkQ.lieAlgebra_isNilpotent
    obtain ⟨Xbar, hXbar⟩ := exists_strictMalcevBasis_aux n (L ⧸ I) hQ_fin
    choose v hv using fun i : Fin n ↦ I.surjective_mkQ (Xbar i)
    let w : Fin (n + 1) → L := Fin.snoc v z
    have hmk_z : I.mkQ z = 0 := (LieIdeal.mkQ_eq_zero (I := I)).mpr (Submodule.subset_span rfl)
    have hw_lin : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha_cast := (Fintype.linearIndependent_iff.mp Xbar.linearIndependent) _ <| by
        simpa only [w, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_add,
          map_sum, map_smul, hv, hmk_z, smul_zero, add_zero, map_zero] using congrArg I.mkQ ha
      have hlast : a (Fin.last n) • z = 0 := by
        rw [Fin.sum_univ_castSucc] at ha; simpa only [w, Fin.snoc_castSucc, Fin.snoc_last,
          ha_cast, zero_smul, Finset.sum_const_zero, zero_add] using ha
      exact Fin.lastCases ((smul_eq_zero.mp hlast).resolve_right hz0) ha_cast
    have hw_span : ⊤ ≤ Submodule.span ℝ (Set.range w) := fun x _ ↦ by
      let s : L := ∑ i : Fin n, (Xbar.repr (I.mkQ x) i) • v i
      have hs_eq : I.mkQ (x - s) = 0 := by
        rw [map_sub, map_sum]; simp only [map_smul, hv, Xbar.sum_repr, sub_self]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((LieIdeal.mkQ_eq_zero (I := I)).mp hs_eq)
      rw [show x = (∑ i : Fin n, (Xbar.repr (I.mkQ x) i) • w i.castSucc) + c • w (Fin.last n) by
        simp only [w, Fin.snoc_castSucc, Fin.snoc_last]; rw [hc]; abel]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i.castSucc, rfl⟩)) (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.last n, rfl⟩))
    let X : Module.Basis (Fin (n + 1)) ℝ L := Module.Basis.mk hw_lin hw_span
    have hX_apply : ∀ k : Fin (n + 1), X k = w k := fun k ↦ Module.Basis.coe_mk hw_lin hw_span ▸ rfl
    have hrepr_cast (y : L) (r' : Fin n) : X.repr y r'.castSucc = Xbar.repr (I.mkQ y) r' := by
      rw [← show ∑ i : Fin n, (X.repr y i.castSucc) • Xbar i = I.mkQ y by
        simpa only [map_add, map_sum, Fin.sum_univ_castSucc, map_smul, hX_apply, w,
          Fin.snoc_castSucc, Fin.snoc_last, hv, hmk_z, smul_zero, add_zero] using
          congrArg I.mkQ (X.sum_repr y), basis_repr_sum_smul]
    refine ⟨X, fun i j r hr ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => simp [malcevStructConstFin_def, hX_apply, w, hcent_z]
    | cast i' => induction j using Fin.lastCases with
      | last => simp [malcevStructConstFin_def, hX_apply, w, hz_cent]
      | cast j' => induction r using Fin.lastCases with
        | last => exact absurd hr (not_le_of_gt
            (max_lt (Fin.castSucc_lt_last i') (Fin.castSucc_lt_last j')))
        | cast r' =>
          have hmax : max i'.castSucc j'.castSucc = (max i' j').castSucc := by
            rcases le_total i' j' with _ | _ <;> simp [*, Fin.castSucc_le_castSucc_iff.mpr]
          rw [malcevStructConstFin_def, hrepr_cast, hX_apply, hX_apply]
          simp only [w, Fin.snoc_castSucc, LieHom.map_lie, hv]
          exact hXbar i' j' r' (Fin.castSucc_le_castSucc_iff.mp (hmax ▸ hr))

/-- Every finite-dimensional nilpotent real Lie algebra admits a strictly upper-triangular
Malcev basis (`c i j r = 0` for `r ≤ max i j`). -/
theorem exists_strictMalcevBasis (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [LieRing.IsNilpotent L] [FiniteDimensional ℝ L] :
    ∃ X : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L,
      ∀ i j r : Fin (Module.finrank ℝ L), r ≤ max i j → malcevStructConstFin X i j r = 0 :=
  exists_strictMalcevBasis_aux (Module.finrank ℝ L) L rfl

/-! ### 2. General-Model Baker-Campbell-Hausdorff Exponential Identity -/

private lemma lie_sum_smul_eq_adCoord_subalgebra {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (𝔥 : LieSubalgebra ℝ L) (Y : Module.Basis (Fin d) ℝ 𝔥) (u v : Fin d → ℝ) :
    ⁅∑ i : Fin d, u i • (Y i : L), ∑ j : Fin d, v j • (Y j : L)⁆ =
      ∑ r : Fin d, QuotientGroup.adCoord (malcevStructConstFin Y) u v r • (Y r : L) := by
  classical
  have hsub : ⁅∑ i : Fin d, u i • Y i, ∑ j : Fin d, v j • Y j⁆ =
      ∑ r : Fin d, QuotientGroup.adCoord (malcevStructConstFin Y) u v r • Y r := by
    rw [sum_lie_sum]
    have hterm (i j : Fin d) : ⁅u i • Y i, v j • Y j⁆ =
        ∑ r : Fin d, (malcevStructConstFin Y i j r * u i * v j) • Y r := by
      rw [smul_lie, lie_smul]; conv_lhs => rw [← Y.sum_repr ⁅Y i, Y j⁆]
      rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, smul_smul, malcevStructConstFin_def]; congr 1; ring
    simp_rw [hterm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [QuotientGroup.adCoord_def, Finset.sum_smul]; rfl
  simpa only [LieSubalgebra.coe_bracket, Submodule.coe_sum 𝔥.toSubmodule, SetLike.val_smul]
    using congrArg (Subtype.val : 𝔥 → L) hsub

section LieBCH
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

private lemma oneSubExpNegDivSelf_ad_apply_subalgebra {d : ℕ}
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (Y : Module.Basis (Fin d) ℝ 𝔥)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConstFin Y i j r = 0) (u v : Fin d → ℝ) :
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
    oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) (∑ i : Fin d, u i • (Y i : _))))
        (∑ r : Fin d, v r • (Y r : LeftInvariantDerivation I G)) =
      ∑ r : Fin d, (∑ k ∈ Finset.range d, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          ((QuotientGroup.adCoord (malcevStructConstFin Y) u)^[k] v r)) •
            (Y r : LeftInvariantDerivation I G) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  dsimp only
  set w : LeftInvariantDerivation I G := ∑ r : Fin d, v r • (Y r : LeftInvariantDerivation I G)
  set adU : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) (∑ i : Fin d, u i • (Y i : _)))
  have hpow (k : ℕ) : (adU ^ k) w = ∑ r : Fin d, ((QuotientGroup.adCoord
      (malcevStructConstFin Y) u)^[k] v r) • (Y r : LeftInvariantDerivation I G) := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      exact lie_sum_smul_eq_adCoord_subalgebra 𝔥 Y u _
  have hneg (k : ℕ) : (-adU) ^ k = (-1 : ℝ) ^ k • adU ^ k := by
    rw [← neg_one_smul ℝ adU, smul_pow]
  have hsum_apply : (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ • (-adU) ^ k) w =
      ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹ • (-adU) ^ k) w :=
    (summable_oneSubExpNegDivSelf adU).map_tsum (ContinuousLinearMap.apply ℝ _ w)
      (ContinuousLinearMap.apply ℝ _ w).continuous
  rw [oneSubExpNegDivSelf_eq_tsum, hsum_apply, tsum_eq_sum (s := Finset.range d) ?_]
  · have hterm (k : ℕ) : (((k + 1).factorial : ℝ)⁻¹ • (-adU) ^ k) w = ∑ r : Fin d,
        (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * ((QuotientGroup.adCoord
          (malcevStructConstFin Y) u)^[k] v r)) • (Y r : LeftInvariantDerivation I G) := by
      rw [hneg, smul_apply, smul_apply, hpow k, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_smul ..).symm
  · intro k hk; rw [hneg, smul_apply, smul_apply, hpow k,
      QuotientGroup.iterAdCoord_eq_zero_of_ge_dim hstrict u v
        (not_lt.mp (Finset.mem_range.not.mp hk))]; simp

/-- Global Baker-Campbell-Hausdorff identity along a strictly upper-triangular basis of any
Lie subalgebra `𝔥 ≤ LeftInvariantDerivation I G`. -/
theorem lieExp_bchCoord_subalgebra {d : ℕ}
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) (Y : Module.Basis (Fin d) ℝ 𝔥)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConstFin Y i j r = 0) (x y : Fin d → ℝ) :
    lieExp (I := I) (∑ r : Fin d, QuotientGroup.bchCoord (malcevStructConstFin Y) x y r •
        (Y r : LeftInvariantDerivation I G)) =
      lieExp (I := I) (∑ r : Fin d, x r • (Y r : LeftInvariantDerivation I G)) *
        lieExp (I := I) (∑ r : Fin d, y r • (Y r : LeftInvariantDerivation I G)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : LieGroup I (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  set c := malcevStructConstFin Y; let Z := QuotientGroup.bchPoly c x y
  let z (t : ℝ) : LeftInvariantDerivation I G := ∑ r, (Z r).eval t • (Y r : _)
  let z' (t : ℝ) : LeftInvariantDerivation I G := ∑ r, (Z r).derivative.eval t • (Y r : _)
  let Y_alg : LeftInvariantDerivation I G := ∑ r, y r • (Y r : LeftInvariantDerivation I G)
  let vY : GroupLieAlgebra I G := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint Y_alg
  have hcurve : (fun t ↦ lieExp (I := I) (z t)) = mulInvariantIntegralCurve (I := I) (G := G)
      vY (lieExp (I := I) (∑ r, x r • (Y r : LeftInvariantDerivation I G))) := by
    refine eq_mulInvariantIntegralCurve vY _ ?_ fun t ↦ ?_
    · change lieExp (I := I) (∑ r, (Z r).eval 0 • (Y r : LeftInvariantDerivation I G)) = _
      simp_rw [Z, QuotientGroup.bchPoly_eval_zero]
    · have hz_deriv : HasDerivAt z (z' t) t := by
        simpa only [z, z'] using HasDerivAt.fun_sum fun r _ ↦
          (Polynomial.hasDerivAt (Z r) t).smul_const (Y r : LeftInvariantDerivation I G)
      have hcomp := HasMFDerivAt.comp t
        (LeftInvariantDerivation.hasMFDerivAt_lieExp (I := I) (G := G) (z t))
        (hasMFDerivAt_iff_hasFDerivAt.mpr hz_deriv.hasFDerivAt)
      have hode_t : oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
          (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) (z t))) (z' t) = Y_alg := by
        rw [oneSubExpNegDivSelf_ad_apply_subalgebra 𝔥 Y hstrict]
        refine Finset.sum_congr rfl fun r _ ↦ congrArg (· • (Y r : LeftInvariantDerivation I G)) ?_
        have hode := congrArg (·.eval t) (QuotientGroup.bchPoly_ode hstrict x y r)
        rw [Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hode; rw [← hode]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Algebra.algebraMap_self, RingHom.id_apply, QuotientGroup.eval_iterAdPoly]; rfl
      refine (show _ = (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField vY
          (lieExp (I := I) (z t))) from ContinuousLinearMap.ext_ring ?_) ▸ hcomp
      change mfderiv I I (fun x ↦ lieExp (I := I) (z t) * x) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (oneSubExpNegDivSelf ℝ
            (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ _ (z t))) ((1 : ℝ) • z' t))) =
        (1 : ℝ) • mulInvariantVectorField vY (lieExp (I := I) (z t))
      rw [one_smul, one_smul, hode_t]
      exact (GroupLieAlgebra.mulInvariantVectorField_apply vY (lieExp (I := I) (z t))).symm
  have h1 := congrFun hcurve 1; rw [mulInvariantIntegralCurve_eq_const_mul] at h1
  change lieExp (I := I) (∑ r, (Z r).eval 1 • (Y r : LeftInvariantDerivation I G)) =
    lieExp (I := I) (∑ r, x r • (Y r : LeftInvariantDerivation I G)) *
      mulInvariantIntegralCurve (I := I) (G := G) vY 1 1 at h1
  rwa [← mulInvariantExp_eq_mulInvariantIntegralCurve, ← lieExp_eq_mulInvariantExp] at h1

/-- **Global Baker-Campbell-Hausdorff law** for any boundaryless finite-dimensional real Lie
group and strictly upper-triangular basis `X` of `LeftInvariantDerivation I G`. -/
theorem lieExp_bchCoord {d : ℕ} (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation I G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConstFin X i j r = 0) (x y : Fin d → ℝ) :
    lieExp (I := I) (∑ r : Fin d, QuotientGroup.bchCoord (malcevStructConstFin X) x y r • X r) =
      lieExp (I := I) (∑ r : Fin d, x r • X r) * lieExp (I := I) (∑ r : Fin d, y r • X r) := by
  let e := (LieSubalgebra.topEquiv (R := ℝ) (L := LeftInvariantDerivation I G)).symm
  let Y : Module.Basis (Fin d) ℝ (⊤ : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :=
    X.map e.toLinearEquiv
  have hY_coe (r : Fin d) : (Y r : LeftInvariantDerivation I G) = X r := rfl
  have hc : malcevStructConstFin Y = malcevStructConstFin X := by
    ext i j r; rw [malcevStructConstFin_def, malcevStructConstFin_def]
    rw [show ⁅Y i, Y j⁆ = e ⁅X i, X j⁆ from (LieEquiv.map_lie e (X i) (X j)).symm]
    simp only [Y, Module.Basis.map_repr, LinearEquiv.trans_apply]; rfl
  simpa only [hc, hY_coe] using
    lieExp_bchCoord_subalgebra (⊤ : LieSubalgebra ℝ _) Y (by rwa [hc]) x y
end LieBCH

/-! ### 3. Smoothness of `bchCoord` -/

section SmoothPoly
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def SmoothPoly (F : P → Polynomial ℝ) : Prop :=
  (∃ D : ℕ, ∀ p : P, (F p).natDegree ≤ D) ∧ ∀ k : ℕ, ContDiff ℝ ∞ (fun p : P ↦ (F p).coeff k)

private lemma smoothPoly_C {f : P → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothPoly (fun p ↦ Polynomial.C (f p)) :=
  ⟨⟨0, fun _ ↦ (Polynomial.natDegree_C _).le⟩, fun k ↦ by
    cases k with
    | zero => simpa using hf
    | succ _ => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : P ↦ (0 : ℝ)))⟩

private lemma smoothPoly_add {F G : P → Polynomial ℝ} (hF : SmoothPoly F) (hG : SmoothPoly G) :
    SmoothPoly (fun p ↦ F p + G p) :=
  ⟨⟨max hF.1.choose hG.1.choose, fun p ↦ (Polynomial.natDegree_add_le _ _).trans
      (max_le_max (hF.1.choose_spec p) (hG.1.choose_spec p))⟩,
    fun k ↦ by simpa only [Polynomial.coeff_add] using (hF.2 k).add (hG.2 k)⟩

private lemma smoothPoly_sum {ι : Type*} (s : Finset ι) (F : ι → P → Polynomial ℝ)
    (hF : ∀ i ∈ s, SmoothPoly (F i)) : SmoothPoly (fun p ↦ ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨0, fun _ ↦ by simp⟩, fun _ ↦ contDiff_const⟩
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using smoothPoly_add
      (hF a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma smoothPoly_mul {F G : P → Polynomial ℝ} (hF : SmoothPoly F) (hG : SmoothPoly G) :
    SmoothPoly (fun p ↦ F p * G p) :=
  ⟨⟨hF.1.choose + hG.1.choose, fun p ↦ Polynomial.natDegree_mul_le.trans
      (add_le_add (hF.1.choose_spec p) (hG.1.choose_spec p))⟩, fun k ↦ by
    simp_rw [Polynomial.coeff_mul]; exact ContDiff.sum fun a _ ↦ (hF.2 a.1).mul (hG.2 a.2)⟩

private lemma smoothPoly_iterAdPoly {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    {U V : P → Fin d → Polynomial ℝ} (hU : ∀ i : Fin d, SmoothPoly (fun p ↦ U p i))
    (hV : ∀ j : Fin d, SmoothPoly (fun p ↦ V p j)) :
    ∀ (k : ℕ) (r : Fin d), SmoothPoly (fun p ↦ QuotientGroup.iterAdPoly c (U p) k (V p) r)
  | 0, r => hV r
  | k + 1, r => by
    simp only [QuotientGroup.iterAdPoly_succ, QuotientGroup.adPoly_def,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact smoothPoly_sum Finset.univ _ fun i _ ↦ smoothPoly_sum Finset.univ _ fun j _ ↦
      smoothPoly_mul (smoothPoly_mul (smoothPoly_C contDiff_const) (hU i))
        (smoothPoly_iterAdPoly c hU hV k j)
end SmoothPoly

private lemma smoothPoly_bchPolyAux {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ∀ (m : ℕ) (r : Fin d),
      SmoothPoly (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ QuotientGroup.bchPolyAux c p.1 p.2 m r)
  | 0, _ => ⟨⟨0, fun _ ↦ by simp⟩, fun _ ↦ contDiff_const⟩
  | m + 1, r => by
    simp only [QuotientGroup.bchPolyAux_succ, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hlt : r.1 < m
    · simp only [hlt, ↓reduceIte]; exact smoothPoly_bchPolyAux c m r
    · by_cases heq : r.1 = m
      · simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
        have hder (j : Fin d) : SmoothPoly (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            (QuotientGroup.bchPolyAux c p.1 p.2 m j).derivative) :=
          ⟨⟨(smoothPoly_bchPolyAux c m j).1.choose, fun p ↦ (Polynomial.natDegree_derivative_le _)
              |>.trans ((Nat.sub_le _ _).trans ((smoothPoly_bchPolyAux c m j).1.choose_spec p))⟩,
            fun k ↦ by simpa only [Polynomial.coeff_derivative] using
              ((smoothPoly_bchPolyAux c m j).2 (k + 1)).mul contDiff_const⟩
        let F : ℕ → (Fin d → ℝ) × (Fin d → ℝ) → Polynomial ℝ := fun k p ↦
          Polynomial.C ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * QuotientGroup.iterAdPoly c
            (QuotientGroup.bchPolyAux c p.1 p.2 m) k
            (fun j ↦ (QuotientGroup.bchPolyAux c p.1 p.2 m j).derivative) r
        have hsum : SmoothPoly (fun p ↦ ∑ k ∈ Finset.Ico 1 d, F k p) :=
          smoothPoly_sum (Finset.Ico 1 d) F fun k _ ↦ smoothPoly_mul (smoothPoly_C contDiff_const)
            (smoothPoly_iterAdPoly c (smoothPoly_bchPolyAux c m) hder k r)
        have hsub : SmoothPoly (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            Polynomial.C (p.2 r) - ∑ k ∈ Finset.Ico 1 d, F k p) :=
          let hC := smoothPoly_C ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) r).comp contDiff_snd)
          ⟨⟨max hC.1.choose hsum.1.choose, fun p ↦ (Polynomial.natDegree_sub_le _ _).trans
              (max_le_max (hC.1.choose_spec p) (hsum.1.choose_spec p))⟩, fun k ↦ by
            simpa only [Polynomial.coeff_sub, Function.comp_apply] using (hC.2 k).sub (hsum.2 k)⟩
        have hint : SmoothPoly (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
            QuotientGroup.integratePoly (Polynomial.C (p.2 r) - ∑ k ∈ Finset.Ico 1 d, F k p)) :=
          ⟨⟨hsub.1.choose + 1, fun p ↦ (QuotientGroup.natDegree_integratePoly_le _).trans
              (Nat.add_le_add_right (hsub.1.choose_spec p) 1)⟩, fun k ↦ by
            cases k with
            | zero => simpa using
                (contDiff_const : ContDiff ℝ ∞ (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ (0 : ℝ)))
            | succ k => simpa only [QuotientGroup.coeff_integratePoly_succ,
                Algebra.algebraMap_self, RingHom.id_apply] using contDiff_const.mul (hsub.2 k)⟩
        have hC1 : SmoothPoly (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ Polynomial.C (p.1 r)) :=
          smoothPoly_C ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) r).comp contDiff_fst)
        exact smoothPoly_add hC1 hint
      · simp only [hlt, ↓reduceIte, heq]; exact ⟨⟨0, fun _ ↦ by simp⟩, fun _ ↦ contDiff_const⟩

/-- Coordinate Baker-Campbell-Hausdorff multiplication `bchCoord c` is `C^∞` smooth. -/
theorem contDiff_bchCoord {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) :
    ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ QuotientGroup.bchCoord c p.1 p.2) := by
  rw [contDiff_pi]; intro r; obtain ⟨⟨D, hD⟩, hcoeff⟩ := smoothPoly_bchPolyAux c d r
  have heval (p : (Fin d → ℝ) × (Fin d → ℝ)) : QuotientGroup.bchCoord c p.1 p.2 r =
      ∑ k ∈ Finset.range (D + 1), (QuotientGroup.bchPoly c p.1 p.2 r).coeff k := by
    rw [QuotientGroup.bchCoord_def, QuotientGroup.bchPoly_def,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hD p))]; simp
  simp_rw [heval]; exact ContDiff.sum fun k _ ↦ hcoeff k

/-! ### 4. Global Associativity of `bchCoord` -/

/-- Global associativity of `bchCoord` for structure constants of a strictly upper-triangular
basis of `LeftInvariantDerivation I G`. -/
theorem bchCoord_assoc
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation I G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConstFin X i j r = 0)
    (x y z : Fin d → ℝ) :
    QuotientGroup.bchCoord (malcevStructConstFin X)
        (QuotientGroup.bchCoord (malcevStructConstFin X) x y) z =
      QuotientGroup.bchCoord (malcevStructConstFin X) x
        (QuotientGroup.bchCoord (malcevStructConstFin X) y z) := by
  set c := malcevStructConstFin X
  let φ : (Fin d → ℝ) →ₗ[ℝ] LeftInvariantDerivation I G := X.equivFun.symm
  have hφ_apply (v : Fin d → ℝ) : φ v = ∑ r : Fin d, v r • X r := X.equivFun_symm_apply v
  let L_fn (t : ℝ) := QuotientGroup.bchCoord c (QuotientGroup.bchCoord c (t • x) (t • y)) (t • z)
  let R_fn (t : ℝ) := QuotientGroup.bchCoord c (t • x) (QuotientGroup.bchCoord c (t • y) (t • z))
  have hbch0 : QuotientGroup.bchCoord c 0 0 = (0 : Fin d → ℝ) :=
    QuotientGroup.bchCoord_zero_right hstrict 0
  have ht_smul (v : Fin d → ℝ) : Tendsto (fun t : ℝ ↦ t • v) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    simpa using hcont.tendsto 0
  have ht_mul {f g : ℝ → Fin d → ℝ} (hf : Tendsto f (𝓝 (0 : ℝ)) (𝓝 0))
      (hg : Tendsto g (𝓝 (0 : ℝ)) (𝓝 0)) :
      Tendsto (fun t ↦ QuotientGroup.bchCoord c (f t) (g t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, hbch0] using
      ((contDiff_bchCoord c).continuous.tendsto (0, 0)).comp (hf.prodMk_nhds hg)
  have ht_φ {f : ℝ → Fin d → ℝ} (hf : Tendsto f (𝓝 (0 : ℝ)) (𝓝 0)) :
      Tendsto (fun t ↦ φ (f t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (φ.continuous_of_finiteDimensional.tendsto 0).comp hf
  have hL0 := ht_φ (ht_mul (ht_mul (ht_smul x) (ht_smul y)) (ht_smul z))
  have hR0 := ht_φ (ht_mul (ht_smul x) (ht_mul (ht_smul y) (ht_smul z)))
  have hev : (fun t : ℝ ↦ φ (L_fn t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ φ (R_fn t) :=
    TauCeti.eventuallyEq_of_tendsto_of_lieExp_eventuallyEq hL0 hR0 <|
      Eventually.of_forall fun t ↦ by
        simp only [L_fn, R_fn, hφ_apply]; rw [lieExp_bchCoord X hstrict, lieExp_bchCoord X hstrict,
          mul_assoc, ← lieExp_bchCoord X hstrict, ← lieExp_bchCoord X hstrict]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  let toP (f : Fin d → ℝ) (i : Fin d) : Polynomial ℝ := Polynomial.C (f i) * Polynomial.X
  have hae (f : Fin d → ℝ) (t : ℝ) : Polynomial.aeval t ∘ toP f = t • f := by
    ext j; simp only [Function.comp_apply, toP, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hae_bch (u v : Fin d → Polynomial ℝ) (t : ℝ) :
      Polynomial.aeval t ∘ QuotientGroup.bchCoord c u v =
        QuotientGroup.bchCoord c (Polynomial.aeval t ∘ u) (Polynomial.aeval t ∘ v) :=
    funext fun _ ↦ QuotientGroup.map_bchCoord (Polynomial.aeval t) hstrict u v _
  ext r
  let LP := QuotientGroup.bchCoord c (QuotientGroup.bchCoord c (toP x) (toP y)) (toP z) r
  let RP := QuotientGroup.bchCoord c (toP x) (QuotientGroup.bchCoord c (toP y) (toP z)) r
  have hP_eq : LP = RP := Polynomial.eq_of_infinite_eval_eq LP RP <|
    (Set.Ioo_infinite (by linarith : -ε < ε)).mono fun t ht ↦ by
      have hr_t : L_fn t r = R_fn t r := by
        simpa only [hφ_apply, basis_repr_sum_smul] using congrArg (fun v ↦ X.repr v r)
          (hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]))
      have hevL : LP.eval t = L_fn t r := by change Polynomial.aeval t LP = _; simp only [LP,
        QuotientGroup.map_bchCoord (Polynomial.aeval t) hstrict, hae_bch, hae, L_fn]
      have hevR : RP.eval t = R_fn t r := by change Polynomial.aeval t RP = _; simp only [RP,
        QuotientGroup.map_bchCoord (Polynomial.aeval t) hstrict, hae_bch, hae, R_fn]
      change Polynomial.eval t LP = Polynomial.eval t RP; rw [hevL, hevR, hr_t]
  simpa only [LP, RP, QuotientGroup.map_bchCoord (Polynomial.aeval (1 : ℝ)) hstrict,
    Function.comp_def, toP, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, mul_one] using
    congrArg (fun p : Polynomial ℝ ↦ Polynomial.aeval (1 : ℝ) p) hP_eq

/-! ### 5. `BchGroup` and Global Exponential Diffeomorphism -/

private lemma simplyConnectedSpace_of_module (V : Type*) [AddCommGroup V] [TopologicalSpace V]
    [Module ℝ V] [ContinuousSMul ℝ V] : SimplyConnectedSpace V :=
  have _ : ContractibleSpace V := (contractible_iff_id_nullhomotopic V).mpr ⟨0, ⟨⟨⟨fun p ↦
    (1 - p.1 : ℝ) • p.2, ((continuous_const.sub continuous_subtype_val).comp
      continuous_fst).smul continuous_snd⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩⟩
  SimplyConnectedSpace.ofContractible V

private abbrev BchGroup {d : ℕ} (_c : Fin d → Fin d → Fin d → ℝ) : Type :=
  EuclideanSpace ℝ (Fin d)

private lemma lieExp_bijective_and_isOpenMap_of_strictMalcevBasis
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [SimplyConnectedSpace G] (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation I G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConstFin X i j r = 0) :
    Function.Bijective (lieExp (I := I) (G := G)) ∧ IsOpenMap (lieExp (I := I) (G := G)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : SimplyConnectedSpace (BchGroup (malcevStructConstFin X)) :=
    simplyConnectedSpace_of_module (EuclideanSpace ℝ (Fin d))
  let v := EuclideanSpace.equiv (Fin d) ℝ
  have hskew := malcevStructConstFin_skew X
  let _ : Group (BchGroup (malcevStructConstFin X)) :=
    { mul := fun x y ↦ v.symm (QuotientGroup.bchCoord (malcevStructConstFin X) (v x) (v y))
      one := v.symm 0, inv := fun x ↦ v.symm (-v x)
      mul_assoc := fun x y z ↦ congrArg v.symm <| by
        change QuotientGroup.bchCoord _ (v (v.symm _)) (v z) =
          QuotientGroup.bchCoord _ (v x) (v (v.symm _))
        rw [v.apply_symm_apply, v.apply_symm_apply]; exact bchCoord_assoc X hstrict _ _ _
      one_mul := fun x ↦ by
        change v.symm (QuotientGroup.bchCoord _ (v (v.symm 0)) (v x)) = x
        rw [v.apply_symm_apply, QuotientGroup.bchCoord_zero_left hstrict hskew, v.symm_apply_apply]
      mul_one := fun x ↦ by
        change v.symm (QuotientGroup.bchCoord _ (v x) (v (v.symm 0))) = x
        rw [v.apply_symm_apply, QuotientGroup.bchCoord_zero_right hstrict, v.symm_apply_apply]
      inv_mul_cancel := fun x ↦ by
        change v.symm (QuotientGroup.bchCoord _ (v (v.symm (-v x))) (v x)) = v.symm 0
        rw [v.apply_symm_apply, QuotientGroup.bchCoord_neg_left hstrict hskew] }
  let _ : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (BchGroup (malcevStructConstFin X)) :=
    { contMDiff_mul := contMDiff_prod_modelWithCornersSelf_iff.mpr (v.symm.contDiff.comp
        ((contDiff_bchCoord (malcevStructConstFin X)).comp
          (v.contDiff.prodMap v.contDiff))).contMDiff
      contMDiff_inv := (v.symm.contDiff.comp (contDiff_neg.comp v.contDiff)).contMDiff }
  let lin : EuclideanSpace ℝ (Fin d) ≃L[ℝ] LeftInvariantDerivation I G :=
    v.trans X.equivFun.symm.toContinuousLinearEquiv
  have hlin_apply (w : EuclideanSpace ℝ (Fin d)) : lin w = ∑ r : Fin d, v w r • X r :=
    X.equivFun_symm_apply (v w)
  let Φ : ContMDiffMonoidMorphism 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞
      (BchGroup (malcevStructConstFin X)) G :=
    { toFun := fun w ↦ lieExp (I := I) (lin w)
      map_one' := by change lieExp (I := I) (lin (v.symm 0)) = 1; simp [lieExp_zero]
      map_mul' := fun x y ↦ by
        change lieExp (I := I) (lin (v.symm _)) =
          lieExp (I := I) (lin x) * lieExp (I := I) (lin y)
        rw [hlin_apply, hlin_apply, hlin_apply, v.apply_symm_apply]
        exact lieExp_bchCoord X hstrict (v x) (v y)
      contMDiff_toFun := (contMDiff_lieExp (I := I) (G := G)).comp lin.contDiff.contMDiff }
  let dLin : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
      𝓘(ℝ, LeftInvariantDerivation I G)⟯ LeftInvariantDerivation I G :=
    ⟨lin.toEquiv, lin.contDiff.contMDiff, lin.symm.contDiff.contMDiff⟩
  have hlieMap_bij : Function.Bijective (lieMap Φ) :=
    Φ.lieMap_bijective_of_isLocalDiffeomorphAt <| (dLin.isLocalDiffeomorph 0).comp I G <| by
      change IsLocalDiffeomorphAt 𝓘(ℝ, _) I ∞ (lieExp (I := I) (G := G)) (lin 0)
      rw [map_zero]; exact isLocalDiffeomorphAt_lieExp_zero (I := I) (G := G)
  rw [show (lieExp (I := I) (G := G)) = (Φ : BchGroup (malcevStructConstFin X) → G) ∘ lin.symm
    from funext fun w ↦ congrArg (lieExp (I := I)) (lin.apply_symm_apply w).symm]
  exact ⟨(Φ.bijective_of_lieMap_bijective_of_simplyConnectedSpace hlieMap_bij).comp
      lin.symm.bijective,
    ((Φ.isLocalHomeomorph_iff_lieMap_bijective).mpr hlieMap_bij).isOpenMap.comp
      lin.symm.toHomeomorph.isOpenMap⟩

section NilpotentSC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [SimplyConnectedSpace G] [LieRing.IsNilpotent (LeftInvariantDerivation I G)]

/-- Global homeomorphism `lieExp : LeftInvariantDerivation I G ≃ₜ G` for a connected, simply
connected nilpotent real Lie group. -/
noncomputable def lieExp_homeomorph_of_nilpotent : LeftInvariantDerivation I G ≃ₜ G :=
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let p := let ⟨X, h⟩ := exists_strictMalcevBasis (LeftInvariantDerivation I G)
    lieExp_bijective_and_isOpenMap_of_strictMalcevBasis I X h
  ⟨Equiv.ofBijective _ p.1, (contMDiff_lieExp (I := I) (G := G)).continuous,
    continuous_def.mpr fun U hU ↦ by
      change IsOpen ((Equiv.ofBijective (lieExp (I := I) (G := G)) p.1).symm ⁻¹' U)
      rw [← Equiv.image_eq_preimage_symm]; exact p.2 U hU⟩

@[simp] theorem lieExp_homeomorph_of_nilpotent_apply (X : LeftInvariantDerivation I G) :
    lieExp_homeomorph_of_nilpotent I (G := G) X = lieExp (I := I) X := by
  rw [lieExp_homeomorph_of_nilpotent]; rfl

/-- **Global nilpotent Lie exponential theorem**: for a connected, simply connected,
finite-dimensional nilpotent real Lie group `G`, `lieExp : 𝔤 → G` is bijective. -/
theorem lieExp_bijective_of_nilpotent : Function.Bijective (lieExp (I := I) (G := G)) :=
  (lieExp_homeomorph_of_nilpotent I (G := G)).bijective

/-- `lieExp` is a closed map for a connected, simply connected nilpotent real Lie group. -/
theorem lieExp_isClosedMap_of_nilpotent : IsClosedMap (lieExp (I := I) (G := G)) :=
  (lieExp_homeomorph_of_nilpotent I (G := G)).isClosedMap
end NilpotentSC

/-! ### 6. Subgroups, Compact Subgroups, Center, and Quotients -/

section NilpotentSubgroups
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [LieRing.IsNilpotent (LeftInvariantDerivation I G)]

/-- In any nilpotent real Lie group, `Subgroup.closure (lieExp '' 𝔥) = lieExp '' 𝔥`. -/
theorem subgroup_closure_lieExp_eq_image (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    (Subgroup.closure (lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G))) : Set G) =
      lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have _ : LieRing.IsNilpotent 𝔥 :=
    Function.Injective.lieAlgebra_isNilpotent (f := 𝔥.incl) Subtype.coe_injective
  obtain ⟨Y, hstrict⟩ := exists_strictMalcevBasis 𝔥
  let K : Subgroup G :=
    { carrier := lieExp (I := I) '' (𝔥 : Set (LeftInvariantDerivation I G))
      one_mem' := ⟨0, 𝔥.zero_mem, lieExp_zero⟩
      mul_mem' := by
        rintro _ _ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, rfl⟩
        have hrepr (Z : LeftInvariantDerivation I G) (hZ : Z ∈ 𝔥) :
            Z = ∑ r, Y.repr ⟨Z, hZ⟩ r • (Y r : LeftInvariantDerivation I G) := by
          have hv := congrArg Subtype.val (Y.sum_repr ⟨Z, hZ⟩).symm
          rw [Submodule.coe_sum 𝔥.toSubmodule] at hv; simpa only [SetLike.val_smul] using hv
        rw [hrepr X₁ hX₁, hrepr X₂ hX₂, ← lieExp_bchCoord_subalgebra 𝔥 Y hstrict]
        exact ⟨_, 𝔥.sum_mem fun r _ ↦ 𝔥.smul_mem _ (Y r).2, rfl⟩
      inv_mem' := by rintro _ ⟨X, hX, rfl⟩; exact ⟨-X, 𝔥.neg_mem hX, lieExp_neg X⟩ }
  exact congrArg (SetLike.coe : Subgroup G → Set G)
    (le_antisymm ((Subgroup.closure_le K).mpr Set.Subset.rfl) fun _ hg ↦ Subgroup.subset_closure hg)

/-- Any closed connected subgroup `K` of a nilpotent real Lie group equals `lieExp '' Lie(K)`. -/
theorem closed_connected_subgroup_eq_lieExp (K : Subgroup G)
    (hK : IsClosed (K : Set G)) (hK_conn : IsConnected (K : Set G)) :
    (K : Set G) = lieExp (I := I) ''
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K : Set (LeftInvariantDerivation I G)) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK
  let _ := d.chartedSpace; let _ := d.lieGroup
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : FiniteDimensional ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
    TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup K
  let _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK_conn.isPreconnected
  have hK_eq : MonoidHom.range d.subtypeVal.toMonoidHom = K := SetLike.ext fun g ↦
    MonoidHom.mem_range.trans ⟨fun ⟨k, hk⟩ ↦ hk ▸ (d.subtypeVal_apply k).symm ▸ k.2,
      fun hg ↦ ⟨⟨g, hg⟩, d.subtypeVal_apply _⟩⟩
  have hlie_eq : (lieMap d.subtypeVal).range = TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K := by
    conv_rhs => rw [← d.range_lieMapSubtypeVal_eq]
    ext X; simp only [LieHom.mem_range, d.lieMapSubtypeVal_apply]
  have hcl : K = Subgroup.closure (lieExp (I := I) ''
      (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K : Set (LeftInvariantDerivation I G))) := by
    conv_lhs => rw [← hK_eq, d.subtypeVal.range_eq_closure_lieExp_image, hlie_eq]
  conv_lhs => rw [hcl]; exact subgroup_closure_lieExp_eq_image I _
end NilpotentSubgroups

section NilpotentSC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [SimplyConnectedSpace G] [LieRing.IsNilpotent (LeftInvariantDerivation I G)]
include I

private lemma simplyConnectedSpace_lieExp_image (S : Set (LeftInvariantDerivation I G))
    (hsc : SimplyConnectedSpace S) : SimplyConnectedSpace (lieExp (I := I) '' S) := by
  have himg := (lieExp_homeomorph_of_nilpotent I (G := G)).isSimplyConnected_image.mpr hsc
  rwa [show (lieExp_homeomorph_of_nilpotent I (G := G)) '' S = lieExp (I := I) '' S from
    Set.ext fun x ↦ by simp [lieExp_homeomorph_of_nilpotent_apply]] at himg

/-- `Subgroup.closure (lieExp '' 𝔥)` is closed (`Knapp Cor. 1.134`, `main.tex:998`). -/
theorem isClosed_subgroup_closure_lieExp (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    IsClosed (Subgroup.closure (lieExp (I := I) ''
      (𝔥 : Set (LeftInvariantDerivation I G))) : Set G) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  rw [subgroup_closure_lieExp_eq_image I 𝔥]
  exact (lieExp_isClosedMap_of_nilpotent I (G := G)) _ (Submodule.isClosed_of_finiteDimensional _)

/-- `Subgroup.closure (lieExp '' 𝔥)` is simply connected (`main.tex:998`). -/
theorem simplyConnectedSpace_subgroup_closure_lieExp
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation I G)) :
    SimplyConnectedSpace (Subgroup.closure (lieExp (I := I) ''
      (𝔥 : Set (LeftInvariantDerivation I G)))) := by
  have h := simplyConnectedSpace_lieExp_image I (G := G) _ (simplyConnectedSpace_of_module 𝔥)
  rwa [← subgroup_closure_lieExp_eq_image I 𝔥] at h

/-- A closed connected subgroup of a connected, simply connected nilpotent Lie group is simply
connected. -/
theorem simplyConnectedSpace_of_isClosed_isConnected (K : Subgroup G)
    (hK : IsClosed (K : Set G)) (hK_conn : IsConnected (K : Set G)) : SimplyConnectedSpace K := by
  have h := simplyConnectedSpace_lieExp_image I (G := G)
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K : Set _) (simplyConnectedSpace_of_module _)
  rwa [← closed_connected_subgroup_eq_lieExp I K hK hK_conn] at h

/-- A connected, simply connected nilpotent real Lie group has no nontrivial compact subgroups
(`main.tex:1067`). -/
theorem isCompact_subgroup_iff_eq_bot_of_nilpotent (K : Subgroup G) :
    IsCompact (K : Set G) ↔ K = ⊥ := by
  refine ⟨fun hK ↦ eq_bot_iff.mpr fun k hk ↦ ?_, fun hK ↦ by subst hK; exact isCompact_singleton⟩
  let e := lieExp_homeomorph_of_nilpotent I (G := G); let X := e.symm k
  have hkX : lieExp (I := I) X = k := by
    simpa only [← lieExp_homeomorph_of_nilpotent_apply I] using e.apply_symm_apply k
  by_cases hX0 : X = 0
  · rw [← hkX, hX0, lieExp_zero]; exact (⊥ : Subgroup G).one_mem
  · obtain ⟨C, hC⟩ := (hK.image e.symm.continuous).isBounded.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖X‖)
    have hle : ‖(n : ℝ) • X‖ ≤ C := (e.injective (by rw [e.apply_symm_apply,
      lieExp_homeomorph_of_nilpotent_apply, Nat.cast_smul_eq_nsmul, lieExp_nsmul, hkX]) :
        e.symm (k ^ n) = (n : ℝ) • X) ▸ hC _ ⟨k ^ n, K.pow_mem hk n, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
    exact absurd hle (not_le_of_gt ((div_lt_iff₀ (norm_pos_iff.mpr hX0)).mp hn))

/-- In a connected, simply connected nilpotent real Lie group, `Z(G) = lieExp '' 𝔷(𝔤)`
(`main.tex:1065`). -/
theorem center_eq_lieExp_center :
    (Subgroup.center G : Set G) =
      lieExp (I := I) '' ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
          LieSubalgebra ℝ (LeftInvariantDerivation I G)) : Set (LeftInvariantDerivation I G)) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  ext g; refine ⟨fun hg ↦ ?_, fun ⟨X, hX, hx⟩ ↦ ?_⟩
  · obtain ⟨X, rfl⟩ := (lieExp_bijective_of_nilpotent I (G := G)).surjective g
    refine ⟨X, ?_, rfl⟩
    rw [SetLike.mem_coe, LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
    have hAd : ∀ Y, TauCeti.Lie.Ad (I := I) (lieExp (I := I) X) Y = Y :=
      (TauCeti.Lie.mem_center_iff_forall_Ad_apply_eq_self (I := I) (lieExp (I := I) X)).mp hg
    let adX := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)
    have hadX_pow (k : ℕ) (Y : LeftInvariantDerivation I G) :
        (adX ^ k) Y = ((LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X) ^ k) Y := by
      induction k generalizing Y with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
    have hexp_one : NormedSpace.exp adX = 1 := ContinuousLinearMap.ext fun Y ↦ by
      have h := LeftInvariantDerivation.Ad_lieExp_apply (I := I) X Y
      dsimp only at h; rw [hAd Y] at h; exact h.symm
    obtain ⟨m, hm⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra ℝ (LeftInvariantDerivation I G)
    have hkill : ∀ k : ℕ, adX ^ k = 0 → adX = 0 := fun k ↦ by
      induction k with
      | zero => intro h; rw [← one_mul adX, ← pow_zero adX, h, zero_mul]
      | succ k ih => cases k with
        | zero => intro h; simpa using h
        | succ k =>
          intro h; change adX ^ (k + 2) = 0 at h; refine ih ?_
          have he := hexp_one.symm.trans (congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) adX)
          rw [tsum_eq_sum (s := Finset.range (k + 2)) fun j hj ↦ by
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hj))
            rw [pow_add, h, zero_mul, smul_zero],
            ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < k + 2)),
            Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at he
          have hmul := congrArg (adX ^ k * ·) (add_left_cancel (he.symm.trans (add_zero 1).symm))
          rw [Finset.mul_sum, mul_zero, Finset.sum_eq_single_of_mem 1
            (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩) fun j hj _ ↦ by
              have hj2 : 2 ≤ j := by simp only [Finset.mem_erase, Finset.mem_range] at hj; omega
              rw [Algebra.mul_smul_comm, ← pow_add, show k + j = (k + 2) + (j - 2) by omega,
                pow_add, h, zero_mul, smul_zero]] at hmul
          simpa [pow_succ] using hmul
    have hadX0 : adX = 0 := hkill m (ContinuousLinearMap.ext fun Y ↦ by rw [hadX_pow, hm X]; rfl)
    intro Y; rw [← lie_skew, show ⁅X, Y⁆ = 0 from congrArg (fun f : _ →L[ℝ] _ ↦ f Y) hadX0,
      neg_zero]
  · rw [← hx, SetLike.mem_coe, TauCeti.Lie.mem_center_iff_forall_Ad_apply_eq_self (I := I)]
    rw [SetLike.mem_coe, LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule] at hX
    exact fun Y ↦ TauCeti.Lie.Ad_lieExp_apply_eq_self_of_lie_eq_zero
      (by rw [← lie_skew, hX Y, neg_zero])

/-- `Subgroup.center G` of a connected, simply connected nilpotent real Lie group is simply
connected. -/
theorem simplyConnectedSpace_center_of_nilpotent : SimplyConnectedSpace (Subgroup.center G) := by
  have h := simplyConnectedSpace_lieExp_image I (G := G)
    ((LieAlgebra.center ℝ (LeftInvariantDerivation I G) :
      LieSubalgebra ℝ (LeftInvariantDerivation I G)) : Set (LeftInvariantDerivation I G))
    (simplyConnectedSpace_of_module _)
  rwa [← center_eq_lieExp_center I (G := G)] at h

/-- A nontrivial connected, simply connected nilpotent real Lie group has nontrivial center
(`main.tex:1065`). -/
theorem nontrivial_center_of_nontrivial [Nontrivial G] : Subgroup.center G ≠ ⊥ := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  have _ : Nontrivial (LeftInvariantDerivation I G) :=
    (lieExp_homeomorph_of_nilpotent I (G := G)).symm.injective.nontrivial
  have _ : Nontrivial (LieAlgebra.center ℝ (LeftInvariantDerivation I G)) :=
    LieAlgebra.non_trivial_center_of_isNilpotent
  obtain ⟨⟨z, hz⟩, hzne⟩ := exists_ne (0 : LieAlgebra.center ℝ (LeftInvariantDerivation I G))
  have hz_mem : lieExp (I := I) z ∈ Subgroup.center G := by
    rw [← SetLike.mem_coe, center_eq_lieExp_center I (G := G)]; exact ⟨z, hz, rfl⟩
  intro hbot; rw [hbot, Subgroup.mem_bot] at hz_mem
  exact hzne <| Subtype.ext <| (lieExp_bijective_of_nilpotent I (G := G)).injective
    (hz_mem.trans (lieExp_zero (I := I)).symm)
end NilpotentSC2

/-- The quotient `G ⧸ K` of a connected, simply connected Lie group by a closed connected normal
subgroup `K` is simply connected (`San Martin Prop. 9.11`, `main.tex:1065`). -/
theorem simplyConnectedSpace_quotient_of_isConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
    [SimplyConnectedSpace G] (K : Subgroup G) [K.Normal]
    (hK_closed : IsClosed (K : Set G)) (hK_conn : IsConnected (K : Set G)) :
    SimplyConnectedSpace (G ⧸ K) := by
  obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, _, _⟩ := exists_quotient_lieGroup_data I K hK_closed
  let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ
  have _ : ConnectedSpace (G ⧸ K) := QuotientGroup.mk_surjective.connectedSpace continuous_quot_mk
  obtain ⟨Qt, hQt1, hQt2, hQt3, hQt4, hQt5, p, _, _, hp_cov, _⟩ :=
    TauCeti.UniversalCover.exists_universalCover (I := 𝓘(ℝ, Q)) (G := G ⧸ K)
  let _ := hQt1; let _ := hQt2; let _ := hQt3; let _ := hQt4; let _ := hQt5
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : IsTopologicalGroup Qt := topologicalGroup_of_lieGroup 𝓘(ℝ, Q) ∞
  have : LocallyPathConnectedSpace H := I.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace H G
  obtain ⟨lift, ⟨hlift1, hlift_comp⟩, _⟩ :=
    hp_cov.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
      (f := ⟨QuotientGroup.mk, continuous_quot_mk⟩) (a₀ := (1 : G)) (e₀ := (1 : Qt)) (map_one p)
  have hlift_apply (g : G) : p (lift g) = QuotientGroup.mk g := congrFun hlift_comp g
  have hlift_mul (x y : G) : lift (x * y) = lift x * lift y := congrFun (hp_cov.eq_of_comp_eq
    (lift.continuous.comp (continuous_mul.comp (continuous_const.prodMk continuous_id)))
    (continuous_mul.comp (continuous_const.prodMk lift.continuous)) (by ext z; simp only
      [Function.comp_apply, id_eq, map_mul, hlift_apply, QuotientGroup.mk_mul]) 1
    (by simp [hlift1])) y
  have hlift_ker : ∀ k ∈ K, lift k = 1 := fun k hk ↦
    (hp_cov.constOn_of_comp hK_conn.isPreconnected lift.continuous.continuousOn (fun a ha a' ha' ↦
      by rw [hlift_apply, hlift_apply, (QuotientGroup.eq_one_iff a).mpr ha,
        (QuotientGroup.eq_one_iff a').mpr ha']) hk K.one_mem).trans hlift1
  let sHom : G ⧸ K →* Qt := QuotientGroup.lift K ⟨⟨lift, hlift1⟩, hlift_mul⟩ hlift_ker
  have hs_cont : Continuous sHom := (QuotientGroup.isOpenMap_coe.isQuotientMap continuous_quot_mk
    QuotientGroup.mk_surjective).continuous_iff.mpr lift.continuous
  have hps (q : G ⧸ K) : p (sHom q) = q := QuotientGroup.induction_on q hlift_apply
  have hsp (x : Qt) : sHom (p x) = x := congrFun (hp_cov.eq_of_comp_eq
    (hs_cont.comp hp_cov.continuous) continuous_id
    (by ext y; simp only [Function.comp_apply, id_eq, hps]) 1 (by simp)) x
  exact (⟨⟨p, sHom, hsp, hps⟩, hp_cov.continuous, hs_cont⟩ : Qt ≃ₜ G ⧸ K).symm.toHomotopyEquiv
    |>.simplyConnectedSpace

end NilpotentExp
end Papers.arxiv_2302_00145
