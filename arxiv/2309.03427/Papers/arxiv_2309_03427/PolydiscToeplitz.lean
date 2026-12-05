module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03427.PolydiscHardySpace

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier

/-!
# Polydisc Toeplitz Operators, Analytic Multipliers, $H^\infty(\mathbb{D}^n)$, and Inner Functions

This module develops under standard Lean axioms polydisc Toeplitz operators
$T_a = P(M_a|_{H^2(\mathbb{T}^n)})$, the Brown-Halmos symbol norm identity, the boundary
analytic multiplier algebra, the algebra $H^\infty(\mathbb{D}^n)$ (`PolydiscHInfty n`), its
isometric algebra isomorphism with boundary multipliers, inner functions, and coordinate
multipliers, supporting J. M. R. do Carmo and M. S. Ferreira, *On the invariant subspace problem
via universal Toeplitz operators on the Hardy space $H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`).

## Main declarations

- `Papers.«arxiv-2309.03427».polydiscToeplitz`, `Papers.«arxiv-2309.03427».norm_polydiscToeplitz`,
  `Papers.«arxiv-2309.03427».adjoint_polydiscToeplitz`,
  `Papers.«arxiv-2309.03427».polydiscMultiplierAlgebra`
- `Papers.«arxiv-2309.03427».PolydiscHInfty`,
  `Papers.«arxiv-2309.03427».PolydiscHInfty.toMultiplierAlgEquiv`,
  `Papers.«arxiv-2309.03427».PolydiscHInfty.boundaryLp`,
  `Papers.«arxiv-2309.03427».PolydiscHInfty.IsInner`,
  `Papers.«arxiv-2309.03427».PolydiscHInfty.coord`, `Papers.«arxiv-2309.03427».PolydiscHInfty.const`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.03427`):
- Section 2.1 (lines 124-135): `PolydiscHInfty`, `PolydiscHInfty.IsInner`,
  `polydiscToeplitz`, `adjoint_polydiscToeplitz`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Submodule
  TopologicalSpace Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2309_03427

open scoped Papers.arxiv_2309_03427

/-! ### Section 3A: Polydisc Toeplitz Operators & Boundary Multiplier Algebra -/

private lemma norm_compress_polydisc_le {n : ℕ} (a : Lp ℂ ∞ (torusHaar n)) :
    ‖(polydiscHardySubmodule n).orthogonalProjectionOnto ∘L
      Lp.multiplicationOperator a ∘L (polydiscHardySubmodule n).subtypeL‖ ≤ ‖a‖ := by
  calc
    _ ≤ ‖(polydiscHardySubmodule n).orthogonalProjectionOnto‖ *
          (‖Lp.multiplicationOperator (E := ℂ) a‖ * ‖(polydiscHardySubmodule n).subtypeL‖) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖a‖ * 1) := by
        gcongr
        · exact (polydiscHardySubmodule n).orthogonalProjectionOnto_norm_le
        · exact Lp.norm_multiplicationOperator_le a
        · exact Submodule.norm_subtypeL_le _
    _ = ‖a‖ := by ring

/-- The polydisc Toeplitz operator map `a ↦ T_a = P (M_a|_{H^2(\mathbb{T}^n)})`. -/
def polydiscToeplitz (n : ℕ) :
    Lp ℂ ∞ (torusHaar n) →L[ℂ] PolydiscHardySpace n →L[ℂ] PolydiscHardySpace n :=
  LinearMap.mkContinuous
    { toFun a := (polydiscHardySubmodule n).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator a ∘L (polydiscHardySubmodule n).subtypeL
      map_add' a b := by simp only [Lp.multiplicationOperator_add, add_comp, comp_add]
      map_smul' c a := by
        simp only [Lp.multiplicationOperator_smul, smul_comp, comp_smul, RingHom.id_apply] }
    1 fun a ↦ (one_mul ‖a‖).symm ▸ norm_compress_polydisc_le a

/-- Definitional unfolding of `polydiscToeplitz`. -/
theorem polydiscToeplitz_def (n : ℕ) (a : Lp ℂ ∞ (torusHaar n)) :
    polydiscToeplitz n a =
      (polydiscHardySubmodule n).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator a ∘L (polydiscHardySubmodule n).subtypeL := by
  rfl

@[simp, grind =]
theorem coe_polydiscToeplitz_apply (n : ℕ) (a : Lp ℂ ∞ (torusHaar n))
    (f : PolydiscHardySpace n) :
    (polydiscToeplitz n a f : Lp ℂ 2 (torusHaar n)) =
      (polydiscHardySubmodule n).starProjection (a • (f : Lp ℂ 2 (torusHaar n))) := by
  rw [polydiscToeplitz_def, Submodule.starProjection_apply, comp_apply, comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- Pairing `f` against `polydiscToeplitz n a g` equals `⟪f, a • g⟫_ℂ` in $L^2(\mathbb{T}^n)$. -/
theorem inner_polydiscToeplitz_apply {n : ℕ} (a : Lp ℂ ∞ (torusHaar n))
    (f g : PolydiscHardySpace n) :
    ⟪f, polydiscToeplitz n a g⟫_ℂ =
      ⟪(f : Lp ℂ 2 (torusHaar n)), a • (g : Lp ℂ 2 (torusHaar n))⟫_ℂ := by
  rw [polydiscToeplitz_def, comp_apply, comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply]

@[simp]
theorem polydiscHardyBasis_repr_polydiscToeplitz_apply {n : ℕ} (a : Lp ℂ ∞ (torusHaar n))
    (f : PolydiscHardySpace n) (k : Fin n → ℕ) :
    (polydiscHardyBasis n).repr (polydiscToeplitz n a f) k =
      mFourierCoeff (a • (f : Lp ℂ 2 (torusHaar n))) (fun i ↦ (k i : ℤ)) := by
  rw [HilbertBasis.repr_apply_apply, inner_polydiscToeplitz_apply, coe_polydiscHardyBasis,
    ← HilbertBasis.repr_apply_apply]
  exact mFourierBasis_repr _ _

/-- The Hilbert-space adjoint of `polydiscToeplitz n a` is `polydiscToeplitz n (star a)`. -/
@[simp]
theorem adjoint_polydiscToeplitz (n : ℕ) (a : Lp ℂ ∞ (torusHaar n)) :
    (polydiscToeplitz n a)† = polydiscToeplitz n (star a) := by
  rw [polydiscToeplitz_def, polydiscToeplitz_def, adjoint_comp, adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    Lp.adjoint_multiplicationOperator, comp_assoc]

/-- A constant symbol acts on `PolydiscHardySpace n` by scalar multiplication. -/
@[simp]
theorem polydiscToeplitz_const (n : ℕ) (c : ℂ) :
    polydiscToeplitz n (Lp.const ∞ (torusHaar n) c) =
      c • ContinuousLinearMap.id ℂ (PolydiscHardySpace n) := by
  ext f : 2
  rw [coe_polydiscToeplitz_apply, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_const]
  simp [Submodule.starProjection_eq_self_iff.mpr ((polydiscHardySubmodule n).smul_mem c f.2)]

@[simp]
theorem polydiscToeplitz_algebraMap (n : ℕ) (c : ℂ) :
    polydiscToeplitz n (algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) c) =
      c • ContinuousLinearMap.id ℂ (PolydiscHardySpace n) := by
  rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply, polydiscToeplitz_const]

@[simp]
theorem polydiscToeplitz_mFourierLp_natCast_basis {n : ℕ} (m k : Fin n → ℕ) :
    polydiscToeplitz n (mFourierLp ∞ (fun i ↦ (m i : ℤ))) (polydiscHardyBasis n k) =
      polydiscHardyBasis n (m + k) := by
  apply Subtype.ext
  have hcast : ((fun i : Fin n ↦ (m i : ℤ)) + fun i ↦ (k i : ℤ)) = fun i ↦ ((m + k) i : ℤ) := by
    ext i; simp
  rw [coe_polydiscToeplitz_apply, coe_polydiscHardyBasis, mFourierLp_smul_mFourierBasis, hcast,
    coe_polydiscHardyBasis]
  exact Submodule.starProjection_eq_self_iff.mpr
    (mFourierBasis_mem_polydiscHardySubmodule n (m + k))

private lemma norm_inner_smul_le_of_mem_span {n : ℕ} (a : Lp ℂ ∞ (torusHaar n))
    {f g : Lp ℂ 2 (torusHaar n)}
    (hf : f ∈ Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))))
    (hg : g ∈ Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n)))) :
    ‖⟪f, a • g⟫_ℂ‖ ≤ ‖polydiscToeplitz n a‖ * ‖f‖ * ‖g‖ := by
  obtain ⟨N, hfN, hgN⟩ := ((eventually_mFourierLp_smul_mem_polydiscHardySubmodule hf).and
    (eventually_mFourierLp_smul_mem_polydiscHardySubmodule hg)).exists
  set eN : Lp ℂ ∞ (torusHaar n) := mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ))
  have hu := ae_norm_mFourierLp_eq_one ∞ (fun _ : Fin n ↦ (N : ℤ))
  have hcomm := congrArg (· g) (Lp.commute_multiplicationOperator (E := ℂ) eN a).eq
  simp only [mul_apply_eq_comp, Lp.multiplicationOperator_apply] at hcomm
  have hinner : ⟪f, a • g⟫_ℂ =
      ⟪(⟨_, hfN⟩ : PolydiscHardySpace n), polydiscToeplitz n a ⟨_, hgN⟩⟫_ℂ := by
    rw [inner_polydiscToeplitz_apply, Submodule.coe_mk, Submodule.coe_mk, ← hcomm]
    simp only [← Lp.multiplicationOperator_apply]
    exact ((LinearMap.norm_map_iff_inner_map_map (Lp.multiplicationOperator (E := ℂ) eN)).1
      (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu) f
      (Lp.multiplicationOperator a g)).symm
  have hnorm (h : Lp ℂ 2 (torusHaar n)) : ‖(eN • h : Lp ℂ 2 (torusHaar n))‖ = ‖h‖ := by
    rw [← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hu]
  calc
    ‖⟪f, a • g⟫_ℂ‖
        ≤ ‖(⟨_, hfN⟩ : PolydiscHardySpace n)‖ *
            (‖polydiscToeplitz n a‖ * ‖(⟨_, hgN⟩ : PolydiscHardySpace n)‖) := by
          rw [hinner]; exact (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
    _ = ‖polydiscToeplitz n a‖ * ‖f‖ * ‖g‖ := by
          rw [← Submodule.norm_coe, ← Submodule.norm_coe, Submodule.coe_mk, Submodule.coe_mk,
            hnorm, hnorm]; ring

/-- **Symbol norm identity.** The operator norm of `polydiscToeplitz n a` equals `‖a‖`. -/
@[simp]
theorem norm_polydiscToeplitz (n : ℕ) (a : Lp ℂ ∞ (torusHaar n)) :
    ‖polydiscToeplitz n a‖ = ‖a‖ := by
  refine le_antisymm (norm_compress_polydisc_le a) ?_
  rw [← Lp.norm_multiplicationOperator (E := ℂ) a]
  have hD : Dense (Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))) :
      Set (Lp ℂ 2 (torusHaar n))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 mFourierBasis.dense_span
  have hbound : ∀ p : Lp ℂ 2 (torusHaar n) × Lp ℂ 2 (torusHaar n),
      ‖⟪p.1, Lp.multiplicationOperator a p.2⟫_ℂ‖ ≤
        ‖polydiscToeplitz n a‖ * ‖p.1‖ * ‖p.2‖ := by
    refine (hD.prod hD).induction (fun p hp ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop))
    rw [Lp.multiplicationOperator_apply]; exact norm_inner_smul_le_of_mem_span a hp.1 hp.2
  refine opNorm_le_of_re_inner_le (norm_nonneg (polydiscToeplitz n a)) fun x y hx hy ↦ ?_
  calc
    RCLike.re ⟪Lp.multiplicationOperator a x, y⟫_ℂ
        ≤ ‖⟪Lp.multiplicationOperator a x, y⟫_ℂ‖ := RCLike.re_le_norm _
    _ = ‖⟪y, Lp.multiplicationOperator a x⟫_ℂ‖ := norm_inner_symm _ _
    _ ≤ ‖polydiscToeplitz n a‖ := by simpa only [hx, hy, mul_one] using hbound (y, x)

/-- The boundary analytic multiplier subalgebra of $L^\infty(\mathbb{T}^n)$ preserving
`polydiscHardySubmodule n`. -/
def polydiscMultiplierAlgebra (n : ℕ) : Subalgebra ℂ (Lp ℂ ∞ (torusHaar n)) where
  carrier := {a | Set.MapsTo (Lp.multiplicationOperator (E := ℂ) a)
    (polydiscHardySubmodule n : Set _) (polydiscHardySubmodule n : Set _)}
  add_mem' ha hb _ hf := by
    simpa only [Lp.multiplicationOperator_add, add_apply, SetLike.mem_coe] using
      (polydiscHardySubmodule n).add_mem (ha hf) (hb hf)
  mul_mem' ha hb _ hf := by
    rw [← Lp.multiplicationOperator_comp_multiplicationOperator, comp_apply]; exact ha (hb hf)
  algebraMap_mem' c _ hf := by
    simpa only [Lp.multiplicationOperator_algebraMap, smul_apply, id_apply, SetLike.mem_coe] using
      (polydiscHardySubmodule n).smul_mem c hf

/-- Definitional unfolding of `polydiscMultiplierAlgebra`. -/
theorem polydiscMultiplierAlgebra_def (n : ℕ) :
    (polydiscMultiplierAlgebra n : Set (Lp ℂ ∞ (torusHaar n))) =
      {a | Set.MapsTo (Lp.multiplicationOperator (E := ℂ) a)
        (polydiscHardySubmodule n : Set _) (polydiscHardySubmodule n : Set _)} := by
  rfl

/-- `a ∈ polydiscMultiplierAlgebra n` iff all negative-coordinate Fourier coefficients of `a`
vanish. -/
@[simp, grind =]
theorem mem_polydiscMultiplierAlgebra_iff {n : ℕ} (a : Lp ℂ ∞ (torusHaar n)) :
    a ∈ polydiscMultiplierAlgebra n ↔
      ∀ k : Fin n → ℤ, (∃ i : Fin n, k i < 0) → mFourierCoeff a k = 0 := by
  constructor
  · intro ha k hk
    have h0 : Lp.multiplicationOperator a (mFourierBasis (0 : Fin n → ℤ)) ∈
        polydiscHardySubmodule n := ha (mFourierBasis_mem_polydiscHardySubmodule n 0)
    have hfc := (mem_polydiscHardySubmodule_iff _).mp h0 k hk
    rwa [Lp.multiplicationOperator_apply, mFourierCoeff_smul_mFourierBasis, sub_zero] at hfc
  · intro ha
    change polydiscHardySubmodule n ≤
      (polydiscHardySubmodule n).comap (Lp.multiplicationOperator a).toLinearMap
    nth_rw 1 [polydiscHardySubmodule_def]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl⟩
      change Lp.multiplicationOperator a (mFourierBasis (fun i ↦ (m i : ℤ))) ∈
        polydiscHardySubmodule n
      rw [Lp.multiplicationOperator_apply, mem_polydiscHardySubmodule_iff]
      rintro k ⟨i, hi⟩; rw [mFourierCoeff_smul_mFourierBasis]; exact ha _ ⟨i, by dsimp; omega⟩
    · exact (isClosed_polydiscHardySubmodule n).preimage (Lp.multiplicationOperator a).continuous

/-- For `a ∈ polydiscMultiplierAlgebra n`, `polydiscToeplitz n a` acts as ambient multiplication. -/
theorem coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra {n : ℕ}
    {a : Lp ℂ ∞ (torusHaar n)} (ha : a ∈ polydiscMultiplierAlgebra n)
    (f : PolydiscHardySpace n) :
    (polydiscToeplitz n a f : Lp ℂ 2 (torusHaar n)) =
      Lp.multiplicationOperator a (f : Lp ℂ 2 (torusHaar n)) := by
  rw [coe_polydiscToeplitz_apply, ← Lp.multiplicationOperator_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (ha f.2)

/-- Toeplitz multiplicativity `T_{a b} = T_a ∘ T_b` when `b ∈ polydiscMultiplierAlgebra n`. -/
theorem polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra {n : ℕ}
    (a : Lp ℂ ∞ (torusHaar n)) {b : Lp ℂ ∞ (torusHaar n)}
    (hb : b ∈ polydiscMultiplierAlgebra n) :
    polydiscToeplitz n (a * b) = (polydiscToeplitz n a).comp (polydiscToeplitz n b) := by
  ext f : 1; apply Subtype.ext
  rw [comp_apply, coe_polydiscToeplitz_apply, coe_polydiscToeplitz_apply,
    coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra hb,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.multiplicationOperator_comp_multiplicationOperator, comp_apply]

private lemma mFourierLp_natCast_mem_polydiscMultiplierAlgebra {n : ℕ} (m : Fin n → ℕ) :
    mFourierLp ∞ (fun i ↦ (m i : ℤ)) ∈ polydiscMultiplierAlgebra n := by
  rw [mem_polydiscMultiplierAlgebra_iff]
  rintro k ⟨i, hi⟩
  rw [mFourierCoeff_mFourierLp, ite_eq_right fun h ↦ by have := congr_fun h i; omega]

private lemma diskFunction_polydiscToeplitz_mFourierLp_natCast {n : ℕ} (m : Fin n → ℕ)
    (g : PolydiscHardySpace n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (polydiscToeplitz n (mFourierLp ∞ (fun i ↦ (m i : ℤ))) g).diskFunction z =
      (∏ i : Fin n, z i ^ m i) * g.diskFunction z := by
  have hinj : Function.Injective (fun j : Fin n → ℕ ↦ m + j) := fun _ _ h ↦
    funext fun i ↦ Nat.add_left_cancel (congr_fun h i)
  let e_m := mFourierLp ∞ (fun i : Fin n ↦ (m i : ℤ))
  have hrepr (k : Fin n → ℕ) : (polydiscHardyBasis n).repr (polydiscToeplitz n e_m g) k =
      if ∀ i, m i ≤ k i then (polydiscHardyBasis n).repr g (fun i ↦ k i - m i) else 0 := by
    rw [polydiscHardyBasis_repr_polydiscToeplitz_apply, mFourierCoeff_mFourierLp_smul]
    split_ifs with hmk
    · rw [polydiscHardyBasis_repr]; congr 1; ext i; simp [Nat.cast_sub (hmk i)]
    · push Not at hmk; obtain ⟨i, hi⟩ := hmk; exact g.mFourierCoeff_eq_zero ⟨i, by dsimp; omega⟩
  have hs := (g.hasSum_diskFunction hz).mul_left (∏ i : Fin n, z i ^ m i)
  have hcomp : HasSum
      ((fun k : Fin n → ℕ ↦
        (polydiscHardyBasis n).repr (polydiscToeplitz n e_m g) k * ∏ i : Fin n, z i ^ k i) ∘
          fun j ↦ m + j)
      ((∏ i : Fin n, z i ^ m i) * g.diskFunction z) := by
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply]
    have hite : (if ∀ i, m i ≤ (m + j) i then
        (polydiscHardyBasis n).repr g (fun i ↦ (m + j) i - m i) else 0) =
        (polydiscHardyBasis n).repr g j := by
      have hcond : ∀ i, m i ≤ (m + j) i := fun i ↦ Nat.le_add_right (m i) (j i)
      refine (ite_eq_left hcond).trans ?_
      exact congrArg ((polydiscHardyBasis n).repr g)
        (funext fun i ↦ Nat.add_sub_cancel_left (m i) (j i))
    rw [hrepr (m + j), hite]
    have hpow : (∏ i : Fin n, z i ^ (m + j) i) =
        (∏ i : Fin n, z i ^ m i) * ∏ i : Fin n, z i ^ j i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _
    rw [hpow]; ring
  have hvanish : ∀ k ∉ Set.range (fun j : Fin n → ℕ ↦ m + j),
      (polydiscHardyBasis n).repr (polydiscToeplitz n e_m g) k * ∏ i : Fin n, z i ^ k i = 0 := by
    intro k hk
    have hnot : ¬ ∀ i, m i ≤ k i := fun hmk ↦
      hk ⟨fun i ↦ k i - m i, funext fun i ↦ Nat.add_sub_of_le (hmk i)⟩
    have hite : (if ∀ i, m i ≤ k i then
        (polydiscHardyBasis n).repr g (fun i ↦ k i - m i) else 0) = 0 := ite_eq_right hnot
    rw [hrepr k, hite, zero_mul]
  exact ((polydiscToeplitz n e_m g).hasSum_diskFunction hz).unique
    ((hinj.hasSum_iff hvanish).mp hcomp)

/-- For `a ∈ polydiscMultiplierAlgebra n`, `(T_a f).diskFunction z` factors as
`(T_a e_0).diskFunction z * f.diskFunction z` on `unitPolydisc n`. -/
theorem diskFunction_polydiscToeplitz_apply {n : ℕ} {a : Lp ℂ ∞ (torusHaar n)}
    (ha : a ∈ polydiscMultiplierAlgebra n) (f : PolydiscHardySpace n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (polydiscToeplitz n a f).diskFunction z =
      (polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z * f.diskFunction z := by
  let evalZ : PolydiscHardySpace n →L[ℂ] ℂ := innerSL ℂ (polydiscReproducingKernel ⟨z, hz⟩)
  have heval (g : PolydiscHardySpace n) : evalZ g = g.diskFunction z :=
    inner_polydiscReproducingKernel ⟨z, hz⟩ g
  let L : PolydiscHardySpace n →L[ℂ] ℂ := evalZ.comp (polydiscToeplitz n a)
  let R : PolydiscHardySpace n →L[ℂ] ℂ :=
    (polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z • evalZ
  have hLR : L = R := by
    apply ContinuousLinearMap.ext_on (s := Set.range (polydiscHardyBasis n))
      (by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
            (polydiscHardyBasis n).dense_span]; rfl)
    rintro _ ⟨m, rfl⟩
    change evalZ (polydiscToeplitz n a (polydiscHardyBasis n m)) =
      (polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z *
        evalZ (polydiscHardyBasis n m)
    rw [heval, heval, PolydiscHardySpace.diskFunction_polydiscHardyBasis m hz]
    have hbasis : polydiscHardyBasis n m =
        polydiscToeplitz n (mFourierLp ∞ (fun i ↦ (m i : ℤ))) (polydiscHardyBasis n 0) := by
      simp
    have hcomm : polydiscToeplitz n a (polydiscHardyBasis n m) =
        polydiscToeplitz n (mFourierLp ∞ (fun i ↦ (m i : ℤ)))
          (polydiscToeplitz n a (polydiscHardyBasis n 0)) := by
      rw [hbasis, ← comp_apply,
        ← polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra a
          (mFourierLp_natCast_mem_polydiscMultiplierAlgebra m),
        mul_comm, polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra _ ha, comp_apply]
    rw [hcomm, diskFunction_polydiscToeplitz_mFourierLp_natCast _ _ hz, mul_comm]
  simpa [L, R, heval, smul_eq_mul] using congrArg (· f) hLR

/-- Reproducing kernels are eigenvectors of `(polydiscToeplitz n a)†` for
`a ∈ polydiscMultiplierAlgebra n`. -/
theorem adjoint_polydiscToeplitz_polydiscReproducingKernel {n : ℕ} {a : Lp ℂ ∞ (torusHaar n)}
    (ha : a ∈ polydiscMultiplierAlgebra n) (z : unitPolydisc n) :
    ((polydiscToeplitz n a)†) (polydiscReproducingKernel z) =
      conj ((polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z.1) •
        polydiscReproducingKernel z :=
  ext_inner_right ℂ fun f ↦ by
    rw [adjoint_inner_left, inner_polydiscReproducingKernel,
      diskFunction_polydiscToeplitz_apply ha f z.2,
      inner_smul_left (𝕜 := ℂ) (E := PolydiscHardySpace n), inner_polydiscReproducingKernel,
      conj_conj]

/-- Pointwise bound on `(T_a e_0).diskFunction` on `unitPolydisc n` for
`a ∈ polydiscMultiplierAlgebra n`. -/
theorem norm_diskFunction_polydiscToeplitz_zero_le {n : ℕ} {a : Lp ℂ ∞ (torusHaar n)}
    (ha : a ∈ polydiscMultiplierAlgebra n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖(polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z‖ ≤ ‖a‖ :=
  le_of_mul_le_mul_right (calc
    ‖(polydiscToeplitz n a (polydiscHardyBasis n 0)).diskFunction z‖ *
        ‖polydiscReproducingKernel ⟨z, hz⟩‖
      = ‖((polydiscToeplitz n a)†) (polydiscReproducingKernel ⟨z, hz⟩)‖ := by
        rw [adjoint_polydiscToeplitz_polydiscReproducingKernel ha ⟨z, hz⟩, norm_smul,
          RCLike.norm_conj]
    _ ≤ ‖(polydiscToeplitz n a)†‖ * ‖polydiscReproducingKernel ⟨z, hz⟩‖ := le_opNorm _ _
    _ = ‖a‖ * ‖polydiscReproducingKernel ⟨z, hz⟩‖ := by
        rw [LinearIsometryEquiv.norm_map, norm_polydiscToeplitz])
    (norm_pos_iff.mpr (polydiscReproducingKernel_ne_zero ⟨z, hz⟩))

/-! ### Section 3B: Bounded Analytic Functions `PolydiscHInfty n`, Boundary Multipliers & Inner -/

/-- The algebra $H^\infty(\mathbb{D}^n)$ of bounded holomorphic functions on `unitPolydisc n`,
normalized to `0` outside `unitPolydisc n`. -/
structure PolydiscHInfty (n : ℕ) where
  /-- Underlying complex-valued function on `Fin n → ℂ`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Holomorphicity on `unitPolydisc n`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc n)
  /-- Uniform boundedness on `unitPolydisc n`. -/
  bounded' : ∃ C : ℝ, ∀ z ∈ unitPolydisc n, ‖toFun z‖ ≤ C
  /-- Canonical normalization to `0` outside `unitPolydisc n`. -/
  eq_zero_of_notMem' : ∀ z ∉ unitPolydisc n, toFun z = 0

namespace PolydiscHInfty

variable {n : ℕ}

/-- Function-like coercion for `PolydiscHInfty n`. -/
instance instFunLike : FunLike (PolydiscHInfty n) (Fin n → ℂ) ℂ where
  coe := PolydiscHInfty.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

/-- Definitional unfolding of `PolydiscHInfty` coercion. -/
theorem toFun_eq_coe (φ : PolydiscHInfty n) : φ.toFun = ⇑φ := by rfl

@[simp, grind =]
theorem eq_zero_of_notMem (φ : PolydiscHInfty n) {z : Fin n → ℂ} (hz : z ∉ unitPolydisc n) :
    φ z = 0 := φ.eq_zero_of_notMem' z hz

/-- Extensionality on `unitPolydisc n` for `PolydiscHInfty n`. -/
@[ext]
theorem ext {φ ψ : PolydiscHInfty n} (h : ∀ z ∈ unitPolydisc n, φ z = ψ z) : φ = ψ :=
  DFunLike.ext φ ψ fun z ↦ by
    by_cases hz : z ∈ unitPolydisc n
    · exact h z hz
    · rw [φ.eq_zero_of_notMem hz, ψ.eq_zero_of_notMem hz]

/-- Every `φ : PolydiscHInfty n` is holomorphic on `unitPolydisc n`. -/
theorem differentiableOn (φ : PolydiscHInfty n) : DifferentiableOn ℂ φ (unitPolydisc n) :=
  φ.differentiableOn'

/-- Every `φ : PolydiscHInfty n` is bounded on `unitPolydisc n`. -/
theorem bounded (φ : PolydiscHInfty n) : ∃ C : ℝ, ∀ z ∈ unitPolydisc n, ‖φ z‖ ≤ C := φ.bounded'

/-- Zero element of `PolydiscHInfty n`. -/
instance instZero : Zero (PolydiscHInfty n) :=
  ⟨⟨0, differentiableOn_const 0, ⟨0, fun _ _ ↦ by simp⟩, fun _ _ ↦ rfl⟩⟩

/-- Multiplicative unit of `PolydiscHInfty n`. -/
instance instOne : One (PolydiscHInfty n) :=
  ⟨⟨fun z ↦ if z ∈ unitPolydisc n then 1 else 0,
    (differentiableOn_const 1).congr fun _ hz ↦ ite_eq_left hz,
    ⟨1, fun _ hz ↦ by rw [ite_eq_left hz, norm_one]⟩, fun _ hz ↦ ite_eq_right hz⟩⟩

/-- Pointwise addition on `PolydiscHInfty n`. -/
instance instAdd : Add (PolydiscHInfty n) where
  add φ ψ := ⟨fun z ↦ φ z + ψ z, φ.differentiableOn.add ψ.differentiableOn,
    let ⟨C₁, h₁⟩ := φ.bounded; let ⟨C₂, h₂⟩ := ψ.bounded
    ⟨C₁ + C₂, fun z hz ↦ (norm_add_le _ _).trans (add_le_add (h₁ z hz) (h₂ z hz))⟩,
    fun _ hz ↦ by simp [hz]⟩

/-- Pointwise negation on `PolydiscHInfty n`. -/
instance instNeg : Neg (PolydiscHInfty n) where
  neg φ := ⟨fun z ↦ -φ z, φ.differentiableOn.neg,
    let ⟨C, hC⟩ := φ.bounded; ⟨C, fun z hz ↦ by rw [norm_neg]; exact hC z hz⟩,
    fun _ hz ↦ by simp [hz]⟩

/-- Pointwise multiplication on `PolydiscHInfty n`. -/
instance instMul : Mul (PolydiscHInfty n) where
  mul φ ψ := ⟨fun z ↦ φ z * ψ z, φ.differentiableOn.mul ψ.differentiableOn,
    let ⟨C₁, h₁⟩ := φ.bounded; let ⟨C₂, h₂⟩ := ψ.bounded
    ⟨max C₁ 0 * max C₂ 0, fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_mul ((h₁ z hz).trans (le_max_left _ _)) ((h₂ z hz).trans (le_max_left _ _))
        (_root_.norm_nonneg _) (le_max_right _ _)⟩,
    fun _ hz ↦ by simp [hz]⟩

/-- Scalar multiplication by `c : ℂ` on `PolydiscHInfty n`. -/
instance instSMulComplex : SMul ℂ (PolydiscHInfty n) where
  smul c φ := ⟨fun z ↦ c * φ z, (differentiableOn_const c).mul φ.differentiableOn,
    let ⟨C, hC⟩ := φ.bounded
    ⟨‖c‖ * max C 0, fun z hz ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC z hz).trans (le_max_left _ _)) (_root_.norm_nonneg _)⟩,
    fun _ hz ↦ by simp [hz]⟩

@[simp, grind =] theorem zero_apply (z : Fin n → ℂ) : (0 : PolydiscHInfty n) z = 0 := by rfl
@[simp, grind =] theorem one_apply_of_mem {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (1 : PolydiscHInfty n) z = 1 := ite_eq_left hz
@[simp, grind =] theorem add_apply (φ ψ : PolydiscHInfty n) (z : Fin n → ℂ) :
    (φ + ψ) z = φ z + ψ z := by rfl
@[simp, grind =] theorem neg_apply (φ : PolydiscHInfty n) (z : Fin n → ℂ) : (-φ) z = -φ z := by rfl
@[simp, grind =] theorem mul_apply (φ ψ : PolydiscHInfty n) (z : Fin n → ℂ) :
    (φ * ψ) z = φ z * ψ z := by rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (φ : PolydiscHInfty n) (z : Fin n → ℂ) :
    (c • φ) z = c * φ z := by rfl

/-- Commutative ring structure on `PolydiscHInfty n`. -/
instance instCommRing : CommRing (PolydiscHInfty n) where
  add_assoc φ ψ χ := ext fun z _ ↦ add_assoc (φ z) (ψ z) (χ z)
  zero_add φ := ext fun z _ ↦ zero_add (φ z)
  add_zero φ := ext fun z _ ↦ add_zero (φ z)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel φ := ext fun z _ ↦ neg_add_cancel (φ z)
  add_comm φ ψ := ext fun z _ ↦ add_comm (φ z) (ψ z)
  left_distrib φ ψ χ := ext fun z _ ↦ mul_add (φ z) (ψ z) (χ z)
  right_distrib φ ψ χ := ext fun z _ ↦ add_mul (φ z) (ψ z) (χ z)
  zero_mul φ := ext fun z _ ↦ zero_mul (φ z)
  mul_zero φ := ext fun z _ ↦ mul_zero (φ z)
  mul_assoc φ ψ χ := ext fun z _ ↦ mul_assoc (φ z) (ψ z) (χ z)
  one_mul φ := ext fun z hz ↦ by rw [mul_apply, one_apply_of_mem hz, one_mul]
  mul_one φ := ext fun z hz ↦ by rw [mul_apply, one_apply_of_mem hz, mul_one]
  mul_comm φ ψ := ext fun z _ ↦ mul_comm (φ z) (ψ z)

@[simp, grind =] theorem sub_apply (φ ψ : PolydiscHInfty n) (z : Fin n → ℂ) :
    (φ - ψ) z = φ z - ψ z := by rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

/-- Complex module structure on `PolydiscHInfty n`. -/
instance instModule : Module ℂ (PolydiscHInfty n) where
  one_smul φ := ext fun z _ ↦ one_mul (φ z)
  mul_smul a b φ := ext fun z _ ↦ mul_assoc a b (φ z)
  smul_zero c := ext fun _ _ ↦ mul_zero c
  smul_add c φ ψ := ext fun z _ ↦ mul_add c (φ z) (ψ z)
  add_smul a b φ := ext fun z _ ↦ add_mul a b (φ z)
  zero_smul φ := ext fun z _ ↦ zero_mul (φ z)

/-- Complex algebra structure on `PolydiscHInfty n`. -/
instance instAlgebra : Algebra ℂ (PolydiscHInfty n) :=
  Algebra.ofModule (fun c φ ψ ↦ ext fun z _ ↦ mul_assoc c (φ z) (ψ z))
    (fun c φ ψ ↦ ext fun z _ ↦ by
      rw [mul_apply, smul_apply, smul_apply, mul_apply, mul_left_comm])

/-- Supremum norm `‖φ‖ = sSup ((fun z ↦ ‖φ z‖) '' unitPolydisc n)` on `PolydiscHInfty n`. -/
instance instNorm : Norm (PolydiscHInfty n) where
  norm φ := sSup ((fun z ↦ ‖φ z‖) '' unitPolydisc n)

/-- Definitional unfolding of the supremum norm on `PolydiscHInfty n`. -/
theorem norm_def (φ : PolydiscHInfty n) :
    ‖φ‖ = sSup ((fun z ↦ ‖φ z‖) '' unitPolydisc n) := by rfl

/-- Pointwise bound `‖φ z‖ ≤ ‖φ‖` on `unitPolydisc n`. -/
theorem norm_apply_le (φ : PolydiscHInfty n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    ‖φ z‖ ≤ ‖φ‖ :=
  let ⟨C, hC⟩ := φ.bounded
  le_csSup ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact hC w hw⟩ ⟨z, hz, rfl⟩

/-- Nonnegativity of `‖φ‖` for `φ : PolydiscHInfty n`. -/
theorem norm_nonneg (φ : PolydiscHInfty n) : 0 ≤ ‖φ‖ :=
  (_root_.norm_nonneg (φ 0)).trans (φ.norm_apply_le (zero_mem_unitPolydisc n))

/-- Least upper bound characterization of `‖φ‖ ≤ C`. -/
theorem norm_le_iff {φ : PolydiscHInfty n} {C : ℝ} :
    ‖φ‖ ≤ C ↔ ∀ z ∈ unitPolydisc n, ‖φ z‖ ≤ C :=
  ⟨fun h z hz ↦ (φ.norm_apply_le hz).trans h,
    fun h ↦ csSup_le ⟨‖φ 0‖, 0, zero_mem_unitPolydisc n, rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)⟩

private lemma radialMean_mul_le (φ : PolydiscHInfty n) (F : PolydiscHardy 2 n)
    {r : Fin n → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean 2 (fun z ↦ φ z * F z) r ≤ ‖φ‖ ^ (2 : ℝ) * ‖F‖ ^ (2 : ℝ) := by
  rw [polydiscRadialMean_def]
  have hint_F : Integrable (fun θ ↦ ‖F (polydiscRadialPoint r θ)‖ ^ (2 : ℝ))
      (polydiscTorusMeasure n) :=
    (((F.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
      (polydiscRadialPoint_mem_unitPolydisc hr)).norm).rpow_const fun _ ↦
        Or.inr two_pos.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
    (hint_F.const_mul (‖φ‖ ^ (2 : ℝ))) (Eventually.of_forall fun θ ↦ ?_)).trans ?_
  · dsimp only
    rw [norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (_root_.norm_nonneg _)
        (φ.norm_apply_le (polydiscRadialPoint_mem_unitPolydisc hr θ)) two_pos.le)
      (Real.rpow_nonneg (_root_.norm_nonneg _) _)
  · rw [integral_const_mul, ← polydiscRadialMean_def]
    exact mul_le_mul_of_nonneg_left (PolydiscHardy.polydiscRadialMean_le_norm_rpow F hr)
      (Real.rpow_nonneg φ.norm_nonneg _)

/-- Canonical inclusion of `PolydiscHInfty n` into `PolydiscHardy 2 n`. -/
def toPolydiscHardy (φ : PolydiscHInfty n) : PolydiscHardy 2 n :=
  ⟨φ, φ.differentiableOn, (satisfiesPolydiscHardyBound_iff 2 n φ).mpr
    ⟨‖φ‖ ^ (2 : ℝ), fun r hr ↦ by
      simpa [PolydiscHardy.monomial_apply_of_mem _ (polydiscRadialPoint_mem_unitPolydisc hr _),
        polydiscRadialMean_def] using radialMean_mul_le φ (PolydiscHardy.monomial 2 n 0) hr⟩,
    fun _ hz ↦ φ.eq_zero_of_notMem hz⟩

/-- Definitional unfolding of `toPolydiscHardy`. -/
theorem toPolydiscHardy_def (φ : PolydiscHInfty n) (z : Fin n → ℂ) :
    φ.toPolydiscHardy z = φ z := by rfl

@[simp, grind =]
theorem coe_toPolydiscHardy (φ : PolydiscHInfty n) : ⇑φ.toPolydiscHardy = ⇑φ := by rfl

private def mulHardyLM (φ : PolydiscHInfty n) : PolydiscHardy 2 n →ₗ[ℂ] PolydiscHardy 2 n where
  toFun F := ⟨fun z ↦ φ z * F z, φ.differentiableOn.mul F.differentiableOn,
    (satisfiesPolydiscHardyBound_iff 2 n _).mpr
      ⟨‖φ‖ ^ (2 : ℝ) * ‖F‖ ^ (2 : ℝ), fun _ hr ↦ radialMean_mul_le φ F hr⟩,
    fun z hz ↦ by simp [φ.eq_zero_of_notMem hz]⟩
  map_add' F G := PolydiscHardy.ext fun z _ ↦ mul_add (φ z) (F z) (G z)
  map_smul' c F := PolydiscHardy.ext fun z _ ↦ mul_left_comm (φ z) c (F z)

private lemma norm_mulHardyLM_le (φ : PolydiscHInfty n) (F : PolydiscHardy 2 n) :
    ‖mulHardyLM φ F‖ ≤ ‖φ‖ * ‖F‖ := by
  have : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  refine (Real.rpow_le_rpow_iff (PolydiscHardy.norm_nonneg _)
    (mul_nonneg φ.norm_nonneg (PolydiscHardy.norm_nonneg F)) two_pos).mp ?_
  rw [PolydiscHardy.norm_rpow_eq_iSup, Real.mul_rpow φ.norm_nonneg (PolydiscHardy.norm_nonneg F)]
  exact ciSup_le fun ⟨_, hr⟩ ↦ radialMean_mul_le φ F hr

private def boundaryMultCLM (φ : PolydiscHInfty n) :
    PolydiscHardySpace n →L[ℂ] PolydiscHardySpace n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ polydiscHardyEquivBoundary n
        (mulHardyLM φ ((polydiscHardyEquivBoundary n).symm f))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    ‖φ‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_mulHardyLM_le φ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

private lemma norm_boundaryMultCLM_le (φ : PolydiscHInfty n) : ‖boundaryMultCLM φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ φ.norm_nonneg _

private lemma diskFunction_boundaryMultCLM (φ : PolydiscHInfty n) (f : PolydiscHardySpace n)
    (z : Fin n → ℂ) : (boundaryMultCLM φ f).diskFunction z = φ z * f.diskFunction z := by
  change (polydiscHardyEquivBoundary n
    (mulHardyLM φ ((polydiscHardyEquivBoundary n).symm f))).diskFunction z = _
  rw [diskFunction_polydiscHardyEquivBoundary]
  change φ z * (polydiscHardyEquivBoundary n).symm f z = _
  rw [coe_polydiscHardyEquivBoundary_symm]

private lemma boundaryMultCLM_basis (φ : PolydiscHInfty n) (m : Fin n → ℕ) :
    (boundaryMultCLM φ (polydiscHardyBasis n m) : Lp ℂ 2 (torusHaar n)) =
      mFourierLp ∞ (fun i ↦ (m i : ℤ)) •
        (polydiscHardyEquivBoundary n φ.toPolydiscHardy : Lp ℂ 2 (torusHaar n)) := by
  have heq : boundaryMultCLM φ (polydiscHardyBasis n m) =
      polydiscToeplitz n (mFourierLp ∞ (fun i ↦ (m i : ℤ)))
        (polydiscHardyEquivBoundary n φ.toPolydiscHardy) :=
    PolydiscHardySpace.ext_diskFunction fun z hz ↦ by
      rw [diskFunction_boundaryMultCLM, PolydiscHardySpace.diskFunction_polydiscHardyBasis m hz,
        diskFunction_polydiscToeplitz_mFourierLp_natCast _ _ hz,
        diskFunction_polydiscHardyEquivBoundary, coe_toPolydiscHardy, mul_comm]
  rw [heq, coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra
    (mFourierLp_natCast_mem_polydiscMultiplierAlgebra m), Lp.multiplicationOperator_apply]

private lemma eventually_boundaryMultCLM_smul_ae (φ : PolydiscHInfty n)
    {p : Lp ℂ 2 (torusHaar n)}
    (hp : p ∈ Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n)))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ hN : (mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • p : Lp ℂ 2 (torusHaar n)) ∈
          polydiscHardySubmodule n,
        ((boundaryMultCLM φ ⟨mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • p, hN⟩ :
            PolydiscHardySpace n) : Lp ℂ 2 (torusHaar n)) =ᵐ[torusHaar n]
          fun θ ↦ mFourier (fun _ : Fin n ↦ (N : ℤ)) θ *
            ((polydiscHardyEquivBoundary n φ.toPolydiscHardy : Lp ℂ 2 (torusHaar n)) θ * p θ) := by
  let g_lp : Lp ℂ 2 (torusHaar n) := polydiscHardyEquivBoundary n φ.toPolydiscHardy
  induction hp using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨m, rfl⟩ := hx
    filter_upwards [Filter.eventually_ge_atTop (Finset.univ.sup fun i : Fin n ↦ (-m i).toNat)]
      with N hN_ge
    have hnn (i : Fin n) : 0 ≤ (N : ℤ) + m i := by
      have := (Finset.le_sup (f := fun j ↦ (-m j).toNat) (Finset.mem_univ i)).trans hN_ge; omega
    let k : Fin n → ℕ := fun i ↦ ((N : ℤ) + m i).toNat
    have hkm : ((fun _ : Fin n ↦ (N : ℤ)) + m) = fun i ↦ (k i : ℤ) :=
      funext fun i ↦ (Int.toNat_of_nonneg (hnn i)).symm
    have hmem : (mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • mFourierBasis m :
        Lp ℂ 2 (torusHaar n)) ∈ polydiscHardySubmodule n := by
      rw [mFourierLp_smul_mFourierBasis, hkm]; exact mFourierBasis_mem_polydiscHardySubmodule n k
    refine ⟨hmem, ?_⟩
    have hsub : (⟨mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • mFourierBasis m, hmem⟩ :
        PolydiscHardySpace n) = polydiscHardyBasis n k :=
      Subtype.ext (by rw [Submodule.coe_mk, mFourierLp_smul_mFourierBasis, hkm,
        coe_polydiscHardyBasis])
    rw [hsub, boundaryMultCLM_basis]
    filter_upwards [coeFn_mFourierLp_smul (fun i ↦ (k i : ℤ)) g_lp, coeFn_mFourierLp 2 m]
      with θ h1 h2
    rw [h1, coe_mFourierBasis, h2, ← hkm, mFourier_add]; change _ = _ * (g_lp θ * _); ring
  | zero =>
    refine Eventually.of_forall fun N ↦ ⟨by simp, ?_⟩
    have h0 : (⟨mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ)) • (0 : Lp ℂ 2 (torusHaar n)), by simp⟩ :
        PolydiscHardySpace n) = 0 := Subtype.ext (by simp)
    rw [h0, map_zero, Submodule.coe_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (torusHaar n)] with θ hθ
    rw [hθ, Pi.zero_apply, mul_zero, mul_zero]
  | add x y _ _ ihx ihy =>
    filter_upwards [ihx, ihy] with N ⟨hx_mem, hx_ae⟩ ⟨hy_mem, hy_ae⟩
    set eN : Lp ℂ ∞ (torusHaar n) := mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ))
    have hadd : (eN • (x + y) : Lp ℂ 2 (torusHaar n)) = eN • x + eN • y := by
      simp only [← Lp.multiplicationOperator_apply, map_add]
    have hxy_mem : (eN • (x + y) : Lp ℂ 2 (torusHaar n)) ∈ polydiscHardySubmodule n := by
      rw [hadd]; exact add_mem hx_mem hy_mem
    refine ⟨hxy_mem, ?_⟩
    have hsub : (⟨eN • (x + y), hxy_mem⟩ : PolydiscHardySpace n) =
        ⟨eN • x, hx_mem⟩ + ⟨eN • y, hy_mem⟩ := Subtype.ext hadd
    rw [hsub, map_add, Submodule.coe_add]
    filter_upwards [Lp.coeFn_add (boundaryMultCLM φ ⟨eN • x, hx_mem⟩ : Lp ℂ 2 (torusHaar n))
      (boundaryMultCLM φ ⟨eN • y, hy_mem⟩ : Lp ℂ 2 (torusHaar n)),
      Lp.coeFn_add x y, hx_ae, hy_ae] with θ h1 h2 hxθ hyθ
    rw [h1, Pi.add_apply, hxθ, hyθ, h2, Pi.add_apply]; ring
  | smul c x _ ihx =>
    filter_upwards [ihx] with N ⟨hx_mem, hx_ae⟩
    set eN : Lp ℂ ∞ (torusHaar n) := mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ))
    have hsm : (eN • (c • x) : Lp ℂ 2 (torusHaar n)) = c • (eN • x) := by
      simp only [← Lp.multiplicationOperator_apply, map_smul]
    have hcx_mem : (eN • (c • x) : Lp ℂ 2 (torusHaar n)) ∈ polydiscHardySubmodule n := by
      rw [hsm]; exact (polydiscHardySubmodule n).smul_mem c hx_mem
    refine ⟨hcx_mem, ?_⟩
    have hsub : (⟨eN • (c • x), hcx_mem⟩ : PolydiscHardySpace n) = c • ⟨eN • x, hx_mem⟩ :=
      Subtype.ext hsm
    rw [hsub, map_smul, Submodule.coe_smul]
    filter_upwards [Lp.coeFn_smul c (boundaryMultCLM φ ⟨eN • x, hx_mem⟩ : Lp ℂ 2 (torusHaar n)),
      Lp.coeFn_smul c x, hx_ae] with θ h1 h2 hxθ
    rw [h1, Pi.smul_apply, smul_eq_mul, hxθ, h2, Pi.smul_apply, smul_eq_mul]; ring

private lemma exists_boundaryLp_spec (φ : PolydiscHInfty n) :
    ∃ a : polydiscMultiplierAlgebra n,
      ‖(a : Lp ℂ ∞ (torusHaar n))‖ ≤ ‖φ‖ ∧ polydiscToeplitz n a = boundaryMultCLM φ := by
  let g : PolydiscHardySpace n := polydiscHardyEquivBoundary n φ.toPolydiscHardy
  let g_lp : Lp ℂ 2 (torusHaar n) := g
  have hD : Dense (Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))) :
      Set (Lp ℂ 2 (torusHaar n))) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 mFourierBasis.dense_span
  have hspan_bound : ∀ p ∈ (Submodule.span ℂ (Set.range (mFourierBasis (d := Fin n))) :
      Set (Lp ℂ 2 (torusHaar n))),
      eLpNorm ((g_lp : UnitAddTorus (Fin n) → ℂ) * ⇑p) 2 (torusHaar n) ≤
        ENNReal.ofReal ‖φ‖ * eLpNorm p 2 (torusHaar n) := by
    intro p hp
    obtain ⟨N, hN, hae⟩ := (eventually_boundaryMultCLM_smul_ae φ hp).exists
    set eN : Lp ℂ ∞ (torusHaar n) := mFourierLp ∞ (fun _ : Fin n ↦ (N : ℤ))
    let u : PolydiscHardySpace n := ⟨eN • p, hN⟩
    have hnorm_lhs : eLpNorm ((g_lp : UnitAddTorus (Fin n) → ℂ) * ⇑p) 2 (torusHaar n) =
        ‖boundaryMultCLM φ u‖ₑ := by
      rw [← ofReal_norm, ← Submodule.norm_coe (boundaryMultCLM φ u), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      refine eLpNorm_congr_norm_ae
        ((Lp.aestronglyMeasurable g_lp).mul (Lp.aestronglyMeasurable p))
        (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hae] with θ hθ
      rw [hθ, Pi.mul_apply, norm_mul, norm_mul, norm_mul, norm_mFourier_apply, one_mul]
    have hnorm_p : eLpNorm p 2 (torusHaar n) = ‖u‖ₑ := by
      have hp_eq : ‖p‖ = ‖u‖ := by
        rw [← Submodule.norm_coe, Submodule.coe_mk, ← Lp.multiplicationOperator_apply,
          Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
            (ae_norm_mFourierLp_eq_one ∞ _) p]
      rw [← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, hp_eq]
    rw [hnorm_lhs, hnorm_p]
    refine ((boundaryMultCLM φ).le_opENorm u).trans ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_boundaryMultCLM_le φ)
  have htop : eLpNorm (g_lp : UnitAddTorus (Fin n) → ℂ) ∞ (torusHaar n) ≤ ENNReal.ofReal ‖φ‖ :=
    eLpNorm_top_le_of_dense_of_eLpNorm_mul_le (by simp) (Lp.aestronglyMeasurable g_lp) hD
      hspan_bound
  have hmemLp : MemLp (g_lp : UnitAddTorus (Fin n) → ℂ) ∞ (torusHaar n) :=
    memLp_iff.mpr (htop.trans_lt ENNReal.ofReal_lt_top)
  let a₀ : Lp ℂ ∞ (torusHaar n) := hmemLp.toLp g_lp
  have ha₀_ae : (a₀ : UnitAddTorus (Fin n) → ℂ) =ᵐ[torusHaar n] g_lp := hmemLp.coeFn_toLp
  have ha₀_mem : a₀ ∈ polydiscMultiplierAlgebra n :=
    (mem_polydiscMultiplierAlgebra_iff a₀).mpr fun k hk ↦ by
      rw [mFourierCoeff_congr_ae ha₀_ae]; exact g.mFourierCoeff_eq_zero hk
  have ha₀_norm : ‖a₀‖ ≤ ‖φ‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ha₀_ae]
    exact ENNReal.toReal_le_of_le_ofReal φ.norm_nonneg htop
  refine ⟨⟨a₀, ha₀_mem⟩, ha₀_norm, ?_⟩
  apply ContinuousLinearMap.ext_on (s := Set.range (polydiscHardyBasis n))
    (by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
          (polydiscHardyBasis n).dense_span]; rfl)
  rintro _ ⟨m, rfl⟩
  apply Subtype.ext
  rw [coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra ha₀_mem,
    Lp.multiplicationOperator_apply, boundaryMultCLM_basis]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a₀ (polydiscHardyBasis n m : Lp ℂ 2 (torusHaar n)),
    ha₀_ae, coeFn_mFourierLp 2 (fun i ↦ (m i : ℤ)),
    coeFn_mFourierLp_smul (fun i ↦ (m i : ℤ)) g_lp] with θ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, coe_polydiscHardyBasis, coe_mFourierBasis, h3, h4,
    mul_comm]

private def ofMultiplier (a : polydiscMultiplierAlgebra n) : PolydiscHInfty n where
  toFun := (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).diskFunction
  differentiableOn' :=
    (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).differentiableOn_diskFunction
  bounded' := ⟨‖(a : Lp ℂ ∞ (torusHaar n))‖,
    fun _ hz ↦ norm_diskFunction_polydiscToeplitz_zero_le a.2 hz⟩
  eq_zero_of_notMem' := fun _ hz ↦
    (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).diskFunction_apply_of_notMem hz

private lemma ofMultiplier_eq_self {a : polydiscMultiplierAlgebra n} {φ : PolydiscHInfty n}
    (ht : polydiscToeplitz n a.1 = boundaryMultCLM φ) : ofMultiplier a = φ :=
  ext fun z hz ↦ by
    change (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).diskFunction z = φ z
    rw [ht, diskFunction_boundaryMultCLM, PolydiscHardySpace.diskFunction_polydiscHardyBasis 0 hz]
    simp

private lemma multiplier_injective : Function.Injective (ofMultiplier (n := n)) := by
  intro a b hab
  apply Subtype.ext
  have hsub : polydiscToeplitz n (a.1 - b.1) (polydiscHardyBasis n 0) = 0 :=
    PolydiscHardySpace.ext_diskFunction fun z _ ↦ by
      rw [map_sub, _root_.sub_apply, PolydiscHardySpace.diskFunction_sub,
        PolydiscHardySpace.diskFunction_zero, sub_eq_zero]
      exact DFunLike.congr_fun hab z
  have hae : (((polydiscToeplitz n (a.1 - b.1) (polydiscHardyBasis n 0) : PolydiscHardySpace n) :
      Lp ℂ 2 (torusHaar n)) : UnitAddTorus (Fin n) → ℂ) =ᵐ[torusHaar n]
      (((a.1 - b.1 : Lp ℂ ∞ (torusHaar n)) : UnitAddTorus (Fin n) → ℂ)) := by
    rw [coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra (sub_mem a.2 b.2)]
    filter_upwards [Lp.multiplicationOperator_ae (a.1 - b.1)
      (polydiscHardyBasis n 0 : Lp ℂ 2 (torusHaar n)),
      coeFn_mFourierLp 2 (0 : Fin n → ℤ)] with θ h1 h2
    have h0 : (fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℤ)) = 0 := rfl
    rw [h1, coe_polydiscHardyBasis, coe_mFourierBasis, h0, h2, mFourier_zero,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rw [hsub, Submodule.coe_zero] at hae
  exact sub_eq_zero.mp <| Lp.ext <| by
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (torusHaar n),
      Lp.coeFn_zero ℂ ∞ (torusHaar n)] with θ h1 h2 h3
    rw [h3, ← h1, h2]

private def ofMultiplierAlgHom (n : ℕ) : polydiscMultiplierAlgebra n →ₐ[ℂ] PolydiscHInfty n where
  toFun := ofMultiplier
  map_one' := ext fun z hz ↦ by
    rw [one_apply_of_mem hz]
    change (polydiscToeplitz n 1 (polydiscHardyBasis n 0)).diskFunction z = 1
    rw [show (1 : Lp ℂ ∞ (torusHaar n)) = algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) 1 from
      (map_one _).symm, polydiscToeplitz_algebraMap, one_smul, id_apply,
      PolydiscHardySpace.diskFunction_polydiscHardyBasis 0 hz]
    simp
  map_mul' a b := ext fun z hz ↦ by
    change (polydiscToeplitz n (a.1 * b.1) (polydiscHardyBasis n 0)).diskFunction z = _
    rw [polydiscToeplitz_mul_of_mem_polydiscMultiplierAlgebra a.1 b.2, comp_apply,
      diskFunction_polydiscToeplitz_apply a.2 _ hz]; rfl
  map_zero' := ext fun z _ ↦ by
    change (polydiscToeplitz n 0 (polydiscHardyBasis n 0)).diskFunction z = 0; simp
  map_add' a b := ext fun z _ ↦ by
    change (polydiscToeplitz n (a.1 + b.1) (polydiscHardyBasis n 0)).diskFunction z = _
    rw [map_add, _root_.add_apply, PolydiscHardySpace.diskFunction_add]; rfl
  commutes' c := ext fun z hz ↦ by
    change (polydiscToeplitz n (algebraMap ℂ (Lp ℂ ∞ (torusHaar n)) c)
      (polydiscHardyBasis n 0)).diskFunction z = (algebraMap ℂ (PolydiscHInfty n) c) z
    rw [Algebra.algebraMap_eq_smul_one (A := PolydiscHInfty n), smul_apply, one_apply_of_mem hz,
      mul_one, polydiscToeplitz_algebraMap, _root_.smul_apply, id_apply,
      PolydiscHardySpace.diskFunction_smul,
      PolydiscHardySpace.diskFunction_polydiscHardyBasis 0 hz]
    simp

/-- Canonical complex algebra isomorphism $H^\infty(\mathbb{D}^n) \simeq_{\mathbb{C}}
\mathrm{polydiscMultiplierAlgebra}\ n$ between bounded holomorphic functions on `unitPolydisc n`
and boundary analytic multipliers in $L^\infty(\mathbb{T}^n)$. -/
def toMultiplierAlgEquiv (n : ℕ) : PolydiscHInfty n ≃ₐ[ℂ] polydiscMultiplierAlgebra n :=
  (AlgEquiv.ofBijective (ofMultiplierAlgHom n)
    ⟨multiplier_injective, fun φ ↦
      let ⟨a, _, ht⟩ := exists_boundaryLp_spec φ
      ⟨a, ofMultiplier_eq_self ht⟩⟩).symm

/-- Definitional characterization of `(toMultiplierAlgEquiv n).symm`. -/
theorem toMultiplierAlgEquiv_symm_def (a : polydiscMultiplierAlgebra n) (z : Fin n → ℂ) :
    (toMultiplierAlgEquiv n).symm a z =
      (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).diskFunction z := by
  have h : (toMultiplierAlgEquiv n).symm a = ofMultiplier a := by
    simp only [toMultiplierAlgEquiv, AlgEquiv.symm_symm]; exact (rfl)
  rw [h]; exact (rfl)

@[simp, grind =]
theorem toMultiplierAlgEquiv_symm_apply (a : polydiscMultiplierAlgebra n) (z : Fin n → ℂ) :
    (toMultiplierAlgEquiv n).symm a z =
      (polydiscToeplitz n a.1 (polydiscHardyBasis n 0)).diskFunction z :=
  toMultiplierAlgEquiv_symm_def a z

/-- Boundary $L^\infty(\mathbb{T}^n)$ representative of `φ : PolydiscHInfty n`. -/
def boundaryLp (φ : PolydiscHInfty n) : Lp ℂ ∞ (torusHaar n) :=
  (toMultiplierAlgEquiv n φ : Lp ℂ ∞ (torusHaar n))

/-- Definitional unfolding of `PolydiscHInfty.boundaryLp`. -/
theorem boundaryLp_def (φ : PolydiscHInfty n) :
    φ.boundaryLp = (toMultiplierAlgEquiv n φ : Lp ℂ ∞ (torusHaar n)) := by rfl

/-- Every `φ.boundaryLp` belongs to `polydiscMultiplierAlgebra n`. -/
@[simp↓]
theorem boundaryLp_mem_polydiscMultiplierAlgebra (φ : PolydiscHInfty n) :
    φ.boundaryLp ∈ polydiscMultiplierAlgebra n := (toMultiplierAlgEquiv n φ).2

@[simp, grind =] theorem boundaryLp_one : (1 : PolydiscHInfty n).boundaryLp = 1 := by
  rw [boundaryLp_def, map_one]; rfl
@[simp, grind =] theorem boundaryLp_zero : (0 : PolydiscHInfty n).boundaryLp = 0 := by
  rw [boundaryLp_def, map_zero]; rfl
@[simp, grind =] theorem boundaryLp_add (φ ψ : PolydiscHInfty n) :
    (φ + ψ).boundaryLp = φ.boundaryLp + ψ.boundaryLp := by rw [boundaryLp_def, map_add]; rfl
@[simp, grind =] theorem boundaryLp_sub (φ ψ : PolydiscHInfty n) :
    (φ - ψ).boundaryLp = φ.boundaryLp - ψ.boundaryLp := by rw [boundaryLp_def, map_sub]; rfl
@[simp, grind =] theorem boundaryLp_mul (φ ψ : PolydiscHInfty n) :
    (φ * ψ).boundaryLp = φ.boundaryLp * ψ.boundaryLp := by rw [boundaryLp_def, map_mul]; rfl
@[simp, grind =] theorem boundaryLp_smul (c : ℂ) (φ : PolydiscHInfty n) :
    (c • φ).boundaryLp = c • φ.boundaryLp := by rw [boundaryLp_def, map_smul]; rfl

/-- Injectivity of `PolydiscHInfty.boundaryLp`. -/
theorem boundaryLp_injective : Function.Injective (boundaryLp (n := n)) :=
  fun _ _ h ↦ (toMultiplierAlgEquiv n).injective (Subtype.ext h)

/-- Evaluating the Toeplitz operator of `φ.boundaryLp` on `polydiscHardyBasis n 0` recovers `φ`. -/
@[simp, grind =]
theorem diskFunction_polydiscToeplitz_boundaryLp_zero (φ : PolydiscHInfty n) :
    (polydiscToeplitz n φ.boundaryLp (polydiscHardyBasis n 0)).diskFunction = φ := by
  ext z
  have h1 := toMultiplierAlgEquiv_symm_apply
    ⟨φ.boundaryLp, φ.boundaryLp_mem_polydiscMultiplierAlgebra⟩ z
  have h2 : (⟨φ.boundaryLp, φ.boundaryLp_mem_polydiscMultiplierAlgebra⟩ :
      polydiscMultiplierAlgebra n) = toMultiplierAlgEquiv n φ := rfl
  rw [← h1, h2, AlgEquiv.symm_apply_apply]

/-- For `φ : PolydiscHInfty n` and `f : PolydiscHardySpace n`, the disk function of
`polydiscToeplitz n φ.boundaryLp f` on `unitPolydisc n` is `φ z * f.diskFunction z`. -/
@[simp↓]
theorem diskFunction_polydiscToeplitz_boundaryLp_apply (φ : PolydiscHInfty n)
    (f : PolydiscHardySpace n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (polydiscToeplitz n φ.boundaryLp f).diskFunction z = φ z * f.diskFunction z := by
  rw [diskFunction_polydiscToeplitz_apply φ.boundaryLp_mem_polydiscMultiplierAlgebra f hz,
    diskFunction_polydiscToeplitz_boundaryLp_zero]

/-- Isometric identity `‖φ.boundaryLp‖ = ‖φ‖`. -/
@[simp]
theorem norm_boundaryLp (φ : PolydiscHInfty n) : ‖φ.boundaryLp‖ = ‖φ‖ := by
  obtain ⟨a, ha_le, ht⟩ := exists_boundaryLp_spec φ
  have ha_eq : a = toMultiplierAlgEquiv n φ := by
    apply multiplier_injective
    refine (ofMultiplier_eq_self ht).trans (ext fun z _ ↦ ?_)
    change φ z = (polydiscToeplitz n φ.boundaryLp (polydiscHardyBasis n 0)).diskFunction z
    rw [diskFunction_polydiscToeplitz_boundaryLp_zero]
  refine le_antisymm (by rw [boundaryLp_def, ← ha_eq]; exact ha_le)
    (norm_le_iff.mpr fun z hz ↦ ?_)
  simpa only [diskFunction_polydiscToeplitz_boundaryLp_zero] using
    norm_diskFunction_polydiscToeplitz_zero_le φ.boundaryLp_mem_polydiscMultiplierAlgebra hz

/-- An inner function in $H^\infty(\mathbb{D}^n)$ is a bounded holomorphic function whose boundary
function `φ.boundaryLp` has modulus `1` almost everywhere on `UnitAddTorus (Fin n)`. -/
def IsInner (φ : PolydiscHInfty n) : Prop :=
  ∀ᵐ θ ∂torusHaar n, ‖φ.boundaryLp θ‖ = 1

/-- Definitional unfolding of `PolydiscHInfty.IsInner`. -/
theorem isInner_def (φ : PolydiscHInfty n) :
    φ.IsInner = (∀ᵐ θ ∂torusHaar n, ‖φ.boundaryLp θ‖ = 1) := by rfl

@[simp, grind =]
theorem isInner_iff (φ : PolydiscHInfty n) :
    φ.IsInner ↔ ∀ᵐ θ ∂torusHaar n, ‖φ.boundaryLp θ‖ = 1 := Iff.rfl

/-- For an inner function `φ`, `polydiscToeplitz n φ.boundaryLp` preserves norms. -/
theorem IsInner.norm_polydiscToeplitz_apply {φ : PolydiscHInfty n} (hφ : φ.IsInner)
    (f : PolydiscHardySpace n) : ‖polydiscToeplitz n φ.boundaryLp f‖ = ‖f‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe f,
    coe_polydiscToeplitz_apply_of_mem_polydiscMultiplierAlgebra
      φ.boundaryLp_mem_polydiscMultiplierAlgebra]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hφ _

/-- For an inner function `φ`, `polydiscToeplitz n φ.boundaryLp` is an isometry. -/
theorem IsInner.isometry_polydiscToeplitz {φ : PolydiscHInfty n} (hφ : φ.IsInner) :
    Isometry (polydiscToeplitz n φ.boundaryLp) :=
  AddMonoidHomClass.isometry_of_norm _ hφ.norm_polydiscToeplitz_apply

/-- Every inner function `φ : PolydiscHInfty n` has supremum norm `‖φ‖ = 1`. -/
theorem IsInner.norm_eq_one {φ : PolydiscHInfty n} (hφ : φ.IsInner) : ‖φ‖ = 1 := by
  rw [← norm_boundaryLp, ← norm_polydiscToeplitz]
  refine le_antisymm
    (opNorm_le_bound _ zero_le_one fun f ↦ by rw [one_mul, hφ.norm_polydiscToeplitz_apply]) ?_
  have h := le_opNorm (polydiscToeplitz n φ.boundaryLp) (polydiscHardyBasis n 0)
  rwa [hφ.norm_polydiscToeplitz_apply, (polydiscHardyBasis n).orthonormal.1 0, mul_one] at h

/-- The `i`-th coordinate function `z ↦ z i` on `unitPolydisc n` in `PolydiscHInfty n`. -/
def coord (n : ℕ) (i : Fin n) : PolydiscHInfty n where
  toFun z := if z ∈ unitPolydisc n then z i else 0
  differentiableOn' := (differentiable_apply i).differentiableOn.congr fun _ hz ↦ ite_eq_left hz
  bounded' := ⟨1, fun z hz ↦ by rw [ite_eq_left hz]; exact (mem_unitPolydisc_iff.mp hz i).le⟩
  eq_zero_of_notMem' := fun _ hz ↦ ite_eq_right hz

/-- Definitional unfolding of `PolydiscHInfty.coord`. -/
theorem coord_def (n : ℕ) (i : Fin n) (z : Fin n → ℂ) :
    coord n i z = if z ∈ unitPolydisc n then z i else 0 := by rfl

@[simp, grind =]
theorem coord_apply_of_mem (n : ℕ) (i : Fin n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    coord n i z = z i := ite_eq_left hz

/-- The boundary representative of `coord n i` is `mFourierLp ∞ (Pi.single i 1)`. -/
@[simp, grind =]
theorem boundaryLp_coord (n : ℕ) (i : Fin n) :
    (coord n i).boundaryLp = mFourierLp ∞ (Pi.single i 1) := by
  classical
  have hm : Pi.single (M := fun _ : Fin n ↦ ℤ) i 1 =
      fun j ↦ ((Pi.single (M := fun _ : Fin n ↦ ℕ) i 1) j : ℤ) := by
    ext j; by_cases h : j = i <;> simp [h]
  have hmem : mFourierLp ∞ (Pi.single i 1) ∈ polydiscMultiplierAlgebra n := by
    rw [hm]; exact mFourierLp_natCast_mem_polydiscMultiplierAlgebra _
  have hsymm : (toMultiplierAlgEquiv n).symm ⟨mFourierLp ∞ (Pi.single i 1), hmem⟩ = coord n i := by
    ext z hz
    rw [toMultiplierAlgEquiv_symm_apply, coord_apply_of_mem n i hz]
    change (polydiscToeplitz n (mFourierLp ∞ (Pi.single i 1))
      (polydiscHardyBasis n 0)).diskFunction z = z i
    rw [hm, polydiscToeplitz_mFourierLp_natCast_basis, add_zero,
      PolydiscHardySpace.diskFunction_polydiscHardyBasis _ hz, Finset.prod_eq_single i
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ (h (Finset.mem_univ i)).elim),
      Pi.single_eq_same, pow_one]
  simpa [boundaryLp_def] using congrArg Subtype.val ((toMultiplierAlgEquiv n).eq_symm_apply.mp
    hsymm.symm)

/-- Every coordinate function `coord n i` is inner. -/
theorem isInner_coord (n : ℕ) (i : Fin n) : (coord n i).IsInner := by
  rw [isInner_iff, boundaryLp_coord]; exact ae_norm_mFourierLp_eq_one ∞ (Pi.single i 1)

/-- Constant element of `PolydiscHInfty n` with value `c : ℂ` on `unitPolydisc n`. -/
def const (n : ℕ) (c : ℂ) : PolydiscHInfty n := c • 1

/-- Definitional unfolding of `PolydiscHInfty.const`. -/
theorem const_def (n : ℕ) (c : ℂ) : const n c = c • (1 : PolydiscHInfty n) := by rfl

@[simp, grind =]
theorem const_apply_of_mem (n : ℕ) (c : ℂ) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    const n c z = c := by rw [const_def, smul_apply, one_apply_of_mem hz, mul_one]

end PolydiscHInfty

end Papers.arxiv_2309_03427

end
