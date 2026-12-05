module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, André Guimarães,
   Jonathan R. Partington, "Paired operators and paired kernels", arXiv:2304.07252v2,
   https://arxiv.org/abs/2304.07252v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07252.BrownHalmos

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Invariance and Near Invariance of Toeplitz and Paired Kernels

Formalizes the invariance and near-invariance properties of Toeplitz kernels on $H^2(\mathbb{T})$
and paired kernels $\ker_{a,b} = \ker S_{a,b}$ on $L^2(\mathbb{T})$ in Lean with standard axioms,
following Section 5 of M. C. Câmara, A. Guimarães, and J. R. Partington,
*Paired operators and paired kernels* (`arXiv:2304.07252`).

## Main declarations

- `Papers.«arxiv-2304.07252».adjoint_hardyShift_eq_toeplitz_circleZBar`,
  `Papers.«arxiv-2304.07252».toeplitz_mem_ker_toeplitz_of_coanalytic`,
  `Papers.«arxiv-2304.07252».adjoint_hardyShift_mem_ker_toeplitz`
- `Papers.«arxiv-2304.07252».IsNearlyBackwardShiftInvariant`,
  `Papers.«arxiv-2304.07252».diskFunction_zero_eq_zero_iff_mem_ker_hankel_circleZBar`,
  `Papers.«arxiv-2304.07252».toeplitz_mem_ker_toeplitz_of_mem_ker_hankel`,
  `Papers.«arxiv-2304.07252».toeplitz_circleZBar_mem_ker_toeplitz_of_mem_ker_hankel`,
  `Papers.«arxiv-2304.07252».isNearlyBackwardShiftInvariant_ker_toeplitz`
- `Papers.«arxiv-2304.07252».mem_ker_of_commute`,
  `Papers.«arxiv-2304.07252».pairedOp_mem_pairedKernel_of_mem`,
  `Papers.«arxiv-2304.07252».transposedPairedOp_mem_ker_of_mem`
- `Papers.«arxiv-2304.07252».multiplicationOperator_mem_pairedKernel_iff`,
  `Papers.«arxiv-2304.07252».multiplicationOperator_mem_pairedKernel_iff_restricted`,
  `Papers.«arxiv-2304.07252».pairedOp_self_mem_pairedKernel`,
  `Papers.«arxiv-2304.07252».exists_pairedKernel_hankelKerSum_witness`

## Source correspondence

- Section 5, Toeplitz kernel invariance and near invariance (`main.tex` lines 628–664,
  `\label{eq:b2}`, `\label{eq:B4}`): `adjoint_hardyShift_eq_toeplitz_circleZBar`,
  `toeplitz_mem_ker_toeplitz_of_coanalytic`, `adjoint_hardyShift_mem_ker_toeplitz`,
  `IsNearlyBackwardShiftInvariant`, `diskFunction_zero_eq_zero_iff_mem_ker_hankel_circleZBar`,
  `toeplitz_mem_ker_toeplitz_of_mem_ker_hankel`,
  `toeplitz_circleZBar_mem_ker_toeplitz_of_mem_ker_hankel`,
  `isNearlyBackwardShiftInvariant_ker_toeplitz`, `mem_ker_of_commute`.
- Proposition 5.1 (lines 666–671): `pairedOp_mem_pairedKernel_of_mem`,
  `transposedPairedOp_mem_ker_of_mem`.
- Proposition 5.2 (lines 676–697): `multiplicationOperator_mem_pairedKernel_iff`,
  `multiplicationOperator_mem_pairedKernel_iff_restricted`.
- Proposition 5.3 (lines 703–709): `pairedOp_self_mem_pairedKernel`,
  `exists_pairedKernel_hankelKerSum_witness`.
-/

public section
noncomputable section

open MeasureTheory Submodule
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_07252

/-! ### Invariance and near invariance of Toeplitz kernels -/

/-- The unilateral backward shift $S^\dagger$ on $H^2(\mathbb{T})$ equals the Toeplitz operator
$T_{\bar z}$. -/
theorem adjoint_hardyShift_eq_toeplitz_circleZBar :
    ContinuousLinearMap.adjoint TauCeti.hardyShift = TauCeti.toeplitz circleZBar := by
  rw [TauCeti.hardyShift_def, TauCeti.adjoint_toeplitz, ← circleZ_def, star_circleZ]

/-- For coanalytic $\varphi, \eta \in \overline{H^\infty(\mathbb{T})}$, the Toeplitz kernel
$\ker T_\varphi$ is invariant under $T_\eta$. -/
theorem toeplitz_mem_ker_toeplitz_of_coanalytic {φ η : CircleLinf}
    (hφ : φ ∈ coanalyticMultiplierAlgebra) (hη : η ∈ coanalyticMultiplierAlgebra)
    {f : TauCeti.HardySpace}
    (hf : f ∈ LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) :
    TauCeti.toeplitz η f ∈
      LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢
  have h1 := TauCeti.toeplitz_comp_of_coanalytic φ η
    ((TauCeti.mem_hardyMultiplierAlgebra_iff (star φ)).mp
      ((mem_coanalyticMultiplierAlgebra_iff φ).mp hφ))
  have h2 := TauCeti.toeplitz_comp_of_coanalytic η φ
    ((TauCeti.mem_hardyMultiplierAlgebra_iff (star η)).mp
      ((mem_coanalyticMultiplierAlgebra_iff η).mp hη))
  have hcomm : TauCeti.toeplitz φ (TauCeti.toeplitz η f) =
      TauCeti.toeplitz η (TauCeti.toeplitz φ f) :=
    DFunLike.congr_fun (h1.trans ((congrArg TauCeti.toeplitz (mul_comm φ η)).trans h2.symm)) f
  rw [hcomm, hf, map_zero]

/-- When $\varphi \in \overline{H^\infty(\mathbb{T})}$, the Toeplitz kernel $\ker T_\varphi$ is
invariant under the backward shift $S^\dagger = T_{\bar z}$. -/
theorem adjoint_hardyShift_mem_ker_toeplitz {φ : CircleLinf}
    (hφ : φ ∈ coanalyticMultiplierAlgebra) {f : TauCeti.HardySpace}
    (hf : f ∈ LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) :
    ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈
      LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
  rw [adjoint_hardyShift_eq_toeplitz_circleZBar]
  exact toeplitz_mem_ker_toeplitz_of_coanalytic hφ circleZBar_mem_coanalyticMultiplierAlgebra hf

/-- A subspace $M \subseteq H^2(\mathbb{T})$ is *nearly $S^\dagger$-invariant* if every $f \in M$
vanishing at the origin satisfies $S^\dagger f \in M$. -/
def IsNearlyBackwardShiftInvariant (M : Submodule ℂ TauCeti.HardySpace) : Prop :=
  ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M

/-- Explicit definition of `IsNearlyBackwardShiftInvariant`. -/
theorem isNearlyBackwardShiftInvariant_def (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔
      ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M := by
  rfl

@[simp, grind =] theorem isNearlyBackwardShiftInvariant_iff
    (M : Submodule ℂ TauCeti.HardySpace) :
    IsNearlyBackwardShiftInvariant M ↔
      ∀ f ∈ M, f.diskFunction 0 = 0 → ContinuousLinearMap.adjoint TauCeti.hardyShift f ∈ M := by
  rfl

/-- A Hardy function $f \in H^2(\mathbb{T})$ satisfies $f(0) = 0$ if and only if $f$ lies in the
kernel of the Hankel operator $H_{\bar z}$. -/
theorem diskFunction_zero_eq_zero_iff_mem_ker_hankel_circleZBar (f : TauCeti.HardySpace) :
    f.diskFunction 0 = 0 ↔
      f ∈ LinearMap.ker
        (TauCeti.hankel circleZBar : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ) := by
  rw [TauCeti.HardySpace.diskFunction_apply_zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hcoord (n : ℕ) :
      TauCeti.negativeHardyBasis.repr (TauCeti.hankel circleZBar f) n =
        fourierCoeff (f : CircleL2) (-(n : ℤ)) := by
    rw [TauCeti.negativeHardyBasis_repr, TauCeti.coe_hankel_apply, ← hardyProj_def,
      ← cohardyProj_apply_eq_sub, fourierCoeff_cohardyProj,
      ite_eq_left (by omega : -(n : ℤ) - 1 < 0), circleZBar_def,
      TauCeti.fourierCoeff_fourierLp_smul]
    congr 1
    omega
  constructor
  · intro hf0
    apply TauCeti.negativeHardyBasis.repr.injective
    rw [map_zero]
    apply lp.ext; funext n
    rw [lp.coeFn_zero, Pi.zero_apply, hcoord]
    cases n with
    | zero => simpa using hf0
    | succ k => exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by omega)
  · intro hhank
    have h0 := hcoord 0
    rwa [hhank, map_zero, lp.coeFn_zero, Pi.zero_apply, Nat.cast_zero, neg_zero, eq_comm] at h0

/-- Every Toeplitz kernel $\ker T_\varphi$ is nearly $T_\eta$-invariant for any coanalytic symbol
$\eta \in \overline{H^\infty(\mathbb{T})}$: if $f \in \ker T_\varphi \cap \ker H_\eta$, then
$T_\eta f \in \ker T_\varphi$. -/
theorem toeplitz_mem_ker_toeplitz_of_mem_ker_hankel (φ : CircleLinf) {η : CircleLinf}
    (hη : η ∈ coanalyticMultiplierAlgebra) {f : TauCeti.HardySpace}
    (hf : f ∈ LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) ⊓
      LinearMap.ker (TauCeti.hankel η : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ)) :
    TauCeti.toeplitz η f ∈
      LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe] at hf
  rcases hf with ⟨hfφ, hfη⟩
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hsemi := DFunLike.congr_fun (TauCeti.toeplitz_comp_sub_toeplitz φ η) f
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply, hfη, map_zero, neg_zero,
    sub_eq_zero] at hsemi
  have hco := DFunLike.congr_fun (TauCeti.toeplitz_comp_of_coanalytic η φ
    ((TauCeti.mem_hardyMultiplierAlgebra_iff (star η)).mp
      ((mem_coanalyticMultiplierAlgebra_iff η).mp hη))) f
  rw [hsemi, mul_comm φ η, ← hco, ContinuousLinearMap.comp_apply, hfφ, map_zero]

/-- Specialization of `toeplitz_mem_ker_toeplitz_of_mem_ker_hankel` to $\eta = \bar z$:
$f \in \ker T_\varphi \cap \ker H_{\bar z}$ implies $T_{\bar z} f \in \ker T_\varphi$. -/
theorem toeplitz_circleZBar_mem_ker_toeplitz_of_mem_ker_hankel (φ : CircleLinf)
    {f : TauCeti.HardySpace}
    (hf : f ∈ LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) ⊓
      LinearMap.ker
        (TauCeti.hankel circleZBar : TauCeti.HardySpace →ₗ[ℂ] ↥TauCeti.hardySubmoduleᗮ)) :
    TauCeti.toeplitz circleZBar f ∈
      LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) :=
  toeplitz_mem_ker_toeplitz_of_mem_ker_hankel φ circleZBar_mem_coanalyticMultiplierAlgebra hf

/-- Every Toeplitz kernel $\ker T_\varphi \subseteq H^2(\mathbb{T})$ is nearly
$S^\dagger$-invariant. -/
theorem isNearlyBackwardShiftInvariant_ker_toeplitz (φ : CircleLinf) :
    IsNearlyBackwardShiftInvariant
      (LinearMap.ker (TauCeti.toeplitz φ : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) := by
  rw [isNearlyBackwardShiftInvariant_iff]
  intro f hf hf0
  rw [adjoint_hardyShift_eq_toeplitz_circleZBar]
  exact toeplitz_circleZBar_mem_ker_toeplitz_of_mem_ker_hankel φ
    ⟨hf, (diskFunction_zero_eq_zero_iff_mem_ker_hankel_circleZBar f).mp hf0⟩

/-! ### Invariance and near invariance of paired kernels -/

/-- If two bounded linear operators $A$ and $B$ commute, then $\ker A$ is invariant under $B$. -/
theorem mem_ker_of_commute {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A B : X →L[ℂ] X} (hAB : Commute A B) {x : X} (hx : x ∈ LinearMap.ker (A : X →ₗ[ℂ] X)) :
    B x ∈ LinearMap.ker (A : X →ₗ[ℂ] X) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
  have h := DFunLike.congr_fun hAB.eq x
  simp only [mul_apply_eq_comp] at h
  rw [h, hx, map_zero]

/-- When $a, a' \in H^\infty(\mathbb{T})$ and $b, b' \in \overline{H^\infty(\mathbb{T})}$, the
paired kernel $\ker S_{a,b}$ is invariant under $S_{a',b'}$. -/
theorem pairedOp_mem_pairedKernel_of_mem {a b a' b' : CircleLinf}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (ha' : a' ∈ TauCeti.hardyMultiplierAlgebra)
    (hb : b ∈ coanalyticMultiplierAlgebra) (hb' : b' ∈ coanalyticMultiplierAlgebra)
    {f : CircleL2} (hf : f ∈ pairedKernel a b) :
    pairedOp a' b' f ∈ pairedKernel a b := by
  rw [pairedKernel_def] at hf ⊢
  exact mem_ker_of_commute (commute_pairedOp_of_mem ha ha' hb hb') hf

/-- When $a, a' \in \overline{H^\infty(\mathbb{T})}$ and $b, b' \in H^\infty(\mathbb{T})$, the
kernel $\ker \Sigma_{a,b}$ is invariant under $\Sigma_{a',b'}$. -/
theorem transposedPairedOp_mem_ker_of_mem {a b a' b' : CircleLinf}
    (ha : a ∈ coanalyticMultiplierAlgebra) (ha' : a' ∈ coanalyticMultiplierAlgebra)
    (hb : b ∈ TauCeti.hardyMultiplierAlgebra) (hb' : b' ∈ TauCeti.hardyMultiplierAlgebra)
    {f : CircleL2}
    (hf : f ∈ LinearMap.ker (transposedPairedOp a b : CircleL2 →ₗ[ℂ] CircleL2)) :
    transposedPairedOp a' b' f ∈
      LinearMap.ker (transposedPairedOp a b : CircleL2 →ₗ[ℂ] CircleL2) :=
  mem_ker_of_commute (commute_transposedPairedOp_of_mem ha ha' hb hb') hf

/-- For a nondegenerate pair $\{a, b\}$ and $f \in \ker_{a,b}$, the product $\eta f$ remains in
$\ker_{a,b}$ if and only if $f \in \ker H_\eta \oplus \ker \tilde H_\eta$. -/
theorem multiplicationOperator_mem_pairedKernel_iff (η : CircleLinf) {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) {f : CircleL2} (hf : f ∈ pairedKernel a b) :
    Lp.multiplicationOperator η f ∈ pairedKernel a b ↔ f ∈ hankelKerSum η := by
  have hf0 : pairedOp a b f = 0 := (mem_pairedKernel_iff_pairedOp a b f).mp hf
  rw [mem_pairedKernel_iff_pairedOp,
    ← multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum η hab f, hf0, map_zero, eq_comm]

/-- Explicit restricted-Hankel formulation of `multiplicationOperator_mem_pairedKernel_iff`:
for nondegenerate $\{a, b\}$ and $f \in \ker_{a,b}$, $\eta f \in \ker_{a,b}$ holds iff
$H_\eta|_{H^2}(P^+ f) = 0$ and $\tilde H_\eta|_{\overline{H^2_0}}(P^- f) = 0$. -/
theorem multiplicationOperator_mem_pairedKernel_iff_restricted (η : CircleLinf)
    {a b : CircleLinf} (hab : IsNondegeneratePair a b) {f : CircleL2}
    (hf : f ∈ pairedKernel a b) :
    Lp.multiplicationOperator η f ∈ pairedKernel a b ↔
      TauCeti.hankel η (TauCeti.hardySubmodule.orthogonalProjectionOnto f) = 0 ∧
        restrictedDualHankel η (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto f) = 0 := by
  rw [multiplicationOperator_mem_pairedKernel_iff η hab hf, mem_hankelKerSum_iff_restricted]

/-- Near-invariance of paired kernels under $S_{\eta,\eta}$: for any $\eta, a, b \in L^\infty$,
every $f \in \ker_{a,b} \cap (\ker H_\eta \oplus \ker \tilde H_\eta)$ satisfies
$S_{\eta,\eta} f \in \ker_{a,b}$. -/
theorem pairedOp_self_mem_pairedKernel (η : CircleLinf) {a b : CircleLinf} {f : CircleL2}
    (hf : f ∈ pairedKernel a b ⊓ hankelKerSum η) :
    pairedOp η η f ∈ pairedKernel a b := by
  rcases hf with ⟨hker, hhank⟩
  have hpos := ((mem_hankelKerSum_iff_hardyProj_mul_eq η f).mp hhank).symm
  have hneg := ((mem_hankelKerSum_iff_cohardyProj_mul_eq η f).mp hhank).symm
  have hca := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) a η) (hardyProj f)
  have hcb := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) b η) (cohardyProj f)
  simp only [mul_apply_eq_comp] at hca hcb
  rw [pairedOp_self, mem_pairedKernel_iff_pairedOp, pairedOp_apply, hpos, hneg, hca, hcb,
    ← map_add, ← pairedOp_apply, (mem_pairedKernel_iff_pairedOp a b f).mp hker, map_zero]

/-- Intended-domain non-vacuity witness for paired-kernel near-invariance: for the nondegenerate
pair $\{\bar z^3, 1\}$ and non-constant symbol $\eta = \bar z$, the nonzero vector
$f = e_1 - e_{-2}$ lies in $\ker_{\bar z^3, 1} \cap
(\ker H_{\bar z} \oplus \ker \tilde H_{\bar z})$ and satisfies
$S_{\bar z, \bar z} f \in \ker_{\bar z^3, 1}$, even though $M_{\bar z}$ does not commute globally
with $S_{\bar z^3, 1}$. -/
theorem exists_pairedKernel_hankelKerSum_witness :
    let a := circleZBar ^ 3
    let b : CircleLinf := 1
    let η := circleZBar
    IsNondegeneratePair a b ∧
      Lp.multiplicationOperator η ∘L pairedOp a b ≠ pairedOp a b ∘L Lp.multiplicationOperator η ∧
      ∃ f ∈ pairedKernel a b ⊓ hankelKerSum η,
        f ≠ 0 ∧ pairedOp η η f ∈ pairedKernel a b ∧ pairedOp η η f ≠ 0 := by
  have ha_unit : IsUnit (circleZBar ^ 3) := isUnit_circleZBar.pow 3
  have hab : IsNondegeneratePair (circleZBar ^ 3) 1 := by
    rw [isNondegeneratePair_iff]
    refine ⟨ae_ne_zero_of_isUnit ha_unit, ae_ne_zero_of_isUnit isUnit_one, ?_⟩
    set h : TauCeti.HardySpace := TauCeti.hardyBasis 0 - TauCeti.hardyBasis 3
    have hh_ne : h ≠ 0 := fun h0 ↦ by
      have hi : ⟪TauCeti.hardyBasis 0, h⟫_ℂ = 0 := by rw [h0, inner_zero_right]
      rw [inner_sub_right, orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 0,
        orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal 0 3, ite_eq_left rfl,
        ite_eq_right (by omega), sub_zero] at hi
      exact one_ne_zero hi
    have hz3 : circleZ ^ 3 = fourierLp (T := 1) ∞ 3 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul (circleZ * circleZ) circleZ, Lp.coeFn_mul circleZ circleZ,
        coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) ∞ 3] with t hm2 hm1 h1 h3
      have hpow : circleZ ^ 3 = circleZ * circleZ * circleZ := by ring
      rw [hpow, hm2, Pi.mul_apply, hm1, Pi.mul_apply, circleZ_def, h1, h3, ← fourier_add,
        ← fourier_add]
      rfl
    have hcoe : (h : CircleL2) = linftyToL2 ((circleZ ^ 3) * (circleZBar ^ 3 - 1)) := by
      have hprod : (circleZ ^ 3) * (circleZBar ^ 3 - 1) = 1 - circleZ ^ 3 := by
        rw [mul_sub, mul_one, ← mul_pow, circleZ_mul_circleZBar, one_pow]
      rw [hprod, map_sub, linftyToL2_one, hz3, linftyToL2_fourierLp, Submodule.coe_sub,
        TauCeti.coe_hardyBasis, TauCeti.coe_hardyBasis, Nat.cast_zero]
      rfl
    filter_upwards [TauCeti.HardySpace.ae_ne_zero hh_ne,
      coeFn_linftyToL2 ((circleZ ^ 3) * (circleZBar ^ 3 - 1)),
      Lp.coeFn_mul (circleZ ^ 3) (circleZBar ^ 3 - 1)] with t ht hlinf hmul h0
    rw [hcoe, hlinf, hmul, Pi.mul_apply, h0, mul_zero] at ht
    exact ht rfl
  have hnot_comm :
      Lp.multiplicationOperator circleZBar ∘L pairedOp (circleZBar ^ 3) 1 ≠
        pairedOp (circleZBar ^ 3) 1 ∘L Lp.multiplicationOperator circleZBar := by
    rw [ne_eq, multiplicationOperator_comp_pairedOp_eq_iff circleZBar hab]
    rintro ⟨c, hc⟩
    have hmem : circleZBar ∈ TauCeti.hardyMultiplierAlgebra :=
      hc ▸ TauCeti.hardyMultiplierAlgebra.algebraMap_mem c
    rw [circleZBar_def, TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff] at hmem
    omega
  set f : CircleL2 := fourierBasis (T := 1) 1 - fourierBasis (T := 1) (-2)
  have he1 : fourierBasis (T := 1) 1 ∈ TauCeti.hardySubmodule :=
    TauCeti.fourierBasis_mem_hardySubmodule 1
  have hem2 : fourierBasis (T := 1) (-2) ∈ TauCeti.hardySubmoduleᗮ := by
    simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 1
  have hmul_zbar (k : ℤ) :
      Lp.multiplicationOperator circleZBar (fourierBasis (T := 1) k) =
        fourierBasis (T := 1) (-1 + k) := by
    rw [circleZBar_def, Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis]
  have hPpos : hardyProj f = fourierBasis (T := 1) 1 := by
    change hardyProj (fourierBasis (T := 1) 1 - fourierBasis (T := 1) (-2)) = _
    rw [sub_eq_add_neg]
    exact hardyProj_add_eq_left he1 (Submodule.neg_mem _ hem2)
  have hPneg : cohardyProj f = -fourierBasis (T := 1) (-2) := by
    change cohardyProj (fourierBasis (T := 1) 1 - fourierBasis (T := 1) (-2)) = _
    rw [sub_eq_add_neg]
    exact cohardyProj_add_eq_right he1 (Submodule.neg_mem _ hem2)
  have hf_ker : f ∈ pairedKernel (circleZBar ^ 3) 1 := by
    rw [mem_pairedKernel_iff, hPpos, hPneg]
    have hpow : circleZBar ^ 3 = circleZBar * (circleZBar * circleZBar) := by ring
    have ha1 : Lp.multiplicationOperator (circleZBar ^ 3) (fourierBasis (T := 1) 1) =
        fourierBasis (T := 1) (-2) := by
      rw [hpow, ← Lp.multiplicationOperator_comp_multiplicationOperator,
        ← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hmul_zbar, hmul_zbar, hmul_zbar]
      norm_num
    have hb1 : Lp.multiplicationOperator 1 (-fourierBasis (T := 1) (-2)) =
        -fourierBasis (T := 1) (-2) := by
      rw [← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap, one_smul,
        ContinuousLinearMap.id_apply]
    rw [ha1, hb1, add_neg_cancel]
  have hf_hank : f ∈ hankelKerSum circleZBar := by
    rw [mem_hankelKerSum_iff_mem_submodules, hPpos, hPneg, hmul_zbar, map_neg, hmul_zbar]
    refine ⟨?_, Submodule.neg_mem _ ?_⟩
    · simpa using TauCeti.fourierBasis_mem_hardySubmodule 0
    · simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 2
  have hf_ne : f ≠ 0 := by
    intro h0
    have hp0 : hardyProj f = 0 := by rw [h0, map_zero]
    rw [hPpos] at hp0
    have hn1 : ‖fourierBasis (T := 1) 1‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 1
    rw [hp0, norm_zero] at hn1
    exact zero_ne_one hn1
  have hSf_ne : pairedOp circleZBar circleZBar f ≠ 0 := by
    rw [pairedOp_self]
    change Lp.multiplicationOperator circleZBar
      (fourierBasis (T := 1) 1 - fourierBasis (T := 1) (-2)) ≠ 0
    rw [map_sub, hmul_zbar, hmul_zbar]
    have he0 : fourierBasis (T := 1) (-1 + 1) ∈ TauCeti.hardySubmodule := by
      simpa using TauCeti.fourierBasis_mem_hardySubmodule 0
    have hem3 : fourierBasis (T := 1) (-1 + -2) ∈ TauCeti.hardySubmoduleᗮ := by
      simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 2
    intro h0
    have hp := congrArg hardyProj h0
    rw [sub_eq_add_neg, hardyProj_add_eq_left he0 (Submodule.neg_mem _ hem3), map_zero] at hp
    have hn0 : ‖fourierBasis (T := 1) (-1 + 1)‖ = 1 :=
      (fourierBasis (T := 1)).orthonormal.1 (-1 + 1)
    rw [hp, norm_zero] at hn0
    exact zero_ne_one hn0
  exact ⟨hab, hnot_comm, f, ⟨hf_ker, hf_hank⟩, hf_ne,
    pairedOp_self_mem_pairedKernel circleZBar ⟨hf_ker, hf_hank⟩, hSf_ne⟩

end Papers.arxiv_2304_07252
