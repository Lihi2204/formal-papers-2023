module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.ExactMomentReduction
public import Papers.arxiv_2308_02733.ClosureBracketSpecializations
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Exact Moment Reproduction of $\Gamma_{m_0}$ (Section 5 Remark 1)

Formalizes Section 5 Remark 1 and low-order moment reproductions ($m_0 = 1, 2$) for the reduced
Scovel-Weinstein map $\Gamma_{m_0}$ from J. W. Burby, *"Variable-moment fluid closures with
Hamiltonian structure"* (`arXiv:2308.02733v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».momentumMonomialPhaseFunc`,
  `Papers.«arxiv-2308.02733».extendedMomentField`: smooth configuration-weighted momentum monomial
  test observables $\varphi(q)\,p_{i_1}\dots p_{i_k}$ and extended fluid moment families.
* `Papers.«arxiv-2308.02733».gammaMomentMap_test_momentumMonomial`,
  `Papers.«arxiv-2308.02733».exists_gammaMomentMap_reproducing_moments`: exact binomial moment
  reproduction for $\Gamma_{m_0}$ (Remark 1 / Eq. `\eqref{f_ansatz_basic}`).
* `Papers.«arxiv-2308.02733».gammaMomentMap_m1_momentum_and_flux`,
  `Papers.«arxiv-2308.02733».gammaMomentMap_m2_moments_and_thirdMomentClosure`: explicit
  low-order moment and closure formulas for $m_0 = 1$ (lines 552–554) and $m_0 = 2$
  (lines 579–580 and Eq. `\eqref{2o_four}` / `\eqref{f_ansatz_basic}` line 591).

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 475–477, 552–555, 579–594): Remark 1 exact
  moment reproduction, $m_0 = 1$ momentum density and flux closure, and $m_0 = 2$ raw moments and
  degree-3 fluid moment closure $\mathcal{T}$.

## Formalization notes

None in Section 5, lines 475–477, 552–555, 579–594.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem configGrad_eq {N : ℕ} (ψ : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    configGrad ψ q i = spatialPartial i ψ q := rfl
private theorem binomialRawMoment_eq {N : ℕ} (u : Fin N → ℝ) (μ : ∀ m, (Fin m → Fin N) → ℝ)
    (k : ℕ) (idx : Fin k → Fin N) : binomialRawMoment u μ k idx = ∑ ℓ ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ ℓ * (Nat.choose k ℓ : ℝ) * symmVecPowerProd u k ℓ (μ (k - ℓ)) idx := rfl
private theorem binomialCenteredMoment_eq {N : ℕ} (u : Fin N → ℝ) (M : ∀ m, (Fin m → Fin N) → ℝ)
    (k : ℕ) (idx : Fin k → Fin N) : binomialCenteredMoment u M k idx = ∑ ℓ ∈ Finset.range (k + 1),
      (Nat.choose k ℓ : ℝ) * symmVecPowerProd u k ℓ (M (k - ℓ)) idx := rfl

private theorem contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-! ### Section 5 Remark 1: Exact Moment Reproduction of $\Gamma_{m_0}$ -/

/-- Test phase-space observable $\varphi(q)\,p_{i_1}\dots p_{i_k} \in C(P)$. -/
def momentumMonomialPhaseFunc {N : ℕ} (k : ℕ) (idx : Fin k → Fin N)
    (φ : ConfigSpaceFunc N) : PhaseSpaceFunc N :=
  PhaseSpaceFunc.ofContDiff (fun z ↦ φ z.1 * monomialP k idx z)
    ((φ.smooth.comp contDiff_fst).mul (contDiff_monomialP k idx))

@[simp] theorem momentumMonomialPhaseFunc_apply {N : ℕ} (k : ℕ) (idx : Fin k → Fin N)
    (φ : ConfigSpaceFunc N) (z : PhaseSpace N) :
    momentumMonomialPhaseFunc k idx φ z = φ z.1 * ∏ a : Fin k, z.2 (idx a) := by
  rw [momentumMonomialPhaseFunc, PhaseSpaceFunc.ofContDiff_apply, monomialP_apply]

/-- Extended moment family equal to `n_fun` in degree $0$, `μ_vec` for
$1 \le d \le m_0$, and $0$ for $d > m_0$. -/
def extendedMomentField {N : ℕ} (m₀ : ℕ) (n_fun : ScalarField N)
    (μ_vec : FluidMomentVec N 1 m₀) : ∀ m, TensorField N m
  | 0, _, q => n_fun q
  | m + 1, idx, q => if h : m + 1 ≤ m₀ then
      (μ_vec ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, h⟩⟩).val idx q else 0

@[simp] theorem extendedMomentField_zero {N : ℕ} (m₀ : ℕ) (n_fun : ScalarField N)
    (μ_vec : FluidMomentVec N 1 m₀) (idx : Fin 0 → Fin N) (q : ConfigSpace N) :
    extendedMomentField m₀ n_fun μ_vec 0 idx q = n_fun q := by rfl

@[simp] theorem extendedMomentField_succ_of_le {N : ℕ} {m₀ m : ℕ} (hm : m + 1 ≤ m₀)
    (n_fun : ScalarField N) (μ_vec : FluidMomentVec N 1 m₀) (idx : Fin (m + 1) → Fin N)
    (q : ConfigSpace N) : extendedMomentField m₀ n_fun μ_vec (m + 1) idx q =
      (μ_vec ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hm⟩⟩).val idx q := by
  simp [extendedMomentField, hm]

@[simp] theorem extendedMomentField_succ_of_gt {N : ℕ} {m₀ m : ℕ} (hm : m₀ < m + 1)
    (n_fun : ScalarField N) (μ_vec : FluidMomentVec N 1 m₀) (idx : Fin (m + 1) → Fin N)
    (q : ConfigSpace N) : extendedMomentField m₀ n_fun μ_vec (m + 1) idx q = 0 := by
  simp [extendedMomentField, Nat.not_le.mpr hm]

private theorem extendedMomentField_eq_zero {N : ℕ} (m₀ : ℕ) (n_fun : ScalarField N)
    (μ_vec : FluidMomentVec N 1 m₀) {m : ℕ} (hm : m = 0) (idx : Fin m → Fin N)
    (q : ConfigSpace N) : extendedMomentField m₀ n_fun μ_vec m idx q = n_fun q := by subst m; rfl

private theorem extendedMomentField_eq_succ {N : ℕ} {m₀ d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ m₀)
    (n_fun : ScalarField N) (μ_vec : FluidMomentVec N 1 m₀) {m : ℕ} (hm : m = d)
    (idx : Fin m → Fin N) (q : ConfigSpace N) : extendedMomentField m₀ n_fun μ_vec m idx q =
      (μ_vec ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd2⟩⟩).val (idx ∘ Fin.cast hm.symm) q := by
  subst m; rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m', rfl⟩
  rw [extendedMomentField_succ_of_le hd2]; rfl

private theorem extendedMomentField_eq_zero_of_gt {N : ℕ} {m₀ d : ℕ} (hd : m₀ < d)
    (n_fun : ScalarField N) (μ_vec : FluidMomentVec N 1 m₀) {m : ℕ} (hm : m = d)
    (idx : Fin m → Fin N) (q : ConfigSpace N) : extendedMomentField m₀ n_fun μ_vec m idx q = 0 := by
  subst m; rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨m', rfl⟩
  exact extendedMomentField_succ_of_gt hd n_fun μ_vec idx q

/-- Iterated momentum partials factor out configuration-space multipliers $\varphi(q)$. -/
theorem momIteratedPartial_config_mul {N : ℕ} (φ : ConfigSpaceFunc N) :
    ∀ (m : ℕ) {f : PhaseSpace N → ℝ}, ContDiff ℝ ∞ f → ∀ (jdx : Fin m → Fin N)
      (z : PhaseSpace N), momIteratedPartial m (fun w ↦ φ w.1 * f w) jdx z =
        φ z.1 * momIteratedPartial m f jdx z
  | 0, _, _, _, _ => by rw [momIteratedPartial_zero, momIteratedPartial_zero]
  | m + 1, f, hf, jdx, z => by
      have hp : (fun w ↦ partialP (fun u ↦ φ u.1 * f u) w (jdx 0)) =
          fun w ↦ φ w.1 * partialP f w (jdx 0) := funext fun w ↦ by
        rw [partialP_eq, partialP_eq]
        have hzero : fderiv ℝ (fun u : PhaseSpace N ↦ (pullbackConfig φ : PhaseSpace N → ℝ) u)
            w (0, Pi.single (jdx 0) 1) = 0 := congrFun (partialP_pullbackConfig φ w) (jdx 0)
        change fderiv ℝ (fun u : PhaseSpace N ↦ (pullbackConfig φ : PhaseSpace N → ℝ) u * f u)
          w (0, Pi.single (jdx 0) 1) = _
        rw [fderiv_fun_mul ((pullbackConfig φ).differentiable w) (hf.differentiable (by simp) w),
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hzero, pullbackConfig_apply]
        ring
      rw [momIteratedPartial_succ, hp, momIteratedPartial_succ]
      exact momIteratedPartial_config_mul φ m (contDiff_fderiv_const hf (0, Pi.single (jdx 0) 1))
        (jdx ∘ Fin.succ) z

/-- Iterated momentum partials of order $m > k$ annihilate degree-$k$ momentum monomials. -/
theorem momIteratedPartial_monomialP_of_lt {N : ℕ} :
    ∀ (k m : ℕ) (_ : k < m) (idx : Fin k → Fin N) (jdx : Fin m → Fin N) (z : PhaseSpace N),
      momIteratedPartial m (monomialP k idx) jdx z = 0
  | _, 0, hkm, _, _, _ => by omega
  | 0, m + 1, _, idx, jdx, z => by
      rw [momIteratedPartial_succ, show (fun w ↦ partialP (monomialP 0 idx) w (jdx 0)) = 0 from
        funext fun w ↦ partialP_monomialP 0 idx w (jdx 0), momIteratedPartial_zero_fn]
  | k + 1, m + 1, hkm, idx, jdx, z => by
      rw [momIteratedPartial_succ, show (fun w ↦ partialP (monomialP (k + 1) idx) w (jdx 0)) =
        fun w ↦ ∑ r : Fin (k + 1), (if idx r = jdx 0 then (1 : ℝ) else 0) *
          monomialP k (idx ∘ r.succAbove) w from
          funext fun w ↦ partialP_monomialP (k + 1) idx w (jdx 0),
        momIteratedPartial_finset_sum Finset.univ m
          (fun r _ ↦ contDiff_const.mul (contDiff_monomialP k (idx ∘ Fin.succAbove r)))]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [momIteratedPartial_smul m _ (contDiff_monomialP k _),
          momIteratedPartial_monomialP_of_lt k m (Nat.lt_of_succ_lt_succ hkm), mul_zero]

private theorem sum_succ_symmVecPowerProd {N ℓ m : ℕ} (M : (Fin (m + 1) → Fin N) → ℝ)
    (u : Fin N → ℝ) (idx : Fin (ℓ + m + 1) → Fin N) :
    (∑ r : Fin (ℓ + m + 1), symmVecPowerProd u (ℓ + m) ℓ
        (fun j ↦ M (Fin.cons (idx r) (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ m).symm)))
        (idx ∘ Fin.succAbove r)) =
      ((ℓ + m + 1 : ℕ) : ℝ) * symmVecPowerProd u (ℓ + m + 1) ℓ
        (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ (m + 1)).symm)) idx := by
  have hℓ : ℓ ≤ ℓ + m := Nat.le_add_right ℓ m
  have hℓ1 : ℓ ≤ ℓ + m + 1 := Nat.le_add_right ℓ (m + 1)
  simp_rw [symmVecPowerProd_of_le u hℓ, symmVecPowerProd_of_le u hℓ1]
  rw [← Finset.mul_sum, mul_left_comm]
  have hk1 :
      ((ℓ + m + 1).factorial : ℝ) = ((ℓ + m + 1 : ℕ) : ℝ) * ((ℓ + m).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hk0 : ((ℓ + m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let p₀ : Fin (ℓ + m + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
  have h0 (r : Fin (ℓ + m + 1)) : r.cycleRange.symm 0 = r :=
    r.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_self r).symm
  let eFun (r : Fin (ℓ + m + 1)) (τ : Equiv.Perm (Fin (ℓ + m))) : Equiv.Perm (Fin (ℓ + m + 1)) :=
    r.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ) * p₀.cycleRange
  have hα0 (r : Fin (ℓ + m + 1)) (τ : Equiv.Perm (Fin (ℓ + m))) : eFun r τ p₀ = r := by
    change r.cycleRange.symm (Equiv.Perm.decomposeFin.symm (0, τ) (p₀.cycleRange p₀)) = r
    rw [Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero, h0]
  let ePerm : Fin (ℓ + m + 1) × Equiv.Perm (Fin (ℓ + m)) ≃ Equiv.Perm (Fin (ℓ + m + 1)) :=
    { toFun := fun ⟨r, τ⟩ ↦ eFun r τ
      invFun := fun σ ↦
        (σ p₀, (Equiv.Perm.decomposeFin ((σ p₀).cycleRange * σ * p₀.cycleRange.symm)).2)
      left_inv := fun ⟨r, τ⟩ ↦ by
        have hp : r.cycleRange * eFun r τ * p₀.cycleRange.symm =
            Equiv.Perm.decomposeFin.symm (0, τ) := by ext x; simp [eFun, Equiv.Perm.mul_apply]
        dsimp only; rw [hα0, hp, Equiv.apply_symm_apply Equiv.Perm.decomposeFin]
      right_inv := fun σ ↦ by
        dsimp only; set π := (σ p₀).cycleRange * σ * p₀.cycleRange.symm
        have hπ0 : (Equiv.Perm.decomposeFin π).1 = 0 := by
          rw [← Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin π).1
            (Equiv.Perm.decomposeFin π).2, Prod.mk.eta, Equiv.symm_apply_apply]
          simp [π, Equiv.Perm.mul_apply]
        dsimp only [eFun]
        rw [← (Prod.ext hπ0 rfl : Equiv.Perm.decomposeFin π = (0, (Equiv.Perm.decomposeFin π).2)),
          Equiv.symm_apply_apply Equiv.Perm.decomposeFin]
        ext x; simp [π, Equiv.Perm.mul_apply] }
  have hα_succ (r : Fin (ℓ + m + 1)) (τ : Equiv.Perm (Fin (ℓ + m))) (x : Fin (ℓ + m)) :
      ePerm (r, τ) (p₀.succAbove x) = r.succAbove (τ x) := by
    change r.cycleRange.symm
      (Equiv.Perm.decomposeFin.symm (0, τ) (p₀.cycleRange (p₀.succAbove x))) = _
    rw [Fin.cycleRange_succAbove, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, r.cycleRange.symm_apply_eq.mpr (Fin.cycleRange_succAbove r (τ x)).symm]
  have hcast_le (i : Fin ℓ) : p₀.succAbove (Fin.castLE hℓ i) = Fin.castLE hℓ1 i := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (show (Fin.castLE hℓ i).castSucc < p₀ from i.isLt)]; rfl
  have hge (s : Fin m) : p₀.succAbove (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ
        (Fin.cast (Nat.add_sub_cancel_left ℓ m).symm s))) = Fin.cast (Nat.add_sub_of_le hℓ1)
      (Fin.natAdd ℓ (Fin.cast (Nat.add_sub_cancel_left ℓ (m + 1)).symm s.succ)) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (by simp [p₀, Fin.le_iff_val_le_val])]
    exact Fin.ext (by simp [Nat.add_assoc])
  have hperm : (∑ r : Fin (ℓ + m + 1), ∑ τ : Equiv.Perm (Fin (ℓ + m)),
        (∏ i : Fin ℓ, u (idx (r.succAbove (τ (Fin.castLE hℓ i))))) *
          M (Fin.cons (idx r) ((fun j : Fin ((ℓ + m) - ℓ) ↦ idx (r.succAbove
            (τ (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j))))) ∘
            Fin.cast (Nat.add_sub_cancel_left ℓ m).symm))) =
        ∑ σ : Equiv.Perm (Fin (ℓ + m + 1)), (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ1 i)))) *
          M ((fun j : Fin ((ℓ + m + 1) - ℓ) ↦ idx (σ (Fin.cast (Nat.add_sub_of_le hℓ1)
            (Fin.natAdd ℓ j)))) ∘ Fin.cast (Nat.add_sub_cancel_left ℓ (m + 1)).symm) := by
    rw [← Equiv.sum_comp ePerm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ by rw [← hcast_le i, hα_succ]) (congrArg M ?_)
    funext a; refine Fin.cases ?_ ?_ a
    · simp only [Fin.cons_zero, Function.comp_apply]
      rw [show Fin.cast (Nat.add_sub_of_le hℓ1) (Fin.natAdd ℓ (Fin.cast
        (Nat.add_sub_cancel_left ℓ (m + 1)).symm 0)) = p₀ from Fin.ext (by simp [p₀]),
        show (ePerm (r, τ)) p₀ = r from hα0 r τ]
    · intro s; simp only [Fin.cons_succ, Function.comp_apply]; rw [← hge s, hα_succ]
  dsimp only [Function.comp_apply]; rw [hperm, hk1]; field_simp

private theorem contraction_momIteratedPartial_monomialP_add {N : ℕ} :
    ∀ (m ℓ : ℕ) (M : (Fin m → Fin N) → ℝ) (u : Fin N → ℝ) (idx : Fin (ℓ + m) → Fin N)
      (q : ConfigSpace N),
      ∑ jdx : Fin m → Fin N, M jdx * momIteratedPartial m (monomialP (ℓ + m) idx) jdx (q, -u) =
        (m.factorial : ℝ) * (-1 : ℝ) ^ ℓ * (Nat.choose (ℓ + m) ℓ : ℝ) * symmVecPowerProd u
          (ℓ + m) ℓ (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ m).symm)) idx
  | 0, ℓ, M, u, idx, q => by
      have hsym :
          symmVecPowerProd u ℓ ℓ
            (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ 0).symm)) idx =
          (∏ a : Fin ℓ, u (idx a)) * M default := by
        rw [symmVecPowerProd_of_le u le_rfl]
        have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
        simp_rw [show ∀ σ : Equiv.Perm (Fin ℓ), (∏ i : Fin ℓ, u (idx (σ (Fin.castLE le_rfl i)))) *
              M ((fun j : Fin (ℓ - ℓ) ↦ idx (σ (Fin.cast (Nat.add_sub_of_le le_rfl)
                (Fin.natAdd ℓ j)))) ∘ Fin.cast (Nat.add_sub_cancel_left ℓ 0).symm) =
            (∏ a : Fin ℓ, u (idx a)) * M default from fun σ ↦ congrArg₂ (· * ·)
          (Equiv.prod_comp σ (fun a ↦ u (idx a))) (congrArg M (Subsingleton.elim _ default)),
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [Fintype.sum_unique, momIteratedPartial_zero, monomialP_apply]
      simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.choose_self, mul_one,
        Pi.neg_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [hsym]; ring
  | m + 1, ℓ, M, u, idx, q => by
      have hstep (x : Fin N) (j' : Fin m → Fin N) :
          momIteratedPartial (m + 1) (monomialP (ℓ + m + 1) idx) (Fin.cons x j') (q, -u) =
            ∑ r : Fin (ℓ + m + 1), (if idx r = x then (1 : ℝ) else 0) *
              momIteratedPartial m (monomialP (ℓ + m) (idx ∘ Fin.succAbove r)) j' (q, -u) := by
        rw [momIteratedPartial_succ, Fin.cons_zero, show (fun w ↦ partialP (monomialP (ℓ + m + 1)
              idx) w x) = fun w ↦ ∑ r : Fin (ℓ + m + 1), (if idx r = x then (1 : ℝ) else 0) *
              monomialP (ℓ + m) (idx ∘ r.succAbove) w from
            funext fun w ↦ partialP_monomialP (ℓ + m + 1) idx w x,
          momIteratedPartial_finset_sum Finset.univ m
            (fun r _ ↦ contDiff_const.mul (contDiff_monomialP (ℓ + m) _))]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [momIteratedPartial_smul m _ (contDiff_monomialP (ℓ + m) _)]; rfl
      have hsplit : (∑ jdx : Fin (m + 1) → Fin N,
          M jdx * momIteratedPartial (m + 1) (monomialP (ℓ + (m + 1)) idx) jdx (q, -u)) =
          ∑ r : Fin (ℓ + m + 1), ∑ j' : Fin m → Fin N, M (Fin.cons (idx r) j') *
            momIteratedPartial m (monomialP (ℓ + m) (idx ∘ Fin.succAbove r)) j' (q, -u) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ Fin N)), Fintype.sum_prod_type]
        change ∑ x : Fin N, ∑ j' : Fin m → Fin N, M (Fin.cons x j') *
          momIteratedPartial (m + 1) (monomialP (ℓ + m + 1) idx) (Fin.cons x j') (q, -u) = _
        simp_rw [hstep, Finset.mul_sum,
          Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Fin N)))]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hIH (r : Fin (ℓ + m + 1)) := contraction_momIteratedPartial_monomialP_add m ℓ
        (fun j' ↦ M (Fin.cons (idx r) j')) u (idx ∘ Fin.succAbove r) q
      rw [hsplit]; simp_rw [hIH, ← Finset.mul_sum, sum_succ_symmVecPowerProd M u idx]
      have hchoose : ((ℓ + m + 1 : ℕ) : ℝ) * (Nat.choose (ℓ + m) ℓ : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose (ℓ + (m + 1)) ℓ : ℝ) := by
        exact_mod_cast (show (ℓ + m + 1) * Nat.choose (ℓ + m) ℓ =
          (m + 1) * Nat.choose (ℓ + m + 1) ℓ by
            have h1 := Nat.choose_mul_succ_eq (ℓ + m) ℓ
            rw [show ℓ + m + 1 - ℓ = m + 1 by omega] at h1; linarith)
      have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      linear_combination
        (m.factorial : ℝ) * (-1 : ℝ) ^ ℓ * symmVecPowerProd u (ℓ + (m + 1)) ℓ
          (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ (m + 1)).symm)) idx * hchoose +
        (-1 : ℝ) ^ ℓ * (Nat.choose (ℓ + (m + 1)) ℓ : ℝ) * symmVecPowerProd u (ℓ + (m + 1)) ℓ
          (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ (m + 1)).symm)) idx * hm1.symm

private theorem contraction_momIteratedPartial_monomialP {N : ℕ} (m k : ℕ) (hm : m ≤ k)
    (M : (Fin m → Fin N) → ℝ) (u : Fin N → ℝ) (idx : Fin k → Fin N) (q : ConfigSpace N) :
    ∑ jdx : Fin m → Fin N, M jdx * momIteratedPartial m (monomialP k idx) jdx (q, -u) =
      (m.factorial : ℝ) * (-1 : ℝ) ^ (k - m) * (Nat.choose k (k - m) : ℝ) * symmVecPowerProd u
        k (k - m) (fun j ↦ M (j ∘ Fin.cast (Nat.sub_sub_self hm).symm)) idx := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ + m = k := ⟨k - m, Nat.sub_add_cancel hm⟩
  rw [contraction_momIteratedPartial_monomialP_add m ℓ M u idx q]
  rw [show (-1 : ℝ) ^ ℓ = (-1 : ℝ) ^ ((ℓ + m) - m) by rw [Nat.add_sub_cancel],
    show (Nat.choose (ℓ + m) ℓ : ℝ) = (Nat.choose (ℓ + m) ((ℓ + m) - m) : ℝ) by
      rw [Nat.add_sub_cancel]]
  exact congrArg _ ((show ∀ (a : ℕ) (_ : a = ℓ) (hc : ℓ + m - a = m), symmVecPowerProd u (ℓ + m) ℓ
      (fun j ↦ M (j ∘ Fin.cast (Nat.add_sub_cancel_left ℓ m).symm)) idx = symmVecPowerProd u
        (ℓ + m) a (fun j ↦ M (j ∘ Fin.cast hc.symm)) idx from fun _ h _ ↦ by subst h; rfl)
    ((ℓ + m) - m) (Nat.add_sub_cancel ℓ m) (Nat.sub_sub_self hm))

/-- **Exact moment reproduction of $\Gamma_{m_0}$ (Remark 1 / Eq. `\eqref{f_ansatz_basic}`)**:
testing $\Gamma_{m_0}$ against $\varphi(q)\,p_{i_1}\dots p_{i_k}$ yields
$\int \varphi\,\mathcal{B}_{-1,\nabla\psi}(\tilde{\bm{\mu}})^k$. -/
theorem gammaMomentMap_test_momentumMonomial {N : ℕ} (m₀ k : ℕ) (ψ : ConfigSpaceFunc N)
    (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (μ_vec : FluidMomentVec N 1 m₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 m₀) (d : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ_vec d).val (C d).val))
    (idx : Fin k → Fin N) (φ : ConfigSpaceFunc N) :
    gammaMomentMap m₀ ψ (scalarFieldToDual n_fun hn) (momentVecToDual μ_vec hμ)
        (momentumMonomialPhaseFunc k idx φ) =
      ∫ q : ConfigSpace N, φ q * binomialRawMoment (configGrad ψ q)
        (fun m jdx ↦ extendedMomentField m₀ n_fun μ_vec m jdx q) k idx := by
  let h := momentumMonomialPhaseFunc k idx φ
  have hInt_d (d : Finset.Icc 1 m₀) := integrable_inv_fac_contraction ψ h μ_vec hμ d
  have hInt_n : Integrable (fun q : ConfigSpace N ↦ n_fun q * h (q, -configGrad ψ q)) :=
    hn (ConfigSpaceFunc.ofContDiff _ (h.smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg)))
  rw [gammaMomentMap_smooth_apply]; simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun d _ ↦ hInt_d d),
    ← integral_add hInt_n (integrable_finsetSum Finset.univ fun d _ ↦ hInt_d d)]
  congr 1; funext q
  have hterm0 : n_fun q * h (q, -configGrad ψ q) = φ q * ((-1 : ℝ) ^ k * (Nat.choose k k : ℝ) *
      symmVecPowerProd (configGrad ψ q) k k
        (fun jdx ↦ extendedMomentField m₀ n_fun μ_vec (k - k) jdx q) idx) := by
    have h0' := contraction_momIteratedPartial_monomialP 0 k (Nat.zero_le k) (fun _ ↦ n_fun q)
      (configGrad ψ q) idx q
    simp only [Fintype.sum_unique, momIteratedPartial_zero, monomialP_apply, Pi.neg_apply,
      Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h0'
    simp_rw [extendedMomentField_eq_zero m₀ n_fun μ_vec (Nat.sub_self k)]
    simp only [h, momentumMonomialPhaseFunc_apply, Pi.neg_apply]; linear_combination φ q * h0'
  have htermd (d : Finset.Icc 1 m₀) : (d.1.factorial : ℝ)⁻¹ * tensorContraction (μ_vec d).val
          (fun jdx q' ↦ momIteratedPartial d.1 h jdx (q', -configGrad ψ q')) q =
        if d.1 ≤ k then φ q * ((-1 : ℝ) ^ (k - d.1) * (Nat.choose k (k - d.1) : ℝ) *
          symmVecPowerProd (configGrad ψ q) k (k - d.1)
            (fun jdx ↦ extendedMomentField m₀ n_fun μ_vec (k - (k - d.1)) jdx q) idx) else 0 := by
    have hcoe : (h : PhaseSpace N → ℝ) = fun w ↦ φ w.1 * monomialP k idx w := rfl
    rw [tensorContraction_eq]; simp_rw [hcoe, momIteratedPartial_config_mul φ d.1
      (contDiff_monomialP k idx) _ (q, -configGrad ψ q)]
    by_cases hd : d.1 ≤ k
    · simp only [hd, ↓reduceIte]
      simp_rw [mul_left_comm ((μ_vec d).val _ q) (φ q), ← Finset.mul_sum]
      rw [mul_left_comm, contraction_momIteratedPartial_monomialP d.1 k hd
        (fun jdx ↦ (μ_vec d).val jdx q) (configGrad ψ q) idx q, show (fun j :
          Fin (k - (k - d.1)) → Fin N ↦ (μ_vec d).val (j ∘ Fin.cast (Nat.sub_sub_self hd).symm) q) =
          fun jdx ↦ extendedMomentField m₀ n_fun μ_vec (k - (k - d.1)) jdx q from funext fun jdx ↦
            (extendedMomentField_eq_succ (Finset.mem_Icc.mp d.2).1 (Finset.mem_Icc.mp d.2).2 n_fun
              μ_vec (Nat.sub_sub_self hd) jdx q).symm]
      have hfac : (d.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d.1)
      field_simp
    · simp [hd, momIteratedPartial_monomialP_of_lt k d.1 (Nat.lt_of_not_le hd)]
  let g (d : ℕ) : ℝ := φ q * ((-1 : ℝ) ^ (k - d) * (Nat.choose k (k - d) : ℝ) *
    symmVecPowerProd (configGrad ψ q) k (k - d)
      (fun jdx ↦ extendedMomentField m₀ n_fun μ_vec (k - (k - d)) jdx q) idx)
  have hsum_split : (∑ d : Finset.Icc 1 m₀, if d.1 ≤ k then g d.1 else 0) =
      ∑ ℓ ∈ Finset.range k, φ q * ((-1 : ℝ) ^ ℓ * (Nat.choose k ℓ : ℝ) *
        symmVecPowerProd (configGrad ψ q) k ℓ
          (fun jdx ↦ extendedMomentField m₀ n_fun μ_vec (k - ℓ) jdx q) idx) := by
    rw [Finset.sum_coe_sort (Finset.Icc 1 m₀) (fun d ↦ if d ≤ k then g d else 0),
      ← Finset.sum_filter, show (Finset.Icc 1 m₀).filter (· ≤ k) = (Finset.Icc 1 k).filter (· ≤ m₀)
        from by ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_]
    · exact Finset.sum_bij' (fun d _ ↦ k - d) (fun ℓ _ ↦ k - ℓ)
        (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
        (fun ℓ hℓ ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hℓ; omega))
        (fun d hd ↦ Nat.sub_sub_self (Finset.mem_Icc.mp hd).2)
        (fun ℓ hℓ ↦ Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_range.mp hℓ))) fun _ _ ↦ rfl
    · have hdm : m₀ < d :=
        Nat.lt_of_not_le ((not_and.mp (by simpa only [Finset.mem_filter] using hnot)) hd)
      simp [g, symmVecPowerProd_of_le (configGrad ψ q) (Nat.sub_le k d),
        extendedMomentField_eq_zero_of_gt hdm n_fun μ_vec
          (Nat.sub_sub_self (Finset.mem_Icc.mp hd).2)]
  rw [hterm0]; simp_rw [htermd]
  rw [hsum_split, add_comm, ← Finset.sum_range_succ, binomialRawMoment_eq, Finset.mul_sum]

/-- Remark 1: any symmetric raw moment family $M^0, \dots, M^{m_0}$ is reproduced by
$\Gamma_{m_0}(\psi, n, \bm{\mu})$ with $n = M^0$ and $\bm{\mu} = \mathcal{B}_{1, \nabla\psi}(M)$. -/
theorem exists_gammaMomentMap_reproducing_moments {N : ℕ} (m₀ : ℕ) (ψ : ConfigSpaceFunc N)
    (M : ∀ m, TensorField N m) (hM_sym : ∀ k ≤ m₀, IsSymmetricTensor (M k))
    (hM_int : ∀ k ≤ m₀, ∀ idx (g : ConfigSpaceFunc N),
      Integrable (fun q : ConfigSpace N ↦ M k idx q * g q)) :
    ∃ (n : Module.Dual ℝ (ConfigSpaceFunc N)) (μ : MomentDual N 1 m₀),
      ∀ k ≤ m₀, ∀ (idx : Fin k → Fin N) (φ : ConfigSpaceFunc N),
        gammaMomentMap m₀ ψ n μ (momentumMonomialPhaseFunc k idx φ) =
          ∫ q : ConfigSpace N, φ q * M k idx q := by
  let n_fun : ScalarField N := M 0 default
  have hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q) :=
    hM_int 0 (Nat.zero_le m₀) default
  let μ_vec : FluidMomentVec N 1 m₀ := fun k ↦
    { val := fun idx q ↦ binomialCenteredMoment (configGrad ψ q) (fun m jdx ↦ M m jdx q) k.1 idx
      isSymmetric := fun σ idx ↦ funext fun q ↦ isSymmetricTensor_binomialCenteredMoment
        (configGrad ψ q) (fun m jdx ↦ M m jdx q) k.1 σ idx }
  have hμ : ∀ (C : SmoothComomentVec N 1 m₀) (k : Finset.Icc 1 m₀),
      Integrable (tensorContraction (μ_vec k).val (C k).val) := by
    intro C k; have hk_le : k.1 ≤ m₀ := (Finset.mem_Icc.mp k.2).2
    rw [show tensorContraction (μ_vec k).val (C k).val = fun q ↦ ∑ idx : Fin k.1 → Fin N,
        ∑ ℓ : Fin (k.1 + 1), ∑ σ : Equiv.Perm (Fin k.1), M (k.1 - ℓ.1) (fun j ↦ idx (σ (Fin.cast
          (Nat.add_sub_of_le (Nat.le_of_lt_succ ℓ.isLt)) (Fin.natAdd ℓ.1 j)))) q *
          ((Nat.choose k.1 ℓ.1 : ℝ) * (k.1.factorial : ℝ)⁻¹ * (∏ i : Fin ℓ.1, configGrad ψ q
            (idx (σ (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) i)))) * C k idx q) from funext fun q ↦ by
      rw [tensorContraction_eq]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      change binomialCenteredMoment (configGrad ψ q) (fun m jdx ↦ M m jdx q) k.1 idx * C k idx q = _
      rw [binomialCenteredMoment_eq, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [symmVecPowerProd_of_le (configGrad ψ q) (Nat.le_of_lt_succ ℓ.isLt)]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ by ring]
    exact integrable_finsetSum Finset.univ fun idx _ ↦ integrable_finsetSum Finset.univ fun ℓ _ ↦
      integrable_finsetSum Finset.univ fun σ _ ↦ hM_int (k.1 - ℓ.1) (by omega) _
        (ConfigSpaceFunc.ofContDiff (fun q ↦ (Nat.choose k.1 ℓ.1 : ℝ) * (k.1.factorial : ℝ)⁻¹ *
          (∏ i : Fin ℓ.1, configGrad ψ q (idx (σ (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) i)))) *
          C k idx q) (((contDiff_const.mul (contDiff_finset_prod Finset.univ fun i _ ↦
            ψ.contDiff_configGrad_apply _)).mul ((C k).contDiff idx))))
  refine ⟨scalarFieldToDual n_fun hn, momentVecToDual μ_vec hμ, fun k hk idx φ ↦ ?_⟩
  rw [gammaMomentMap_test_momentumMonomial]; congr 1; funext q
  have hbc0 {d : ℕ} (hd : d = 0) (jdx : Fin d → Fin N) :
      binomialCenteredMoment (configGrad ψ q) (fun m ldx ↦ M m ldx q) d jdx = M 0 default q := by
    subst d
    rw [binomialCenteredMoment_eq, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul,
      symmVecPowerProd_of_le _ le_rfl, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
    exact congrArg (fun f ↦ M 0 f q) (Subsingleton.elim _ default)
  have hext : binomialRawMoment (configGrad ψ q)
      (fun m jdx ↦ extendedMomentField m₀ n_fun μ_vec m jdx q) k idx =
      binomialRawMoment (configGrad ψ q) (fun m jdx ↦ binomialCenteredMoment (configGrad ψ q)
        (fun d ldx ↦ M d ldx q) m jdx) k idx := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hℓ)
    congr 1; rw [symmVecPowerProd_of_le _ hℓ_le, symmVecPowerProd_of_le _ hℓ_le]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ congrArg (_ * ·) ?_; dsimp only
    by_cases hkℓ : k - ℓ = 0
    · rw [extendedMomentField_eq_zero m₀ n_fun μ_vec hkℓ, hbc0 hkℓ]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkℓ
      rw [extendedMomentField_eq_succ (by omega) (by omega) n_fun μ_vec hm]
      exact (show ∀ (a : ℕ) (ha : k - ℓ = a) h1 h2 (f : Fin (k - ℓ) → Fin N),
        (μ_vec ⟨a, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩).val (f ∘ Fin.cast ha.symm) q =
          binomialCenteredMoment (configGrad ψ q) (fun d ldx ↦ M d ldx q) (k - ℓ) f from by
        rintro _ rfl _ _ _; rfl) (m + 1) hm (by omega) (by omega) _
  rw [hext, binomialRawMoment_binomialCenteredMoment (configGrad ψ q) (fun m jdx ↦ M m jdx q) k
    (fun σ jdx ↦ funext_iff.mp (hM_sym k hk σ jdx) q)]

private theorem sum_perm_fin_two (f : Equiv.Perm (Fin 2) → ℝ) :
    (∑ σ : Equiv.Perm (Fin 2), f σ) = f 1 + f (Equiv.swap 0 1) := by
  let e : Fin 2 ≃ Equiv.Perm (Fin 2) := ⟨![1, Equiv.swap 0 1], fun σ ↦ if σ 0 = 0 then 0 else 1,
    fun a ↦ by fin_cases a <;> decide, fun σ ↦ Equiv.Perm.ext fun x ↦ by
      have h := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      by_cases h0 : σ 0 = 0 <;> (fin_cases x <;> simp [h0] <;> omega)⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private theorem sum_perm_fin_three_apply (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), g (σ 0) (σ 1) (σ 2)) =
      g 0 1 2 + g 0 2 1 + (g 1 0 2 + g 1 2 0) + (g 2 1 0 + g 2 0 1) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  have h1 (p : Fin 3) : (∑ q : Equiv.Perm (Fin 2), g (Equiv.Perm.decomposeFin.symm (p, q) 0)
      (Equiv.Perm.decomposeFin.symm (p, q) 1) (Equiv.Perm.decomposeFin.symm (p, q) 2)) =
      ∑ r : Fin 2, g (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (r, 1)) 0)
        (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (r, 1)) 1)
        (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (r, 1)) 2) := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_unique _
  simp_rw [h1]; rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_two]; congr

private theorem binomialRawMoment_one {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (i : Fin N) :
    binomialRawMoment u M 1 (fun _ ↦ i) = M 1 (fun _ ↦ i) - u i * M 0 default := by
  rw [binomialRawMoment_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    symmVecPowerProd_of_le _ (by decide : 0 ≤ 1), symmVecPowerProd_of_le _ (by decide : 1 ≤ 1),
    Fintype.sum_unique, Nat.factorial_one, inv_one, Fin.prod_univ_zero, Fin.prod_univ_one]
  rw [congrArg (M 0) (Subsingleton.elim (fun _ : Fin 0 ↦ i) default)]; ring

private theorem binomialRawMoment_two {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (hM2 : ∀ i j, M 2 ![j, i] = M 2 ![i, j]) (i j : Fin N) :
    binomialRawMoment u M 2 ![i, j] = M 2 ![i, j] -
      (u i * M 1 (fun _ ↦ j) + u j * M 1 (fun _ ↦ i)) + u i * u j * M 0 default := by
  rw [binomialRawMoment_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hle : Fin.castLE (by decide : 1 ≤ 2) 0 = 0 ∧ Fin.castLE (by decide : 2 ≤ 2) 0 = 0 ∧
      Fin.castLE (by decide : 2 ≤ 2) 1 = 1 := ⟨rfl, rfl, rfl⟩
  have h0 (σ : Equiv.Perm (Fin 2)) : M 0 (fun x ↦ ![i, j] (σ (Fin.cast
      (Nat.add_sub_of_le (by decide : 2 ≤ 2)) (Fin.natAdd 2 x)))) = M 0 default :=
    congrArg (M 0) (Subsingleton.elim _ _)
  have h1 (σ : Equiv.Perm (Fin 2)) : M 1 (fun x ↦ ![i, j] (σ (Fin.cast
      (Nat.add_sub_of_le (by decide : 1 ≤ 2)) (Fin.natAdd 1 x)))) = M 1 (fun _ ↦ ![i, j] (σ 1)) :=
    congrArg (M 1) (funext fun x ↦ by fin_cases x; rfl)
  have h2 (σ : Equiv.Perm (Fin 2)) : M 2 (fun x ↦ ![i, j] (σ (Fin.cast (Nat.add_sub_of_le
      (by decide : 0 ≤ 2)) (Fin.natAdd 0 x)))) = M 2 ![ ![i, j] (σ 0), ![i, j] (σ 1) ] :=
    congrArg (M 2) (funext fun x ↦ by fin_cases x <;> rfl)
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, one_mul, symmVecPowerProd_of_le _ (by decide : 0 ≤ 2),
    symmVecPowerProd_of_le _ (by decide : 1 ≤ 2), symmVecPowerProd_of_le _ (by decide : 2 ≤ 2),
    sum_perm_fin_two, Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, hle.1, hle.2.1,
    hle.2.2, h0, h1, h2, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.factorial_two, hM2 i j]
  norm_num; ring

private theorem binomialRawMoment_three_of_zero {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (hM3 : ∀ idx, M 3 idx = 0)
    (hM2 : ∀ a b, M 2 ![b, a] = M 2 ![a, b]) (i j k : Fin N) :
    binomialRawMoment u M 3 ![i, j, k] =
      -(u i * M 2 ![j, k] + u j * M 2 ![i, k] + u k * M 2 ![i, j]) +
        (u i * u j * M 1 (fun _ ↦ k) + u i * u k * M 1 (fun _ ↦ j) +
          u j * u k * M 1 (fun _ ↦ i)) - u i * u j * u k * M 0 default := by
  rw [binomialRawMoment_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hl : Fin.castLE (by decide : 1 ≤ 3) 0 = 0 ∧ Fin.castLE (by decide : 2 ≤ 3) 0 = 0 ∧
      Fin.castLE (by decide : 2 ≤ 3) 1 = 1 ∧ Fin.castLE (by decide : 3 ≤ 3) 0 = 0 ∧
      Fin.castLE (by decide : 3 ≤ 3) 1 = 1 ∧ Fin.castLE (by decide : 3 ≤ 3) 2 = 2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hM2' (σ : Equiv.Perm (Fin 3)) : M 2 (fun x ↦ ![i, j, k] (σ (Fin.cast (Nat.add_sub_of_le
      (by decide : 1 ≤ 3)) (Fin.natAdd 1 x)))) = M 2 ![ ![i, j, k] (σ 1), ![i, j, k] (σ 2) ] :=
    congrArg (M 2) (funext fun x ↦ by fin_cases x <;> rfl)
  have hM1' (σ : Equiv.Perm (Fin 3)) : M 1 (fun x ↦ ![i, j, k] (σ (Fin.cast (Nat.add_sub_of_le
      (by decide : 2 ≤ 3)) (Fin.natAdd 2 x)))) = M 1 (fun _ ↦ ![i, j, k] (σ 2)) :=
    congrArg (M 1) (funext fun x ↦ by fin_cases x; rfl)
  have hM0' (σ : Equiv.Perm (Fin 3)) : M 0 (fun x ↦ ![i, j, k] (σ (Fin.cast
      (Nat.add_sub_of_le (by decide : 3 ≤ 3)) (Fin.natAdd 3 x)))) = M 0 default :=
    congrArg (M 0) (Subsingleton.elim _ _)
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, one_mul, symmVecPowerProd_of_le _ (by decide : 0 ≤ 3),
    symmVecPowerProd_of_le _ (by decide : 1 ≤ 3), symmVecPowerProd_of_le _ (by decide : 2 ≤ 3),
    symmVecPowerProd_of_le _ (by decide : 3 ≤ 3), hM3, mul_zero, Finset.sum_const_zero, zero_add,
    Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1,
    hl.2.2.2.2.1, hl.2.2.2.2.2, hM0', hM1', hM2']
  rw [sum_perm_fin_three_apply
      (fun a b c ↦ u (![i, j, k] a) * M 2 ![ ![i, j, k] b, ![i, j, k] c ]),
    sum_perm_fin_three_apply
      (fun a b c ↦ u (![i, j, k] a) * u (![i, j, k] b) * M 1 (fun _ ↦ ![i, j, k] c)),
    sum_perm_fin_three_apply
      (fun a b c ↦ u (![i, j, k] a) * u (![i, j, k] b) * u (![i, j, k] c) * M 0 default)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hM2]
  norm_num [Nat.choose, Nat.factorial]; ring

/-- Explicit low-order moment reproduction for $m_0 = 1$ (lines 552–554). -/
theorem gammaMomentMap_m1_momentum_and_flux {N : ℕ} (m : ℝ) (ψ φ : ConfigSpaceFunc N)
    (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (P₀ : VecField N)
    (hμ : ∀ (C : SmoothComomentVec N 1 1) (d : Finset.Icc 1 1),
      Integrable (tensorContraction (momentVec1 P₀ d).val (C d).val)) (i j : Fin N) :
    gammaMomentMap 1 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec1 P₀) hμ)
        (momentumMonomialPhaseFunc 1 (fun _ ↦ i) φ) =
      ∫ q : ConfigSpace N, φ q * (P₀ i q - n_fun q * spatialPartial i ψ q) ∧
    m⁻¹ * gammaMomentMap 1 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec1 P₀) hμ)
        (momentumMonomialPhaseFunc 2 ![i, j] φ) =
      ∫ q : ConfigSpace N, φ q * m1MomentumFluxClosure m ψ n_fun P₀ i j q := by
  refine ⟨?_, ?_⟩
  · rw [gammaMomentMap_test_momentumMonomial]; congr 1; funext q; rw [binomialRawMoment_one]
    simp only [extendedMomentField_succ_of_le (le_rfl : 1 ≤ 1), extendedMomentField_zero,
      momentVec1_val, configGrad_eq]; ring
  · rw [gammaMomentMap_test_momentumMonomial, ← integral_const_mul]; congr 1; funext q
    rw [binomialRawMoment_two _ _ (fun _ _ ↦ by simp)]
    simp only [extendedMomentField_succ_of_gt (by decide : 1 < 2),
      extendedMomentField_succ_of_le (le_rfl : 1 ≤ 1), extendedMomentField_zero,
      momentVec1_val, configGrad_eq]
    change m⁻¹ * (φ q * (0 - (spatialPartial i ψ q * P₀ j q + spatialPartial j ψ q * P₀ i q) +
        spatialPartial i ψ q * spatialPartial j ψ q * n_fun q)) =
      φ q * (-m⁻¹ * spatialPartial i ψ q * P₀ j q - m⁻¹ * P₀ i q * spatialPartial j ψ q +
        m⁻¹ * n_fun q * spatialPartial i ψ q * spatialPartial j ψ q); ring

/-- Explicit low-order moment reproduction for $m_0 = 2$ (lines 579–580 & 591). -/
theorem gammaMomentMap_m2_moments_and_thirdMomentClosure {N : ℕ} (m : ℝ) (hm : m ≠ 0)
    (ψ φ : ConfigSpaceFunc N) (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (P₀ : VecField N) (S₀ : MatField N) (hS : IsSymmetricMat S₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 2) (d : Finset.Icc 1 2),
      Integrable (tensorContraction (momentVec2 P₀ S₀ hS d).val (C d).val))
    (v : VecField N) (hv : ∀ a q, v a q = -m⁻¹ * spatialPartial a ψ q) (i j k : Fin N) :
    gammaMomentMap 2 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec2 P₀ S₀ hS) hμ)
        (momentumMonomialPhaseFunc 1 (fun _ ↦ i) φ) =
      ∫ q : ConfigSpace N, φ q * rawMomentumFromCentered m n_fun P₀ v i q ∧
    gammaMomentMap 2 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec2 P₀ S₀ hS) hμ)
        (momentumMonomialPhaseFunc 2 ![i, j] φ) =
      ∫ q : ConfigSpace N, φ q * rawMomentumFluxFromCentered m n_fun P₀ v S₀ i j q ∧
    gammaMomentMap 2 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec2 P₀ S₀ hS) hμ)
        (momentumMonomialPhaseFunc 3 ![i, j, k] φ) =
      ∫ q : ConfigSpace N, φ q * thirdMomentClosureCentered m n_fun P₀ v S₀ i j k q := by
  have hgrad (a : Fin N) (q : ConfigSpace N) : configGrad ψ q a = -m * v a q := by
    rw [configGrad_eq, hv a q]; field_simp [hm]
  have hm1 (a : Fin N) (q : ConfigSpace N) (h : 0 + 1 ∈ Finset.Icc 1 2) :
      (momentVec2 P₀ S₀ hS ⟨0 + 1, h⟩).val (fun _ ↦ a) q = P₀ a q :=
    momentVec2_one_val P₀ S₀ hS (fun _ ↦ a) q
  have hm2 (a b : Fin N) (q : ConfigSpace N) (h : 1 + 1 ∈ Finset.Icc 1 2) :
      (momentVec2 P₀ S₀ hS ⟨1 + 1, h⟩).val ![a, b] q = S₀ a b q :=
    momentVec2_two_val P₀ S₀ hS ![a, b] q
  refine ⟨?_, ?_, ?_⟩
  · rw [gammaMomentMap_test_momentumMonomial]; congr 1; funext q; rw [binomialRawMoment_one]
    simp only [extendedMomentField_succ_of_le (by decide : 1 ≤ 2), extendedMomentField_zero,
      hm1, hgrad]; change _ = φ q * (P₀ i q + m * n_fun q * v i q); ring
  · rw [gammaMomentMap_test_momentumMonomial]; congr 1; funext q
    rw [binomialRawMoment_two _ _ (fun a b ↦ by simp [hS b a q])]
    simp only [extendedMomentField_succ_of_le (by decide : 2 ≤ 2),
      extendedMomentField_succ_of_le (by decide : 1 ≤ 2), extendedMomentField_zero, hm2, hm1,
      hgrad]; change _ = φ q * (S₀ i j q + m * (v i q * P₀ j q + P₀ i q * v j q) +
      m ^ 2 * n_fun q * v i q * v j q); ring
  · rw [gammaMomentMap_test_momentumMonomial]; congr 1; funext q
    rw [binomialRawMoment_three_of_zero _ _ (fun _ ↦ by simp) (fun a b ↦ by simp [hS b a q])]
    simp only [extendedMomentField_succ_of_le (by decide : 2 ≤ 2),
      extendedMomentField_succ_of_le (by decide : 1 ≤ 2), extendedMomentField_zero, hm2, hm1,
      hgrad]
    change _ = φ q * (3 * m * ((1 / 3 : ℝ) * (v i q * S₀ j k q + v j q * S₀ i k q +
      v k q * S₀ i j q)) + 3 * m ^ 2 * ((1 / 3 : ℝ) * (v i q * v j q * P₀ k q +
      v i q * v k q * P₀ j q + v j q * v k q * P₀ i q)) + m ^ 3 * n_fun q * (v i q * v j q * v k q))
    ring

end Papers.arxiv_2308_02733

end
