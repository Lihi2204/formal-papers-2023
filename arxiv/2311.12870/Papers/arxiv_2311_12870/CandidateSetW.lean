module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.RadialIntegrals
public import Papers.arxiv_2311_12870.FockSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Candidate Set $W$, Recursive $L^2$ Tower Bounds, and Inclusion $W \subseteq V$

This module formalizes Section 4 and the recursive candidate-tower $L^2$ bounds of Section 5 and
Section 6 of Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction operator without
any cutoffs* (`arXiv:2311.12870v1`), constructing the recursive multi-photon candidate states
$\ket{\chi} = \sum_{k=0}^\infty \ket{\chi_{m+2k}}$, the candidate subset $W \subseteq \mathbf{H}$,
the super-exponential recursive $L^2$ bounds on $\chi_{m+2k}$ and uniform $C_2$ norm bound, the
support inclusion $\mathrm{supp}(\chi_{m+2(k+1)}) \subseteq F_{m+2(k+1)} \times \mathbb{R}^3$, and
the inclusion $W \subseteq V$.

## Main declarations

* `Papers.«arxiv-2311.12870».chiWeightF`, `chiStepTerm`, `chiStep`, `chiTruncSet`, `chiTowerFn`:
  pointwise recursive construction of the multi-photon candidate tower $\chi_{m+2k}$.
* `Papers.«arxiv-2311.12870».chiStepTermLp`, `chiStepLp`, `chiTowerLp`,
  `norm_chiStepTermLp_sq_le`, `norm_chiStepLp_sq_le`, `norm_chiTowerLp_sq_le_decayProd`,
  `norm_chiTowerLp_succ_le_geom`: $L^2$ tower construction and recursive/geometric norm bounds.
* `Papers.«arxiv-2311.12870».mkCandidateChi`, `norm_mkCandidateChi_sq_le_tsum`,
  `norm_mkCandidateChi_sq_le_constC2`, `norm_mkCandidateChi_sub_ketSector_le`: Fock-space candidate
  vector $\ket{\chi}$ and uniform $C_2$ and tail proximity bounds.
* `Papers.«arxiv-2311.12870».support_chiTowerFn_succ_subset_setF`, `projTCompl_mkCandidateChi`,
  `candidateSetW`, `inDomainV_mkCandidateChi`, `candidateSetW_subset_inDomainV`: support theorem,
  projection identity $\hat 1_{T^\complement}\ket{\chi} =
  \ket{1_{F_m^\complement \times \mathbb{R}^3}\chi_m}$, candidate set $W$, and $W \subseteq V$.

## Source correspondence

* Section 4, Eq. `\label{chi_n}` and lines 436–502: `chiStepTerm`, `chiStep`, `chiTowerFn`,
  `support_chiTowerFn_succ_subset_setF`, `projTCompl_mkCandidateChi`, `candidateSetW`,
  `candidateSetW_subset_inDomainV`.
* Section 5, Eqs. `\label{chi_n_j_v1}`, `\label{f_n}`, `\label{chi_n_j_v2}`,
  `\label{chi_n_j_norm_bound_rec}`, `\label{chi_n_norm_bound_rec}`, `\label{chi_n_norm_bound}`:
  `chiWeightF`, `chiStepTerm_eq_factored`, `norm_chiStepTermLp_sq_le`, `norm_chiStepLp_sq_le`,
  `norm_chiTowerLp_sq_le_decayProd`.
* Section 6, Eqs. `\label{chi_norm_bound}`, `\label{chi_norm_bound_simult}`:
  `norm_mkCandidateChi_sq_le_tsum`, `norm_mkCandidateChi_sq_le_constC2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_12870

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

/-! ### 1. Recursive Multi-Photon Tower -/

/-- The normalized shell-and-truncation weight $f_{n+2}(\mathbf{k}_1, \dots, \mathbf{k}_{n+2}) =
\frac{\sqrt{n+2}\, 1_{E_{n+2}}(\mathbf{k})\, 1_{D^\complement}(\mathrm{init}\,\mathbf{k})}
{2\pi\sqrt{n+1}}$ from Section 5. -/
def chiWeightF (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (k : PhotonMomenta (n + 2)) : ℝ :=
  (shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
    (fun _ ↦ Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ))) k

theorem chiWeightF_apply (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (k : PhotonMomenta (n + 2)) :
    chiWeightF n D k =
      (shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
        (fun _ ↦ Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ))) k := by
  rfl

/-- The weight $f_{n+2}$ is everywhere non-negative. -/
theorem chiWeightF_nonneg (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (k : PhotonMomenta (n + 2)) : 0 ≤ chiWeightF n D k := by
  rw [chiWeightF_apply]
  refine Set.indicator_nonneg (fun _ _ ↦ ?_) k
  positivity

/-- The weight $f_{n+2}$ satisfies $f_{n+2}(\mathbf{k}) \le 1$ everywhere. -/
theorem chiWeightF_le_one (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (k : PhotonMomenta (n + 2)) : chiWeightF n D k ≤ 1 := by
  rw [chiWeightF_apply]
  by_cases hk : k ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ
  · rw [Set.indicator_of_mem hk, div_le_one (by positivity)]
    have hle : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hsqrt4 : Real.sqrt ((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
    calc
      Real.sqrt ((n + 2 : ℕ) : ℝ)
        ≤ Real.sqrt ((2 : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hle
      _ = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), hsqrt4]
      _ ≤ 2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · rw [Set.indicator_of_notMem hk]
    exact zero_le_one

/-- Squared bound `(chiWeightF n D k) ^ 2 ≤ (n + 2) / (4 * π² * (n + 1))`. -/
theorem sq_chiWeightF_le (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (k : PhotonMomenta (n + 2)) :
    chiWeightF n D k ^ 2 ≤ ((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ)) := by
  rw [chiWeightF_apply]
  by_cases hk : k ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ
  · rw [Set.indicator_of_mem hk, div_pow, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    apply le_of_eq
    ring
  · rw [Set.indicator_of_notMem hk, zero_pow two_ne_zero]
    positivity

/-- Single summand $\chi_{n+2, j}$ stepping from sector $n$ to sector $n + 2$ with truncation
set $D \subseteq (\mathbb{R}^3)^{n+1}$. -/
def chiStepTerm (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (j : Fin (n + 1))
    (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 2)) : ℂ :=
  (((shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
    (fun k ↦ -Real.sqrt ((n + 2 : ℕ) : ℝ) /
      (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) * pWeight (n + 1) (Fin.init k) *
        Real.sqrt (‖k (Fin.last (n + 1))‖ ^ 5) * Real.sqrt ‖k j.castSucc‖)) x.1 : ℝ) : ℂ) *
    g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1)))

theorem chiStepTerm_apply (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (j : Fin (n + 1))
    (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 2)) :
    chiStepTerm n D j g x =
      (((shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
        (fun k ↦ -Real.sqrt ((n + 2 : ℕ) : ℝ) /
          (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) * pWeight (n + 1) (Fin.init k) *
            Real.sqrt (‖k (Fin.last (n + 1))‖ ^ 5) * Real.sqrt ‖k j.castSucc‖)) x.1 : ℝ) : ℂ) *
        g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))) := by
  rfl

/-- Full recursive step $\chi_{n+2} = \sum_{j=1}^{n+1} \chi_{n+2, j}$ from sector $n$ to sector
$n + 2$. -/
def chiStep (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (g : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 2)) : ℂ :=
  ∑ j : Fin (n + 1), chiStepTerm n D j g x

theorem chiStep_apply (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (g : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 2)) :
    chiStep n D g x = ∑ j : Fin (n + 1), chiStepTerm n D j g x := by
  rfl

/-- Factored form of $\chi_{n+2, j}$ matching Section 5, Eq. `\label{chi_n_j_v2}`. -/
theorem chiStepTerm_eq_factored (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (j : Fin (n + 1))
    (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 2)) :
    chiStepTerm n D j g x =
      (((-Real.exp (-((n + 2 : ℕ) : ℝ)) *
        (ball3 1)ᶜ.indicator (fun q ↦ (Real.sqrt (‖q‖ ^ 5))⁻¹) (x.1 (Fin.last (n + 1))) *
        (chiWeightF n D x.1 /
          (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)) *
        (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) : ℝ) : ℂ) *
      g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))) := by
  rw [chiStepTerm_apply, chiWeightF_apply]
  congr 1
  congr 1
  by_cases hx : x.1 ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ
  · have h1 : x.1 (Fin.last (n + 1)) ∈ (ball3 1)ᶜ := by
      rw [mem_compl_iff, mem_ball3_iff, not_lt]
      exact (one_lt_norm_last_of_mem_shellE hx.1).le
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem h1, Set.indicator_of_mem hx, pWeight_apply]
    have hexp : Real.exp (-((n + 2 : ℕ) : ℝ)) = (Real.exp ((n + 1 + 1 : ℕ) : ℝ))⁻¹ :=
      Real.exp_neg ((n + 2 : ℕ) : ℝ)
    have hprod : ∏ i : Fin (n + 1), (‖Fin.init x.1 i‖ ^ 2 + 1) ^ 2 =
        ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) *
          ∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2 := by
      simpa [Fin.init] using
        (Finset.mul_prod_erase Finset.univ (fun i : Fin (n + 1) ↦ (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)
          (Finset.mem_univ j)).symm
    rw [hexp, hprod]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    ring

private theorem measurePreserving_chiStepSplit (n : ℕ) (j : Fin (n + 1)) :
    MeasurePreserving
      (fun x : ConfigSpace (n + 2) ↦
        (((removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))),
          x.1 j.castSucc), x.1 (Fin.last (n + 1))))
      volume volume := by
  have h1 := measurePreserving_removeCoord_add_prod (Fin.last (n + 1))
  have h2 := (measurePreserving_removeCoord_add_prod j).prod
    (MeasurePreserving.id (volume : Measure Vec3))
  convert h2.comp h1 using 1
  funext x
  simp only [Function.comp_apply, removeCoord_last]
  ext <;> simp [Fin.init]
  abel

private theorem quasiMeasurePreserving_chiStepRecoil (n : ℕ) (j : Fin (n + 1)) :
    QuasiMeasurePreserving
      (fun x : ConfigSpace (n + 2) ↦
        (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))))
      volume volume :=
  (measurePreserving_chiStepSplit n j).quasiMeasurePreserving.fst.fst

/-- `chiStepTerm` preserves `AEStronglyMeasurable` when `D` is measurable. -/
theorem AEStronglyMeasurable.chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (j : Fin (n + 1)) {g : ConfigSpace n → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (Papers.arxiv_2311_12870.chiStepTerm n D j g) volume := by
  have hset : MeasurableSet (shellE (n + 1) ∩ extendPhotonSet Dᶜ) :=
    (MeasurableSet.shellE (n + 1)).inter (MeasurableSet.extendPhotonSet hD.compl)
  have hp : Measurable (fun k : PhotonMomenta (n + 2) ↦ pWeight (n + 1) (Fin.init k)) := by
    have heq : (fun k : PhotonMomenta (n + 2) ↦ pWeight (n + 1) (Fin.init k)) =
        fun k ↦ Real.exp ((n + 1 + 1 : ℕ) : ℝ) *
          ∏ i : Fin (n + 1), (‖k i.castSucc‖ ^ 2 + 1) ^ 2 := by
      funext k; rw [pWeight_apply]; rfl
    rw [heq]; fun_prop
  have hcoef : Measurable (fun x : ConfigSpace (n + 2) ↦
      (((shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
        (fun k ↦ -Real.sqrt ((n + 2 : ℕ) : ℝ) /
          (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) * pWeight (n + 1) (Fin.init k) *
            Real.sqrt (‖k (Fin.last (n + 1))‖ ^ 5) * Real.sqrt ‖k j.castSucc‖)) x.1 : ℝ) : ℂ)) := by
    refine Complex.measurable_ofReal.comp ?_
    refine (Measurable.indicator ?_ hset).comp measurable_fst
    refine measurable_const.neg.div ?_
    refine (((measurable_const.mul hp).mul ?_).mul ?_)
    · exact Real.continuous_sqrt.measurable.comp
        ((continuous_norm.comp (continuous_apply (Fin.last (n + 1)))).pow 5).measurable
    · exact Real.continuous_sqrt.measurable.comp
        (continuous_norm.comp (continuous_apply j.castSucc)).measurable
  have hbody : Papers.arxiv_2311_12870.chiStepTerm n D j g =
      fun x ↦ (((shellE (n + 1) ∩ extendPhotonSet Dᶜ).indicator
        (fun k ↦ -Real.sqrt ((n + 2 : ℕ) : ℝ) /
          (2 * Real.pi * Real.sqrt ((n + 1 : ℕ) : ℝ) * pWeight (n + 1) (Fin.init k) *
            Real.sqrt (‖k (Fin.last (n + 1))‖ ^ 5) * Real.sqrt ‖k j.castSucc‖)) x.1 : ℝ) : ℂ) *
        g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))) := by
    funext x; exact chiStepTerm_apply n D j g x
  rw [hbody]
  exact hcoef.aestronglyMeasurable.mul
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_chiStepRecoil n j))

/-- `chiStep` preserves `AEStronglyMeasurable` when `D` is measurable. -/
theorem AEStronglyMeasurable.chiStep {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) {g : ConfigSpace n → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (Papers.arxiv_2311_12870.chiStep n D g) volume := by
  have hbody : Papers.arxiv_2311_12870.chiStep n D g =
      fun x ↦ ∑ j : Fin (n + 1), Papers.arxiv_2311_12870.chiStepTerm n D j g x := by
    funext x; exact chiStep_apply n D g x
  rw [hbody]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    AEStronglyMeasurable.chiStepTerm hD j hg

/-- `chiStepTerm` respects almost-everywhere equality. -/
theorem chiStepTerm_congr_ae {n : ℕ} (D : Set (PhotonMomenta (n + 1))) (j : Fin (n + 1))
    {f g : ConfigSpace n → ℂ} (hfg : f =ᵐ[volume] g) :
    chiStepTerm n D j f =ᵐ[volume] chiStepTerm n D j g := by
  filter_upwards [(quasiMeasurePreserving_chiStepRecoil n j).ae_eq_comp hfg] with x hx
  simp only [Function.comp_apply] at hx
  rw [chiStepTerm_apply, chiStepTerm_apply, hx]

/-- `chiStep` respects almost-everywhere equality. -/
theorem chiStep_congr_ae {n : ℕ} (D : Set (PhotonMomenta (n + 1)))
    {f g : ConfigSpace n → ℂ} (hfg : f =ᵐ[volume] g) :
    chiStep n D f =ᵐ[volume] chiStep n D g := by
  filter_upwards [eventually_all.mpr fun j : Fin (n + 1) ↦ chiStepTerm_congr_ae D j hfg] with x hx
  rw [chiStep_apply, chiStep_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hx j

/-- Step-indexed truncation sets $D_{m+2k+1}$: equal to $D$ at $k = 0$ and $\emptyset$ for
$k \ge 1$. -/
def chiTruncSet (m : ℕ) (D : Set (PhotonMomenta (m + 1))) :
    ∀ k : ℕ, Set (PhotonMomenta (m + 2 * k + 1))
  | 0 => D
  | _ + 1 => ∅

@[simp]
theorem chiTruncSet_zero (m : ℕ) (D : Set (PhotonMomenta (m + 1))) :
    chiTruncSet m D 0 = D := by
  rfl

@[simp]
theorem chiTruncSet_succ (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (k : ℕ) :
    chiTruncSet m D (k + 1) = ∅ := by
  rfl

theorem MeasurableSet.chiTruncSet {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) :
    ∀ k : ℕ, MeasurableSet (Papers.arxiv_2311_12870.chiTruncSet m D k)
  | 0 => hD
  | _ + 1 => MeasurableSet.empty

/-- The recursive function tower $\chi_{m+2k} : \mathrm{ConfigSpace}(m + 2k) \to \mathbb{C}$ built
from a base sector function $\chi_m$. -/
def chiTowerFn (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (χ0 : ConfigSpace m → ℂ) :
    ∀ k : ℕ, ConfigSpace (m + 2 * k) → ℂ
  | 0 => χ0
  | k + 1 => chiStep (m + 2 * k) (chiTruncSet m D k) (chiTowerFn m D χ0 k)

@[simp]
theorem chiTowerFn_zero (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (χ0 : ConfigSpace m → ℂ) :
    chiTowerFn m D χ0 0 = χ0 := by
  rfl

theorem chiTowerFn_succ (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (χ0 : ConfigSpace m → ℂ)
    (k : ℕ) :
    chiTowerFn m D χ0 (k + 1) =
      chiStep (m + 2 * k) (chiTruncSet m D k) (chiTowerFn m D χ0 k) := by
  rfl

theorem AEStronglyMeasurable.chiTowerFn {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) {χ0 : ConfigSpace m → ℂ}
    (hχ0 : AEStronglyMeasurable χ0 volume) :
    ∀ k : ℕ, AEStronglyMeasurable (Papers.arxiv_2311_12870.chiTowerFn m D χ0 k) volume
  | 0 => hχ0
  | k + 1 => AEStronglyMeasurable.chiStep (MeasurableSet.chiTruncSet hD k)
      (AEStronglyMeasurable.chiTowerFn hD hχ0 k)

/-! ### 2. Recursive $L^2$ Bounds -/

/-- Super-exponential lower bound $\exp(\exp(n + 2) / 2) < \|\mathbf{k}_{n+2}\|$ on the shell
$E_{n+2}$. -/
theorem exp_exp_div_two_lt_norm_last_of_mem_shellE (n : ℕ) {k : PhotonMomenta (n + 2)}
    (hk : k ∈ shellE (n + 1)) :
    Real.exp (Real.exp ((n + 2 : ℕ) : ℝ) / 2) < ‖k (Fin.last (n + 1))‖ := by
  rw [mem_shellE_iff] at hk
  have hp : Real.exp ((n + 2 : ℕ) : ℝ) / 2 ≤ pWeight (n + 1) (Fin.init k) / 2 :=
    div_le_div_of_nonneg_right (exp_le_pWeight (n + 1) (Fin.init k)) zero_le_two
  exact (Real.exp_le_exp.mpr hp).trans_lt hk.1

private theorem sq_le_exp_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ Real.exp (Real.exp x) := by
  have hexp_pos : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have h2 : 1 + Real.exp x + (Real.exp x) ^ 2 / 2 ≤ Real.exp (Real.exp x) := by
    have h := Real.sum_le_exp_of_nonneg hexp_pos 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    linarith
  have h3 : (1 + x) ^ 2 / 2 ≤ (Real.exp x) ^ 2 / 2 := by
    gcongr
    linarith [Real.add_one_le_exp x]
  nlinarith

private theorem exp_neg_exp_mul_sq_le_one {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-Real.exp x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact sq_le_exp_exp_of_nonneg hx

private theorem exp_neg_exp_le_inv_nat_add_two (n : ℕ) :
    Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) ≤ ((n + 2 : ℕ) : ℝ)⁻¹ := by
  let x : ℝ := ((n + 2 : ℕ) : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ n + 2)
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  rw [le_inv_comm₀ (Real.exp_pos _) hxpos]
  calc
    x ≤ x ^ 2 := by nlinarith
    _ ≤ Real.exp (Real.exp x) := sq_le_exp_exp_of_nonneg hxpos.le
    _ = (Real.exp (-Real.exp x))⁻¹ := by rw [Real.exp_neg, inv_inv]

private theorem lintegral_enorm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, Nat.cast_ofNat, one_div,
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [lintegral_enorm_sq_eq_eLpNorm_sq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

private theorem one_le_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, (1 : ℝ) ≤ f j) : (1 : ℝ) ≤ ∏ j ∈ s, f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : (1 : ℝ) ≤ ∏ j ∈ s, f j := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    nlinarith

private theorem memLp_two_and_norm_sq_le_of_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal B) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ^ 2 ≤ B := by
  have heq := lintegral_enorm_sq_eq_eLpNorm_sq hf
  have hsq_lt : eLpNorm f 2 μ ^ 2 < ∞ := heq ▸ hle.trans_lt ENNReal.ofReal_lt_top
  have hlt : eLpNorm f 2 μ < ∞ := by
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hsq_lt
    have h1 := ENNReal.rpow_lt_top_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by positivity) hsq_lt.ne
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
  refine ⟨hlt, ?_⟩
  rw [← ENNReal.toReal_pow, ← heq]
  exact ENNReal.toReal_le_of_le_ofReal hB hle

private theorem lintegral_compl_ball3_inv_norm_fifth {R : ℝ} (hR : 0 < R) :
    (∫⁻ q : Vec3, ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)) =
      ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * Real.log R)) := by
  have hint : Integrable (fun q : Vec3 ↦ (ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q) :=
    (integrableOn_inv_norm_fifth_compl_ball3 hR).integrable_indicator
      (measurableSet_ball3 R).compl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q),
    MeasureTheory.integral_indicator (measurableSet_ball3 R).compl,
    integral_compl_ball3_inv_norm_fifth hR]
  congr 2
  rw [neg_mul, Real.exp_neg, mul_comm (2 : ℝ) (Real.log R), Real.exp_mul, Real.exp_log hR,
    Real.rpow_two]

private theorem lintegral_weight_inv_norm_eq :
    (∫⁻ q : Vec3, ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹)) =
      ENNReal.ofReal (2 * Real.pi / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_weight_inv_norm
    (ae_of_all _ fun q ↦ by positivity), integral_weight_inv_norm]

private theorem chiStepTerm_lintegral_sq_le {n : ℕ} (D : Set (PhotonMomenta (n + 1)))
    (j : Fin (n + 1)) {g : ConfigSpace n → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : ConfigSpace (n + 2), ‖chiStepTerm n D j g x‖ₑ ^ 2) ≤
      ENNReal.ofReal ((((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
        ∫⁻ z : ConfigSpace n, ‖g z‖ₑ ^ 2 := by
  let R : ℝ := Real.exp (Real.exp ((n + 2 : ℕ) : ℝ) / 2)
  have hR : 0 < R := Real.exp_pos _
  have hpt : ∀ x : ConfigSpace (n + 2),
      ‖chiStepTerm n D j g x‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) *
          (((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ)))) *
        ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun q ↦ (‖q‖ ^ 5)⁻¹) (x.1 (Fin.last (n + 1)))) *
        ENNReal.ofReal (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹) *
        ‖g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1)))‖ₑ ^ 2 := by
    intro x
    by_cases hx : x.1 ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ
    · have hRmem : x.1 (Fin.last (n + 1)) ∈ (ball3 R)ᶜ := by
        rw [mem_compl_iff, mem_ball3_iff, not_lt]
        exact (exp_exp_div_two_lt_norm_last_of_mem_shellE n hx.1).le
      have h1mem : x.1 (Fin.last (n + 1)) ∈ (ball3 1)ᶜ := by
        rw [mem_compl_iff, mem_ball3_iff, not_lt]
        exact (one_lt_norm_last_of_mem_shellE hx.1).le
      rw [chiStepTerm_eq_factored, Set.indicator_of_mem h1mem, Set.indicator_of_mem hRmem,
        eNorm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hreal :
          ‖(((-Real.exp (-((n + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last (n + 1))‖ ^ 5))⁻¹ *
            (chiWeightF n D x.1 /
              (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)) *
            (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) : ℝ) : ℂ)‖ ^ 2 ≤
            (Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) *
              (((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ)))) *
            (‖x.1 (Fin.last (n + 1))‖ ^ 5)⁻¹ *
            ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hprod_ge : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2 :=
          one_le_prod_finset _ _ fun i _ ↦ by nlinarith [sq_nonneg ‖x.1 i.castSucc‖]
        have hprod_inv :
            ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹ := by
            positivity
          have hle1 : (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ hprod_ge
          nlinarith
        have hexp_sq :
            (-Real.exp (-((n + 2 : ℕ) : ℝ))) ^ 2 = Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) := by
          rw [neg_sq, sq, ← Real.exp_add]; ring_nf
        have hkn_sq : ((Real.sqrt (‖x.1 (Fin.last (n + 1))‖ ^ 5))⁻¹) ^ 2 =
            (‖x.1 (Fin.last (n + 1))‖ ^ 5)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt (by positivity)]
        have hkj_sq : ((((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)⁻¹) ^ 2 =
            ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ := by
          rw [inv_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]
          ring_nf
        have hf_sq := sq_chiWeightF_le n D x.1
        calc
          (-Real.exp (-((n + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last (n + 1))‖ ^ 5))⁻¹ *
              (chiWeightF n D x.1 /
                (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)) *
              (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2
            = (-Real.exp (-((n + 2 : ℕ) : ℝ))) ^ 2 * (chiWeightF n D x.1 ^ 2) *
                ((Real.sqrt (‖x.1 (Fin.last (n + 1))‖ ^ 5))⁻¹) ^ 2 *
                ((((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)⁻¹) ^ 2 *
                ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2 := by ring
          _ ≤ Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) *
                (((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ))) *
                (‖x.1 (Fin.last (n + 1))‖ ^ 5)⁻¹ *
                ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ * 1 := by
              rw [hexp_sq, hkn_sq, hkj_sq]
              gcongr
          _ = (Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) *
                (((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ)))) *
                (‖x.1 (Fin.last (n + 1))‖ ^ 5)⁻¹ *
                ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ := by ring
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
        coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hzero : chiStepTerm n D j g x = 0 := by
        rw [chiStepTerm_apply, Set.indicator_of_notMem hx]
        simp
      simp [hzero]
  let c0 : ℝ≥0∞ := ENNReal.ofReal
    (Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) *
      (((n + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ))))
  let wKn : Vec3 → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal ((ball3 R)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)
  let wKj : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹)
  have hmKn : Measurable wKn :=
    ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow 5).measurable.inv).indicator (measurableSet_ball3 R).compl)
  have hmKj : Measurable wKj :=
    ENNReal.measurable_ofReal.comp
      ((((continuous_norm.pow 2).add continuous_const).pow 4).mul continuous_norm).measurable.inv
  have hmG : AEMeasurable (fun z : ConfigSpace n ↦ ‖g z‖ₑ ^ 2) volume := hg.eNorm.pow_const 2
  let F : (ConfigSpace n × Vec3) × Vec3 → ℝ≥0∞ :=
    fun p ↦ c0 * wKn p.2 * (wKj p.1.2 * (‖g p.1.1‖ₑ ^ 2))
  have hmF1 : AEMeasurable (fun zq : ConfigSpace n × Vec3 ↦ wKj zq.2 * (‖g zq.1‖ₑ ^ 2)) volume :=
    (hmKj.comp measurable_snd).aemeasurable.mul
      (hmG.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hmF : AEMeasurable F volume :=
    (aemeasurable_const.mul (hmKn.comp measurable_snd).aemeasurable).mul
      (hmF1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hmp := measurePreserving_chiStepSplit n j
  calc
    (∫⁻ x : ConfigSpace (n + 2), ‖chiStepTerm n D j g x‖ₑ ^ 2)
      ≤ ∫⁻ x : ConfigSpace (n + 2),
          F (((removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (n + 1))),
            x.1 j.castSucc), x.1 (Fin.last (n + 1))) := by
        refine lintegral_mono fun x ↦ (hpt x).trans_eq ?_
        dsimp [F, c0, wKn, wKj]
        ring
    _ = ∫⁻ p : (ConfigSpace n × Vec3) × Vec3, F p := by
        rw [← hmp.map_eq, lintegral_map' (hmp.map_eq ▸ hmF) hmp.aemeasurable]
    _ = (c0 * ∫⁻ kn : Vec3, wKn kn) *
          ((∫⁻ kj : Vec3, wKj kj) * ∫⁻ z : ConfigSpace n, ‖g z‖ₑ ^ 2) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmF]
        have hinner1 : ∀ z : ConfigSpace n × Vec3,
            (∫⁻ kn : Vec3, F (z, kn)) =
              (c0 * ∫⁻ kn : Vec3, wKn kn) * (wKj z.2 * ‖g z.1‖ₑ ^ 2) := by
          intro z
          dsimp only [F]
          rw [lintegral_mul_const'' _ (hmKn.aemeasurable.const_mul c0),
            lintegral_const_mul'' _ hmKn.aemeasurable]
        simp_rw [hinner1]
        rw [lintegral_const_mul'' _ hmF1]
        congr 1
        rw [Measure.volume_eq_prod, lintegral_prod _ hmF1]
        have hinner2 : ∀ z1 : ConfigSpace n,
            (∫⁻ kj : Vec3, wKj kj * ‖g z1‖ₑ ^ 2) =
              (∫⁻ kj : Vec3, wKj kj) * ‖g z1‖ₑ ^ 2 :=
          fun _ ↦ lintegral_mul_const'' _ hmKj.aemeasurable
        simp_rw [hinner2]
        rw [lintegral_const_mul'' _ hmG]
    _ = ENNReal.ofReal ((((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
          Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ))) *
          ∫⁻ z : ConfigSpace n, ‖g z‖ₑ ^ 2 := by
        have hKn_val : ∫⁻ kn : Vec3, wKn kn =
            ENNReal.ofReal (2 * Real.pi * Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ))) := by
          dsimp [wKn, R]
          rw [lintegral_compl_ball3_inv_norm_fifth hR, Real.log_exp]
          ring_nf
        rw [hKn_val, lintegral_weight_inv_norm_eq]
        dsimp [c0]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-- Every summand $\chi_{n+2, j} g$ belongs to $L^2(\mathrm{ConfigSpace}(n + 2))$ whenever $D$ is
measurable and $g \in L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem MemLp.chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))} (hD : MeasurableSet D)
    (j : Fin (n + 1)) {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    MemLp (Papers.arxiv_2311_12870.chiStepTerm n D j g) 2 volume := by
  let gLp : SectorHilbert n := hg.toLp g
  have hcongr := chiStepTerm_congr_ae D j (MemLp.coeFn_toLp hg)
  have hmain := memLp_two_and_norm_sq_le_of_lintegral
    (AEStronglyMeasurable.chiStepTerm hD j (Lp.aestronglyMeasurable gLp))
    (B := (((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
      Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖gLp‖ ^ 2)
    (by positivity) (by
      rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq gLp]
      exact chiStepTerm_lintegral_sq_le D j (Lp.aestronglyMeasurable gLp))
  exact hmain.1.ae_eq hcongr

private theorem memLp_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- The full step $\chi_{n+2} g$ belongs to $L^2(\mathrm{ConfigSpace}(n + 2))$ whenever $D$ is
measurable and $g \in L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem MemLp.chiStep {n : ℕ} {D : Set (PhotonMomenta (n + 1))} (hD : MeasurableSet D)
    {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    MemLp (Papers.arxiv_2311_12870.chiStep n D g) 2 volume := by
  have hbody : Papers.arxiv_2311_12870.chiStep n D g =
      fun x ↦ ∑ j : Fin (n + 1), Papers.arxiv_2311_12870.chiStepTerm n D j g x := by
    funext x; exact chiStep_apply n D g x
  rw [hbody]
  exact memLp_finsetSum Finset.univ fun j _ ↦ MemLp.chiStepTerm hD j hg

/-- The $L^2$ sector element $\chi_{n+2, j} g \in \mathrm{SectorHilbert}(n + 2)$. -/
def chiStepTermLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (j : Fin (n + 1)) (g : SectorHilbert n) : SectorHilbert (n + 2) :=
  (MemLp.chiStepTerm hD j (Lp.memLp g)).toLp (chiStepTerm n D j g)

/-- The $L^2$ sector element $\chi_{n+2} g \in \mathrm{SectorHilbert}(n + 2)$. -/
def chiStepLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) : SectorHilbert (n + 2) :=
  (MemLp.chiStep hD (Lp.memLp g)).toLp (chiStep n D g)

theorem coeFn_chiStepTermLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (j : Fin (n + 1)) (g : SectorHilbert n) :
    chiStepTermLp n D hD j g =ᵐ[volume] chiStepTerm n D j g :=
  MemLp.coeFn_toLp (MemLp.chiStepTerm hD j (Lp.memLp g))

theorem coeFn_chiStepLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) :
    chiStepLp n D hD g =ᵐ[volume] chiStep n D g :=
  MemLp.coeFn_toLp (MemLp.chiStep hD (Lp.memLp g))

private theorem coeFn_finsetSum_sector {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → SectorHilbert n) :
    ((∑ a ∈ s, v a : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ a ∈ s, v a x := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace n))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (v a) (∑ b ∈ s, v b), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

theorem chiStepLp_eq_sum (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) :
    chiStepLp n D hD g = ∑ j : Fin (n + 1), chiStepTermLp n D hD j g := by
  apply Lp.ext
  have hsum : (↑(∑ j : Fin (n + 1), chiStepTermLp n D hD j g) : ConfigSpace (n + 2) → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j : Fin (n + 1), chiStepTerm n D j g x := by
    filter_upwards [coeFn_finsetSum_sector Finset.univ (fun j ↦ chiStepTermLp n D hD j g),
      eventually_all.mpr fun j : Fin (n + 1) ↦ coeFn_chiStepTermLp n D hD j g] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  filter_upwards [coeFn_chiStepLp n D hD g, hsum] with x hx1 hx2
  rw [hx1, hx2, chiStep_apply]

/-- Sharpened super-exponential $L^2$ bound on $\chi_{n+2, j} g$ retaining the shell factor
$\exp(-\exp(n + 2))$. -/
theorem norm_chiStepTermLp_sq_le_sharpened (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (j : Fin (n + 1)) (g : SectorHilbert n) :
    ‖chiStepTermLp n D hD j g‖ ^ 2 ≤
      (((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  have hb := (memLp_two_and_norm_sq_le_of_lintegral
    (AEStronglyMeasurable.chiStepTerm hD j (Lp.aestronglyMeasurable g))
    (B := (((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
      Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2)
    (by positivity) (by
      rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq g]
      exact chiStepTerm_lintegral_sq_le D j (Lp.aestronglyMeasurable g))).2
  rwa [← Lp.norm_toLp (chiStepTerm n D j g) (MemLp.chiStepTerm hD j (Lp.memLp g))] at hb

/-- Recursive $L^2$ bound on $\chi_{n+2, j} g$ matching Section 5,
Eq. `\label{chi_n_j_norm_bound_rec}`:
$\|\chi_{n+2, j} g\|^2 \le \frac{(2\pi)^2 e^{-2(n+2)}}{n + 2} \|g\|^2$. -/
theorem norm_chiStepTermLp_sq_le (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (j : Fin (n + 1)) (g : SectorHilbert n) :
    ‖chiStepTermLp n D hD j g‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
  refine (norm_chiStepTermLp_sq_le_sharpened n D hD j g).trans ?_
  have hfrac : ((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) ≤ (2 * Real.pi) ^ 2 := by
    have h1 : ((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast; linarith
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact h1.trans (by nlinarith)
  have hexp := exp_neg_exp_le_inv_nat_add_two n
  calc
    (((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2
      ≤ (2 * Real.pi) ^ 2 * ((n + 2 : ℕ) : ℝ)⁻¹ * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
        gcongr
    _ = (2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
        ring

/-- Sharpened $L^2$ bound on the full step $\chi_{n+2} g$:
$\|\chi_{n+2} g\|^2 \le \frac{(n+1)(n+2)}{3} e^{-e^{n+2}} e^{-2(n+2)} \|g\|^2$. -/
theorem norm_chiStepLp_sq_le_sharpened (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) :
    ‖chiStepLp n D hD g‖ ^ 2 ≤
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) / 3) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  rw [chiStepLp_eq_sum]
  refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ
    (fun j : Fin (n + 1) ↦ chiStepTermLp n D hD j g)).trans ?_
  have hsum : (∑ j : Fin (n + 1), ‖chiStepTermLp n D hD j g‖ ^ 2) ≤
      ((n + 1 : ℕ) : ℝ) * ((((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2) := by
    calc
      (∑ j : Fin (n + 1), ‖chiStepTermLp n D hD j g‖ ^ 2)
        ≤ ∑ _j : Fin (n + 1), ((((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
            Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) *
            Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ norm_chiStepTermLp_sq_le_sharpened n D hD j g
      _ = ((n + 1 : ℕ) : ℝ) * ((((n + 2 : ℕ) : ℝ) / (3 * ((n + 1 : ℕ) : ℝ))) *
            Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) *
            Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2) := by
          simp
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  rw [hcard]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Recursive $L^2$ bound on $\chi_{n+2} g$ matching Section 5,
Eq. `\label{chi_n_norm_bound_rec}`:
$\|\chi_{n+2} g\|^2 \le (2\pi)^2 (n + 2) e^{-2(n+2)} \|g\|^2$. -/
theorem norm_chiStepLp_sq_le (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) :
    ‖chiStepLp n D hD g‖ ^ 2 ≤
      (2 * Real.pi) ^ 2 * ((n + 2 : ℕ) : ℝ) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  rw [chiStepLp_eq_sum]
  refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ
    (fun j : Fin (n + 1) ↦ chiStepTermLp n D hD j g)).trans ?_
  have hsum : (∑ j : Fin (n + 1), ‖chiStepTermLp n D hD j g‖ ^ 2) ≤
      ((n + 1 : ℕ) : ℝ) *
        ((2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2) := by
    calc
      (∑ j : Fin (n + 1), ‖chiStepTermLp n D hD j g‖ ^ 2)
        ≤ ∑ _j : Fin (n + 1),
            ((2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) /
              ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ norm_chiStepTermLp_sq_le n D hD j g
      _ = ((n + 1 : ℕ) : ℝ) *
            ((2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) /
              ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2) := by
          simp
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  rw [hcard]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    push_cast; nlinarith
  calc
    ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) *
        ((2 * Real.pi) ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2))
      = (2 * Real.pi) ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 2 : ℕ) : ℝ)) *
          Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by ring
    _ ≤ (2 * Real.pi) ^ 2 * ((n + 2 : ℕ) : ℝ) *
          Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by gcongr

/-- Every level of `chiTowerFn m D χm` belongs to $L^2$. -/
theorem MemLp.chiTowerFn {m : ℕ} {D : Set (PhotonMomenta (m + 1))} (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    ∀ k : ℕ, MemLp (Papers.arxiv_2311_12870.chiTowerFn m D χm k) 2 volume
  | 0 => Lp.memLp χm
  | k + 1 => MemLp.chiStep (MeasurableSet.chiTruncSet hD k) (MemLp.chiTowerFn hD χm k)

/-- The recursive $L^2$ sector tower $\chi_{m+2k} \in \mathrm{SectorHilbert}(m + 2k)$. -/
def chiTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) : ∀ k : ℕ, SectorHilbert (m + 2 * k)
  | 0 => χm
  | k + 1 => chiStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
      (chiTowerLp m D hD χm k)

@[simp]
theorem chiTowerLp_zero (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    chiTowerLp m D hD χm 0 = χm := by
  rfl

theorem chiTowerLp_succ (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (k : ℕ) :
    chiTowerLp m D hD χm (k + 1) =
      chiStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
        (chiTowerLp m D hD χm k) := by
  rfl

theorem coeFn_chiTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    ∀ k : ℕ, (chiTowerLp m D hD χm k : ConfigSpace (m + 2 * k) → ℂ) =ᵐ[volume]
      chiTowerFn m D χm k
  | 0 => EventuallyEq.rfl
  | k + 1 => by
    rw [chiTowerLp_succ, chiTowerFn_succ]
    exact (coeFn_chiStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
      (chiTowerLp m D hD χm k)).trans
      (chiStep_congr_ae (chiTruncSet m D k) (coeFn_chiTowerLp m D hD χm k))

/-- Exact product $L^2$ bound on $\chi_{m+2k}$ matching Section 5, Eq. `\label{chi_n_norm_bound}`:
$\|\chi_{m+2k}\|^2 \le \prod_{j=2,4,\dots}^{2k} ((2\pi)^2 j e^{-2(m+j)}) \|\chi_m\|^2$. -/
theorem norm_chiTowerLp_sq_le_decayProd (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ∀ k : ℕ, ‖chiTowerLp m D hD χm k‖ ^ 2 ≤ decayProd ((2 * Real.pi) ^ 2) m k * ‖χm‖ ^ 2
  | 0 => by simp
  | k + 1 => by
    rw [chiTowerLp_succ, decayProd_succ]
    have hstep := norm_chiStepLp_sq_le_sharpened (m + 2 * k) (chiTruncSet m D k)
      (MeasurableSet.chiTruncSet hD k) (chiTowerLp m D hD χm k)
    have hih := norm_chiTowerLp_sq_le_decayProd m D hD χm k
    let x : ℝ := ((m + 2 * k + 2 : ℕ) : ℝ)
    have hx_eq : x = (m : ℝ) + 2 * (k + 1 : ℝ) := by dsimp [x]; push_cast; ring
    have hcoef :
        (((m + 2 * k + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x) ≤
          (2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ) := by
      have h1 : (((m + 2 * k + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x) ≤
          x ^ 2 * Real.exp (-Real.exp x) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlt : ((m + 2 * k + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
        have hx0 : 0 ≤ x := by positivity
        nlinarith
      have h2 := exp_neg_exp_mul_sq_le_one (show 0 ≤ x by positivity)
      have h3 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ) := by
        have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
          have := Real.two_le_pi; nlinarith
        have hk1 : (1 : ℝ) ≤ (2 * (k + 1) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
        nlinarith
      exact (h1.trans h2).trans h3
    calc
      ‖chiStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
          (chiTowerLp m D hD χm k)‖ ^ 2
        ≤ ((((m + 2 * k + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x)) *
            Real.exp (-2 * x) * ‖chiTowerLp m D hD χm k‖ ^ 2 := by
          simpa [x, mul_assoc] using hstep
      _ ≤ ((2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ)) * Real.exp (-2 * x) *
            (decayProd ((2 * Real.pi) ^ 2) m k * ‖χm‖ ^ 2) := by
          refine mul_le_mul ?_ hih (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = decayProd ((2 * Real.pi) ^ 2) m k *
            ((2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ) *
              Real.exp (-2 * ((m : ℝ) + 2 * (k + 1 : ℝ)))) * ‖χm‖ ^ 2 := by
          rw [hx_eq]; ring

private theorem exp_neg_four_lt_inv_34 : Real.exp (-4 : ℝ) ≤ (1 : ℝ) / 34 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-- Geometric norm decay $\|\chi_{m+2(k+1)}\| \le \frac{1}{10} (1/2)^k \|\chi_m\|$ for all
$m, k \in \mathbb{N}$. -/
theorem norm_chiTowerLp_succ_le_geom (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    ‖chiTowerLp m D hD χm (k + 1)‖ ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χm‖ := by
  have hsq : ‖chiTowerLp m D hD χm (k + 1)‖ ^ 2 ≤
      ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χm‖) ^ 2 := by
    induction k with
    | zero =>
      rw [chiTowerLp_succ]
      have hstep := norm_chiStepLp_sq_le_sharpened m D hD χm
      let x : ℝ := ((m + 2 : ℕ) : ℝ)
      have h1 : (((m + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x) ≤ 1 / 3 := by
        have hle : ((m + 1 : ℕ) : ℝ) * x ≤ x ^ 2 := by
          have : ((m + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
          have : 0 ≤ x := by positivity
          nlinarith
        have h2 := exp_neg_exp_mul_sq_le_one (show 0 ≤ x by positivity)
        calc
          (((m + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x)
            ≤ (x ^ 2 / 3) * Real.exp (-Real.exp x) := by gcongr
          _ = (1 / 3) * (x ^ 2 * Real.exp (-Real.exp x)) := by ring
          _ ≤ (1 / 3) * 1 := by gcongr
          _ = 1 / 3 := by ring
      have h2 : Real.exp (-2 * x) ≤ (1 : ℝ) / 34 := by
        refine (Real.exp_le_exp.mpr ?_).trans exp_neg_four_lt_inv_34
        dsimp [x]; push_cast; linarith
      calc
        ‖chiStepLp m (chiTruncSet m D 0) (MeasurableSet.chiTruncSet hD 0) χm‖ ^ 2
          ≤ ((((m + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x)) *
              Real.exp (-2 * x) * ‖χm‖ ^ 2 := by
            simpa [x, mul_assoc] using hstep
        _ ≤ (1 / 3 : ℝ) * (1 / 34 : ℝ) * ‖χm‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ 0 * ‖χm‖) ^ 2 := by
            have : (0 : ℝ) ≤ ‖χm‖ ^ 2 := sq_nonneg _
            nlinarith
    | succ k ih =>
      rw [chiTowerLp_succ]
      have hstep := norm_chiStepLp_sq_le_sharpened (m + 2 * (k + 1)) (chiTruncSet m D (k + 1))
        (MeasurableSet.chiTruncSet hD (k + 1)) (chiTowerLp m D hD χm (k + 1))
      let x : ℝ := ((m + 2 * (k + 1) + 2 : ℕ) : ℝ)
      have h1 : (((m + 2 * (k + 1) + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x) ≤ 1 := by
        have hle : ((m + 2 * (k + 1) + 1 : ℕ) : ℝ) * x / 3 ≤ x ^ 2 := by
          have : ((m + 2 * (k + 1) + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
          have : 0 ≤ x := by positivity
          nlinarith
        exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
          (exp_neg_exp_mul_sq_le_one (show 0 ≤ x by positivity))
      have h2 : Real.exp (-2 * x) ≤ (1 / 2 : ℝ) ^ 2 := by
        refine ((Real.exp_le_exp.mpr ?_).trans exp_neg_four_lt_inv_34).trans (by norm_num)
        dsimp [x]; push_cast; linarith
      calc
        ‖chiStepLp (m + 2 * (k + 1)) (chiTruncSet m D (k + 1))
            (MeasurableSet.chiTruncSet hD (k + 1)) (chiTowerLp m D hD χm (k + 1))‖ ^ 2
          ≤ ((((m + 2 * (k + 1) + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x)) *
              Real.exp (-2 * x) * ‖chiTowerLp m D hD χm (k + 1)‖ ^ 2 := by
            simpa [x, mul_assoc] using hstep
        _ ≤ 1 * (1 / 2 : ℝ) ^ 2 * ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χm‖) ^ 2 := by
            refine mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) ih (sq_nonneg _)
              (by positivity)
        _ = ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * ‖χm‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### 3. Fock State `mkCandidateChi`, Candidate Set `candidateSetW`, and $W \subseteq V$ -/

/-- Square-integrability requirement on $\hat A^-_m \chi_m$: vacuous at $m = 0$, and requiring
`MemLp (aMinusSector m' χm) 2 volume` when $m = m' + 1$. -/
def aMinusBaseMemLp : ∀ m : ℕ, SectorHilbert m → Prop
  | 0, _ => True
  | m' + 1, χm => MemLp (aMinusSector m' χm) 2 volume

@[simp]
theorem aMinusBaseMemLp_zero (χ0 : SectorHilbert 0) : aMinusBaseMemLp 0 χ0 ↔ True :=
  Iff.rfl

@[simp]
theorem aMinusBaseMemLp_succ (m' : ℕ) (χm : SectorHilbert (m' + 1)) :
    aMinusBaseMemLp (m' + 1) χm ↔ MemLp (aMinusSector m' χm) 2 volume :=
  Iff.rfl

/-- The Fock vector $\ket{\hat A^-_m \chi_m}$ (`0` at $m = 0$, and the $(m-1)$-photon sector state
at $m \ge 1$). -/
def aMinusBaseKet : ∀ (m : ℕ) (χm : SectorHilbert m), aMinusBaseMemLp m χm → FockHilbert
  | 0, _, _ => 0
  | m' + 1, χm, h =>
    let hm : MemLp (aMinusSector m' χm) 2 volume := h
    ketSector m' (hm.toLp (aMinusSector m' χm))

@[simp]
theorem aMinusBaseKet_zero (χ0 : SectorHilbert 0) (h : aMinusBaseMemLp 0 χ0) :
    aMinusBaseKet 0 χ0 h = 0 := by
  rfl

@[simp]
theorem aMinusBaseKet_succ (m' : ℕ) (χm : SectorHilbert (m' + 1))
    (h : aMinusBaseMemLp (m' + 1) χm) :
    aMinusBaseKet (m' + 1) χm h =
      ketSector m' (MemLp.toLp (aMinusSector m' χm) ((aMinusBaseMemLp_succ m' χm).mp h)) := by
  rfl

/-- Summability in `FockHilbert` of the single-sector states $\ket{\chi_{m+2k}}$. -/
theorem summable_ketSector_chiTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    Summable (fun k : ℕ ↦ ketSector (m + 2 * k) (chiTowerLp m D hD χm k)) := by
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_geometric_two).mul_left (1 / 10 : ℝ)).mul_right ‖χm‖)
  rw [norm_ketSector]
  simpa [mul_assoc] using norm_chiTowerLp_succ_le_geom m D hD χm k

/-- The multi-photon candidate Fock state $\ket{\chi} = \sum_{k=0}^\infty \ket{\chi_{m+2k}} \in
\mathbf{H}$. -/
def mkCandidateChi (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) : FockHilbert :=
  ∑' k : ℕ, ketSector (m + 2 * k) (chiTowerLp m D hD χm k)

theorem mkCandidateChi_def (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    mkCandidateChi m D hD χm = ∑' k : ℕ, ketSector (m + 2 * k) (chiTowerLp m D hD χm k) := by
  rfl

private def fockEvalCLM (n : ℕ) : FockHilbert →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun ψ ↦ by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero ψ n)

private theorem tsum_fock_apply {f : ℕ → FockHilbert} (hf : Summable f) (n : ℕ) :
    (∑' k : ℕ, f k) n = ∑' k : ℕ, f k n :=
  (fockEvalCLM n).map_tsum hf

@[simp]
theorem mkCandidateChi_apply_even (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    mkCandidateChi m D hD χm (m + 2 * k) = chiTowerLp m D hD χm k := by
  rw [mkCandidateChi_def, tsum_fock_apply (summable_ketSector_chiTowerLp m D hD χm),
    tsum_eq_single k]
  · simp
  · intro k' hk'
    exact ketSector_apply_of_ne _ (by omega)

theorem mkCandidateChi_apply_of_forall_ne (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) {n : ℕ} (hn : ∀ k : ℕ, n ≠ m + 2 * k) :
    mkCandidateChi m D hD χm n = 0 := by
  rw [mkCandidateChi_def, tsum_fock_apply (summable_ketSector_chiTowerLp m D hD χm)]
  simp [ketSector_apply_of_ne _ (hn _)]

/-- Series $L^2$ norm bound on $\ket{\chi}$ matching Section 6, Eq. `\label{chi_norm_bound}`:
$\|\chi\|^2 \le
  \sum_{k=0}^\infty \prod_{j=2,4,\dots}^{2k} ((2\pi)^2 j e^{-2(m+j)}) \|\chi_m\|^2$. -/
theorem norm_mkCandidateChi_sq_le_tsum (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖mkCandidateChi m D hD χm‖ ^ 2 ≤
      (∑' k : ℕ, decayProd ((2 * Real.pi) ^ 2) m k) * ‖χm‖ ^ 2 := by
  rw [fock_norm_sq_eq_tsum]
  have hinj : Function.Injective (fun k : ℕ ↦ m + 2 * k) := by
    intro k₁ k₂ h
    dsimp at h
    omega
  have hsupp : Function.support (fun n : ℕ ↦ ‖mkCandidateChi m D hD χm n‖ ^ 2) ⊆
      Set.range (fun k : ℕ ↦ m + 2 * k) := by
    intro n hn
    by_contra hnot
    apply hn
    dsimp only
    rw [mkCandidateChi_apply_of_forall_ne m D hD χm fun k hk ↦ hnot ⟨k, hk.symm⟩, norm_zero,
      zero_pow two_ne_zero]
  rw [← hinj.tsum_eq hsupp]
  simp_rw [mkCandidateChi_apply_even]
  have hC : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
  rw [← tsum_mul_right]
  refine (Summable.of_nonneg_of_le (fun k ↦ sq_nonneg _)
    (norm_chiTowerLp_sq_le_decayProd m D hD χm)
    ((summable_decayProd hC m).mul_right (‖χm‖ ^ 2))).tsum_le_tsum
    (norm_chiTowerLp_sq_le_decayProd m D hD χm)
    ((summable_decayProd hC m).mul_right (‖χm‖ ^ 2))

/-- Uniform $L^2$ norm bound $\|\chi\|^2 \le C_2 \|\chi_m\|^2$ across all $m \in \mathbb{N}$
matching Section 6, Eq. `\label{chi_norm_bound_simult}`. -/
theorem norm_mkCandidateChi_sq_le_constC2 (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖mkCandidateChi m D hD χm‖ ^ 2 ≤ constC2 * ‖χm‖ ^ 2 :=
  (norm_mkCandidateChi_sq_le_tsum m D hD χm).trans
    (mul_le_mul_of_nonneg_right (tsum_decayProd_le_constC2 m) (sq_nonneg _))

/-- Tail proximity bound $\|\ket{\chi} - \ket{\chi_m}\| \le \frac{1}{5} \|\chi_m\|$. -/
theorem norm_mkCandidateChi_sub_ketSector_le (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖mkCandidateChi m D hD χm - ketSector m χm‖ ≤ (1 / 5 : ℝ) * ‖χm‖ := by
  have hsub : mkCandidateChi m D hD χm - ketSector m χm =
      ∑' k : ℕ, ketSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1)) := by
    have hs := summable_ketSector_chiTowerLp m D hD χm
    rw [mkCandidateChi_def, hs.tsum_eq_zero_add]
    simp
  rw [hsub]
  have hs_tail : Summable (fun k : ℕ ↦
      ‖ketSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_geometric_two).mul_left (1 / 10 : ℝ)).mul_right ‖χm‖)
    rw [norm_ketSector]
    simpa [mul_assoc] using norm_chiTowerLp_succ_le_geom m D hD χm k
  refine (norm_tsum_le_tsum_norm hs_tail).trans ?_
  calc
    (∑' k : ℕ, ‖ketSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1))‖)
      ≤ ∑' k : ℕ, (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖χm‖) := by
        refine hs_tail.tsum_le_tsum (fun k ↦ ?_)
          (((summable_geometric_two).mul_right ‖χm‖).mul_left (1 / 10 : ℝ))
        rw [norm_ketSector]
        simpa [mul_assoc] using norm_chiTowerLp_succ_le_geom m D hD χm k
    _ = (1 / 10 : ℝ) * ((∑' k : ℕ, (1 / 2 : ℝ) ^ k) * ‖χm‖) := by
        rw [tsum_mul_left, tsum_mul_right]
    _ = (1 / 5 : ℝ) * ‖χm‖ := by
        rw [tsum_geometric_two]
        ring

/-- Support theorem (Section 4): if $F_{m+1} \subseteq D$, then for every $k \in \mathbb{N}$,
$\chi_{m+2(k+1)}$ vanishes outside $F_{m+2(k+1)} \times \mathbb{R}^3$. -/
theorem support_chiTowerFn_succ_subset_setF {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hFD : setF (m + 1) ⊆ D) (χ0 : ConfigSpace m → ℂ) :
    ∀ k : ℕ, Function.support (chiTowerFn m D χ0 (k + 1)) ⊆
      setF (m + 2 * (k + 1)) ×ˢ Set.univ
  | 0 => by
    intro x hx
    rw [Function.mem_support, chiTowerFn_succ, chiStep_apply] at hx
    obtain ⟨j, hj, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [chiStepTerm_apply] at hterm
    have hmem : x.1 ∈ shellE (m + 2 * 0 + 1) ∩ extendPhotonSet (chiTruncSet m D 0)ᶜ := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hterm
      exact hterm (by simp)
    have hinit_notD : Fin.init x.1 ∉ D := by
      have h2 : x.1 ∈ extendPhotonSet Dᶜ := by simpa using hmem.2
      rwa [mem_extendPhotonSet, mem_compl_iff] at h2
    refine ⟨?_, trivial⟩
    change x.1 ∈ setF (m + 2)
    rw [setF_add_two]
    exact self_subset_symmetrizeSet _
      ⟨(mem_extendPhotonSet _ _).mpr fun hF ↦ hinit_notD (hFD hF), hmem.1⟩
  | k + 1 => by
    intro x hx
    have ih := support_chiTowerFn_succ_subset_setF hFD χ0 k
    rw [Function.mem_support, chiTowerFn_succ, chiStep_apply] at hx
    obtain ⟨j, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [chiStepTerm_apply] at hterm
    have hmem : x.1 ∈ shellE (m + 2 * (k + 1) + 1) ∩
        extendPhotonSet (chiTruncSet m D (k + 1))ᶜ := by
      by_contra hnot
      rw [Set.indicator_of_notMem hnot] at hterm
      exact hterm (by simp)
    have hg_ne : chiTowerFn m D χ0 (k + 1)
        (removeCoord j (Fin.init x.1),
          x.2 + x.1 j.castSucc + x.1 (Fin.last (m + 2 * (k + 1) + 1))) ≠ 0 :=
      right_ne_zero_of_mul hterm
    have hprev : removeCoord j (Fin.init x.1) ∈ setF (m + 2 * (k + 1)) := (ih hg_ne).1
    have hnotF : Fin.init x.1 ∉ setF (m + 2 * (k + 1) + 1) :=
      fun hF ↦ removeCoord_notMem_setF_of_mem_setF hF j hprev
    refine ⟨?_, trivial⟩
    change x.1 ∈ setF ((m + 2 * (k + 1)) + 2)
    rw [setF_add_two]
    exact self_subset_symmetrizeSet _ ⟨(mem_extendPhotonSet _ _).mpr hnotF, hmem.1⟩

/-- Pointwise vanishing of $1_{F_{m+2(k+1)}^\complement \times \mathbb{R}^3} \chi_{m+2(k+1)}$ when
$F_{m+1} \subseteq D$. -/
theorem indicatorTCompl_chiTowerFn_succ_eq_zero {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hFD : setF (m + 1) ⊆ D) (χ0 : ConfigSpace m → ℂ) (k : ℕ) :
    indicatorTCompl (m + 2 * (k + 1)) (chiTowerFn m D χ0 (k + 1)) = 0 := by
  ext x
  rw [indicatorTCompl_apply, Pi.zero_apply]
  by_cases hx : x ∈ (setF (m + 2 * (k + 1)))ᶜ ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hx]
    by_contra hne
    exact hx.1 (support_chiTowerFn_succ_subset_setF hFD χ0 k hne).1
  · exact Set.indicator_of_notMem hx _

/-- Action of $\hat 1_{T^\complement}$ on $\ket{\chi}$ (Section 4):
$\hat 1_{T^\complement} \ket{\chi} = \ket{1_{F_m^\complement \times \mathbb{R}^3} \chi_m}$. -/
theorem projTCompl_mkCandidateChi {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) (hFD : setF (m + 1) ⊆ D) (χm : SectorHilbert m) :
    projTCompl (mkCandidateChi m D hD χm) = ketSector m (projTComplSector m χm) := by
  apply lp.ext; funext n
  rw [projTCompl_apply]
  by_cases hnm : n = m
  · subst hnm
    have hev : mkCandidateChi n D hD χm n = χm := by
      simpa using mkCandidateChi_apply_even n D hD χm 0
    rw [hev, ketSector_apply_self]
  · rw [ketSector_apply_of_ne _ hnm]
    by_cases hex : ∃ k : ℕ, n = m + 2 * k
    · rcases hex with ⟨k, rfl⟩
      cases k with
      | zero => exact False.elim (hnm (by omega))
      | succ k =>
        rw [mkCandidateChi_apply_even]
        apply Lp.ext
        filter_upwards [coeFn_projTComplSector (m + 2 * (k + 1))
          (chiTowerLp m D hD χm (k + 1)),
          coeFn_chiTowerLp m D hD χm (k + 1), Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2 hz
        rw [hx1, hz, Pi.zero_apply, indicatorTCompl_apply]
        by_cases hxm : x ∈ (setF (m + 2 * (k + 1)))ᶜ ×ˢ (Set.univ : Set Vec3)
        · rw [Set.indicator_of_mem hxm, hx2]
          have h0 := congr_fun (indicatorTCompl_chiTowerFn_succ_eq_zero hFD χm k) x
          rwa [indicatorTCompl_apply, Set.indicator_of_mem hxm, Pi.zero_apply] at h0
        · exact Set.indicator_of_notMem hxm _
    · push Not at hex
      rw [mkCandidateChi_apply_of_forall_ne m D hD χm hex, map_zero]

/-- The candidate set $W \subseteq \mathbf{H}$ from Section 4. -/
def candidateSetW : Set FockHilbert :=
  {χ : FockHilbert | ∃ (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m),
      setF (m + 1) ⊆ D ∧
      symmetrizeSet D = D ∧
      aMinusBaseMemLp m χm ∧
      MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume ∧
      χ = mkCandidateChi m D hD χm}

@[simp]
theorem mem_candidateSetW_iff (χ : FockHilbert) :
    χ ∈ candidateSetW ↔
      ∃ (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
        (χm : SectorHilbert m),
        setF (m + 1) ⊆ D ∧
        symmetrizeSet D = D ∧
        aMinusBaseMemLp m χm ∧
        MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume ∧
        χ = mkCandidateChi m D hD χm :=
  Iff.rfl

theorem mkCandidateChi_mem_candidateSetW {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) (hFD : setF (m + 1) ⊆ D) (hSym : symmetrizeSet D = D)
    {χm : SectorHilbert m} (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    mkCandidateChi m D hD χm ∈ candidateSetW :=
  ⟨m, D, hD, χm, hFD, hSym, hMinus, hPlus, rfl⟩

/-- Every candidate state constructed from $F_{m+1} \subseteq D$ with
$1_{D \times \mathbb{R}^3} \hat A^+_m \chi_m \in L^2$ belongs to $V$. -/
theorem inDomainV_mkCandidateChi {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) (hFD : setF (m + 1) ⊆ D) {χm : SectorHilbert m}
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    inDomainV (mkCandidateChi m D hD χm) := by
  let χ := mkCandidateChi m D hD χm
  have hproj := projTCompl_mkCandidateChi hD hFD χm
  have hv_zero : ∀ n : ℕ, n ≠ m → vSectorFn χ n =ᵐ[volume] 0 := by
    intro n hnm
    have hcomp : indicatorTCompl n (χ n) =ᵐ[volume] 0 := by
      have hsec : projTComplSector n (χ n) = 0 := by
        have h1 := congr_arg (fun ψ : FockHilbert ↦ ψ n) hproj
        simpa [χ, projTCompl_apply, ketSector_apply_of_ne _ hnm] using h1
      refine (coeFn_projTComplSector n (χ n)).symm.trans ?_
      rw [hsec]
      exact Lp.coeFn_zero ℂ 2 volume
    have haplus : aPlusSector n (indicatorTCompl n (χ n)) =ᵐ[volume] 0 := by
      refine (aPlusSector_congr_ae hcomp).trans (Eventually.of_forall fun x ↦ ?_)
      simp [aPlusSector_apply, aPlusTerm_apply]
    filter_upwards [haplus] with x hx
    rw [vSectorFn_def, indicatorT_apply, Pi.zero_apply]
    by_cases hxm : x ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hxm]
      exact hx
    · exact Set.indicator_of_notMem hxm _
  have hv_m : vSectorFn χ m =
      (setF (m + 1) ×ˢ Set.univ).indicator
        ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) := by
    have hχm : χ m = χm := by
      simpa [χ] using mkCandidateChi_apply_even m D hD χm 0
    rw [vSectorFn_eq_indicatorT_aPlusSector, hχm, indicatorT_def]
    ext x
    by_cases hxm : x ∈ setF (m + 1) ×ˢ (Set.univ : Set Vec3)
    · have hxD : x ∈ D ×ˢ (Set.univ : Set Vec3) := ⟨hFD hxm.1, trivial⟩
      rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm, Set.indicator_of_mem hxD]
    · rw [Set.indicator_of_notMem hxm, Set.indicator_of_notMem hxm]
  rw [inDomainV_iff]
  refine ⟨fun n ↦ ?_, ?_⟩
  · by_cases hnm : n = m
    · subst hnm
      rw [hv_m]
      exact MemLp.indicator
        (((MeasurableSet.setF (n + 1)).prod MeasurableSet.univ).nullMeasurableSet) hPlus
    · exact (MemLp.zero : MemLp (0 : ConfigSpace (n + 1) → ℂ) 2 volume).ae_eq (hv_zero n hnm).symm
  · refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
    have hnm : n ≠ m := by simpa using hn
    rw [eLpNorm_congr_ae (hv_zero n hnm), eLpNorm_zero, ENNReal.toReal_zero,
      zero_pow two_ne_zero]

/-- Section 4 main theorem: $W \subseteq V$. -/
theorem candidateSetW_subset_inDomainV : candidateSetW ⊆ {ψ | inDomainV ψ} := by
  rintro _ ⟨m, D, hD, χm, hFD, _, _, hPlus, rfl⟩
  exact inDomainV_mkCandidateChi hD hFD hPlus

end Papers.arxiv_2311_12870
end
end
