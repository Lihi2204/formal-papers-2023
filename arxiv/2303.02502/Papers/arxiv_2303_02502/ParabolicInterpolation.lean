module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPointwise
public import Papers.arxiv_2303_02502.ParabolicRegularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Continuous-in-Time Interpolation, Arzelà–Ascoli Compactness, and Viscosity Solutions

Piecewise-linear temporal interpolation Eq. (5.13) and Euler form Eq. (5.14) of
the spatially continuous explicit parabolic scheme Eq. (5.7), uniform space-time `L^\infty`
and continuity-modulus bounds, Arzelà–Ascoli extraction of a locally uniformly convergent
subsequence, and the parabolic fractional `p`-Laplacian viscosity solution predicates
(Definition 5.1) with exact subsolution/supersolution duality, verbatim-local discrepancy
counterexamples, and `[Nontrivial]` witnesses.

## Main declarations
* `interpTimeIndex`, `interpSchemeSol`,
  `interpSchemeSol_eq_linear`, `interpSchemeSol_timeGridPoint`,
  `interpSchemeSol_zero`, `interpSchemeSol_eq_euler`,
  `spaceSchemeSol_neg`, `interpSchemeSol_neg`.
* `abs_interpSchemeSol_le`, `timeHolderModulus`,
  `exists_interpSchemeSol_spaceTime_modulus`,
  `continuousOn_interpSchemeSol`,
  `exists_subseq_tendstoLocallyUniformly_interpSchemeSol`.
* `posFracPLaplacianPV`, `posFracPLaplacianPV_neg`,
  `IsParabolicFracPLapViscSupersol`, `IsParabolicFracPLapViscSubsol`,
  `IsParabolicFracPLapViscSol`, `isBoundedContDiffOn_spatial_slice`,
  `exists_tendsto_negFracPLaplacianPV_of_isBoundedContDiffOn`,
  `isParabolicFracPLapViscSubsol_iff_neg_supersol`,
  `not_verbatim_local_viscSupersol_zero`,
  `not_discontinuous_Ioo_viscSupersol_zero`,
  `not_isParabolicFracPLapViscSupersol_jump_down`,
  `isParabolicFracPLapViscSol_linear_time`,
  `not_isParabolicFracPLapViscSupersol_zero_one`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Eq. (5.13) (line 1598), Eq. (5.14) (line 1601), space-time `L^\infty` and equicontinuity
  bounds (lines 1604–1610), Arzelà–Ascoli Corollary 5.6 (lines 1611–1613), and Definition 5.1
  (lines 1617–1623).

## Formalization notes
* **Nonlocal global touching in Definition 5.1**: Line 1621 states `\varphi(x, t) \le u(x, t)`
  only locally on `B_R(x_0) \times (t_0 - R, t_0)`, whereas `(-\Delta)_p^s \varphi(x_0, t_0)` is
  nonlocal and depends on `\varphi(\cdot, t_0)` across all of `\mathbb{R}^d`. Under the verbatim
  local-only touching condition, even `u \equiv 0` fails to be a viscosity supersolution for
  `u_0 = 0, f = 0` (`not_verbatim_local_viscSupersol_zero`), because `\varphi` can
  vanish on `B_R(x_0)` and equal `+1` outside `B_1(0)`, yielding
  `(-\Delta)_p^s \varphi(x_0, t_0) < 0`. `IsParabolicFracPLapViscSupersol` and
  `IsParabolicFracPLapViscSubsol` repair this with global-in-space touching on
  `\mathbb{R}^d \times (\max(0, t_0 - R), t_0)` and
  `ContinuousOn \varphi (\mathbb{R}^d \times [0, T])`.
* **Index range typo in Eq. (5.13)**: Line 1598 writes `j = 0, \dots, N` where the upper
  endpoint `t_{j+1}` requires `j = 0, \dots, N - 1` (`j : Fin N`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Continuous-in-Time Interpolation (Eq. (5.13), Eq. (5.14)) -/

section TimeInterpolation

variable {d : ℕ}

/-- Cell index `j = min (N - 1) ⌊t / τ⌋₊` selecting the time subinterval `[t_j, t_{j+1}]`. -/
def interpTimeIndex (τ : ℝ) (N : ℕ) (t : ℝ) : ℕ := min (N - 1) ⌊t / τ⌋₊

/-- Definitional unfolding of `interpTimeIndex`. -/
theorem interpTimeIndex_def (τ : ℝ) (N : ℕ) (t : ℝ) :
    interpTimeIndex τ N t = min (N - 1) ⌊t / τ⌋₊ := by rfl

/-- When `1 ≤ N`, `interpTimeIndex τ N t < N`. -/
theorem interpTimeIndex_lt {τ : ℝ} {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    interpTimeIndex τ N t < N :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)

/-- For `0 < τ` and `0 ≤ t`, `timeGridPoint τ (interpTimeIndex τ N t) ≤ t`. -/
theorem timeGridPoint_interpTimeIndex_le {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    timeGridPoint τ (interpTimeIndex τ N t) ≤ t := by
  rw [timeGridPoint_def, interpTimeIndex_def]
  have hle : ((min (N - 1) ⌊t / τ⌋₊ : ℕ) : ℝ) ≤ t / τ :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg ht hτ.le))
  exact (mul_le_mul_of_nonneg_left hle hτ.le).trans_eq (mul_div_cancel₀ t hτ.ne')

/-- For `0 < τ`, `1 ≤ N`, and `t ≤ timeGridPoint τ N`,
`t ≤ timeGridPoint τ (interpTimeIndex τ N t + 1)`. -/
theorem le_timeGridPoint_interpTimeIndex_succ {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (htN : t ≤ timeGridPoint τ N) :
    t ≤ timeGridPoint τ (interpTimeIndex τ N t + 1) := by
  rw [interpTimeIndex_def]
  rcases le_total (N - 1) ⌊t / τ⌋₊ with hle | hge
  · rw [min_eq_left hle, Nat.sub_add_cancel hN]; exact htN
  · rw [min_eq_right hge, timeGridPoint_def]
    have hlt : t / τ < ((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / τ)
    exact (mul_div_cancel₀ t hτ.ne').symm.le.trans (mul_le_mul_of_nonneg_left hlt.le hτ.le)

/-- Piecewise-linear continuous-in-time interpolation Eq. (5.13) of `spaceSchemeSol`. -/
def interpSchemeSol (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    let j := interpTimeIndex τ N t
    ((timeGridPoint τ (j + 1) - t) / τ) *
        spaceSchemeSol ω p h τ N u₀ f ⟨j, Nat.lt_succ_of_lt (interpTimeIndex_lt hN t)⟩ x +
      ((t - timeGridPoint τ j) / τ) *
        spaceSchemeSol ω p h τ N u₀ f ⟨j + 1, Nat.succ_lt_succ (interpTimeIndex_lt hN t)⟩ x
  else u₀ x

/-- Definitional unfolding of `interpSchemeSol`. -/
theorem interpSchemeSol_def (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    interpSchemeSol ω p h τ N u₀ f x t =
      if hN : 1 ≤ N then
        let j := interpTimeIndex τ N t
        ((timeGridPoint τ (j + 1) - t) / τ) *
            spaceSchemeSol ω p h τ N u₀ f ⟨j, Nat.lt_succ_of_lt (interpTimeIndex_lt hN t)⟩ x +
          ((t - timeGridPoint τ j) / τ) *
            spaceSchemeSol ω p h τ N u₀ f ⟨j + 1, Nat.succ_lt_succ (interpTimeIndex_lt hN t)⟩ x
      else u₀ x := by rfl

private lemma interpSchemeSol_of_idx {ω : (Fin d → ℤ) → ℝ} {p h τ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    {m : ℕ} (hm : m < N) (hidx : interpTimeIndex τ N t = m) :
    interpSchemeSol ω p h τ N u₀ f x t =
      ((timeGridPoint τ (m + 1) - t) / τ) *
          spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm⟩ x +
        ((t - timeGridPoint τ m) / τ) *
          spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.succ_lt_succ hm⟩ x := by
  rw [interpSchemeSol_def, dite_eq_left hN]
  have hfin1 : (⟨interpTimeIndex τ N t, Nat.lt_succ_of_lt (interpTimeIndex_lt hN t)⟩ :
      Fin (N + 1)) = ⟨m, Nat.lt_succ_of_lt hm⟩ := Fin.ext hidx
  have hfin2 : (⟨interpTimeIndex τ N t + 1, Nat.succ_lt_succ (interpTimeIndex_lt hN t)⟩ :
      Fin (N + 1)) = ⟨m + 1, Nat.succ_lt_succ hm⟩ := Fin.ext (by simp [hidx])
  dsimp only; rw [hfin1, hfin2, hidx]

/-- Exact piecewise-linear formula Eq. (5.13) on every subinterval `[t_j, t_{j+1}]`
(`j : Fin N`) for `0 < τ`. -/
theorem interpSchemeSol_eq_linear (ω : (Fin d → ℤ) → ℝ) (p h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1))) :
    interpSchemeSol ω p h τ N u₀ f x t =
      ((timeGridPoint τ (j.1 + 1) - t) / τ) * spaceSchemeSol ω p h τ N u₀ f j.castSucc x +
        ((t - timeGridPoint τ j.1) / τ) * spaceSchemeSol ω p h τ N u₀ f j.succ x := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos j).ne')
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hfloor : ⌊timeGridPoint τ (j.1 + 1) / τ⌋₊ = j.1 + 1 := by
      rw [timeGridPoint_def, mul_div_cancel_left₀ _ hτ.ne', Nat.floor_natCast]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt j.isLt) with hlt | heq
    · have hidx : interpTimeIndex τ N (timeGridPoint τ (j.1 + 1)) = j.1 + 1 := by
        rw [interpTimeIndex_def, hfloor, min_eq_right (Nat.succ_le_of_lt hlt)]
      rw [interpSchemeSol_of_idx hN (by omega : j.1 + 1 < N) hidx]
      simp only [timeGridPoint_succ, add_sub_cancel_left, div_self hτ.ne', sub_self, zero_div,
        one_mul, zero_mul, add_zero, zero_add]
      rfl
    · exact interpSchemeSol_of_idx hN j.isLt (by
        rw [interpTimeIndex_def, hfloor, ← heq, min_eq_left (Nat.le_succ _)])
  · have hj_le : (j.1 : ℝ) ≤ t / τ := by
      rw [le_div_iff₀ hτ, mul_comm]; simpa [timeGridPoint_def] using ht.1
    have hlt_div : t / τ < (j.1 : ℝ) + 1 := by
      rw [div_lt_iff₀ hτ, mul_comm]
      linarith [ht_lt, show timeGridPoint τ (j.1 + 1) = τ * ((j.1 : ℝ) + 1) by
        rw [timeGridPoint_def, Nat.cast_add, Nat.cast_one]]
    have hfloor : ⌊t / τ⌋₊ = j.1 :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hj_le)).mpr ⟨hj_le, hlt_div⟩
    exact interpSchemeSol_of_idx hN j.isLt (by
      rw [interpTimeIndex_def, hfloor, min_eq_right (Nat.le_sub_one_of_lt j.isLt)])

/-- Agreement of `interpSchemeSol` with `spaceSchemeSol` at every time grid point `t_j`
(`j : Fin (N + 1)`) when `0 < τ` and `1 ≤ N`. -/
theorem interpSchemeSol_timeGridPoint (ω : (Fin d → ℤ) → ℝ) (p h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (hN : 1 ≤ N) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin (N + 1)) :
    interpSchemeSol ω p h τ N u₀ f x (timeGridPoint τ j.1) =
      spaceSchemeSol ω p h τ N u₀ f j x := by
  by_cases hj : j.1 < N
  · have hmem : timeGridPoint τ j.1 ∈
        Set.Icc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1)) := by
      rw [Set.mem_Icc, timeGridPoint_succ]; exact ⟨le_rfl, by linarith⟩
    rw [interpSchemeSol_eq_linear ω p h hτ u₀ f x ⟨j.1, hj⟩ hmem]
    simp only [timeGridPoint_succ, add_sub_cancel_left, div_self hτ.ne', sub_self, zero_div,
      one_mul, zero_mul, add_zero]
    rfl
  · have hjN : j.1 = N := by omega
    let k : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hk1 : k.1 + 1 = N := Nat.sub_add_cancel hN
    have htj_eq : timeGridPoint τ j.1 = timeGridPoint τ (k.1 + 1) := by rw [hjN, hk1]
    have hmem : timeGridPoint τ j.1 ∈
        Set.Icc (timeGridPoint τ k.1) (timeGridPoint τ (k.1 + 1)) := by
      rw [htj_eq, Set.mem_Icc, timeGridPoint_succ]; exact ⟨by linarith, le_rfl⟩
    rw [interpSchemeSol_eq_linear ω p h hτ u₀ f x k hmem, htj_eq, timeGridPoint_succ,
      sub_self, zero_div, add_sub_cancel_left, div_self hτ.ne', zero_mul, one_mul, zero_add]
    congr 1; exact Fin.ext (by simp [k, hk1, hjN])

/-- Initial condition `interpSchemeSol ... x 0 = u₀ x` for `0 < τ`. -/
@[simp, grind =]
theorem interpSchemeSol_zero (ω : (Fin d → ℤ) → ℝ) (p h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    interpSchemeSol ω p h τ N u₀ f x 0 = u₀ x := by
  by_cases hN : 1 ≤ N
  · rw [← timeGridPoint_zero τ, show (0 : ℕ) = (0 : Fin (N + 1)).1 from rfl,
      interpSchemeSol_timeGridPoint ω p h hτ hN u₀ f x 0, spaceSchemeSol_zero]
  · rw [interpSchemeSol_def, dite_eq_right hN]

/-- Euler representation Eq. (5.14) of `interpSchemeSol` on every subinterval
`[t_j, t_{j+1}]` (`j : Fin N`). -/
theorem interpSchemeSol_eq_euler (ω : (Fin d → ℤ) → ℝ) (p h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1))) :
    interpSchemeSol ω p h τ N u₀ f x t =
      interpSchemeSol ω p h τ N u₀ f x (timeGridPoint τ j.1) +
        (t - timeGridPoint τ j.1) *
          (discreteNonlocalOp ω p h
              (fun y ↦ interpSchemeSol ω p h τ N u₀ f y (timeGridPoint τ j.1)) x + f x) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hgrid (y : EuclideanSpace ℝ (Fin d)) :
      interpSchemeSol ω p h τ N u₀ f y (timeGridPoint τ j.1) =
        spaceSchemeSol ω p h τ N u₀ f j.castSucc y :=
    interpSchemeSol_timeGridPoint ω p h hτ hN u₀ f y j.castSucc
  rw [interpSchemeSol_eq_linear ω p h hτ u₀ f x j ht, hgrid x,
    show (fun y ↦ interpSchemeSol ω p h τ N u₀ f y (timeGridPoint τ j.1)) =
      spaceSchemeSol ω p h τ N u₀ f j.castSucc from funext hgrid,
    spaceSchemeSol_succ, timeGridPoint_succ]
  field_simp [hτ.ne']; ring

/-- Oddness of `spaceSchemeSol` under negating `(u₀, f)`: `U[-u₀, -f] = -U[u₀, f]`. -/
@[simp, grind =]
theorem spaceSchemeSol_neg (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    spaceSchemeSol ω p h τ N (-u₀) (-f) j x = -spaceSchemeSol ω p h τ N u₀ f j x := by
  induction j using Fin.induction generalizing x with
  | zero => simp
  | succ j ih =>
    rw [spaceSchemeSol_succ, spaceSchemeSol_succ,
      show spaceSchemeSol ω p h τ N (-u₀) (-f) j.castSucc =
        -spaceSchemeSol ω p h τ N u₀ f j.castSucc from funext ih,
      discreteNonlocalOp_neg, Pi.neg_apply, Pi.neg_apply]
    ring

/-- Oddness of `interpSchemeSol` under negating `(u₀, f)`: `U[-u₀, -f](x, t) = -U[u₀, f](x, t)`. -/
@[simp, grind =]
theorem interpSchemeSol_neg (ω : (Fin d → ℤ) → ℝ) (p h τ : ℝ) (N : ℕ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    interpSchemeSol ω p h τ N (-u₀) (-f) x t = -interpSchemeSol ω p h τ N u₀ f x t := by
  rw [interpSchemeSol_def, interpSchemeSol_def]
  split_ifs with hN
  · simp only [spaceSchemeSol_neg]; ring
  · simp

end TimeInterpolation

/-! ### Section 2: Space-Time `L^\infty` Bound, Equicontinuity Modulus, and Arzelà–Ascoli -/

section EquicontinuityAndAscoli

variable {d : ℕ}

private lemma abs_convex_interp_le {a b u v M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ M) (hv : |v| ≤ M) : |a * u + b * v| ≤ M :=
  calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
    _ = M := by rw [← add_mul, hab, one_mul]

/-- **Space-time `L^\infty` bound (line 1606):** for all `x` and `t ∈ [0, T]`,
`|U(x, t)| ≤ supNorm u₀ + T * supNorm f`. -/
theorem abs_interpSchemeSol_le (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (hTN : timeGridPoint τ N = T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) (x : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |interpSchemeSol ω p h τ N u₀ f x t| ≤ supNorm u₀ + T * supNorm f := by
  have hbh := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN.le hω hu₀ hf hcfl
  set j : ℕ := interpTimeIndex τ N t
  have hj_lt : j < N := interpTimeIndex_lt hN t
  have htj_le : timeGridPoint τ j ≤ t := timeGridPoint_interpTimeIndex_le hcfl.tau_pos N ht.1
  have ht_le_succ : t ≤ timeGridPoint τ (j + 1) :=
    le_timeGridPoint_interpTimeIndex_succ hcfl.tau_pos hN (hTN.symm ▸ ht.2)
  rw [interpSchemeSol_eq_linear ω p h hcfl.tau_pos u₀ f x ⟨j, hj_lt⟩ ⟨htj_le, ht_le_succ⟩]
  have ht_j1_le_T : timeGridPoint τ (j + 1) ≤ T := hTN ▸ by
    rw [timeGridPoint_def, timeGridPoint_def]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hj_lt)) hcfl.tau_pos.le
  exact abs_convex_interp_le (div_nonneg (sub_nonneg.mpr ht_le_succ) hcfl.tau_pos.le)
    (div_nonneg (sub_nonneg.mpr htj_le) hcfl.tau_pos.le)
    (by rw [timeGridPoint_succ]; field_simp [hcfl.tau_pos.ne']; ring)
    (((hbh _).1 x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (htj_le.trans ht.2) (supNorm_nonneg f))))
    (((hbh _).1 x).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_j1_le_T (supNorm_nonneg f))))

/-- Temporal continuity modulus `\overline{\Lambda}_{u_0, f}(\delta)` from
Lemma 5.5 (`2023-03-04-OrdersMVP.tex:1529-1539`):
`K * L_{u_0}^{p / E} * \delta^{a / E} + \|f\|_\infty \delta` where `E = 2 + (1 - a)(p - 2)`. -/
def timeHolderModulus (K a p : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) : ℝ :=
  K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
      δ ^ (a / (2 + (1 - a) * (p - 2))) +
    supNorm f * δ

/-- Definitional unfolding of `timeHolderModulus`. -/
theorem timeHolderModulus_def (K a p : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) :
    timeHolderModulus K a p u₀ f δ =
      K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
          δ ^ (a / (2 + (1 - a) * (p - 2))) +
        supNorm f * δ := by rfl

/-- `timeHolderModulus` vanishes at `δ = 0` when `0 < a ≤ 1` and `2 ≤ p`. -/
@[simp, grind =]
theorem timeHolderModulus_zero (K : ℝ) {a p : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hp : 2 ≤ p)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    timeHolderModulus K a p u₀ f 0 = 0 := by
  have hE : 0 < 2 + (1 - a) * (p - 2) := by nlinarith [ha.1, ha.2]
  rw [timeHolderModulus_def, Real.zero_rpow (div_pos ha.1 hE).ne', mul_zero, mul_zero, add_zero]

/-- Monotonicity of `timeHolderModulus K a p u₀ f` on `[0, ∞)` when `0 ≤ K`, `0 < a ≤ 1`,
and `2 ≤ p`. -/
theorem timeHolderModulus_mono {K a p : ℝ} (hK : 0 ≤ K) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hp : 2 ≤ p) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hδ : δ₁ ≤ δ₂) :
    timeHolderModulus K a p u₀ f δ₁ ≤ timeHolderModulus K a p u₀ f δ₂ := by
  have hE : 0 < 2 + (1 - a) * (p - 2) := by nlinarith [ha.1, ha.2]
  rw [timeHolderModulus_def, timeHolderModulus_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₁ hδ (div_nonneg ha.1.le hE.le))
      (mul_nonneg hK (Real.rpow_nonneg (dataConst_nonneg a u₀) _)))
    (mul_le_mul_of_nonneg_left hδ (supNorm_nonneg f))

/-- `timeHolderModulus K a p u₀ f δ → 0` as `δ → 0` when `0 < a ≤ 1` and `2 ≤ p`. -/
theorem tendsto_timeHolderModulus_zero (K : ℝ) {a p : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hp : 2 ≤ p) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Tendsto (timeHolderModulus K a p u₀ f) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hE : 0 < 2 + (1 - a) * (p - 2) := by nlinarith [ha.1, ha.2]
  have hexp : 0 < a / (2 + (1 - a) * (p - 2)) := div_pos ha.1 hE
  have h1 : Tendsto (fun δ : ℝ ↦ K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
      δ ^ (a / (2 + (1 - a) * (p - 2)))) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [Real.zero_rpow hexp.ne'] using
      ((Real.continuous_rpow_const hexp.le).tendsto (0 : ℝ)).const_mul
        (K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))))
  have h2 : Tendsto (fun δ : ℝ ↦ supNorm f * δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (supNorm f)
  exact (by simpa using h1.add h2 : Tendsto (fun δ : ℝ ↦
      K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
        δ ^ (a / (2 + (1 - a) * (p - 2))) + supNorm f * δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).congr
    fun δ ↦ (timeHolderModulus_def K a p u₀ f δ).symm

private lemma interpSchemeSol_same_interval_le {ω : (Fin d → ℤ) → ℝ} {p h τ K a : ℝ}
    (hτ : 0 < τ) (hK : 0 < K) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hp : 2 ≤ p)
    {N : ℕ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstep : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      |spaceSchemeSol ω p h τ N u₀ f j.succ x - spaceSchemeSol ω p h τ N u₀ f j.castSucc x| ≤
        timeHolderModulus K a p u₀ f τ)
    (j : Fin N) (x : EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1)))
    (ht₂ : t₂ ∈ Set.Icc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1))) :
    |interpSchemeSol ω p h τ N u₀ f x t₁ - interpSchemeSol ω p h τ N u₀ f x t₂| ≤
      timeHolderModulus K a p u₀ f |t₁ - t₂| := by
  have hE : 0 < 2 + (1 - a) * (p - 2) := by nlinarith [ha.1, ha.2]
  have hθ_pos : 0 < a / (2 + (1 - a) * (p - 2)) := div_pos ha.1 hE
  have hθ_le1 : a / (2 + (1 - a) * (p - 2)) ≤ 1 := by rw [div_le_one hE]; nlinarith [ha.1, ha.2]
  rw [interpSchemeSol_eq_linear ω p h hτ u₀ f x j ht₁,
    interpSchemeSol_eq_linear ω p h hτ u₀ f x j ht₂]
  set U0 := spaceSchemeSol ω p h τ N u₀ f j.castSucc x
  set U1 := spaceSchemeSol ω p h τ N u₀ f j.succ x
  rw [show ((timeGridPoint τ (j.1 + 1) - t₁) / τ * U0 + (t₁ - timeGridPoint τ j.1) / τ * U1) -
      ((timeGridPoint τ (j.1 + 1) - t₂) / τ * U0 + (t₂ - timeGridPoint τ j.1) / τ * U1) =
      ((t₁ - t₂) / τ) * (U1 - U0) by ring, abs_mul, abs_div, abs_of_pos hτ]
  set q : ℝ := |t₁ - t₂| / τ
  have hq0 : 0 ≤ q := div_nonneg (abs_nonneg _) hτ.le
  have hq1 : q ≤ 1 := by
    rw [div_le_one hτ, abs_le]; have hsucc := timeGridPoint_succ τ j.1
    exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  have hq_rpow : q ≤ q ^ (a / (2 + (1 - a) * (p - 2))) := by
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · rw [← hq_zero, Real.zero_rpow hθ_pos.ne']
    · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq_pos hq1 hθ_le1
  have hrpow_eq : q ^ (a / (2 + (1 - a) * (p - 2))) * τ ^ (a / (2 + (1 - a) * (p - 2))) =
      |t₁ - t₂| ^ (a / (2 + (1 - a) * (p - 2))) := by
    rw [← Real.mul_rpow hq0 hτ.le]; dsimp [q]; rw [div_mul_cancel₀ _ hτ.ne']
  have h1 : q * (K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
        τ ^ (a / (2 + (1 - a) * (p - 2)))) ≤
      K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
        |t₁ - t₂| ^ (a / (2 + (1 - a) * (p - 2))) := by
    rw [show q * (K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
        τ ^ (a / (2 + (1 - a) * (p - 2)))) =
      (K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2)))) *
        (q * τ ^ (a / (2 + (1 - a) * (p - 2)))) by ring, ← hrpow_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hq_rpow (Real.rpow_nonneg hτ.le _))
      (mul_nonneg hK.le (Real.rpow_nonneg (dataConst_nonneg a u₀) _))
  calc q * |U1 - U0| ≤ q * timeHolderModulus K a p u₀ f τ :=
        mul_le_mul_of_nonneg_left (hstep j x) hq0
    _ = q * (K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
            τ ^ (a / (2 + (1 - a) * (p - 2)))) + q * (supNorm f * τ) := by
        rw [timeHolderModulus_def, mul_add]
    _ ≤ timeHolderModulus K a p u₀ f |t₁ - t₂| := by
        rw [timeHolderModulus_def, show q * (supNorm f * τ) = supNorm f * |t₁ - t₂| by
          dsimp [q]; field_simp [hτ.ne']]
        exact add_le_add h1 le_rfl

/-- **Uniform space-time continuity modulus (line 1609):** there exists `K > 0` depending only on
`(s, p, d, a)` such that for all admissible scheme parameters and data, for all `x, z ∈ ℝ^d` and
`t, t' ∈ [0, T]`,
`|U(x, t) - U(z, t')| ≤ holderModulus a u₀ ‖x - z‖ + T * holderModulus a f ‖x - z‖ +`
`3 * timeHolderModulus K a p u₀ f |t - t'|`. -/
theorem exists_interpSchemeSol_spaceTime_modulus (hd : 1 ≤ d) {s p a : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ K > (0 : ℝ), ∀ {T h r τ : ℝ} {N : ℕ} {ω : (Fin d → ℤ) → ℝ}
      {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ},
      0 < T → 1 ≤ N → timeGridPoint τ N = T → IsSchemeWeightFamily s p h r ω →
      IsBoundedHolderData a u₀ → IsBoundedHolderData a f →
      IsCFLAdmissible s p d a T u₀ f h r τ →
      ∀ (x z : EuclideanSpace ℝ (Fin d)), ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ t' ∈ Set.Icc (0 : ℝ) T,
        |interpSchemeSol ω p h τ N u₀ f x t - interpSchemeSol ω p h τ N u₀ f z t'| ≤
          holderModulus a u₀ ‖x - z‖ + T * holderModulus a f ‖x - z‖ +
            3 * timeHolderModulus K a p u₀ f |t - t'| := by
  obtain ⟨K, hK_pos, hK⟩ := spaceSchemeSol_time_holder (d := d) hd hs₀ hs₁ hp ha
  refine ⟨K, hK_pos, fun {T h r τ N ω u₀ f} hT hN hTN hω hu₀ hf hcfl x z t ht t' ht' ↦ ?_⟩
  have hbh := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT.le hTN.le hω hu₀ hf hcfl
  have htime_grid : ∀ {m : ℕ} (hm : m < N + 1) (k : ℕ) (hmk : m + k < N + 1)
      (y : EuclideanSpace ℝ (Fin d)),
      |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ y -
          spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ y| ≤
        timeHolderModulus K a p u₀ f (timeGridPoint τ k) := fun hm k hmk y ↦
    hK hT.le hTN.le hω hu₀ hf hcfl hm k hmk y
  have hstep : ∀ (j : Fin N) (y : EuclideanSpace ℝ (Fin d)),
      |spaceSchemeSol ω p h τ N u₀ f j.succ y - spaceSchemeSol ω p h τ N u₀ f j.castSucc y| ≤
        timeHolderModulus K a p u₀ f τ := fun j y ↦ by
    have h1 := htime_grid (Nat.lt_succ_of_lt j.isLt) 1 (Nat.succ_lt_succ j.isLt) y
    rwa [show timeGridPoint τ 1 = τ by rw [timeGridPoint_def, Nat.cast_one, mul_one]] at h1
  have hspace : |interpSchemeSol ω p h τ N u₀ f x t - interpSchemeSol ω p h τ N u₀ f z t| ≤
      holderModulus a u₀ ‖x - z‖ + T * holderModulus a f ‖x - z‖ := by
    set j : ℕ := interpTimeIndex τ N t
    have hj_lt : j < N := interpTimeIndex_lt hN t
    have htj_le : timeGridPoint τ j ≤ t := timeGridPoint_interpTimeIndex_le hcfl.tau_pos N ht.1
    have ht_le_succ : t ≤ timeGridPoint τ (j + 1) :=
      le_timeGridPoint_interpTimeIndex_succ hcfl.tau_pos hN (hTN.symm ▸ ht.2)
    rw [interpSchemeSol_eq_linear ω p h hcfl.tau_pos u₀ f x ⟨j, hj_lt⟩ ⟨htj_le, ht_le_succ⟩,
      interpSchemeSol_eq_linear ω p h hcfl.tau_pos u₀ f z ⟨j, hj_lt⟩ ⟨htj_le, ht_le_succ⟩]
    have hf_nn : 0 ≤ holderModulus a f ‖x - z‖ := by
      rw [holderModulus_def]
      exact mul_nonneg (dataConst_nonneg a f) (Real.rpow_nonneg (norm_nonneg _) _)
    have ht_j1_le_T : timeGridPoint τ (j + 1) ≤ T := hTN ▸ by
      rw [timeGridPoint_def, timeGridPoint_def]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hj_lt)) hcfl.tau_pos.le
    rw [show ((timeGridPoint τ (j + 1) - t) / τ *
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).castSucc x +
          (t - timeGridPoint τ j) / τ *
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).succ x) -
        ((timeGridPoint τ (j + 1) - t) / τ *
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).castSucc z +
          (t - timeGridPoint τ j) / τ *
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).succ z) =
        ((timeGridPoint τ (j + 1) - t) / τ) *
          (spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).castSucc x -
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).castSucc z) +
        ((t - timeGridPoint τ j) / τ) *
          (spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).succ x -
            spaceSchemeSol ω p h τ N u₀ f (⟨j, hj_lt⟩ : Fin N).succ z) by ring]
    exact abs_convex_interp_le (div_nonneg (sub_nonneg.mpr ht_le_succ) hcfl.tau_pos.le)
      (div_nonneg (sub_nonneg.mpr htj_le) hcfl.tau_pos.le)
      (by rw [timeGridPoint_succ]; field_simp [hcfl.tau_pos.ne']; ring)
      (((hbh _).2 x z).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (htj_le.trans ht.2) hf_nn)))
      (((hbh _).2 x z).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_j1_le_T hf_nn)))
  have htime_ord : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc (0 : ℝ) T → s₂ ∈ Set.Icc (0 : ℝ) T → s₁ ≤ s₂ →
      |interpSchemeSol ω p h τ N u₀ f z s₁ - interpSchemeSol ω p h τ N u₀ f z s₂| ≤
        3 * timeHolderModulus K a p u₀ f (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hs12
    set j := interpTimeIndex τ N s₁; set m := interpTimeIndex τ N s₂
    have hj_lt : j < N := interpTimeIndex_lt hN s₁; have hm_lt : m < N := interpTimeIndex_lt hN s₂
    have hs1_mem : s₁ ∈ Set.Icc (timeGridPoint τ j) (timeGridPoint τ (j + 1)) :=
      ⟨timeGridPoint_interpTimeIndex_le hcfl.tau_pos N hs₁.1,
        le_timeGridPoint_interpTimeIndex_succ hcfl.tau_pos hN (hTN.symm ▸ hs₁.2)⟩
    have hs2_mem : s₂ ∈ Set.Icc (timeGridPoint τ m) (timeGridPoint τ (m + 1)) :=
      ⟨timeGridPoint_interpTimeIndex_le hcfl.tau_pos N hs₂.1,
        le_timeGridPoint_interpTimeIndex_succ hcfl.tau_pos hN (hTN.symm ▸ hs₂.2)⟩
    have hjm : j ≤ m := min_le_min le_rfl
      (Nat.floor_mono (div_le_div_of_nonneg_right hs12 hcfl.tau_pos.le))
    have hmod_nn : 0 ≤ timeHolderModulus K a p u₀ f (s₂ - s₁) := by
      rw [← timeHolderModulus_zero K ha hp.le u₀ f]
      exact timeHolderModulus_mono hK_pos.le ha hp.le u₀ f le_rfl (sub_nonneg.mpr hs12)
    rcases eq_or_lt_of_le hjm with heq | hlt
    · have hsame := interpSchemeSol_same_interval_le hcfl.tau_pos hK_pos ha hp.le hstep
        ⟨j, hj_lt⟩ z hs1_mem (heq ▸ hs2_mem)
      rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs12)] at hsame; linarith
    · have hj1_le_m : j + 1 ≤ m := Nat.succ_le_of_lt hlt
      set t_j1 := timeGridPoint τ (j + 1); set t_m := timeGridPoint τ m
      have ht_j1_mem : t_j1 ∈ Set.Icc (timeGridPoint τ j) (timeGridPoint τ (j + 1)) :=
        ⟨by change timeGridPoint τ j ≤ timeGridPoint τ (j + 1)
            rw [timeGridPoint_succ]; linarith [hcfl.tau_pos], le_rfl⟩
      have ht_m_mem : t_m ∈ Set.Icc (timeGridPoint τ m) (timeGridPoint τ (m + 1)) :=
        ⟨le_rfl, by change timeGridPoint τ m ≤ timeGridPoint τ (m + 1)
                    rw [timeGridPoint_succ]; linarith [hcfl.tau_pos]⟩
      have ht_j1_le_tm : t_j1 ≤ t_m := by
        dsimp [t_j1, t_m]; rw [timeGridPoint_def, timeGridPoint_def]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj1_le_m) hcfl.tau_pos.le
      have hp1 : |interpSchemeSol ω p h τ N u₀ f z s₁ - interpSchemeSol ω p h τ N u₀ f z t_j1| ≤
          timeHolderModulus K a p u₀ f (s₂ - s₁) := by
        refine (interpSchemeSol_same_interval_le hcfl.tau_pos hK_pos ha hp.le hstep
          ⟨j, hj_lt⟩ z hs1_mem ht_j1_mem).trans ?_
        rw [abs_sub_comm s₁ t_j1, abs_of_nonneg (sub_nonneg.mpr hs1_mem.2)]
        exact timeHolderModulus_mono hK_pos.le ha hp.le u₀ f (sub_nonneg.mpr hs1_mem.2)
          (by linarith [hs2_mem.1])
      have hp2 : |interpSchemeSol ω p h τ N u₀ f z t_j1 - interpSchemeSol ω p h τ N u₀ f z t_m| ≤
          timeHolderModulus K a p u₀ f (s₂ - s₁) := by
        set k : ℕ := m - (j + 1); have hmk : j + 1 + k = m := Nat.add_sub_of_le hj1_le_m
        have hgrid1 := interpSchemeSol_timeGridPoint ω p h hcfl.tau_pos hN u₀ f z
          ⟨j + 1, Nat.succ_lt_succ hj_lt⟩
        have hgrid2 : interpSchemeSol ω p h τ N u₀ f z t_m =
            spaceSchemeSol ω p h τ N u₀ f ⟨j + 1 + k, hmk.symm ▸ Nat.lt_succ_of_lt hm_lt⟩ z := by
          have := interpSchemeSol_timeGridPoint ω p h hcfl.tau_pos hN u₀ f z
            ⟨m, Nat.lt_succ_of_lt hm_lt⟩
          convert this using 2; exact Fin.ext hmk
        rw [hgrid1, hgrid2, abs_sub_comm]
        refine (htime_grid (Nat.succ_lt_succ hj_lt) k
          (hmk.symm ▸ Nat.lt_succ_of_lt hm_lt) z).trans ?_
        rw [show timeGridPoint τ k = t_m - t_j1 by
          dsimp [t_m, t_j1]; rw [timeGridPoint_def, timeGridPoint_def, timeGridPoint_def,
            ← mul_sub, ← Nat.cast_sub hj1_le_m]]
        exact timeHolderModulus_mono hK_pos.le ha hp.le u₀ f (sub_nonneg.mpr ht_j1_le_tm)
          (by linarith [hs1_mem.2, hs2_mem.1])
      have hp3 : |interpSchemeSol ω p h τ N u₀ f z t_m - interpSchemeSol ω p h τ N u₀ f z s₂| ≤
          timeHolderModulus K a p u₀ f (s₂ - s₁) := by
        refine (interpSchemeSol_same_interval_le hcfl.tau_pos hK_pos ha hp.le hstep
          ⟨m, hm_lt⟩ z ht_m_mem hs2_mem).trans ?_
        rw [abs_sub_comm t_m s₂, abs_of_nonneg (sub_nonneg.mpr hs2_mem.1)]
        exact timeHolderModulus_mono hK_pos.le ha hp.le u₀ f (sub_nonneg.mpr hs2_mem.1)
          (by linarith [hs1_mem.2])
      have htri1 := abs_add_le
        (interpSchemeSol ω p h τ N u₀ f z s₁ - interpSchemeSol ω p h τ N u₀ f z t_j1)
        ((interpSchemeSol ω p h τ N u₀ f z t_j1 - interpSchemeSol ω p h τ N u₀ f z t_m) +
          (interpSchemeSol ω p h τ N u₀ f z t_m - interpSchemeSol ω p h τ N u₀ f z s₂))
      have htri2 := abs_add_le
        (interpSchemeSol ω p h τ N u₀ f z t_j1 - interpSchemeSol ω p h τ N u₀ f z t_m)
        (interpSchemeSol ω p h τ N u₀ f z t_m - interpSchemeSol ω p h τ N u₀ f z s₂)
      rw [show interpSchemeSol ω p h τ N u₀ f z s₁ - interpSchemeSol ω p h τ N u₀ f z s₂ =
          (interpSchemeSol ω p h τ N u₀ f z s₁ - interpSchemeSol ω p h τ N u₀ f z t_j1) +
            ((interpSchemeSol ω p h τ N u₀ f z t_j1 - interpSchemeSol ω p h τ N u₀ f z t_m) +
              (interpSchemeSol ω p h τ N u₀ f z t_m - interpSchemeSol ω p h τ N u₀ f z s₂)) by
        ring]
      linarith
  have htime : |interpSchemeSol ω p h τ N u₀ f z t - interpSchemeSol ω p h τ N u₀ f z t'| ≤
      3 * timeHolderModulus K a p u₀ f |t - t'| := by
    rcases le_total t t' with hle | hge
    · rw [abs_sub_comm t t', abs_of_nonneg (sub_nonneg.mpr hle)]; exact htime_ord ht ht' hle
    · rw [abs_sub_comm (interpSchemeSol ω p h τ N u₀ f z t), abs_of_nonneg (sub_nonneg.mpr hge)]
      exact htime_ord ht' ht hge
  rw [show interpSchemeSol ω p h τ N u₀ f x t - interpSchemeSol ω p h τ N u₀ f z t' =
      (interpSchemeSol ω p h τ N u₀ f x t - interpSchemeSol ω p h τ N u₀ f z t) +
        (interpSchemeSol ω p h τ N u₀ f z t - interpSchemeSol ω p h τ N u₀ f z t') by ring]
  exact (abs_add_le _ _).trans (add_le_add hspace htime)

private lemma tendsto_spaceTime_modulus_zero {K a p T : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hp : 2 ≤ p) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Tendsto (fun δ : ℝ ↦ holderModulus a u₀ δ + T * holderModulus a f δ +
      3 * timeHolderModulus K a p u₀ f δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun δ : ℝ ↦ holderModulus a u₀ δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hr : Tendsto (fun δ : ℝ ↦ dataConst a u₀ * δ ^ a) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [Real.zero_rpow ha.1.ne'] using
        ((Real.continuous_rpow_const ha.1.le).tendsto (0 : ℝ)).const_mul (dataConst a u₀)
    exact hr.congr fun δ ↦ (holderModulus_def a u₀ δ).symm
  have h2 : Tendsto (fun δ : ℝ ↦ T * holderModulus a f δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hr : Tendsto (fun δ : ℝ ↦ T * (dataConst a f * δ ^ a)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa [Real.zero_rpow ha.1.ne'] using
        (((Real.continuous_rpow_const ha.1.le).tendsto (0 : ℝ)).const_mul
          (dataConst a f)).const_mul T
    exact hr.congr fun δ ↦ by rw [holderModulus_def]
  have h3 : Tendsto (fun δ : ℝ ↦ 3 * timeHolderModulus K a p u₀ f δ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_timeHolderModulus_zero K ha hp u₀ f).const_mul 3
  simpa using (h1.add h2).add h3

private lemma spaceTime_modulus_le_of_dist {K a p T : ℝ} (hK : 0 ≤ K) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hp : 2 ≤ p) (hT : 0 ≤ T) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {t₁ t₂ D : ℝ}
    (hx : ‖x₁ - x₂‖ ≤ D) (ht : |t₁ - t₂| ≤ D) :
    holderModulus a u₀ ‖x₁ - x₂‖ + T * holderModulus a f ‖x₁ - x₂‖ +
        3 * timeHolderModulus K a p u₀ f |t₁ - t₂| ≤
      holderModulus a u₀ D + T * holderModulus a f D + 3 * timeHolderModulus K a p u₀ f D := by
  have hpow := Real.rpow_le_rpow (norm_nonneg (x₁ - x₂)) hx ha.1.le
  have hf1 : holderModulus a u₀ ‖x₁ - x₂‖ ≤ holderModulus a u₀ D := by
    rw [holderModulus_def, holderModulus_def]
    exact mul_le_mul_of_nonneg_left hpow (dataConst_nonneg a u₀)
  have hf2 : T * holderModulus a f ‖x₁ - x₂‖ ≤ T * holderModulus a f D := by
    rw [holderModulus_def, holderModulus_def]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (dataConst_nonneg a f)) hT
  have hf3 := mul_le_mul_of_nonneg_left
    (timeHolderModulus_mono hK ha hp u₀ f (abs_nonneg _) ht) (by norm_num : (0 : ℝ) ≤ 3)
  linarith

/-- Continuity of `interpSchemeSol` on `Set.univ ×ˢ Set.Icc 0 T`. -/
theorem continuousOn_interpSchemeSol (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) (hTN : timeGridPoint τ N = T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ interpSchemeSol ω p h τ N u₀ f q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T) := by
  obtain ⟨K, hK_pos, hmod⟩ := exists_interpSchemeSol_spaceTime_modulus (d := d) hd hs₀ hs₁ hp ha
  rw [Metric.continuousOn_iff]; intro q hq ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp
    (tendsto_spaceTime_modulus_zero (K := K) (T := T) ha hp.le u₀ f) ε hε
  refine ⟨δ, hδ_pos, fun q' hq' hdist ↦ ?_⟩
  have hle := hmod hT hN hTN hω hu₀ hf hcfl q'.1 q.1 q'.2 hq'.2 q.2 hq.2
  have hx : ‖q'.1 - q.1‖ ≤ dist q' q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have ht : |q'.2 - q.2| ≤ dist q' q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hlt := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg (x := q'))]; exact hdist)
  rw [Real.dist_eq, sub_zero] at hlt; rw [Real.dist_eq]
  exact ((hle.trans (spaceTime_modulus_le_of_dist hK_pos.le ha hp.le hT.le u₀ f hx ht)).trans
    (le_abs_self _)).trans_lt hlt

private lemma exists_subseq_tendstoLocallyUniformly_slab {T M : ℝ} (hT : 0 < T)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hcont : ∀ k, ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ U k q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    {b : ℝ → ℝ} (hb : Tendsto b (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hmod : ∀ k (x₁ x₂ : EuclideanSpace ℝ (Fin d)),
      ∀ t₁ ∈ Set.Icc (0 : ℝ) T, ∀ t₂ ∈ Set.Icc (0 : ℝ) T,
        |U k x₁ t₁ - U k x₂ t₂| ≤ b (max ‖x₁ - x₂‖ |t₁ - t₂|))
    (hbd : ∀ k x, ∀ t ∈ Set.Icc (0 : ℝ) T, |U k x t| ≤ M)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hinit : ∀ k x, U k x 0 = u₀ x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, |u (x, t)| ≤ M) ∧
      (∀ x, u (x, 0) = u₀ x) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
        K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
        TendstoUniformlyOn (fun k q ↦ U (σ k) q.1 q.2) u atTop K) := by
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → C(EuclideanSpace ℝ (Fin d) × Set.Icc (0 : ℝ) T, ℝ) := fun k ↦
    ⟨fun q ↦ U k q.1 q.2.1,
      (hcont k).comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun q ↦ ⟨mem_univ _, q.2.2⟩⟩
  have hF_equi : Equicontinuous fun k ↦ ⇑(F k) := by
    refine Metric.equicontinuous_of_continuity_modulus b hb _ fun q₁ q₂ k ↦ ?_
    change |U k q₁.1 q₁.2.1 - U k q₂.1 q₂.2.1| ≤ b (dist q₁ q₂)
    rw [Prod.dist_eq, dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact hmod k q₁.1 q₂.1 q₁.2.1 q₁.2.2 q₂.2.1 q₂.2.2
  have hcomp : IsCompact (closure (range F)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hF_equi fun q ↦
      ⟨Set.Icc (-M) M, isCompact_Icc, fun k ↦ abs_le.mp (hbd k q.1 q.2.1 q.2.2)⟩
  obtain ⟨g, -, σ, hσ, hlim⟩ := hcomp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  have hloc : TendstoLocallyUniformly (fun k q ↦ U (σ k) q.1 q.2.1) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  let clamp : ℝ → Set.Icc (0 : ℝ) T := fun t ↦
    ⟨max 0 (min T t), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  let lift : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × Set.Icc (0 : ℝ) T :=
    fun q ↦ (q.1, clamp q.2)
  have hlift_cont : Continuous lift := continuous_fst.prodMk (hclamp_cont.comp continuous_snd)
  let u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := g ∘ lift
  have hcl_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T → (clamp t : ℝ) = t := fun ht ↦ by
    dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hu_eq : ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T),
      u (x, t) = g (x, ⟨t, ht⟩) := fun x {t} ht ↦ by
    change g (x, clamp t) = g (x, ⟨t, ht⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (hcl_eq ht))
  have hpt : ∀ (q : EuclideanSpace ℝ (Fin d) × Set.Icc (0 : ℝ) T),
      Tendsto (fun k ↦ U (σ k) q.1 q.2.1) atTop (𝓝 (g q)) := fun q ↦
    ((tendstoLocallyUniformly_iff_forall_isCompact.mp hloc) {q} isCompact_singleton).tendsto_at
      (mem_singleton q)
  refine ⟨σ, hσ, u, (g.continuous.comp hlift_cont).continuousOn, fun x t ht ↦ ?_, fun x ↦ ?_,
    fun K hK hK_sub ↦ ?_⟩
  · rw [hu_eq x ht]
    exact le_of_tendsto (hpt (x, ⟨t, ht⟩)).abs (Eventually.of_forall fun k ↦ hbd (σ k) x t ht)
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
    rw [hu_eq x h0]
    have ht0 := hpt (x, ⟨0, h0⟩)
    rw [show (fun k ↦ U (σ k) x 0) = fun _ ↦ u₀ x from funext fun k ↦ hinit (σ k) x] at ht0
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  · have hunif' := (tendstoLocallyUniformly_iff_forall_isCompact.mp hloc) (lift '' K)
      (hK.image hlift_cont)
    refine ((hunif'.comp lift).mono (Set.subset_preimage_image lift K)).congr
      (Eventually.of_forall fun k q hq ↦ ?_)
    dsimp only [Function.comp_apply, lift]; rw [hcl_eq (hK_sub hq).2]

/-- **Arzelà–Ascoli Corollary (lines 1611–1613):** any sequence of admissible interpolated scheme
solutions on `ℝ^d × [0, T]` admits a subsequence converging uniformly on every compact subset of
`ℝ^d × [0, T]` to a continuous bounded function `u` with initial trace `u(x, 0) = u₀(x)`. -/
theorem exists_subseq_tendstoLocallyUniformly_interpSchemeSol (hd : 1 ≤ d) {s p a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 < T)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    {h r τ : ℕ → ℝ} {N : ℕ → ℕ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    (hadm : ∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = T ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧
      IsCFLAdmissible s p d a T u₀ f (h k) (r k) (τ k)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
      ContinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) T, |u (x, t)| ≤ supNorm u₀ + T * supNorm f) ∧
      (∀ x, u (x, 0) = u₀ x) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d) × ℝ), IsCompact K →
        K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) T →
        TendstoUniformlyOn
          (fun k q ↦ interpSchemeSol (ω (σ k)) p (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f q.1 q.2)
          u atTop K) := by
  obtain ⟨K₀, hK₀_pos, hmod⟩ := exists_interpSchemeSol_spaceTime_modulus (d := d) hd hs₀ hs₁ hp ha
  exact exists_subseq_tendstoLocallyUniformly_slab hT
    (fun k x t ↦ interpSchemeSol (ω k) p (h k) (τ k) (N k) u₀ f x t)
    (fun k ↦ continuousOn_interpSchemeSol hd hs₀ hs₁ hp ha hT (hadm k).1 (hadm k).2.1
      (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2)
    (tendsto_spaceTime_modulus_zero (K := K₀) (T := T) ha hp.le u₀ f)
    (fun k x₁ x₂ t₁ ht₁ t₂ ht₂ ↦
      (hmod hT (hadm k).1 (hadm k).2.1 (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2
        x₁ x₂ t₁ ht₁ t₂ ht₂).trans
      (spaceTime_modulus_le_of_dist hK₀_pos.le ha hp.le hT.le u₀ f
        (le_max_left _ _) (le_max_right _ _)))
    (fun k x t ht ↦ abs_interpSchemeSol_le hd hs₀ hs₁ hp ha hT.le (hadm k).1 (hadm k).2.1
      (hadm k).2.2.1 hu₀ hf (hadm k).2.2.2 x ht)
    (fun k x ↦ interpSchemeSol_zero _ p _ (hadm k).2.2.2.tau_pos _ u₀ f x)

end EquicontinuityAndAscoli

/-! ### Section 3: Viscosity Solution Predicates, Duality, and Witnesses -/

section ViscositySolutions

section PosOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive principal-value fractional `p`-Laplacian
`(-\Delta)_p^s φ(x) = -negFracPLaplacianPV s p φ x`. -/
def posFracPLaplacianPV (s p : ℝ) (φ : E → ℝ) (x : E) : ℝ := -negFracPLaplacianPV s p φ x

/-- Definitional unfolding of `posFracPLaplacianPV`. -/
theorem posFracPLaplacianPV_def (s p : ℝ) (φ : E → ℝ) (x : E) :
    posFracPLaplacianPV s p φ x = -negFracPLaplacianPV s p φ x := by rfl

/-- Agreement with `fracPLaplacianPV` from `FractionalSphereMoments`. -/
theorem posFracPLaplacianPV_eq_fracPLaplacianPV (s p : ℝ) (φ : E → ℝ) (x : E) :
    posFracPLaplacianPV s p φ x = fracPLaplacianPV s p φ x := by
  rw [posFracPLaplacianPV_def, fracPLaplacianPV_def]

/-- `posFracPLaplacianPV` vanishes on constant functions. -/
@[simp]
theorem posFracPLaplacianPV_const (s p c : ℝ) (x : E) :
    posFracPLaplacianPV s p (fun _ : E ↦ c) x = 0 := by simp [posFracPLaplacianPV_def]

/-- `posFracPLaplacianPV` vanishes on the zero function. -/
@[simp, grind =]
theorem posFracPLaplacianPV_zero (s p : ℝ) (x : E) :
    posFracPLaplacianPV s p (0 : E → ℝ) x = 0 := posFracPLaplacianPV_const s p 0 x

/-- Oddness of `posFracPLaplacianPV` under negation whenever the principal-value limit exists
(explicit convergence guard required because `Filter.limUnder` defaults via `Classical.choice` on
non-convergent filters). -/
theorem posFracPLaplacianPV_neg {s p : ℝ} {φ : E → ℝ} {x : E} {L : ℝ}
    (hL : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 L)) :
    posFracPLaplacianPV s p (-φ) x = -posFracPLaplacianPV s p φ x := by
  rw [posFracPLaplacianPV_def, posFracPLaplacianPV_def, negFracPLaplacianPV_neg_of_tendsto hL]

end PosOperator

section ViscDefs

variable {d : ℕ}

/-- **Viscosity supersolution** of `\partial_t u + (-\Delta)_p^s u = f` on `ℝ^d × (0, T)` with
initial datum `u_0` (Definition 5.1, repaired with global-in-space touching). -/
def IsParabolicFracPLapViscSupersol (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
    LowerSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u₀ x ≤ u (x, 0)) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
      ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
        IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
        ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
        BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
        φ (x₀, t₀) = u (x₀, t₀) →
        (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, φ (x, t) ≤ u (x, t)) →
        f x₀ ≤ deriv (fun t ↦ φ (x₀, t)) t₀ + posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀)

/-- Definitional unfolding of `IsParabolicFracPLapViscSupersol`. -/
theorem isParabolicFracPLapViscSupersol_def (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    IsParabolicFracPLapViscSupersol s p T u₀ f u =
      (BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
        LowerSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u₀ x ≤ u (x, 0)) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
          ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
            IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
            ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
            BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
            φ (x₀, t₀) = u (x₀, t₀) →
            (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, φ (x, t) ≤ u (x, t)) →
            f x₀ ≤ deriv (fun t ↦ φ (x₀, t)) t₀ +
              posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀)) := by rfl

/-- Characterization of `IsParabolicFracPLapViscSupersol`. -/
@[grind =]
theorem isParabolicFracPLapViscSupersol_iff {s p T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    IsParabolicFracPLapViscSupersol s p T u₀ f u ↔
      BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
        LowerSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u₀ x ≤ u (x, 0)) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
          ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
            IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
            ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
            BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
            φ (x₀, t₀) = u (x₀, t₀) →
            (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, φ (x, t) ≤ u (x, t)) →
            f x₀ ≤ deriv (fun t ↦ φ (x₀, t)) t₀ +
              posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀) := by rfl

/-- **Viscosity subsolution** of `\partial_t u + (-\Delta)_p^s u = f` on `ℝ^d × (0, T)` with
initial datum `u_0` (Definition 5.1, exact dual of `IsParabolicFracPLapViscSupersol`). -/
def IsParabolicFracPLapViscSubsol (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
    UpperSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u (x, 0) ≤ u₀ x) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
      ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
        IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
        ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
        BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
        φ (x₀, t₀) = u (x₀, t₀) →
        (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, u (x, t) ≤ φ (x, t)) →
        deriv (fun t ↦ φ (x₀, t)) t₀ + posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀ ≤ f x₀)

/-- Definitional unfolding of `IsParabolicFracPLapViscSubsol`. -/
theorem isParabolicFracPLapViscSubsol_def (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    IsParabolicFracPLapViscSubsol s p T u₀ f u =
      (BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
        UpperSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u (x, 0) ≤ u₀ x) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
          ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
            IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
            ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
            BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
            φ (x₀, t₀) = u (x₀, t₀) →
            (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, u (x, t) ≤ φ (x, t)) →
            deriv (fun t ↦ φ (x₀, t)) t₀ +
              posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀ ≤ f x₀)) := by rfl

/-- Characterization of `IsParabolicFracPLapViscSubsol`. -/
@[grind =]
theorem isParabolicFracPLapViscSubsol_iff {s p T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    IsParabolicFracPLapViscSubsol s p T u₀ f u ↔
      BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ∧
        UpperSemicontinuousOn u (Set.univ ×ˢ Set.Icc (0 : ℝ) T) ∧ (∀ x, u (x, 0) ≤ u₀ x) ∧
        (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
          ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
            IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
            ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
            BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
            φ (x₀, t₀) = u (x₀, t₀) →
            (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, u (x, t) ≤ φ (x, t)) →
            deriv (fun t ↦ φ (x₀, t)) t₀ +
              posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀ ≤ f x₀) := by rfl

/-- **Viscosity solution** of `\partial_t u + (-\Delta)_p^s u = f` on `ℝ^d × (0, T)` with
initial datum `u_0`. -/
def IsParabolicFracPLapViscSol (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  IsParabolicFracPLapViscSupersol s p T u₀ f u ∧ IsParabolicFracPLapViscSubsol s p T u₀ f u

/-- Definitional unfolding of `IsParabolicFracPLapViscSol`. -/
theorem isParabolicFracPLapViscSol_def (s p T : ℝ) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    IsParabolicFracPLapViscSol s p T u₀ f u =
      (IsParabolicFracPLapViscSupersol s p T u₀ f u ∧
        IsParabolicFracPLapViscSubsol s p T u₀ f u) := by rfl

/-- Characterization of `IsParabolicFracPLapViscSol`. -/
@[grind =]
theorem isParabolicFracPLapViscSol_iff {s p T : ℝ} {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    IsParabolicFracPLapViscSol s p T u₀ f u ↔
      IsParabolicFracPLapViscSupersol s p T u₀ f u ∧
        IsParabolicFracPLapViscSubsol s p T u₀ f u := by rfl

/-- Spatial slice regularity: restricting a `C_b^k` space-time test function on
`ball x₀ R ×ˢ Ioo (t₀ - R) (t₀ + R)` to time `t₀` yields a `C_b^k(ball x₀ R)` spatial function. -/
theorem isBoundedContDiffOn_spatial_slice {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {t₀ R : ℝ} (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ : IsBoundedContDiffOn k (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ) :
    IsBoundedContDiffOn k (Metric.ball x₀ R) (fun x ↦ φ (x, t₀)) := by
  let Ω := Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; change ‖(v, (0 : ℝ))‖ ≤ ‖v‖
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
  have hslice_eq : (fun x ↦ φ (x, t₀)) = (fun q ↦ φ (q + (0, t₀))) ∘ ι := by ext x; simp [ι]
  refine isBoundedContDiffOn_iff.mpr ⟨hφ.contDiffOn.comp (contDiffOn_id.prodMk contDiffOn_const)
      fun x hx ↦ ⟨hx, by linarith, by linarith⟩, fun j hj ↦ ?_⟩
  obtain ⟨M, hM⟩ := hφ.bddAbove hj
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  have hxt₀ : (x, t₀) ∈ Ω := ⟨hx, by linarith, by linarith⟩
  have hcd_loc : ContDiffOn ℝ j (fun q ↦ φ (q + (0, t₀))) ((fun q ↦ q + (0, t₀)) ⁻¹' Ω) :=
    (hφ.contDiffOn.of_le (by exact_mod_cast hj)).comp (contDiffOn_id.add contDiffOn_const)
      fun _ hq ↦ hq
  have hpre_open : IsOpen ((fun q ↦ q + (0, t₀)) ⁻¹' Ω) :=
    hΩ_open.preimage (continuous_id.add continuous_const)
  have hpre_mem : ι x ∈ (fun q ↦ q + (0, t₀)) ⁻¹' Ω := by
    change ι x + (0, t₀) ∈ Ω; simpa [ι] using hxt₀
  have hpre2_open : IsOpen (ι ⁻¹' ((fun q ↦ q + (0, t₀)) ⁻¹' Ω)) :=
    hpre_open.preimage ι.continuous
  have h1 := ι.iteratedFDerivWithin_comp_right hcd_loc hpre_open.uniqueDiffOn
    hpre2_open.uniqueDiffOn hpre_mem (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre2_open hpre_mem,
    iteratedFDerivWithin_of_isOpen j hpre_open hpre_mem] at h1
  have hiter_shift : iteratedFDeriv ℝ j (fun q ↦ φ (q + (0, t₀))) (ι x) =
      iteratedFDeriv ℝ j φ (x, t₀) := by
    simpa [ι] using iteratedFDeriv_comp_add_right j (0, t₀) (f := φ) (ι x)
  rw [hslice_eq, h1, hiter_shift]
  have hprod_le : (∏ _i : Fin j, ‖ι‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg ι) hι_norm
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _))).trans
    (hM ⟨(x, t₀), hxt₀, rfl⟩)

private lemma integrableOn_compl_ball_of_cont_bdd (hd : 1 ≤ d) {s p r : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bdd : BddAbove ((fun x ↦ |ψ x|) '' Set.univ)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        pLaplaceVec p (ψ (x₀ + y) - ψ x₀) /
          ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, hM⟩ := hψ_bdd
  have hM_ge : ∀ z, |ψ z| ≤ M := fun z ↦ hM ⟨z, mem_univ z, rfl⟩
  have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ volume := by
    refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume)
      (half_pos hr)).mpr (by nlinarith)).mono_set fun y hy ↦ ?_
    simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hy ⊢
    linarith
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      pLaplaceVec p (ψ (x₀ + y) - ψ x₀) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p)) volume :=
    (((continuous_pLaplaceVec hp).comp
        ((hψ_cont.comp (continuous_const.add continuous_id)).sub continuous_const)).measurable.div
      (measurable_norm.pow_const _)).aestronglyMeasurable
  refine (hrpow.const_mul ((2 * M) ^ (p - 1))).mono' hmeas.restrict (ae_of_all _ fun y ↦ ?_)
  rw [div_eq_mul_inv, norm_mul, norm_pLaplaceVec hp, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
    ← Real.rpow_neg (norm_nonneg y)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hM_ge (x₀ + y), hM_ge x₀])) (by linarith))
    (Real.rpow_nonneg (norm_nonneg y) _)

private lemma integrableOn_ball_pLaplaceVec {p r : ℝ} (hp : 1 < p)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ + y) - ψ x₀))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
  (((continuous_pLaplaceVec hp).comp
      ((hψ_cont.comp (continuous_const.add continuous_id)).sub
        continuous_const)).continuousOn.integrableOn_compact
    (isCompact_closedBall _ r)).mono_set Metric.ball_subset_closedBall

private lemma integrableOn_ball_symmSecondDiffPLap (hd : 1 ≤ d) {s p R r : ℝ} (hs₁ : s < 1)
    (hp : 2 ≤ p) (hR : 0 < R) (hr₀ : 0 < r) (hr_lt : r < R / 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) ψ) (hψ_cont : Continuous ψ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      symmSecondDiffPLap p ψ x₀ y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hp1 : 1 < p := by linarith
  set M1 := iteratedFDerivSupNorm 1 (Metric.ball x₀ R) ψ
  set M2 := iteratedFDerivSupNorm 2 (Metric.ball x₀ R) ψ
  have hM1 : 0 ≤ M1 := iteratedFDerivSupNorm_nonneg 1 _ _
  have hC_bd : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, y ≠ 0 →
      |symmSecondDiffPLap p ψ x₀ y| ≤ (p - 1) * M1 ^ (p - 2) * M2 := by
    intro y hy hy0
    have hy_lt : ‖y‖ < R / 2 := (mem_ball_zero_iff.mp hy).trans hr_lt
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hx0_mem : x₀ ∈ Metric.ball x₀ (R / 2) := mem_ball_self (half_pos hR)
    have hlip : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < R / 2 →
        |ψ (x₀ + v) - ψ x₀| ≤ M1 * ‖v‖ := fun v hv ↦ by
      have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Metric.ball x₀ R)
        (fun z hz ↦ (hψ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
          (by norm_num))
        (fun z hz ↦ by
          rw [← norm_iteratedFDeriv_one]
          exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hψ (by norm_num) hz)
        (convex_ball x₀ R) (mem_ball_self hR)
        (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using hseg
    have ht1 := abs_sub_firstOrderTaylor_le hψ hx0_mem hy_lt
    have ht2 := abs_sub_firstOrderTaylor_le hψ hx0_mem (y := -y) (by simpa using hy_lt)
    simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at ht2
    have h2d : |(ψ (x₀ + y) - ψ x₀) - (ψ x₀ - ψ (x₀ - y))| ≤ M2 * ‖y‖ ^ 2 := by
      rw [show (ψ (x₀ + y) - ψ x₀) - (ψ x₀ - ψ (x₀ - y)) =
        (ψ (x₀ + y) - ψ x₀ - ⟪∇ ψ x₀, y⟫) + (ψ (x₀ - y) - ψ x₀ - -⟪∇ ψ x₀, y⟫) by ring]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hfd2 : |ψ x₀ - ψ (x₀ - y)| ≤ M1 * ‖y‖ := by
      rw [abs_sub_comm]; simpa [sub_eq_add_neg, norm_neg] using hlip (-y) (by simpa using hy_lt)
    have hmax := max_le (hlip y hy_lt) hfd2
    have hnum : |pLaplaceVec p (ψ (x₀ + y) - ψ x₀) + pLaplaceVec p (ψ (x₀ - y) - ψ x₀)| ≤
        (p - 1) * M1 ^ (p - 2) * M2 * ‖y‖ ^ p := by
      rw [show pLaplaceVec p (ψ (x₀ - y) - ψ x₀) = -pLaplaceVec p (ψ x₀ - ψ (x₀ - y)) by
        rw [← pLaplaceVec_neg, neg_sub], ← sub_eq_add_neg]
      refine (abs_pLaplaceVec_sub_le_of_two_le hp _ _).trans ?_
      have hrp := Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax (sub_nonneg.mpr hp)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hrp (by linarith)) h2d (abs_nonneg _)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))).trans_eq ?_
      rw [Real.mul_rpow hM1 (norm_nonneg y)]
      have hpow : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]; congr 1; push_cast; ring
      calc (p - 1) * (M1 ^ (p - 2) * ‖y‖ ^ (p - 2)) * (M2 * ‖y‖ ^ 2)
          = (p - 1) * M1 ^ (p - 2) * M2 * (‖y‖ ^ (p - 2) * ‖y‖ ^ 2) := by ring
        _ = (p - 1) * M1 ^ (p - 2) * M2 * ‖y‖ ^ p := by rw [hpow]
    rw [symmSecondDiffPLap_def, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) p)]
    exact (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (norm_nonneg y) p)).trans_eq
      (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hy_pos p).ne')
  have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) volume := by
    refine (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) hr₀).mpr ?_
    linarith [mul_pos (sub_pos.mpr hs₁) (by linarith : (0 : ℝ) < p)]
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      symmSecondDiffPLap p ψ x₀ y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p)) volume := by
    have hJ1 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ + y) - ψ x₀) :=
      (continuous_pLaplaceVec hp1).comp
        ((hψ_cont.comp (continuous_const.add continuous_id)).sub continuous_const)
    have hJ2 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ - y) - ψ x₀) :=
      (continuous_pLaplaceVec hp1).comp
        ((hψ_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ symmSecondDiffPLap p ψ x₀ y /
          ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p)) =
        fun y ↦ ((pLaplaceVec p (ψ (x₀ + y) - ψ x₀) + pLaplaceVec p (ψ (x₀ - y) - ψ x₀)) /
          ‖y‖ ^ p) / ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p)
      from funext fun y ↦ by rw [symmSecondDiffPLap_def]]
    exact (((hJ1.add hJ2).measurable.div (measurable_norm.pow_const p)).div
      (measurable_norm.pow_const _)).aestronglyMeasurable
  refine (hrpow.const_mul ((p - 1) * M1 ^ (p - 2) * M2)).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin d))))] with y hy hy0
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
    div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg y)]
  exact mul_le_mul_of_nonneg_right (hC_bd y hy hy0) (Real.rpow_nonneg (norm_nonneg y) _)

/-- Existence of the principal-value limit defining `negFracPLaplacianPV` for any globally
continuous bounded function that is `C_b^2` on `ball x₀ R` (`1 ≤ d`, `0 < s < 1`, `2 ≤ p`). -/
theorem exists_tendsto_negFracPLaplacianPV_of_isBoundedContDiffOn (hd : 1 ≤ d) {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsBoundedContDiffOn 2 (Metric.ball x₀ R) ψ)
    (hψ_cont : Continuous ψ) (hψ_bdd : BddAbove ((fun x ↦ |ψ x|) '' Set.univ)) :
    ∃ L : ℝ, Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ,
        pLaplaceVec p (ψ (x₀ + y) - ψ x₀) /
          ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 L) := by
  have hp1 : 1 < p := by linarith
  set r : ℝ := R / 4; have hr_pos : 0 < r := by dsimp [r]; positivity
  exact ⟨_, tendsto_setIntegral_compl_ball_eq_half_symm_add hr_pos x₀
    (integrableOn_compl_ball_of_cont_bdd hd hs₀ hp1 hr_pos x₀ hψ_cont hψ_bdd)
    (integrableOn_ball_symmSecondDiffPLap hd hs₁ hp hR hr_pos (by dsimp [r]; linarith) x₀ hψ
      hψ_cont)
    (integrableOn_ball_pLaplaceVec hp1 hψ_cont x₀)⟩

/-- **Exact subsolution/supersolution duality** (for `1 ≤ d`, `0 < s < 1`, `2 ≤ p`):
`u` is a viscosity subsolution for `(u₀, f)` if and only if `-u` is a viscosity supersolution
for `(-u₀, -f)`. -/
theorem isParabolicFracPLapViscSubsol_iff_neg_supersol (hd : 1 ≤ d) {s p T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    IsParabolicFracPLapViscSubsol s p T u₀ f u ↔
      IsParabolicFracPLapViscSupersol s p T (-u₀) (-f) (-u) := by
  have hneg_pos {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ R : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T)
      (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
      (hφ_cd : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ)
      (hφ_cont : ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
      (hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T))) :
      posFracPLaplacianPV s p (fun x ↦ (-φ) (x, t₀)) x₀ =
        -posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀ := by
    have hslice_bdd : BddAbove ((fun x ↦ |φ (x, t₀)|) '' Set.univ) := by
      obtain ⟨M, hM⟩ := hφ_bdd
      exact ⟨M, by rintro _ ⟨x, _, rfl⟩
                   exact hM ⟨(x, t₀), ⟨mem_univ x, ht₀.1.le, ht₀.2.le⟩, rfl⟩⟩
    obtain ⟨L, hL⟩ := exists_tendsto_negFracPLaplacianPV_of_isBoundedContDiffOn hd hs₀ hs₁ hp hR
      ((isBoundedContDiffOn_spatial_slice hR hφ_cd).of_le (by norm_num : 2 ≤ 4))
      (hφ_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun x ↦ ⟨mem_univ x, ht₀.1.le, ht₀.2.le⟩) hslice_bdd
    exact posFracPLaplacianPV_neg hL
  rw [isParabolicFracPLapViscSubsol_iff, isParabolicFracPLapViscSupersol_iff,
    show BddAbove ((fun q ↦ |(-u) q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) ↔
      BddAbove ((fun q ↦ |u q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) by simp,
    lowerSemicontinuousOn_neg_iff,
    show (∀ x, (-u₀) x ≤ (-u) (x, 0)) ↔ ∀ x, u (x, 0) ≤ u₀ x by simp]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hsub ↦ ?_, fun hsup ↦ ?_⟩))
  · intro x₀ t₀ ht₀ R hR φ hφ_cd hφ_cont hφ_bdd htouch hbelow
    have hle := hsub x₀ t₀ ht₀ R hR (-φ) hφ_cd.neg hφ_cont.neg (by simpa using hφ_bdd)
      (by simpa [Pi.neg_apply] using congrArg Neg.neg htouch)
      (fun x t ht ↦ by simpa [Pi.neg_apply] using neg_le_neg (hbelow x t ht))
    rw [show deriv (fun t ↦ (-φ) (x₀, t)) t₀ = -deriv (fun t ↦ φ (x₀, t)) t₀ from deriv.neg,
      hneg_pos ht₀ hR hφ_cd hφ_cont hφ_bdd] at hle
    simp only [Pi.neg_apply]; linarith
  · intro x₀ t₀ ht₀ R hR φ hφ_cd hφ_cont hφ_bdd htouch habove
    have hge := hsup x₀ t₀ ht₀ R hR (-φ) hφ_cd.neg hφ_cont.neg (by simpa using hφ_bdd)
      (by simpa [Pi.neg_apply] using congrArg Neg.neg htouch)
      (fun x t ht ↦ by simpa [Pi.neg_apply] using neg_le_neg (habove x t ht))
    rw [show deriv (fun t ↦ (-φ) (x₀, t)) t₀ = -deriv (fun t ↦ φ (x₀, t)) t₀ from deriv.neg,
      hneg_pos ht₀ hR hφ_cd hφ_cont hφ_bdd] at hge
    simp only [Pi.neg_apply] at hge; linarith

end ViscDefs

/-! ### Section 4: Verbatim-Local Counterexample and `[Nontrivial]` Witnesses -/

section ViscWitnesses

variable {d : ℕ}

private lemma posFracPLaplacianPV_lt_zero_of_symm_nonneg (hd : 1 ≤ d) {s p r : ℝ}
    (hs₀ : 0 < s) (hp : 1 < p) (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bdd : BddAbove ((fun x ↦ |ψ x|) '' Set.univ))
    (hψ0 : ψ 0 = 0) (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_one : ∀ x, 1 ≤ ‖x‖ → ψ x = 1)
    (hint_symm : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      symmSecondDiffPLap p ψ 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))
    (hball_nn : 0 ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      symmSecondDiffPLap p ψ 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p)) :
    posFracPLaplacianPV s p ψ 0 < 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hint_compl := integrableOn_compl_ball_of_cont_bdd hd hs₀ hp hr₀ 0 hψ_cont hψ_bdd
  have hint_J := integrableOn_ball_pLaplaceVec hp hψ_cont (r := r) 0
  let A : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 \ Metric.closedBall 0 1
  have hA_sub : A ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ := fun y hy ↦ by
    have h1 : 1 < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy.2
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; linarith
  have hA_open : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hA_ne : A.Nonempty := by
    obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
    exact ⟨(3 / 2 : ℝ) • e, by simp [norm_smul, he]; norm_num,
      by simp [norm_smul, he]; norm_num⟩
  have hA_fin : (volume : Measure (EuclideanSpace ℝ (Fin d))) A ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hA_vol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real A :=
    ENNReal.toReal_pos (hA_open.measure_pos volume hA_ne).ne' hA_fin
  set c_lb : ℝ := (2 : ℝ) ^ (-((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p))
  have hnn : ∀ y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      0 ≤ pLaplaceVec p (ψ (0 + y) - ψ 0) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p) := fun y _ ↦ by
    rw [zero_add, hψ0, sub_zero, pLaplaceVec_real_of_nonneg hp (hψ_nonneg y)]
    exact div_nonneg (Real.rpow_nonneg (hψ_nonneg y) _) (Real.rpow_nonneg (norm_nonneg y) _)
  have hmono_set := setIntegral_mono_set hint_compl
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet.compl hnn) (Eventually.of_forall hA_sub)
  have hlb_A : c_lb * (volume : Measure (EuclideanSpace ℝ (Fin d))).real A ≤
      ∫ y in A, pLaplaceVec p (ψ (0 + y) - ψ 0) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p) := by
    rw [show c_lb * (volume : Measure (EuclideanSpace ℝ (Fin d))).real A = ∫ _ in A, c_lb by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const hA_fin) (hint_compl.mono_set hA_sub)
      hA_open.measurableSet fun y hy ↦ ?_
    have hy1 : 1 ≤ ‖y‖ := le_of_lt (by simpa [mem_closedBall_zero_iff] using hy.2)
    have hy2 : ‖y‖ < 2 := by simpa [mem_ball_zero_iff] using hy.1
    rw [zero_add, hψ0, sub_zero, hψ_one y hy1, pLaplaceVec_real_one, one_div,
      ← Real.rpow_neg (norm_nonneg y)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hy2.le (by nlinarith)
  have hcompl_pos : 0 < ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
      pLaplaceVec p (ψ (0 + y) - ψ 0) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p) :=
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hA_vol).trans_le (hlb_A.trans hmono_set)
  have hneg_pos : 0 < negFracPLaplacianPV s p ψ 0 := by
    rw [negFracPLaplacianPV_eq_half_symm_add_compl hr₀ 0 hint_compl hint_symm hint_J]
    linarith
  rw [posFracPLaplacianPV_def]; linarith

private def rampTest (x : EuclideanSpace ℝ (Fin d)) : ℝ := max 0 (min 1 (2 * (‖x‖ - 1 / 2)))

private lemma rampTest_zero_of_lt_half {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < 1 / 2) :
    rampTest x = 0 := by
  dsimp [rampTest]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma rampTest_continuous : Continuous (rampTest (d := d)) :=
  continuous_const.max
    (continuous_const.min (continuous_const.mul (continuous_norm.sub continuous_const)))

private lemma rampTest_bounds (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rampTest x ∧ rampTest x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma posFracPLaplacianPV_rampTest_neg (hd : 1 ≤ d) {s p R : ℝ}
    (hs₀ : 0 < s) (hp : 1 < p) (hR₀ : 0 < R) (hR₁ : R ≤ 1 / 2) :
    posFracPLaplacianPV s p (rampTest (d := d)) 0 < 0 := by
  have hψ0 : rampTest (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
    rampTest_zero_of_lt_half (by simp)
  have hsymm_zero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2),
      symmSecondDiffPLap p rampTest 0 y = 0 := fun y hy ↦ by
    have hlt : ‖y‖ < 1 / 2 := (mem_ball_zero_iff.mp hy).trans (by linarith)
    rw [symmSecondDiffPLap_def, zero_add, zero_sub, hψ0,
      rampTest_zero_of_lt_half hlt, rampTest_zero_of_lt_half (by simpa using hlt)]; simp
  have hint_symm : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      symmSecondDiffPLap p rampTest 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2)) :=
    integrableOn_zero.congr_fun
      (fun y hy ↦ by simp [hsymm_zero y hy]) isOpen_ball.measurableSet
  have hball_nn : 0 ≤ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R / 2),
      symmSecondDiffPLap p rampTest 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p) :=
    setIntegral_nonneg isOpen_ball.measurableSet fun y hy ↦ by
      rw [hsymm_zero y hy, zero_div]
  have hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin d) ↦ |rampTest x|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; dsimp only
           rw [abs_of_nonneg (rampTest_bounds x).1]; exact (rampTest_bounds x).2⟩
  exact posFracPLaplacianPV_lt_zero_of_symm_nonneg hd hs₀ hp (half_pos hR₀) (by linarith)
    rampTest_continuous hbdd hψ0 (fun x ↦ (rampTest_bounds x).1)
    (fun x hx ↦ by dsimp [rampTest]; rw [min_eq_left (by linarith), max_eq_right zero_le_one])
    hint_symm hball_nn

/-- **Counterexample for verbatim local-only Definition 5.1
(`2023-03-04-OrdersMVP.tex:1617-1623`):**
under the verbatim local touching condition (`φ ≤ u` only on `B_R(x₀) × (t₀ - R, t₀)`), for every
`1 ≤ d`, `0 < s < 1`, `1 < p`, and `0 < T`, even `u ≡ 0` with `u₀ = 0, f = 0` FAILS the verbatim
supersolution inequality, witnessed by the continuous bounded radially ramping test function
`φ(x, t) = max 0 (min 1 (2 * (‖x‖ - 1 / 2)))`. -/
theorem not_verbatim_local_viscSupersol_zero (hd : 1 ≤ d) {s p T : ℝ}
    (hs₀ : 0 < s) (_hs₁ : s < 1) (hp : 1 < p) (hT : 0 < T) :
    ¬ (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
      ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
        IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
        ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T) →
        BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
        φ (x₀, t₀) = (0 : ℝ) →
        (∀ x ∈ Metric.ball x₀ R, ∀ t ∈ Set.Ioo (t₀ - R) t₀, φ (x, t) ≤ (0 : ℝ)) →
        (0 : ℝ) ≤ deriv (fun t ↦ φ (x₀, t)) t₀ +
          posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀) := by
  intro hver
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ rampTest q.1
  let R : ℝ := min (1 / 2) (T / 4)
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  have hzero : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, rampTest x = 0 := fun x hx ↦
    rampTest_zero_of_lt_half ((mem_ball_zero_iff.mp hx).trans_le (min_le_left _ _))
  have hφ_cd : IsBoundedContDiffOn 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Ioo (T / 2 - R) (T / 2 + R)) φ :=
    (isBoundedContDiffOn_const 4 _ (0 : ℝ)).congr_of_isOpen (isOpen_ball.prod isOpen_Ioo)
      fun q hq ↦ hzero q.1 hq.1
  have hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) :=
    ⟨1, by rintro _ ⟨q, _, rfl⟩; dsimp only [φ]
           rw [abs_of_nonneg (rampTest_bounds q.1).1]; exact (rampTest_bounds q.1).2⟩
  have h0 : rampTest (0 : EuclideanSpace ℝ (Fin d)) = 0 := hzero 0 (mem_ball_self hR_pos)
  have hineq := hver 0 (T / 2) ⟨by positivity, by linarith⟩ R hR_pos φ hφ_cd
    (rampTest_continuous.comp continuous_fst).continuousOn hφ_bdd h0
    (fun x hx _ _ ↦ (hzero x hx).le)
  rw [deriv_const (T / 2) (rampTest (0 : EuclideanSpace ℝ (Fin d))), zero_add] at hineq
  have hneg_pv := posFracPLaplacianPV_rampTest_neg hd hs₀ hp hR_pos (min_le_left _ _)
  change (0 : ℝ) ≤ posFracPLaplacianPV s p rampTest 0 at hineq
  linarith

/-- **Counterexample showing `ContinuousOn φ` cannot be omitted under `Ioo` touching:**
if `ContinuousOn φ (ℝ^d × [0, T])` is dropped (retaining `IsBoundedContDiffOn 4` on
`B_R(x₀) × (t₀ - R, t₀ + R)`, global `Measurable φ`, and `φ ∈ L^∞(Q̄_T)`), then for every
`1 ≤ d`, `0 < s < 1`, `1 < p`, and `0 < T`, even `u ≡ 0` (`u₀ = 0, f = 0`) FAILS the
supersolution inequality with touching on `ℝ^d × (\max(0, t₀ - R), t₀)`. -/
theorem not_discontinuous_Ioo_viscSupersol_zero (hd : 1 ≤ d) {s p T : ℝ}
    (hs₀ : 0 < s) (_hs₁ : s < 1) (hp : 1 < p) (hT : 0 < T) :
    ¬ (∀ x₀ : EuclideanSpace ℝ (Fin d), ∀ t₀ ∈ Set.Ioo (0 : ℝ) T, ∀ R > (0 : ℝ),
      ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
        IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ →
        Measurable φ →
        BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) →
        φ (x₀, t₀) = (0 : ℝ) →
        (∀ x, ∀ t ∈ Set.Ioo (max 0 (t₀ - R)) t₀, φ (x, t) ≤ (0 : ℝ)) →
        (0 : ℝ) ≤ deriv (fun t ↦ φ (x₀, t)) t₀ +
          posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀) := by
  classical
  intro hver
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ if q.2 = T / 2 then rampTest q.1 else 0
  let R : ℝ := min (1 / 2) (T / 4)
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  have hzero : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, rampTest x = 0 := fun x hx ↦
    rampTest_zero_of_lt_half ((mem_ball_zero_iff.mp hx).trans_le (min_le_left _ _))
  have hφ_cd : IsBoundedContDiffOn 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Ioo (T / 2 - R) (T / 2 + R)) φ :=
    (isBoundedContDiffOn_const 4 _ (0 : ℝ)).congr_of_isOpen (isOpen_ball.prod isOpen_Ioo)
      fun q hq ↦ by dsimp [φ]; split_ifs <;> simp [hzero q.1 hq.1]
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurable_snd (measurableSet_singleton (T / 2)))
      (rampTest_continuous.comp continuous_fst).measurable measurable_const
  have hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) :=
    ⟨1, by rintro _ ⟨q, _, rfl⟩; dsimp only [φ]; split_ifs
           · rw [abs_of_nonneg (rampTest_bounds q.1).1]; exact (rampTest_bounds q.1).2
           · norm_num⟩
  have h0 : rampTest (0 : EuclideanSpace ℝ (Fin d)) = 0 := hzero 0 (mem_ball_self hR_pos)
  have hineq := hver 0 (T / 2) ⟨by positivity, by linarith⟩ R hR_pos φ hφ_cd hφ_meas hφ_bdd
    (by simp [φ, h0]) fun x t ht ↦ by
      dsimp [φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.2.ne]
  have hslice_t : (fun t ↦ φ (0, t)) = fun _ ↦ (0 : ℝ) := by
    ext t; dsimp [φ]; split_ifs <;> simp [h0]
  have hslice_x : (fun x ↦ φ (x, T / 2)) = rampTest := by ext x; simp [φ]
  rw [hslice_t, deriv_const (T / 2) (0 : ℝ), zero_add, hslice_x] at hineq
  have hneg_pv := posFracPLaplacianPV_rampTest_neg hd hs₀ hp hR_pos (min_le_left _ _)
  linarith

/-- **Jump-down past-touching witness confirming `Set.Ioo` semantics:** for `1 ≤ d`,
`0 < s < 1`, and `2 ≤ p`, the lower semicontinuous step function `u(x, t) = 1_{t < 1 / 2}` fails
`IsParabolicFracPLapViscSupersol s p 1 (fun _ ↦ 1) 0 u`, witnessed by the smooth-on-`B_{1/2}(0)`
test function `φ(x, t) = min 1 ‖x‖ ^ 2` touching `u` at `(0, 1 / 2)` from below on
`ℝ^d × (0, 1 / 2)`. -/
theorem not_isParabolicFracPLapViscSupersol_jump_down (hd : 1 ≤ d) {s p : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) :
    ¬ IsParabolicFracPLapViscSupersol (d := d) s p 1 (fun _ ↦ 1) 0
      (fun q ↦ if q.2 < 1 / 2 then 1 else 0) := by
  classical
  intro hsup; rw [isParabolicFracPLapViscSupersol_iff] at hsup
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min 1 (‖x‖ ^ 2)
  let φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun q ↦ ψ q.1
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ×ˢ
    Set.Ioo ((1 / 2 : ℝ) - 1 / 2) (1 / 2 + 1 / 2)
  have hcd4 : ContDiff ℝ (4 : ℕ) (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖ ^ 2) :=
    contDiff_fst.norm_sq ℝ
  have hφ_cd : IsBoundedContDiffOn 4 Ω φ :=
    (ContDiff.isBoundedContDiffOn_of_isBounded hcd4
      (Metric.isBounded_ball.prod (Metric.isBounded_Ioo _ _))).congr_of_isOpen
      (isOpen_ball.prod isOpen_Ioo) fun q hq ↦ by
        have h1 : ‖q.1‖ < 1 / 2 := mem_ball_zero_iff.mp hq.1
        exact min_eq_right (by nlinarith [norm_nonneg q.1])
  have hcd2 : ContDiff ℝ (2 : ℕ) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hψ_cd : IsBoundedContDiffOn 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ψ :=
    (ContDiff.isBoundedContDiffOn_of_isBounded hcd2 Metric.isBounded_ball).congr_of_isOpen
      isOpen_ball fun x hx ↦ by
        have h1 : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
        exact min_eq_right (by nlinarith [norm_nonneg x])
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun _ ↦ le_min zero_le_one (sq_nonneg _)
  have hψ_le1 : ∀ x, ψ x ≤ 1 := fun _ ↦ min_le_left _ _
  have hψ_cont : Continuous ψ := continuous_const.min (continuous_norm.pow 2)
  have hψ_bdd : BddAbove ((fun x ↦ |ψ x|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨x, _, rfl⟩; dsimp only; rw [abs_of_nonneg (hψ_nn x)]; exact hψ_le1 x⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ⟨1, by rintro _ ⟨q, _, rfl⟩; dsimp only [φ]
           rw [abs_of_nonneg (hψ_nn q.1)]; exact hψ_le1 q.1⟩
  have hineq := hsup.2.2.2 0 (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) (by norm_num) φ
    hφ_cd (hψ_cont.comp continuous_fst).continuousOn hφ_bdd (by simp [φ, ψ])
    fun x t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]; exact hψ_le1 x
  have hp1 : 1 < p := by linarith
  have hsymm_nn : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ symmSecondDiffPLap p ψ 0 y := fun y ↦ by
    rw [symmSecondDiffPLap_def, zero_add, zero_sub, hψ0, sub_zero, sub_zero,
      pLaplaceVec_real_of_nonneg hp1 (hψ_nn y), pLaplaceVec_real_of_nonneg hp1 (hψ_nn (-y))]
    exact div_nonneg (add_nonneg (Real.rpow_nonneg (hψ_nn y) _)
      (Real.rpow_nonneg (hψ_nn (-y)) _)) (Real.rpow_nonneg (norm_nonneg y) _)
  have hint_symm := integrableOn_ball_symmSecondDiffPLap hd hs₁ hp (R := 1 / 2) (r := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) 0 hψ_cd hψ_cont
  have hneg_pv := posFracPLaplacianPV_lt_zero_of_symm_nonneg hd hs₀ hp1 (by norm_num) (by norm_num)
    hψ_cont hψ_bdd hψ0 hψ_nn (fun x hx ↦ min_eq_left (by nlinarith)) hint_symm
    (setIntegral_nonneg isOpen_ball.measurableSet fun y _ ↦
      div_nonneg (hsymm_nn y) (Real.rpow_nonneg (norm_nonneg y) _))
  change (0 : ℝ) ≤ deriv (fun t ↦ φ (0, t)) (1 / 2) + posFracPLaplacianPV s p ψ 0 at hineq
  rw [deriv_const (1 / 2) (ψ 0), zero_add] at hineq
  linarith

/-- Positive `[Nontrivial]` witness: for `1 ≤ d`, `0 < s < 1`, `2 ≤ p`, any `T : ℝ`, and any
`c₀, c : ℝ`, the spatially constant affine-in-time function `u(x, t) = c₀ + c * t` is a
viscosity solution of `\partial_t u + (-\Delta)_p^s u = c` with initial datum `u₀ ≡ c₀`. -/
theorem isParabolicFracPLapViscSol_linear_time (hd : 1 ≤ d) {s p T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) (c₀ c : ℝ) :
    IsParabolicFracPLapViscSol (d := d) s p T (fun _ ↦ c₀) (fun _ ↦ c)
      (fun q ↦ c₀ + c * q.2) := by
  have hsuper : ∀ (a₀ a : ℝ),
      IsParabolicFracPLapViscSupersol (d := d) s p T (fun _ ↦ a₀) (fun _ ↦ a)
        (fun q ↦ a₀ + a * q.2) := by
    intro a₀ a; rw [isParabolicFracPLapViscSupersol_iff]
    refine ⟨⟨|a₀| + |a| * T, ?_⟩,
      (continuous_const.add (continuous_const.mul
        continuous_snd)).continuousOn.lowerSemicontinuousOn,
      fun _ ↦ by simp, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by
        rw [abs_mul, abs_of_nonneg hq.2.1]
        exact mul_le_mul_of_nonneg_left hq.2.2 (abs_nonneg a)))
    · intro x₀ t₀ ht₀ R hR φ hφ_cd hφ_cont hφ_bdd htouch hbelow
      have hderiv_ge : a ≤ deriv (fun t ↦ φ (x₀, t)) t₀ := by
        have hxt₀ : (x₀, t₀) ∈ Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R) :=
          ⟨mem_ball_self hR, by linarith, by linarith⟩
        have hdiff_t : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ :=
          ((hφ_cd.contDiffOn.contDiffAt
            ((isOpen_ball.prod isOpen_Ioo).mem_nhds hxt₀)).differentiableAt
            (by norm_num)).comp t₀ ((differentiableAt_const x₀).prodMk differentiableAt_id)
        refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hdiff_t.hasDerivAt).1 ?_
        filter_upwards [Ioo_mem_nhdsLT (max_lt ht₀.1 (by linarith : t₀ - R < t₀))] with t ht
        rw [slope_def_field, htouch, le_div_iff_of_neg (sub_neg.mpr ht.2)]
        nlinarith [hbelow x₀ t ht]
      have hpos_ge : 0 ≤ posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀ := by
        have hslice_bdd : BddAbove ((fun x ↦ |φ (x, t₀)|) '' Set.univ) := by
          obtain ⟨M, hM⟩ := hφ_bdd
          exact ⟨M, by rintro _ ⟨x, _, rfl⟩
                       exact hM ⟨(x, t₀), ⟨mem_univ x, ht₀.1.le, ht₀.2.le⟩, rfl⟩⟩
        obtain ⟨L, hL⟩ := exists_tendsto_negFracPLaplacianPV_of_isBoundedContDiffOn hd hs₀ hs₁ hp hR
          ((isBoundedContDiffOn_spatial_slice hR hφ_cd).of_le (by norm_num : 2 ≤ 4))
          (hφ_cont.comp_continuous (continuous_id.prodMk continuous_const)
            fun x ↦ ⟨mem_univ x, ht₀.1.le, ht₀.2.le⟩) hslice_bdd
        have hle_pt : ∀ y : EuclideanSpace ℝ (Fin d), φ (x₀ + y, t₀) - φ (x₀, t₀) ≤ 0 := fun y ↦ by
          have hφ_y_cont : ContinuousAt (fun t ↦ φ (x₀ + y, t)) t₀ :=
            (hφ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun _ ht ↦ ⟨mem_univ _, ht⟩).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
          have hlt_le : 𝓝[<] t₀ ≤ 𝓝 t₀ := nhdsWithin_le_nhds
          have hle_t₀ : φ (x₀ + y, t₀) ≤ a₀ + a * t₀ :=
            le_of_tendsto_of_tendsto (hφ_y_cont.tendsto.mono_left hlt_le)
              ((continuous_const.add
                (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left hlt_le)
              (eventually_of_mem (Ioo_mem_nhdsLT (max_lt ht₀.1 (by linarith : t₀ - R < t₀)))
                fun t ht ↦ hbelow (x₀ + y) t ht)
          linarith [htouch]
        have hL_le : L ≤ 0 := le_of_tendsto hL (Eventually.of_forall fun ε ↦
          setIntegral_nonpos isOpen_ball.measurableSet.compl fun y _ ↦ by
            rw [pLaplaceVec_real_of_nonpos (by linarith) (hle_pt y)]
            exact div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (Real.rpow_nonneg (neg_nonneg.mpr (hle_pt y)) _))
              (Real.rpow_nonneg (norm_nonneg y) _))
        rw [posFracPLaplacianPV_def, negFracPLaplacianPV_def, hL.limUnder_eq]; linarith
      linarith
  refine isParabolicFracPLapViscSol_iff.mpr
    ⟨hsuper c₀ c, (isParabolicFracPLapViscSubsol_iff_neg_supersol hd hs₀ hs₁ hp).mpr ?_⟩
  rw [show -(fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ c₀ + c * q.2) =
        fun q ↦ (-c₀) + (-c) * q.2 by ext q; simp; ring,
    show -(fun _ : EuclideanSpace ℝ (Fin d) ↦ c₀) = fun _ ↦ -c₀ from rfl,
    show -(fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ -c from rfl]
  exact hsuper (-c₀) (-c)

/-- Negative `[Nontrivial]` witness: for `0 < T`, `u ≡ 0` fails to be a viscosity supersolution
for `u₀ = 0` and forcing `f ≡ 1`. -/
theorem not_isParabolicFracPLapViscSupersol_zero_one {s p T : ℝ} (hT : 0 < T) :
    ¬ IsParabolicFracPLapViscSupersol (d := d) s p T 0 (fun _ ↦ 1) 0 := by
  intro hsup; rw [isParabolicFracPLapViscSupersol_iff] at hsup
  have hineq := hsup.2.2.2 0 (T / 2) ⟨by positivity, by linarith⟩ (T / 4) (by positivity) 0
    (isBoundedContDiffOn_const 4 _ 0) continuousOn_const
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩ rfl (fun _ _ _ ↦ le_rfl)
  change (1 : ℝ) ≤ deriv (fun _ : ℝ ↦ (0 : ℝ)) (T / 2) +
      posFracPLaplacianPV s p (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) 0 at hineq
  rw [deriv_const (T / 2) 0, posFracPLaplacianPV_const] at hineq
  norm_num at hineq

end ViscWitnesses

end ViscositySolutions

end Papers.arxiv_2303_02502
end
