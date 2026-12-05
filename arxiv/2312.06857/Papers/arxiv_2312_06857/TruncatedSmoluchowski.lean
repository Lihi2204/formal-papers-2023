module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_06857.SmoluchowskiKinetics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Closed-Form Unit-Kernel Solution and Truncated Smoluchowski Systems

This module formalizes Smoluchowski's classical closed-form unit-kernel solution and the finite
`N`-cluster truncated Smoluchowski aggregation equations studied in `arXiv:2312.06857v1`:

1. **Smoluchowski's exact infinite-dimensional unit-kernel solution**: `smoluchowskiUnitExactSol`,
   verification of `IsDiscreteSmoluchowskiSolOn unitDiscreteKernel` on `[0, T]`, and exact mass
   conservation `discreteTotalMass (smoluchowskiUnitExactSol t) = 1` for all `t ≥ 0`.
2. **Truncated `N`-cluster Smoluchowski systems and mass-flux defect**: truncated operators
   (`truncLossOp`, `truncSmoluchowskiOp`, `truncSourceSmoluchowskiOp`), truncated mass
   `truncTotalMass`, the exact finite-truncation mass-flux defect identity over pairs `(i, j)`
   with `i + j > N`, resulting mass dissipation bounds, and explicit closed-form `N = 1` solutions
   with and without a monomer source.

## Main declarations

* `Papers.arxiv_2312_06857.smoluchowskiUnitExactSol`,
  `Papers.arxiv_2312_06857.isDiscreteSmoluchowskiSolOn_unit_exact`,
  `Papers.arxiv_2312_06857.discreteTotalMass_smoluchowskiUnitExactSol`
* `Papers.arxiv_2312_06857.truncLossOp`, `Papers.arxiv_2312_06857.truncSmoluchowskiOp`,
  `Papers.arxiv_2312_06857.truncSourceSmoluchowskiOp`,
  `Papers.arxiv_2312_06857.truncTotalMass`
* `Papers.arxiv_2312_06857.IsTruncSmoluchowskiSolOn`,
  `Papers.arxiv_2312_06857.IsTruncSourceSmoluchowskiSolOn`
* `Papers.arxiv_2312_06857.sum_mass_truncSmoluchowskiOp`
* `Papers.arxiv_2312_06857.truncTotalMass_le_of_isTruncSmoluchowskiSolOn`,
  `Papers.arxiv_2312_06857.truncTotalMass_le_add_one_of_isTruncSourceSmoluchowskiSolOn`
* `Papers.arxiv_2312_06857.isTruncSourceSmoluchowskiSolOn_unit_monodisperseInit`,
  `Papers.arxiv_2312_06857.isTruncSourceSmoluchowskiSolOn_unit_tanh`,
  `Papers.arxiv_2312_06857.isTruncSmoluchowskiSolOn_unit_inv`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Section II.A (`\eqref{eq:Smol1}`, `\eqref{eq:Mass}` analytical unit-kernel solution):
  `smoluchowskiUnitExactSol`, `isDiscreteSmoluchowskiSolOn_unit_exact`,
  `discreteTotalMass_smoluchowskiUnitExactSol`.
* Section II.B, `\eqref{eq:Smol-trunc}` and mass-conservation violation analysis: `truncLossOp`,
  `truncSmoluchowskiOp`, `IsTruncSmoluchowskiSolOn`, `sum_mass_truncSmoluchowskiOp`,
  `truncTotalMass_le_of_isTruncSmoluchowskiSolOn`.
* Section II.B, `\eqref{problem:smol-bin}`: `truncSourceSmoluchowskiOp`,
  `IsTruncSourceSmoluchowskiSolOn`, `truncTotalMass_le_add_one_of_isTruncSourceSmoluchowskiSolOn`,
  `isTruncSourceSmoluchowskiSolOn_unit_monodisperseInit`,
  `isTruncSourceSmoluchowskiSolOn_unit_tanh`, `isTruncSmoluchowskiSolOn_unit_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

/-! ### Section 1: Exact Closed-Form Solution for the Infinite Unit-Kernel System -/

/-- Smoluchowski's classical closed-form infinite-dimensional solution for the unit kernel
`unitDiscreteKernel` and monodisperse initial data `monodisperseInit`:
`c_k(t) = (2 / (2 + t))^2 (t / (2 + t))^{k - 1}` for `k ≥ 1`. -/
noncomputable def smoluchowskiUnitExactSol (t : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k then (2 / (2 + t)) ^ 2 * (t / (2 + t)) ^ (k - 1) else 0

theorem smoluchowskiUnitExactSol_def (t : ℝ) (k : ℕ) :
    smoluchowskiUnitExactSol t k =
      if 1 ≤ k then (2 / (2 + t)) ^ 2 * (t / (2 + t)) ^ (k - 1) else 0 :=
  by rfl

/-- At `t = 0`, `smoluchowskiUnitExactSol` coincides with `monodisperseInit`. -/
@[simp]
theorem smoluchowskiUnitExactSol_zero : smoluchowskiUnitExactSol 0 = monodisperseInit := by
  ext k
  rw [smoluchowskiUnitExactSol_def, monodisperseInit_def]
  by_cases hk1 : k = 1
  · subst hk1
    norm_num
  · split_ifs with hk
    · have hkm1 : k - 1 ≠ 0 := by omega
      simp [zero_pow hkm1]
    · rfl

private lemma card_filter_antidiagonal_pos (k : ℕ) :
    ((Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).card = k - 1 := by
  have hmap : ((Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).image Prod.fst =
      Finset.Icc 1 (k - 1) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_Icc,
      Prod.exists]
    constructor
    · rintro ⟨i', j, ⟨hij, hi', hj⟩, rfl⟩
      omega
    · intro ⟨hi, hik⟩
      exact ⟨i, k - i, ⟨by omega, hi, by omega⟩, rfl⟩
  have hinj : Set.InjOn Prod.fst
      (((Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)) : Set (ℕ × ℕ)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (h_eq : i₁ = i₂)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at h₁ h₂
    ext
    · exact h_eq
    · omega
  rw [← Finset.card_image_of_injOn hinj, hmap, Nat.card_Icc]
  omega

/-- Smoluchowski's closed-form profile `smoluchowskiUnitExactSol` solves the infinite discrete
Smoluchowski system `IsDiscreteSmoluchowskiSolOn unitDiscreteKernel` on `[0, T]`. -/
theorem isDiscreteSmoluchowskiSolOn_unit_exact (T : ℝ) :
    IsDiscreteSmoluchowskiSolOn unitDiscreteKernel smoluchowskiUnitExactSol T := by
  have hloss_hasSum : ∀ t : ℝ, 0 ≤ t →
      HasSum (fun i : ℕ ↦
          if 1 ≤ i then unitDiscreteKernel i 1 * smoluchowskiUnitExactSol t i else 0)
        (2 / (2 + t)) := by
    intro t ht
    have h2t : 0 < 2 + t := by linarith
    have hq0 : 0 ≤ t / (2 + t) := div_nonneg ht h2t.le
    have hq1 : t / (2 + t) < 1 := (div_lt_one h2t).mpr (by linarith)
    have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((2 / (2 + t)) ^ 2)
    have hval : (2 / (2 + t)) ^ 2 * (1 - t / (2 + t))⁻¹ = 2 / (2 + t) := by
      have h1q : 1 - t / (2 + t) = 2 / (2 + t) := by
        field_simp [h2t.ne']
        ring
      rw [h1q]
      field_simp [h2t.ne']
    rw [hval] at hgeom
    have hsum0 : 2 / (2 + t) -
        (∑ i ∈ Finset.range 1,
          if 1 ≤ i then unitDiscreteKernel i 1 * smoluchowskiUnitExactSol t i else 0) =
        2 / (2 + t) := by
      simp
    rw [← hasSum_nat_add_iff' 1, hsum0]
    have hfun : (fun m : ℕ ↦
        if 1 ≤ m + 1 then
          unitDiscreteKernel (m + 1) 1 * smoluchowskiUnitExactSol t (m + 1)
        else 0) = fun m : ℕ ↦ (2 / (2 + t)) ^ 2 * (t / (2 + t)) ^ m := by
      ext m
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      simp [hm1, smoluchowskiUnitExactSol_def]
    rwa [hfun]
  rw [isDiscreteSmoluchowskiSolOn_iff]
  refine ⟨fun t ht k _ ↦ ?_, fun k hk t ht ↦ ?_⟩
  · simpa only [unitDiscreteKernel_apply] using (hloss_hasSum t ht.1).summable
  · have ht0 : 0 ≤ t := ht.1
    have h2t : 0 < 2 + t := by linarith
    have hp_deriv : HasDerivAt (fun s : ℝ ↦ 2 / (2 + s)) (-(2 / (2 + t) ^ 2)) t := by
      have h_add : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := (hasDerivAt_id t).const_add 2
      simpa [div_eq_mul_inv, sq] using (h_add.inv h2t.ne').const_mul (2 : ℝ)
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ s / (2 + s)) (2 / (2 + t) ^ 2) t := by
      have h_eq : ∀ᶠ s in nhds t, s / (2 + s) = 1 - 2 / (2 + s) := by
        filter_upwards [(continuous_const.add continuous_id).tendsto t
          (Ioi_mem_nhds h2t)] with s hs
        have hs_pos : 0 < 2 + s := hs
        field_simp [hs_pos.ne']
        ring
      have h_sub : HasDerivAt (fun s : ℝ ↦ 1 - 2 / (2 + s)) (2 / (2 + t) ^ 2) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hp_deriv
      exact h_sub.congr_of_eventuallyEq h_eq
    have hp2_deriv : HasDerivAt (fun s : ℝ ↦ (2 / (2 + s)) ^ 2) (-(8 / (2 + t) ^ 3)) t := by
      refine (hp_deriv.pow 2).congr_deriv ?_
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      field_simp [h2t.ne']
      ring
    have hloss_eq : discreteLossOp unitDiscreteKernel (smoluchowskiUnitExactSol t) k =
        (2 / (2 + t)) ^ 3 * (t / (2 + t)) ^ (k - 1) := by
      rw [discreteLossOp_def, smoluchowskiUnitExactSol_def, ite_eq_left hk]
      have htsum : (∑' i : ℕ, if 1 ≤ i then
          unitDiscreteKernel i k * smoluchowskiUnitExactSol t i else 0) = 2 / (2 + t) := by
        simpa only [unitDiscreteKernel_apply] using (hloss_hasSum t ht0).tsum_eq
      rw [htsum]
      ring
    have hgain_eq : discreteGainOp unitDiscreteKernel (smoluchowskiUnitExactSol t) k =
        (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) * (2 / (2 + t)) ^ 4 * (t / (2 + t)) ^ (k - 2) := by
      rw [discreteGainOp_def]
      have hconst : ∀ p ∈ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
          unitDiscreteKernel p.1 p.2 * smoluchowskiUnitExactSol t p.1 *
            smoluchowskiUnitExactSol t p.2 =
            (2 / (2 + t)) ^ 4 * (t / (2 + t)) ^ (k - 2) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [unitDiscreteKernel_apply, one_mul, smoluchowskiUnitExactSol_def,
          smoluchowskiUnitExactSol_def, ite_eq_left hp.2.1, ite_eq_left hp.2.2]
        have hexp : (p.1 - 1) + (p.2 - 1) = k - 2 := by omega
        calc
          (2 / (2 + t)) ^ 2 * (t / (2 + t)) ^ (p.1 - 1) *
              ((2 / (2 + t)) ^ 2 * (t / (2 + t)) ^ (p.2 - 1)) =
              (2 / (2 + t)) ^ 4 * ((t / (2 + t)) ^ (p.1 - 1) * (t / (2 + t)) ^ (p.2 - 1)) := by
            ring
          _ = (2 / (2 + t)) ^ 4 * (t / (2 + t)) ^ (k - 2) := by
            rw [← pow_add, hexp]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_antidiagonal_pos, nsmul_eq_mul]
      ring
    have hfn_eq : (fun s ↦ smoluchowskiUnitExactSol s k) =
        fun s ↦ (2 / (2 + s)) ^ 2 * (s / (2 + s)) ^ (k - 1) := by
      ext s
      simp [smoluchowskiUnitExactSol_def, hk]
    rw [hfn_eq, discreteSmoluchowskiOp_def, hgain_eq, hloss_eq]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, pow_zero, mul_one, CharP.cast_eq_zero]
      refine hp2_deriv.hasDerivWithinAt.congr_deriv ?_
      field_simp [h2t.ne']
      ring
    · have hqk_deriv : HasDerivAt (fun s : ℝ ↦ (s / (2 + s)) ^ (k - 1))
          (((k - 1 : ℕ) : ℝ) * (t / (2 + t)) ^ (k - 2) * (2 / (2 + t) ^ 2)) t := by
        have hp := hq_deriv.pow (k - 1)
        have hsub2 : k - 1 - 1 = k - 2 := by omega
        rwa [hsub2] at hp
      refine (hp2_deriv.mul hqk_deriv).hasDerivWithinAt.congr_deriv ?_
      have hq_split : (t / (2 + t)) ^ (k - 1) = (t / (2 + t)) ^ (k - 2) * (t / (2 + t)) := by
        have hk_eq : k - 1 = (k - 2) + 1 := by omega
        rw [hk_eq, pow_succ]
      rw [hq_split]
      field_simp [h2t.ne']
      ring

/-- Total cluster mass of Smoluchowski's infinite-dimensional unit-kernel solution
`smoluchowskiUnitExactSol` is conserved at `1` for all `t ≥ 0`, instantiating
`discreteTotalMass_eq_of_isDiscreteSmoluchowskiSolOn`. -/
theorem discreteTotalMass_smoluchowskiUnitExactSol {t : ℝ} (ht : 0 ≤ t) :
    discreteTotalMass (smoluchowskiUnitExactSol t) = 1 := by
  let q : ℝ := t / (2 + t)
  have h2t : 0 < 2 + t := by linarith
  have hq0 : 0 ≤ q := div_nonneg ht h2t.le
  have hq1 : q < 1 := (div_lt_one h2t).mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  let b : ℕ → ℝ := fun i ↦ if 1 ≤ i then q ^ (i - 1) else 0
  let a : ℕ → ℝ := fun i ↦ if 1 ≤ i then (i : ℝ) * q ^ (i - 1) else 0
  have hb_sum : Summable b := by
    rw [← summable_nat_add_iff 1]
    refine (summable_geometric_of_lt_one hq0 hq1).congr fun m ↦ ?_
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    simp [b, hm1]
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff 1]
    have hpow := summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    refine (hpow.add (summable_geometric_of_lt_one hq0 hq1)).congr fun m ↦ ?_
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    simp only [a, hm1, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_one]
    ring
  have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ by
    dsimp only [b]
    split_ifs <;> positivity
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by
    dsimp only [a]
    split_ifs <;> positivity
  let M : ℕ × ℕ → ℝ := fun p ↦ a p.1 * b p.2 + b p.1 * a p.2
  have hM : Summable M :=
    (Summable.mul_of_nonneg ha_sum hb_sum ha_nn hb_nn).add
      (Summable.mul_of_nonneg hb_sum ha_sum hb_nn ha_nn)
  have hcb : ∀ s ∈ Set.Icc 0 t, ∀ i ≥ 1, |smoluchowskiUnitExactSol s i| ≤ b i := by
    intro s hs i hi
    have hs0 : 0 ≤ s := hs.1
    have hst : s ≤ t := hs.2
    have h2s : 0 < 2 + s := by linarith
    have hp_le : (2 / (2 + s)) ^ 2 ≤ 1 := by
      have hp0 : 0 ≤ 2 / (2 + s) := div_nonneg zero_le_two h2s.le
      have hp1 : 2 / (2 + s) ≤ 1 := (div_le_one h2s).mpr (by linarith)
      nlinarith
    have hqs_le : s / (2 + s) ≤ q := by
      have h1 : s / (2 + s) = 1 - 2 / (2 + s) := by field_simp [h2s.ne']; ring
      have h2 : q = 1 - 2 / (2 + t) := by dsimp only [q]; field_simp [h2t.ne']; ring
      have hdiv_le : 2 / (2 + t) ≤ 2 / (2 + s) :=
        div_le_div_of_nonneg_left zero_le_two h2s (by linarith)
      linarith
    have hc_nn : 0 ≤ smoluchowskiUnitExactSol s i := by
      rw [smoluchowskiUnitExactSol_def, ite_eq_left hi]
      have hqs0 : 0 ≤ s / (2 + s) := div_nonneg hs0 h2s.le
      positivity
    rw [abs_of_nonneg hc_nn, smoluchowskiUnitExactSol_def, ite_eq_left hi]
    dsimp only [b]
    rw [ite_eq_left hi]
    have hqs0 : 0 ≤ s / (2 + s) := div_nonneg hs0 h2s.le
    calc
      (2 / (2 + s)) ^ 2 * (s / (2 + s)) ^ (i - 1) ≤ 1 * q ^ (i - 1) := by
        gcongr
      _ = q ^ (i - 1) := one_mul _
  have hM_bound : ∀ s ∈ Set.Icc 0 t, ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      ((i + j : ℕ) : ℝ) * unitDiscreteKernel i j * |smoluchowskiUnitExactSol s i| *
        |smoluchowskiUnitExactSol s j| ≤ M (i, j) := by
    intro s hs i j hi hj
    have hbi := hcb s hs i hi
    have hbj := hcb s hs j hj
    calc
      ((i + j : ℕ) : ℝ) * unitDiscreteKernel i j * |smoluchowskiUnitExactSol s i| *
          |smoluchowskiUnitExactSol s j|
        = ((i + j : ℕ) : ℝ) * (|smoluchowskiUnitExactSol s i| *
            |smoluchowskiUnitExactSol s j|) := by
            rw [unitDiscreteKernel_apply, mul_one, mul_assoc]
      _ ≤ ((i + j : ℕ) : ℝ) * (b i * b j) := by
            gcongr
      _ = M (i, j) := by
            simp only [M, a, b, ite_eq_left hi, ite_eq_left hj]
            push_cast
            ring
  have hc0 : Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * smoluchowskiUnitExactSol 0 k else 0 := by
    rw [smoluchowskiUnitExactSol_zero]
    exact summable_mass_monodisperseInit
  have hcons := (discreteTotalMass_eq_of_isDiscreteSmoluchowskiSolOn ht
    isDiscreteSymmetricKernel_unitDiscreteKernel (isDiscreteSmoluchowskiSolOn_unit_exact t)
    hc0 hM hM_bound).2.2 t (Set.right_mem_Icc.mpr ht)
  rwa [smoluchowskiUnitExactSol_zero, discreteTotalMass_monodisperseInit] at hcons

/-! ### Section 2: Truncated `N`-Cluster Smoluchowski Equations and Mass-Flux Defect -/

/-- Truncated `N`-cluster coagulation loss operator `c_k ∑_{j = 1}^N K_{k,j} c_j`. -/
def truncLossOp (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  c k * ∑ j ∈ Finset.Icc 1 N, K k j * c j

theorem truncLossOp_def (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    truncLossOp K N c k = c k * ∑ j ∈ Finset.Icc 1 N, K k j * c j :=
  by rfl

/-- Truncated `N`-cluster Smoluchowski right-hand side
`discreteGainOp K c k - truncLossOp K N c k`. -/
noncomputable def truncSmoluchowskiOp (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  discreteGainOp K c k - truncLossOp K N c k

theorem truncSmoluchowskiOp_def (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    truncSmoluchowskiOp K N c k = discreteGainOp K c k - truncLossOp K N c k :=
  by rfl

/-- Truncated `N`-cluster Smoluchowski right-hand side with unit monomer source
`truncSmoluchowskiOp K N c k + monomerSource k`. -/
noncomputable def truncSourceSmoluchowskiOp (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  truncSmoluchowskiOp K N c k + monomerSource k

theorem truncSourceSmoluchowskiOp_def (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    truncSourceSmoluchowskiOp K N c k = truncSmoluchowskiOp K N c k + monomerSource k :=
  by rfl

/-- Truncated total cluster mass `∑_{k = 1}^N k c_k`. -/
def truncTotalMass (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * c k

theorem truncTotalMass_def (N : ℕ) (c : ℕ → ℝ) :
    truncTotalMass N c = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * c k :=
  by rfl

@[simp]
theorem truncTotalMass_zero (c : ℕ → ℝ) : truncTotalMass 0 c = 0 := by
  simp [truncTotalMass_def]

/-- For `1 ≤ N`, the truncated total mass of `monodisperseInit` equals `1`. -/
theorem truncTotalMass_monodisperseInit {N : ℕ} (hN : 1 ≤ N) :
    truncTotalMass N monodisperseInit = 1 := by
  rw [truncTotalMass_def]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk1
    simp [hk1]
  · intro hnot
    exact absurd h1 hnot

/-- Trajectory predicate for solutions of the truncated `N`-cluster Smoluchowski system on
`[0, T]`. -/
def IsTruncSmoluchowskiSolOn (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℝ → ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun s ↦ c s k) (truncSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t

theorem isTruncSmoluchowskiSolOn_def (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℝ → ℕ → ℝ) (T : ℝ) :
    IsTruncSmoluchowskiSolOn K N c T =
      ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ c s k) (truncSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t :=
  by rfl

@[simp, grind =]
theorem isTruncSmoluchowskiSolOn_iff {K : ℕ → ℕ → ℝ} {N : ℕ} {c : ℝ → ℕ → ℝ} {T : ℝ} :
    IsTruncSmoluchowskiSolOn K N c T ↔
      ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ c s k) (truncSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Trajectory predicate for solutions of the truncated `N`-cluster Smoluchowski system with unit
monomer source on `[0, T]`. -/
def IsTruncSourceSmoluchowskiSolOn (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℝ → ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun s ↦ c s k) (truncSourceSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t

theorem isTruncSourceSmoluchowskiSolOn_def (K : ℕ → ℕ → ℝ) (N : ℕ) (c : ℝ → ℕ → ℝ) (T : ℝ) :
    IsTruncSourceSmoluchowskiSolOn K N c T =
      ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ c s k) (truncSourceSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t :=
  by rfl

@[simp, grind =]
theorem isTruncSourceSmoluchowskiSolOn_iff {K : ℕ → ℕ → ℝ} {N : ℕ} {c : ℝ → ℕ → ℝ} {T : ℝ} :
    IsTruncSourceSmoluchowskiSolOn K N c T ↔
      ∀ k ∈ Finset.Icc 1 N, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ c s k) (truncSourceSmoluchowskiOp K N (c t) k) (Set.Icc 0 T) t :=
  Iff.rfl

private lemma biUnion_filter_antidiagonal_eq (N : ℕ) :
    (Finset.Icc 1 N).biUnion
        (fun k ↦ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)) =
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_antidiagonal,
    Finset.mem_product]
  constructor
  · rintro ⟨k, ⟨_, hkN⟩, rfl, hi, hj⟩
    exact ⟨⟨⟨hi, by omega⟩, ⟨hj, by omega⟩⟩, hkN⟩
  · rintro ⟨⟨⟨hi, _⟩, ⟨hj, _⟩⟩, hijN⟩
    exact ⟨i + j, ⟨by omega, hijN⟩, rfl, hi, hj⟩

/-- Exact finite-truncation mass-flux defect identity: for a coagulation kernel `K` symmetric on
`{1, ..., N}`, the instantaneous first moment of `truncSmoluchowskiOp K N c` equals minus the
mass flux carried out of `{1, ..., N}` by binary collisions `(i, j)` with `i + j > N`. -/
theorem sum_mass_truncSmoluchowskiOp {K : ℕ → ℕ → ℝ} {N : ℕ} (c : ℕ → ℝ)
    (hK : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, K i j = K j i) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * truncSmoluchowskiOp K N c k =
      -(1 / 2 : ℝ) *
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ N < p.1 + p.2),
          ((p.1 + p.2 : ℕ) : ℝ) * K p.1 p.2 * c p.1 * c p.2 := by
  let S := Finset.Icc 1 N
  let F : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + p.2 : ℕ) : ℝ) * K p.1 p.2 * c p.1 * c p.2
  simp_rw [truncSmoluchowskiOp_def, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hgain : ∑ k ∈ S, (k : ℝ) * discreteGainOp K c k =
      (1 / 2 : ℝ) * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 + p.2 ≤ N), F p := by
    have hdisj : (S : Set ℕ).PairwiseDisjoint
        (fun k ↦ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)) := by
      intro k₁ _ k₂ _ hk12
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hk12 ?_
      have h1 := (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp1).1)
      have h2 := (Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp2).1)
      omega
    calc
      ∑ k ∈ S, (k : ℝ) * discreteGainOp K c k
        = (1 / 2 : ℝ) * ∑ k ∈ S,
            ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2), F p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [discreteGainOp_def, ← mul_left_comm (1 / 2 : ℝ), Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
            dsimp only [F]
            rw [hp_sum]
            ring
      _ = (1 / 2 : ℝ) * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 + p.2 ≤ N), F p := by
            rw [← Finset.sum_biUnion hdisj, biUnion_filter_antidiagonal_eq N]
  have hloss : ∑ k ∈ S, (k : ℝ) * truncLossOp K N c k =
      (1 / 2 : ℝ) * ∑ p ∈ S ×ˢ S, F p := by
    have hprod1 : ∑ k ∈ S, (k : ℝ) * truncLossOp K N c k =
        ∑ p ∈ S ×ˢ S, (p.1 : ℝ) * K p.1 p.2 * c p.1 * c p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [truncLossOp_def, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hprod2 : ∑ p ∈ S ×ˢ S, (p.1 : ℝ) * K p.1 p.2 * c p.1 * c p.2 =
        ∑ p ∈ S ×ˢ S, (p.2 : ℝ) * K p.1 p.2 * c p.1 * c p.2 := by
      rw [Finset.sum_product, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hK j hj i hi]
      ring
    calc
      ∑ k ∈ S, (k : ℝ) * truncLossOp K N c k
        = (1 / 2 : ℝ) * ((∑ p ∈ S ×ˢ S, (p.1 : ℝ) * K p.1 p.2 * c p.1 * c p.2) +
            ∑ p ∈ S ×ˢ S, (p.2 : ℝ) * K p.1 p.2 * c p.1 * c p.2) := by
            rw [hprod1, hprod2]
            ring
      _ = (1 / 2 : ℝ) * ∑ p ∈ S ×ˢ S, F p := by
            rw [← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp only [F]
            push_cast
            ring
  have hsplit : ∑ p ∈ S ×ˢ S, F p =
      (∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 + p.2 ≤ N), F p) +
        ∑ p ∈ (S ×ˢ S).filter (fun p ↦ N < p.1 + p.2), F p := by
    have hnot : (S ×ˢ S).filter (fun p ↦ ¬ p.1 + p.2 ≤ N) =
        (S ×ˢ S).filter (fun p ↦ N < p.1 + p.2) := by
      refine Finset.filter_congr fun p _ ↦ not_le
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  rw [hgain, hloss, hsplit]
  ring

private lemma antitoneOn_of_hasDerivWithinAt_nonpos_on {D : Set ℝ} (hD : Convex ℝ D)
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ D, HasDerivWithinAt f (f' x) D x)
    (hnonpos : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun x hx ↦ (hderiv x hx).continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ hnonpos x (interior_subset hx))

private lemma sum_mass_truncSmoluchowskiOp_nonpos {K : ℕ → ℕ → ℝ} {N : ℕ} {c : ℕ → ℝ}
    (hK : IsDiscreteSymmetricKernel K) (hc : ∀ k ∈ Finset.Icc 1 N, 0 ≤ c k) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * truncSmoluchowskiOp K N c k ≤ 0 := by
  rw [sum_mass_truncSmoluchowskiOp c fun i hi j hj ↦
    hK.symm (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1]
  have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ N < p.1 + p.2),
      ((p.1 + p.2 : ℕ) : ℝ) * K p.1 p.2 * c p.1 * c p.2 := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp_prod := (Finset.mem_filter.mp hp).1
    have hp1 := (Finset.mem_product.mp hp_prod).1
    have hp2 := (Finset.mem_product.mp hp_prod).2
    have hK_nn := hK.nonneg (Finset.mem_Icc.mp hp1).1 (Finset.mem_Icc.mp hp2).1
    have hc1 := hc p.1 hp1
    have hc2 := hc p.2 hp2
    positivity
  linarith

/-- Nonnegativity of cluster densities and of a symmetric kernel `K` implies monotonic dissipation
`truncTotalMass N (c t) ≤ truncTotalMass N (c 0)` for any solution of the truncated `N`-cluster
Smoluchowski system on `[0, T]`. -/
theorem truncTotalMass_le_of_isTruncSmoluchowskiSolOn {K : ℕ → ℕ → ℝ} {N : ℕ} {c : ℝ → ℕ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hK : IsDiscreteSymmetricKernel K)
    (hsol : IsTruncSmoluchowskiSolOn K N c T)
    (hc : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.Icc 1 N, 0 ≤ c t k) :
    ∀ t ∈ Set.Icc 0 T, truncTotalMass N (c t) ≤ truncTotalMass N (c 0) := by
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ truncTotalMass N (c r))
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * truncSmoluchowskiOp K N (c s) k) (Set.Icc 0 T) s := by
    intro s hs
    simp_rw [truncTotalMass_def]
    exact HasDerivWithinAt.fun_sum fun k hk ↦ (hsol k hk s hs).const_mul (k : ℝ)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos_on (convex_Icc 0 T) hderiv
    fun s hs ↦ sum_mass_truncSmoluchowskiOp_nonpos hK (hc s hs)
  intro t ht
  exact hanti (Set.left_mem_Icc.mpr hT) ht ht.1

/-- For any nonnegative solution of the truncated `N`-cluster monomer-source Smoluchowski system
(`1 ≤ N`) starting from `c 0 = monodisperseInit` on `[0, T]`, truncated total mass satisfies the
upper bound `truncTotalMass N (c t) ≤ t + 1` (bounded above by the infinite-system mass `t + 1`). -/
theorem truncTotalMass_le_add_one_of_isTruncSourceSmoluchowskiSolOn {K : ℕ → ℕ → ℝ} {N : ℕ}
    {c : ℝ → ℕ → ℝ} {T : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hK : IsDiscreteSymmetricKernel K)
    (hsol : IsTruncSourceSmoluchowskiSolOn K N c T) (hc0 : c 0 = monodisperseInit)
    (hc : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.Icc 1 N, 0 ≤ c t k) :
    ∀ t ∈ Set.Icc 0 T, truncTotalMass N (c t) ≤ t + 1 := by
  have hsrc_sum : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * monomerSource k = 1 := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1
      simp [hk1]
    · intro hnot
      exact absurd h1 hnot
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ truncTotalMass N (c r) - r)
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * truncSmoluchowskiOp K N (c s) k) (Set.Icc 0 T) s := by
    intro s hs
    have hmass : HasDerivWithinAt (fun r ↦ truncTotalMass N (c r))
        (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * truncSourceSmoluchowskiOp K N (c s) k)
        (Set.Icc 0 T) s := by
      simp_rw [truncTotalMass_def]
      exact HasDerivWithinAt.fun_sum fun k hk ↦ (hsol k hk s hs).const_mul (k : ℝ)
    refine (hmass.fun_sub (hasDerivWithinAt_id s (Set.Icc 0 T))).congr_deriv ?_
    simp_rw [truncSourceSmoluchowskiOp_def, mul_add]
    rw [Finset.sum_add_distrib, hsrc_sum, add_sub_cancel_right]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos_on (convex_Icc 0 T) hderiv
    fun s hs ↦ sum_mass_truncSmoluchowskiOp_nonpos hK (hc s hs)
  intro t ht
  have hle := hanti (Set.left_mem_Icc.mpr hT) ht ht.1
  have h0 : truncTotalMass N (c 0) - 0 = 1 := by
    rw [hc0, truncTotalMass_monodisperseInit hN, sub_zero]
  linarith

/-! ### Section 3: Concrete Exact Solutions for Truncated `N = 1` Benchmark Systems -/

private lemma truncSmoluchowskiOp_unit_one (c : ℕ → ℝ) :
    truncSmoluchowskiOp unitDiscreteKernel 1 c 1 = -(c 1 ^ 2) := by
  simp only [truncSmoluchowskiOp_def, discreteGainOp_one, truncLossOp_def, Finset.Icc_self,
    Finset.sum_singleton, unitDiscreteKernel_apply, one_mul, zero_sub, sq]

private lemma truncSourceSmoluchowskiOp_unit_one (c : ℕ → ℝ) :
    truncSourceSmoluchowskiOp unitDiscreteKernel 1 c 1 = 1 - c 1 ^ 2 := by
  rw [truncSourceSmoluchowskiOp_def, truncSmoluchowskiOp_unit_one, monomerSource_one]
  ring

/-- For `N = 1` and `unitDiscreteKernel`, the stationary monodisperse profile
`fun _ k ↦ monodisperseInit k` solves `IsTruncSourceSmoluchowskiSolOn` on `[0, T]` for every `T`. -/
theorem isTruncSourceSmoluchowskiSolOn_unit_monodisperseInit (T : ℝ) :
    IsTruncSourceSmoluchowskiSolOn unitDiscreteKernel 1 (fun _ k ↦ monodisperseInit k) T := by
  intro k hk t _
  have hk1 : k = 1 := Finset.mem_singleton.mp (by rwa [Finset.Icc_self] at hk)
  subst hk1
  dsimp only
  rw [truncSourceSmoluchowskiOp_unit_one, monodisperseInit_one]
  simpa using hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)

/-- For `N = 1` and `unitDiscreteKernel`, the smooth non-constant hyperbolic-tangent trajectory
`fun t k ↦ if k = 1 then Real.tanh t else 0` solves `IsTruncSourceSmoluchowskiSolOn` on `[0, T]`
for every `T`. -/
theorem isTruncSourceSmoluchowskiSolOn_unit_tanh (T : ℝ) :
    IsTruncSourceSmoluchowskiSolOn unitDiscreteKernel 1
      (fun t k ↦ if k = 1 then Real.tanh t else 0) T := by
  intro k hk t _
  have hk1 : k = 1 := Finset.mem_singleton.mp (by rwa [Finset.Icc_self] at hk)
  subst hk1
  simp only [↓reduceIte, truncSourceSmoluchowskiOp_unit_one]
  have htanh_deriv : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
    have hdiv := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have hfun : (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh := by
      ext s
      exact (Real.tanh_eq_sinh_div_cosh s).symm
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    field_simp [hc_ne]
  exact htanh_deriv.hasDerivWithinAt

/-- For `N = 1` and `unitDiscreteKernel`, the rational profile
`fun t k ↦ if k = 1 then (1 + t)⁻¹ else 0` solves `IsTruncSmoluchowskiSolOn` on `[0, T]` with
monodisperse initial value at `t = 0`. -/
theorem isTruncSmoluchowskiSolOn_unit_inv (T : ℝ) :
    (fun k ↦ if k = 1 then (1 + (0 : ℝ))⁻¹ else 0) = monodisperseInit ∧
      IsTruncSmoluchowskiSolOn unitDiscreteKernel 1
        (fun t k ↦ if k = 1 then (1 + t)⁻¹ else 0) T := by
  refine ⟨?_, fun k hk t ht ↦ ?_⟩
  · ext k
    rw [monodisperseInit_def]
    split_ifs <;> norm_num
  · have hk1 : k = 1 := Finset.mem_singleton.mp (by rwa [Finset.Icc_self] at hk)
    subst hk1
    simp only [↓reduceIte, truncSmoluchowskiOp_unit_one]
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h_add : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    refine (h_add.inv h1t.ne').hasDerivWithinAt.congr_deriv ?_
    field_simp [h1t.ne']

end Papers.arxiv_2312_06857
