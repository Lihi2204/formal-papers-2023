module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05799.FloquetAndSymmetry
public import Papers.arxiv_2305_05799.OrbitGeometry
public import Papers.arxiv_2305_05799.RidgeAndRC
public import Papers.arxiv_2305_05799.SeeingDouble
public import Papers.arxiv_2305_05799.Witnesses

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Degenerate Seeing-Double Periodic Orbit and Floquet Multiplier Witness

This module constructs an explicit, non-degenerate $N = 2$, $D = 2$ closed-loop periodic orbit
witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for Flynn,
Tsachouridis, and Amann, *Seeing double with a multifunctional reservoir computer*
(`arXiv:2305.05799`):

1. **Concrete periodic-orbit RC parameters (`rotW1`, `rotWout`)**: with $\gamma = 5$,
   $\sigma = 1/5$, $\mathbf{M} = \frac{1}{2}\mathbf{I}_2$,
   $\mathbf{W}_{\mathrm{in}} = \frac{1}{2}\mathbf{I}_2$, and
   $\mathbf{W}_{\mathrm{out}} = [2\,\mathrm{rotW1} \mid \mathbf{0}]$ with diagonal-plus-skew
   linear readout `rotW1` ($\mathbf{W}_{\mathrm{out}}^{(2)} = 0$), the planar closed-loop vector
   field preserves the annulus $1/10 \le \|\boldsymbol{r}\| \le 7/10$, rotates with strictly
   positive angular speed $\dot{\theta} \ge 27/100$, and admits a first-return radius fixed point
   by the intermediate value theorem.
2. **Unit Floquet multiplier & minimal-set consequences (`witness_periodic_floquet_finTwo`)**:
   proves the existence of a non-stationary periodic orbit in $(-1, 1)^2$ realizing `IsMinimalSet`,
   refuting `Flow.HasGlobalESP`, and exhibiting unit Floquet multiplier `1` for
   `closedLoopMonodromy`.

## Source correspondence (`MAIN_rev2_2.tex`)

* `\label{sssec:SD_Floq_anal}`, Eq. (16), `\label{ssec:EoCDyn_full}`:
  `isRoot_charpoly_closedLoopMonodromy_complex_conj`,
  `charpoly_closedLoopMonodromy_finTwo_eq_mul_of_periodic`,
  `second_floquetMultiplier_finTwo_of_periodic`, `witness_periodic_floquet_finTwo`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### 1. Linear Readout Definition and Scalar Estimates -/

section Parameters

/-- Linear readout matrix producing a self-sustained planar limit cycle inside `(-1, 1)^2` under
`γ = 5`, `σ = 1/5`, `M = (1/2) I₂`, `Win = (1/2) I₂`, `Wout = [2 rotW1 | 0]`. -/
noncomputable def rotW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 5 * (51 / 100) else if i = 0 then -(5 / 4) else 5 / 4

/-- Definitional equality for `rotW1`. -/
lemma rotW1_def : rotW1 =
    Matrix.of fun i j ↦ if i = j then 5 * (51 / 100) else if i = 0 then -(5 / 4) else 5 / 4 :=
  rfl

/-- Entrywise evaluation of `rotW1`. -/
@[simp] lemma rotW1_apply (i j : Fin 2) :
    rotW1 i j = if i = j then 5 * (51 / 100) else if i = 0 then -(5 / 4) else 5 / 4 := rfl

private noncomputable def rotM : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def rotWin : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def rotWout : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockReadoutMatrix ((2 : ℝ) • rotW1) 0

private noncomputable def rotFlow : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  closedLoopFlow rcDecayRate (1 / 5) rotM rotWin rotWout

private noncomputable def rotZ0 (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (101 / 100 : ℝ) * r 0 - (1 / 4 : ℝ) * r 1

private noncomputable def rotZ1 (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * r 0 + (101 / 100 : ℝ) * r 1

private lemma rot_closedLoopField_apply (r : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    closedLoopField rcDecayRate (1 / 5) rotM rotWin rotWout r i =
    if i = 0 then 5 * (-r 0 + Real.tanh (rotZ0 r)) else 5 * (-r 1 + Real.tanh (rotZ1 r)) := by
  have hlin : readoutLinear rotWout = (2 : ℝ) • rotW1 := readoutLinear_blockReadoutMatrix _ _
  have hsq : readoutSquare rotWout = 0 := readoutSquare_blockReadoutMatrix _ _
  have hpsi : psiHat rotWout r = (2 : ℝ) • rotW1.toEuclideanLin r := by
    ext j; simp [psiHat_eq_add, hlin, hsq, Matrix.toLpLin_apply]
  rw [closedLoopField_apply, rcDecayRate_def, hpsi]
  simp only [rotM, rotWin, Matrix.toLpLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotW1_apply]
    dsimp [rotZ0]; ring_nf
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotW1_apply]
    dsimp [rotZ1]; ring_nf

private lemma rotZ_norm_sq (r : EuclideanSpace ℝ (Fin 2)) :
    rotZ0 r ^ 2 + rotZ1 r ^ 2 = (10826 / 10000 : ℝ) * ‖r‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp [rotZ0, rotZ1]; ring

private lemma rot_inner_z (r : EuclideanSpace ℝ (Fin 2)) :
    r 0 * rotZ0 r + r 1 * rotZ1 r = (101 / 100 : ℝ) * ‖r‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp [rotZ0, rotZ1]; ring

private lemma rot_wedge_z (r : EuclideanSpace ℝ (Fin 2)) :
    r 0 * rotZ1 r - r 1 * rotZ0 r = (1 / 4 : ℝ) * ‖r‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp [rotZ0, rotZ1]; ring

end Parameters

section TanhBounds

private lemma abs_tanh_le_abs (z : ℝ) : |Real.tanh z| ≤ |z| := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith); simpa [Real.tanh_neg, abs_neg] using h
  rw [abs_of_nonneg (Real.tanh_nonneg hz), abs_of_nonneg hz]
  let f : ℝ → ℝ := fun x ↦ x - Real.tanh x
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn
      (fun x _ ↦
        ((hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)).differentiableAt.differentiableWithinAt)
      fun x _ ↦ ?_
    have hd : HasDerivAt f (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    rw [hd.deriv]
    have h1 : 1 / Real.cosh x ^ 2 ≤ 1 := by
      rw [one_div, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (Real.one_le_cosh x)
    linarith
  have h0 : f 0 ≤ f z := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at h0; simp only [Real.tanh_zero, sub_zero] at h0; linarith

private lemma abs_tanh_sub_self_le (z : ℝ) : |Real.tanh z - z| ≤ |z| ^ 3 / 3 := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    have heq : Real.tanh z - z = -(Real.tanh (-z) - (-z)) := by rw [Real.tanh_neg]; ring
    rw [heq, abs_neg, ← abs_neg z]; exact h
  rw [abs_of_nonneg hz]
  let f : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - (x - Real.tanh x)
  have hf_cont : Continuous f :=
    ((continuous_pow 3).div_const 3).sub (continuous_id.sub Real.continuous_tanh)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x ^ 2 - Real.tanh x ^ 2) x := fun x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := by
      simpa [mul_comm] using ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - Real.tanh s) (1 - 1 / Real.cosh x ^ 2) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_tanh x)
    refine (hd1.sub hd2).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq x
    linarith
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hf_deriv x).deriv]
    have hx0 : 0 ≤ x := interior_subset hx
    have h1 := Real.tanh_nonneg hx0
    have h2 : Real.tanh x ≤ x := by
      have habs := abs_tanh_le_abs x
      rwa [abs_of_nonneg h1, abs_of_nonneg hx0] at habs
    nlinarith
  have hle_diff : 0 ≤ f z := by
    simpa [f, Real.tanh_zero] using hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  have hpos_diff : 0 ≤ z - Real.tanh z := by
    have habs := abs_tanh_le_abs z
    rw [abs_of_nonneg (Real.tanh_nonneg hz), abs_of_nonneg hz] at habs
    linarith
  rw [abs_of_nonpos (by linarith)]
  dsimp [f] at hle_diff; linarith

private lemma exp_eight_fifths_gt : (41 / 9 : ℝ) < Real.exp (8 / 5) := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (27182818283 / 10000000000 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hexp8 : Real.exp (8 / 5) ^ 5 = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
  have hcmp : (41 / 9 : ℝ) ^ 5 < (27182818283 / 10000000000 : ℝ) ^ 8 := by norm_num
  have hpow5 : (41 / 9 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := hcmp.trans (hpow.trans_eq hexp8.symm)
  exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow5

private lemma tanh_ge_four_fifths_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 4 / 5) :
    (4 / 5 : ℝ) * z ≤ Real.tanh z := by
  let g : ℝ → ℝ := fun x ↦ Real.tanh x - (4 / 5) * x
  have hg_cont : Continuous g := Real.continuous_tanh.sub (continuous_const.mul continuous_id)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (1 - Real.tanh x ^ 2 - 4 / 5) x := fun x ↦ by
    have hd := (Real.hasDerivAt_tanh x).sub ((hasDerivAt_id x).const_mul (4 / 5))
    refine hd.congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq x
    linarith
  have hg_anti : AntitoneOn (fun x : ℝ ↦ 1 - Real.tanh x ^ 2 - 4 / 5) (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ Real.tanh a := Real.tanh_nonneg (Set.mem_Ici.mp ha)
    have hlt : Real.tanh a ≤ Real.tanh b := Real.tanh_strictMono.monotone hab
    nlinarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg_end : 0 ≤ g (4 / 5) := by
    have he := exp_eight_fifths_gt
    have hpos : 0 < Real.exp (4 / 5) := Real.exp_pos _
    have hprod : Real.exp (4 / 5) * Real.exp (4 / 5) = Real.exp (8 / 5) := by
      rw [← Real.exp_add]; ring_nf
    have h1 : (41 / 9 : ℝ) * Real.exp (-(4 / 5)) < Real.exp (4 / 5) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
    have htanh : (16 / 25 : ℝ) < Real.tanh (4 / 5) := by
      rw [Real.tanh_eq, lt_div_iff₀ (by positivity)]; linarith
    dsimp [g]; linarith
  by_contra hlt
  have hlt' : g z < 0 := by dsimp [g] at hlt ⊢; linarith
  have hz_pos : 0 < z := lt_of_le_of_ne hz0 fun h ↦ by
    rw [← h, hg0] at hlt'; exact lt_irrefl 0 hlt'
  have hz_lt : z < 4 / 5 := lt_of_le_of_ne hz1 fun h ↦ by rw [h] at hlt'; linarith
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ 1 - Real.tanh x ^ 2 - 4 / 5)
    hz_pos hg_cont.continuousOn fun x _ ↦ hg_deriv x
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ 1 - Real.tanh x ^ 2 - 4 / 5)
    hz_lt hg_cont.continuousOn fun x _ ↦ hg_deriv x
  have hc₁_neg : 1 - Real.tanh c₁ ^ 2 - 4 / 5 < 0 := by
    rw [hc₁', hg0, sub_zero]; exact div_neg_of_neg_of_pos hlt' (sub_pos.mpr hz_pos)
  have hc₂_pos : 0 < 1 - Real.tanh c₂ ^ 2 - 4 / 5 := by
    rw [hc₂']; exact div_pos (by linarith) (sub_pos.mpr hz_lt)
  have hle := hg_anti (Set.mem_Ici.mpr hc₁.1.le)
    (Set.mem_Ici.mpr (hc₁.1.le.trans (hc₁.2.trans hc₂.1).le)) (hc₁.2.trans hc₂.1).le
  linarith

private lemma tanh_sq_le_sub_fourth {z : ℝ} (hz : z ^ 2 ≤ 3 / 5) :
    Real.tanh z ^ 2 ≤ z ^ 2 - z ^ 4 / 3 := by
  wlog hz0 : 0 ≤ z generalizing z
  · have h := this (by simpa using hz) (by linarith : 0 ≤ -z)
    have h4 : (-z) ^ 4 = z ^ 4 := by ring
    simpa [Real.tanh_neg, h4] using h
  have hz45 : z ≤ 4 / 5 := by
    have hsq : z ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  let ψ : ℝ → ℝ := fun x ↦ x - x ^ 3 / 5 - Real.tanh x
  have hψ_cont : Continuous ψ :=
    (continuous_id.sub ((continuous_pow 3).div_const 5)).sub Real.continuous_tanh
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (Real.tanh x ^ 2 - (3 / 5) * x ^ 2) x := fun x ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 5) (1 - (3 / 5) * x ^ 2) x := by
      have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 5) ((3 / 5) * x ^ 2) x := by
        simpa [mul_comm] using ((hasDerivAt_pow 3 x).div_const 5).congr_deriv (by ring)
      exact (hasDerivAt_id x).sub hd3
    refine (hd1.sub (Real.hasDerivAt_tanh x)).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq x
    linarith
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (4 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (4 / 5)) hψ_cont.continuousOn
      (fun x _ ↦ (hψ_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hψ_deriv x).deriv]
    have hx' : x ∈ Set.Icc (0 : ℝ) (4 / 5) := interior_subset hx
    have ht := tanh_ge_four_fifths_mul hx'.1 hx'.2
    have ht0 : 0 ≤ Real.tanh x := Real.tanh_nonneg hx'.1
    nlinarith [hx'.1]
  have hle_upper : Real.tanh z ≤ z - z ^ 3 / 5 := by
    have h0 := hψ_mono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz45⟩ hz0
    dsimp [ψ] at h0; simp only [sub_zero, Real.tanh_zero] at h0; linarith
  have hnonneg : 0 ≤ Real.tanh z := Real.tanh_nonneg hz0
  have hsq_le : Real.tanh z ^ 2 ≤ (z - z ^ 3 / 5) ^ 2 := by nlinarith
  have hpoly : (z - z ^ 3 / 5) ^ 2 - (z ^ 2 - z ^ 4 / 3) =
      z ^ 4 * (z ^ 2 / 25 - 2 / 30) := by ring
  have hneg_tail : z ^ 4 * (z ^ 2 / 25 - 2 / 30) ≤ 0 := by
    have hz4 : 0 ≤ z ^ 4 := by positivity
    have hfac : z ^ 2 / 25 - 2 / 30 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hz4 hfac
  linarith

end TanhBounds

section AnnulusAndLift

private lemma le_of_hasDerivWithinAt_nonpos_of_Ioo {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Ici 0)) (hderiv : ∀ s ≥ 0, HasDerivAt g (g' s) s)
    (hg0 : g 0 ≤ a) (hdec : ∀ s ≥ 0, a < g s → g s ≤ b → g' s ≤ 0) :
    ∀ t ≥ 0, g t ≤ a := by
  intro t ht0
  by_contra hgt
  have hgt' : a < g t := lt_of_not_ge hgt
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by rw [← h] at hgt'; linarith
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Ici 0 := fun s hs ↦ hs.1
  have hcont_t : ContinuousOn g (Set.Icc 0 t) := hcont.mono hIcc_sub
  have hex_t1 : ∃ t₁ ∈ Set.Ioc 0 t, a < g t₁ ∧ ∀ s ∈ Set.Icc 0 t₁, g s ≤ b := by
    by_cases hall : ∀ s ∈ Set.Icc 0 t, g s ≤ b
    · exact ⟨t, ⟨ht_pos, le_rfl⟩, hgt', hall⟩
    · push Not at hall
      obtain ⟨s₀, hs₀, hs₀_gt⟩ := hall
      let S : Set ℝ := {s ∈ Set.Icc 0 t | b ≤ g s}
      have hS_ne : S.Nonempty := ⟨s₀, hs₀, hs₀_gt.le⟩
      have hS_closed : IsClosed S :=
        hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
      let t₁ : ℝ := sInf S
      have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
        have hb := ht₁_mem.2; rw [← h] at hb; linarith
      have ht₁_lt_b : ∀ s ∈ Set.Ico 0 t₁, g s < b := fun s hs ↦ by
        by_contra hge
        have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, not_lt.mp hge⟩
        exact absurd (csInf_le hS_bdd hmem) (not_le_of_gt hs.2)
      have hnh : 𝓝[<] t₁ ≤ 𝓝[Set.Icc 0 t] t₁ :=
        nhdsWithin_le_iff.mpr <| mem_of_superset (Ioo_mem_nhdsLT ht₁_pos)
          (fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩)
      have htend : Tendsto g (𝓝[<] t₁) (𝓝 (g t₁)) :=
        (hcont_t t₁ ht₁_mem.1).tendsto.mono_left hnh
      have hle_b : g t₁ ≤ b := le_of_tendsto htend <|
        mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun s hs ↦ (ht₁_lt_b s ⟨hs.1.le, hs.2⟩).le
      have hga : a < g t₁ := hab.trans_le ht₁_mem.2
      refine ⟨t₁, ⟨ht₁_pos, ht₁_mem.1.2⟩, hga, fun s hs ↦ ?_⟩
      rcases hs.2.eq_or_lt with rfl | hslt
      · exact hle_b
      · exact (ht₁_lt_b s ⟨hs.1, hslt⟩).le
  obtain ⟨t₁, ht₁_mem, ht₁_gt, ht₁_le⟩ := hex_t1
  let T : Set ℝ := {s ∈ Set.Icc 0 t₁ | g s ≤ a}
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, ht₁_mem.1.le⟩, hg0⟩
  have hT_closed : IsClosed T :=
    (hcont.mono (show Set.Icc 0 t₁ ⊆ Set.Ici 0 from fun _ h ↦ h.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hT_bdd : BddAbove T := ⟨t₁, fun _ h ↦ h.1.2⟩
  let tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have htstar_lt : tstar < t₁ := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    have ha := htstar_mem.2; rw [h] at ha; linarith
  have hsub_t1 : Set.Icc tstar t₁ ⊆ Set.Ici 0 := fun _ h ↦ htstar_mem.1.1.trans h.1
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' htstar_lt (hcont.mono hsub_t1)
    fun x hx ↦ hderiv x (htstar_mem.1.1.trans hx.1.le)
  have hc_not_T : c ∉ T := fun h ↦ absurd (le_csSup hT_bdd h) (not_le_of_gt hc.1)
  have hc_Icc : c ∈ Set.Icc 0 t₁ := ⟨htstar_mem.1.1.trans hc.1.le, hc.2.le⟩
  have hc_gt : a < g c := by
    by_contra hle; exact hc_not_T ⟨hc_Icc, not_lt.mp hle⟩
  have hc_pos : 0 < (g t₁ - g tstar) / (t₁ - tstar) :=
    div_pos (by linarith [htstar_mem.2]) (sub_pos.mpr htstar_lt)
  have hc_nonpos : g' c ≤ 0 := hdec c hc_Icc.1 hc_gt (ht₁_le c hc_Icc)
  linarith

private lemma rotFlow_norm_sq_bounds {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10))
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 100 : ℝ) ≤ ‖rotFlow t (vec2 ρ₀ 0)‖ ^ 2 ∧ ‖rotFlow t (vec2 ρ₀ 0)‖ ^ 2 ≤ 49 / 100 := by
  let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ rotFlow s (vec2 ρ₀ 0)
  let g : ℝ → ℝ := fun s ↦ ‖r s‖ ^ 2
  let g' : ℝ → ℝ := fun s ↦ 2 * ⟪r s, closedLoopField rcDecayRate (1 / 5) rotM rotWin rotWout (r s)⟫
  have hr_deriv : ∀ s ≥ 0,
      HasDerivAt r (closedLoopField rcDecayRate (1 / 5) rotM rotWin rotWout (r s)) s :=
    fun s _ ↦ hasDerivAt_closedLoopFlow rcDecayRate (1 / 5) rotM rotWin rotWout (vec2 ρ₀ 0) s
  have hg_cont : Continuous g :=
    (rotFlow.continuous continuous_id continuous_const).norm.pow 2
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hd := (hr_deriv s hs).inner ℝ (hr_deriv s hs)
    simpa only [g, g', real_inner_self_eq_norm_sq, real_inner_comm (r s), two_mul] using hd
  have hg0 : g 0 = ρ₀ ^ 2 := by simp [g, r, norm_sq_vec2]
  have hg'_eq : ∀ s : ℝ, g' s = 10 * (-g s +
      (r s 0 * Real.tanh (rotZ0 (r s)) + r s 1 * Real.tanh (rotZ1 (r s)))) := fun s ↦ by
    dsimp [g', g]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, rot_closedLoopField_apply, ↓reduceIte, Fin.reduceEq]
    ring
  have hupper : g t ≤ 49 / 100 := by
    refine le_of_hasDerivWithinAt_nonpos_of_Ioo (a := 49 / 100) (b := 51 / 100)
      (by norm_num) hg_cont.continuousOn hg_deriv (by rw [hg0]; nlinarith [hρ₀.1, hρ₀.2])
      (fun s _ hgt hle ↦ ?_) t ht
    rw [hg'_eq s]
    have hz_sq : rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2 ≤ 3 / 5 := by
      rw [rotZ_norm_sq]; dsimp [g] at hle; linarith
    have htanh0 := tanh_sq_le_sub_fourth (z := rotZ0 (r s)) (by nlinarith [sq_nonneg (rotZ1 (r s))])
    have htanh1 := tanh_sq_le_sub_fourth (z := rotZ1 (r s)) (by nlinarith [sq_nonneg (rotZ0 (r s))])
    have h4 : (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) ^ 2 ≤
        2 * (rotZ0 (r s) ^ 4 + rotZ1 (r s) ^ 4) := by
      nlinarith [sq_nonneg (rotZ0 (r s) ^ 2 - rotZ1 (r s) ^ 2)]
    have htanh_sum : Real.tanh (rotZ0 (r s)) ^ 2 + Real.tanh (rotZ1 (r s)) ^ 2 ≤
        (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) - (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) ^ 2 / 6 := by
      linarith
    have hpoly_le : (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) -
        (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) ^ 2 / 6 ≤ g s := by
      rw [rotZ_norm_sq]; dsimp [g] at hgt ⊢
      have hfac : (826 / 10000 : ℝ) ≤ (10826 / 10000) ^ 2 / 6 * ‖r s‖ ^ 2 := by nlinarith
      nlinarith
    have hcs : (r s 0 * Real.tanh (rotZ0 (r s)) + r s 1 * Real.tanh (rotZ1 (r s))) ^ 2 ≤
        g s * (Real.tanh (rotZ0 (r s)) ^ 2 + Real.tanh (rotZ1 (r s)) ^ 2) := by
      have hg_eq : g s = r s 0 ^ 2 + r s 1 ^ 2 := by
        dsimp [g]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hg_eq]
      nlinarith [sq_nonneg (r s 0 * Real.tanh (rotZ1 (r s)) - r s 1 * Real.tanh (rotZ0 (r s)))]
    have hsq_dot : (r s 0 * Real.tanh (rotZ0 (r s)) + r s 1 * Real.tanh (rotZ1 (r s))) ^ 2 ≤
        g s ^ 2 :=
      (hcs.trans (mul_le_mul_of_nonneg_left (htanh_sum.trans hpoly_le)
        (by positivity : 0 ≤ g s))).trans_eq (sq (g s)).symm
    have hdot_le : r s 0 * Real.tanh (rotZ0 (r s)) + r s 1 * Real.tanh (rotZ1 (r s)) ≤ g s :=
      le_of_sq_le_sq hsq_dot (by linarith)
    linarith
  have hlower : -g t ≤ -1 / 100 := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hg_cont.neg.continuousOn
      (fun s hs ↦ (hg_deriv s hs).neg.hasDerivWithinAt)
      (by change -(g 0) ≤ -1 / 100; rw [hg0]; nlinarith [hρ₀.1]) (fun s _ hgt ↦ ?_) t ht
    rw [hg'_eq s]
    have hdiff0 := abs_tanh_sub_self_le (rotZ0 (r s))
    have hdiff1 := abs_tanh_sub_self_le (rotZ1 (r s))
    have htri0 : r s 0 * Real.tanh (rotZ0 (r s)) ≥
        r s 0 * rotZ0 (r s) - |r s 0| * |rotZ0 (r s)| ^ 3 / 3 := by
      have habs : |r s 0 * (Real.tanh (rotZ0 (r s)) - rotZ0 (r s))| ≤
          |r s 0| * (|rotZ0 (r s)| ^ 3 / 3) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff0 (abs_nonneg _)
      linarith [(abs_le.mp habs).1]
    have htri1 : r s 1 * Real.tanh (rotZ1 (r s)) ≥
        r s 1 * rotZ1 (r s) - |r s 1| * |rotZ1 (r s)| ^ 3 / 3 := by
      have habs : |r s 1 * (Real.tanh (rotZ1 (r s)) - rotZ1 (r s))| ≤
          |r s 1| * (|rotZ1 (r s)| ^ 3 / 3) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)
      linarith [(abs_le.mp habs).1]
    have hcs_err : (|r s 0| * |rotZ0 (r s)| ^ 3 + |r s 1| * |rotZ1 (r s)| ^ 3) ^ 2 ≤
        (r s 0 ^ 2 + r s 1 ^ 2) * (rotZ0 (r s) ^ 6 + rotZ1 (r s) ^ 6) := by
      have hsq_eq : (|r s 0| * |rotZ0 (r s)| ^ 3 + |r s 1| * |rotZ1 (r s)| ^ 3) ^ 2 +
          (|r s 0| * |rotZ1 (r s)| ^ 3 - |r s 1| * |rotZ0 (r s)| ^ 3) ^ 2 =
          (|r s 0| ^ 2 + |r s 1| ^ 2) * ((|rotZ0 (r s)| ^ 3) ^ 2 + (|rotZ1 (r s)| ^ 3) ^ 2) := by
        ring
      have hr0_sq : |r s 0| ^ 2 = r s 0 ^ 2 := sq_abs _
      have hr1_sq : |r s 1| ^ 2 = r s 1 ^ 2 := sq_abs _
      have hz0_sq : (|rotZ0 (r s)| ^ 3) ^ 2 = rotZ0 (r s) ^ 6 := by
        rw [← pow_mul, show 3 * 2 = 2 * 3 by ring, pow_mul, sq_abs]; ring
      have hz1_sq : (|rotZ1 (r s)| ^ 3) ^ 2 = rotZ1 (r s) ^ 6 := by
        rw [← pow_mul, show 3 * 2 = 2 * 3 by ring, pow_mul, sq_abs]; ring
      rw [hr0_sq, hr1_sq, hz0_sq, hz1_sq] at hsq_eq
      linarith [sq_nonneg (|r s 0| * |rotZ1 (r s)| ^ 3 - |r s 1| * |rotZ0 (r s)| ^ 3)]
    have hz6 : rotZ0 (r s) ^ 6 + rotZ1 (r s) ^ 6 ≤ (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) ^ 3 := by
      nlinarith [sq_nonneg (rotZ0 (r s)), sq_nonneg (rotZ1 (r s)),
        sq_nonneg (rotZ0 (r s) * rotZ1 (r s))]
    have hg_eq : g s = r s 0 ^ 2 + r s 1 ^ 2 := by
      dsimp [g]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have herr_sq : (|r s 0| * |rotZ0 (r s)| ^ 3 + |r s 1| * |rotZ1 (r s)| ^ 3) ^ 2 ≤
        (2 * g s ^ 2) ^ 2 := by
      have h1 : (r s 0 ^ 2 + r s 1 ^ 2) * (rotZ0 (r s) ^ 6 + rotZ1 (r s) ^ 6) ≤
          g s * (rotZ0 (r s) ^ 2 + rotZ1 (r s) ^ 2) ^ 3 := by
        rw [← hg_eq]; exact mul_le_mul_of_nonneg_left hz6 (by positivity)
      rw [rotZ_norm_sq] at h1
      have hconst : (10826 / 10000 : ℝ) ^ 3 ≤ 4 := by norm_num
      have h2 : g s * ((10826 / 10000 : ℝ) * ‖r s‖ ^ 2) ^ 3 =
          (10826 / 10000 : ℝ) ^ 3 * g s ^ 4 := by dsimp [g]; ring
      rw [h2] at h1
      exact hcs_err.trans (h1.trans (by
        have : (10826 / 10000 : ℝ) ^ 3 * g s ^ 4 ≤ 4 * g s ^ 4 :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        linarith))
    have herr : |r s 0| * |rotZ0 (r s)| ^ 3 + |r s 1| * |rotZ1 (r s)| ^ 3 ≤ 2 * g s ^ 2 :=
      le_of_sq_le_sq herr_sq (by positivity)
    have hinner := rot_inner_z (r s)
    change r s 0 * rotZ0 (r s) + r s 1 * rotZ1 (r s) = 101 / 100 * g s at hinner
    have hgs_lt : g s < 1 / 100 := by
      have h' : -1 / 100 < -(g s) := hgt
      linarith
    have hgs_nonneg : 0 ≤ g s := by positivity
    have hquad : 0 ≤ g s * (1 / 100 - (2 / 3) * g s) :=
      mul_nonneg hgs_nonneg (by linarith)
    linarith
  exact ⟨by linarith, hupper⟩

private noncomputable def rotOmega (ρ₀ t : ℝ) : ℝ :=
  let r := rotFlow t (vec2 ρ₀ 0)
  5 * (r 0 * Real.tanh (rotZ1 r) - r 1 * Real.tanh (rotZ0 r)) / max (‖r‖ ^ 2) (1 / 200)

private lemma continuous_uncurry_rotOmega : Continuous (uncurry rotOmega) := by
  have hflow : Continuous (fun p : ℝ × ℝ ↦ rotFlow p.2 (vec2 p.1 0)) :=
    rotFlow.continuous continuous_snd
      (continuous_vec2.comp (continuous_fst.prodMk continuous_const))
  have hr0 : Continuous (fun p : ℝ × ℝ ↦ rotFlow p.2 (vec2 p.1 0) 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hflow
  have hr1 : Continuous (fun p : ℝ × ℝ ↦ rotFlow p.2 (vec2 p.1 0) 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hflow
  have hz0 : Continuous (fun p : ℝ × ℝ ↦ rotZ0 (rotFlow p.2 (vec2 p.1 0))) :=
    (continuous_const.mul hr0).sub (continuous_const.mul hr1)
  have hz1 : Continuous (fun p : ℝ × ℝ ↦ rotZ1 (rotFlow p.2 (vec2 p.1 0))) :=
    (continuous_const.mul hr0).add (continuous_const.mul hr1)
  have hnum : Continuous (fun p : ℝ × ℝ ↦ 5 * (rotFlow p.2 (vec2 p.1 0) 0 *
      Real.tanh (rotZ1 (rotFlow p.2 (vec2 p.1 0))) -
      rotFlow p.2 (vec2 p.1 0) 1 * Real.tanh (rotZ0 (rotFlow p.2 (vec2 p.1 0))))) :=
    continuous_const.mul ((hr0.mul (Real.continuous_tanh.comp hz1)).sub
      (hr1.mul (Real.continuous_tanh.comp hz0)))
  have hden : Continuous (fun p : ℝ × ℝ ↦ max (‖rotFlow p.2 (vec2 p.1 0)‖ ^ 2) (1 / 200)) :=
    (hflow.norm.pow 2).max continuous_const
  exact hnum.div hden fun p ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

private lemma rotOmega_ge {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10))
    {t : ℝ} (ht : 0 ≤ t) : 27 / 100 ≤ rotOmega ρ₀ t := by
  let r := rotFlow t (vec2 ρ₀ 0)
  have ⟨hlo, hhi⟩ := rotFlow_norm_sq_bounds hρ₀ ht
  have hmax : max (‖r‖ ^ 2) (1 / 200) = ‖r‖ ^ 2 := max_eq_left (by linarith)
  have hr_pos : 0 < ‖r‖ ^ 2 := by linarith
  dsimp [rotOmega]; rw [hmax, le_div_iff₀ hr_pos]
  have hdiff0 := abs_tanh_sub_self_le (rotZ0 r)
  have hdiff1 := abs_tanh_sub_self_le (rotZ1 r)
  have hb1 : |r 0 * (Real.tanh (rotZ1 r) - rotZ1 r)| ≤ |r 0| * |rotZ1 r| ^ 3 / 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff1 (abs_nonneg _)).trans_eq (by ring)
  have hb0 : |r 1 * (Real.tanh (rotZ0 r) - rotZ0 r)| ≤ |r 1| * |rotZ0 r| ^ 3 / 3 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff0 (abs_nonneg _)).trans_eq (by ring)
  have hcs_err : (|r 0| * |rotZ1 r| ^ 3 + |r 1| * |rotZ0 r| ^ 3) ^ 2 ≤
      (r 0 ^ 2 + r 1 ^ 2) * (rotZ1 r ^ 6 + rotZ0 r ^ 6) := by
    have hsq_eq : (|r 0| * |rotZ1 r| ^ 3 + |r 1| * |rotZ0 r| ^ 3) ^ 2 +
        (|r 0| * |rotZ0 r| ^ 3 - |r 1| * |rotZ1 r| ^ 3) ^ 2 =
        (|r 0| ^ 2 + |r 1| ^ 2) * ((|rotZ1 r| ^ 3) ^ 2 + (|rotZ0 r| ^ 3) ^ 2) := by ring
    have hr0_sq : |r 0| ^ 2 = r 0 ^ 2 := sq_abs _
    have hr1_sq : |r 1| ^ 2 = r 1 ^ 2 := sq_abs _
    have hz1_sq : (|rotZ1 r| ^ 3) ^ 2 = rotZ1 r ^ 6 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by ring, pow_mul, sq_abs]; ring
    have hz0_sq : (|rotZ0 r| ^ 3) ^ 2 = rotZ0 r ^ 6 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by ring, pow_mul, sq_abs]; ring
    rw [hr0_sq, hr1_sq, hz1_sq, hz0_sq] at hsq_eq
    linarith [sq_nonneg (|r 0| * |rotZ0 r| ^ 3 - |r 1| * |rotZ1 r| ^ 3)]
  have hz6 : rotZ1 r ^ 6 + rotZ0 r ^ 6 ≤ (rotZ0 r ^ 2 + rotZ1 r ^ 2) ^ 3 := by
    nlinarith [sq_nonneg (rotZ0 r), sq_nonneg (rotZ1 r), sq_nonneg (rotZ0 r * rotZ1 r)]
  have hnorm_sq_eq : ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have herr_sq : (|r 0| * |rotZ1 r| ^ 3 + |r 1| * |rotZ0 r| ^ 3) ^ 2 ≤
      ((115 / 100 : ℝ) * (‖r‖ ^ 2) ^ 2) ^ 2 := by
    have h1 : (r 0 ^ 2 + r 1 ^ 2) * (rotZ1 r ^ 6 + rotZ0 r ^ 6) ≤
        ‖r‖ ^ 2 * (rotZ0 r ^ 2 + rotZ1 r ^ 2) ^ 3 := by
      rw [← hnorm_sq_eq]; exact mul_le_mul_of_nonneg_left hz6 (by positivity)
    rw [rotZ_norm_sq] at h1
    have hconst : (10826 / 10000 : ℝ) ^ 3 ≤ (115 / 100 : ℝ) ^ 2 := by norm_num
    have h2 : ‖r‖ ^ 2 * ((10826 / 10000 : ℝ) * ‖r‖ ^ 2) ^ 3 =
        (10826 / 10000 : ℝ) ^ 3 * (‖r‖ ^ 2) ^ 4 := by ring
    rw [h2] at h1
    have h3 : (10826 / 10000 : ℝ) ^ 3 * (‖r‖ ^ 2) ^ 4 ≤ (115 / 100 : ℝ) ^ 2 * (‖r‖ ^ 2) ^ 4 :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    exact hcs_err.trans (h1.trans (by linarith))
  have herr : |r 0| * |rotZ1 r| ^ 3 + |r 1| * |rotZ0 r| ^ 3 ≤ (115 / 100 : ℝ) * (‖r‖ ^ 2) ^ 2 :=
    le_of_sq_le_sq herr_sq (by positivity)
  have hwedge := rot_wedge_z r
  have hdot1 : r 0 * Real.tanh (rotZ1 r) - r 1 * Real.tanh (rotZ0 r) ≥
      (1 / 4 : ℝ) * ‖r‖ ^ 2 - (115 / 300 : ℝ) * (‖r‖ ^ 2) ^ 2 := by
    linarith [(abs_le.mp hb1).1, (abs_le.mp hb0).2]
  have hquad : (27 / 100 : ℝ) * ‖r‖ ^ 2 ≤
      5 * ((1 / 4 : ℝ) * ‖r‖ ^ 2 - (115 / 300 : ℝ) * (‖r‖ ^ 2) ^ 2) := by nlinarith
  linarith

private noncomputable def rotTheta (ρ₀ t : ℝ) : ℝ := ∫ s in 0..t, rotOmega ρ₀ s

@[simp] private lemma rotTheta_zero (ρ₀ : ℝ) : rotTheta ρ₀ 0 = 0 := intervalIntegral.integral_same

private lemma hasDerivAt_rotTheta (ρ₀ t : ℝ) :
    HasDerivAt (rotTheta ρ₀) (rotOmega ρ₀ t) t := by
  have hcont : Continuous (rotOmega ρ₀) :=
    continuous_uncurry_rotOmega.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).hasDerivAt

private lemma continuous_rotTheta (ρ₀ : ℝ) : Continuous (rotTheta ρ₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_rotTheta ρ₀ t).continuousAt

private lemma continuousOn_rotTheta {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun ρ₀ ↦ rotTheta ρ₀ t) (Set.Icc (1 / 10 : ℝ) (7 / 10)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun {x x₀} hx ↦ ?_
  have hx_tend : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1400 : ℝ))
    (Eventually.of_forall fun n ↦ (continuous_uncurry_rotOmega.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ ?_)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ ↦ (continuous_uncurry_rotOmega.comp
      (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hx_tend)
  rw [Set.uIoc_of_le ht] at hs
  have hs0 : 0 ≤ s := hs.1.le
  have hxn_mem : (x n).1 ∈ Set.Icc (1 / 10 : ℝ) (7 / 10) := (x n).2
  have ⟨_, hhi⟩ := rotFlow_norm_sq_bounds hxn_mem hs0
  let r := rotFlow s (vec2 (x n).1 0)
  have hnorm_sq : r 0 ^ 2 + r 1 ^ 2 ≤ 49 / 100 := by
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hhi
  have hr0 : |r 0| ≤ 7 / 10 :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (r 1)]) (by norm_num)
  have hr1 : |r 1| ≤ 7 / 10 :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (r 0)]) (by norm_num)
  have ht1 : |Real.tanh (rotZ1 r)| ≤ 1 :=
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  have ht0 : |Real.tanh (rotZ0 r)| ≤ 1 :=
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  have hden : (1 / 200 : ℝ) ≤ max (‖r‖ ^ 2) (1 / 200) := le_max_right _ _
  have hnum : |5 * (r 0 * Real.tanh (rotZ1 r) - r 1 * Real.tanh (rotZ0 r))| ≤ 7 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have htri := abs_sub (r 0 * Real.tanh (rotZ1 r)) (r 1 * Real.tanh (rotZ0 r))
    rw [abs_mul, abs_mul] at htri
    have h1 : |r 0| * |Real.tanh (rotZ1 r)| ≤ 7 / 10 := by nlinarith [abs_nonneg (r 0)]
    have h2 : |r 1| * |Real.tanh (rotZ0 r)| ≤ 7 / 10 := by nlinarith [abs_nonneg (r 1)]
    linarith
  dsimp [rotOmega]
  change |5 * (r 0 * Real.tanh (rotZ1 r) - r 1 * Real.tanh (rotZ0 r)) / max (‖r‖ ^ 2) (1 / 200)| ≤
    1400
  rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) hden), div_le_iff₀
    (lt_of_lt_of_le (by norm_num) hden)]
  nlinarith

private lemma rotFlow_polar_eq {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10))
    {t : ℝ} (ht : 0 ≤ t) :
    rotFlow t (vec2 ρ₀ 0) 0 = ‖rotFlow t (vec2 ρ₀ 0)‖ * Real.cos (rotTheta ρ₀ t) ∧
    rotFlow t (vec2 ρ₀ 0) 1 = ‖rotFlow t (vec2 ρ₀ 0)‖ * Real.sin (rotTheta ρ₀ t) := by
  let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ rotFlow s (vec2 ρ₀ 0)
  let θ : ℝ → ℝ := rotTheta ρ₀
  let g : ℝ → ℝ := fun s ↦ ‖r s‖ ^ 2
  let p : ℝ → ℝ := fun s ↦ r s 0 * Real.cos (θ s) + r s 1 * Real.sin (θ s)
  let q : ℝ → ℝ := fun s ↦ -r s 0 * Real.sin (θ s) + r s 1 * Real.cos (θ s)
  let V : ℝ → ℝ := fun s ↦ q s ^ 2 / g s
  have hr_deriv : ∀ s ≥ 0,
      HasDerivAt r (closedLoopField rcDecayRate (1 / 5) rotM rotWin rotWout (r s)) s :=
    fun s _ ↦ hasDerivAt_closedLoopFlow rcDecayRate (1 / 5) rotM rotWin rotWout (vec2 ρ₀ 0) s
  have hr0_deriv : ∀ s ≥ 0, HasDerivAt (fun τ ↦ r τ 0) (5 * (-r s 0 + Real.tanh (rotZ0 (r s))))
      s := fun s hs ↦ by
    have hd := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, rot_closedLoopField_apply,
      ↓reduceIte] using hd
  have hr1_deriv : ∀ s ≥ 0, HasDerivAt (fun τ ↦ r τ 1) (5 * (-r s 1 + Real.tanh (rotZ1 (r s))))
      s := fun s hs ↦ by
    have hd := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hr_deriv s hs)
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, rot_closedLoopField_apply,
      Fin.reduceEq, ↓reduceIte] using hd
  have hg_eq : ∀ s : ℝ, g s = r s 0 ^ 2 + r s 1 ^ 2 := fun s ↦ by
    dsimp [g]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hg_pos : ∀ s ≥ 0, 0 < g s := fun s hs ↦ by
    have ⟨hlo, _⟩ := rotFlow_norm_sq_bounds hρ₀ hs
    linarith
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g (2 * (r s 0 * (5 * (-r s 0 + Real.tanh (rotZ0 (r s)))) +
      r s 1 * (5 * (-r s 1 + Real.tanh (rotZ1 (r s)))))) s := fun s hs ↦ by
    have heq : g = fun τ ↦ r τ 0 ^ 2 + r τ 1 ^ 2 := funext hg_eq
    rw [heq]
    have hd0 := (hr0_deriv s hs).pow 2
    have hd1 := (hr1_deriv s hs).pow 2
    exact (hd0.add hd1).congr_deriv (by ring)
  have hθ_deriv : ∀ s : ℝ, HasDerivAt θ (rotOmega ρ₀ s) s := hasDerivAt_rotTheta ρ₀
  have hω_eq : ∀ s ≥ 0, rotOmega ρ₀ s =
      (r s 0 * (5 * (-r s 1 + Real.tanh (rotZ1 (r s)))) -
        r s 1 * (5 * (-r s 0 + Real.tanh (rotZ0 (r s))))) / g s := fun s hs ↦ by
    have ⟨hlo, _⟩ := rotFlow_norm_sq_bounds hρ₀ hs
    have hmax : max (‖r s‖ ^ 2) (1 / 200) = g s :=
      max_eq_left (by change 1 / 200 ≤ ‖r s‖ ^ 2; linarith)
    dsimp [rotOmega]; rw [hmax]; ring
  have hV_deriv : ∀ s ≥ 0, HasDerivAt V 0 s := fun s hs ↦ by
    have hq0 := ((hr0_deriv s hs).neg.mul ((hθ_deriv s).sin)).add
      ((hr1_deriv s hs).mul ((hθ_deriv s).cos))
    have hq_d : HasDerivAt q
        (-(5 * (-r s 0 + Real.tanh (rotZ0 (r s)))) * Real.sin (θ s) +
          (-r s 0) * (Real.cos (θ s) * rotOmega ρ₀ s) +
          (5 * (-r s 1 + Real.tanh (rotZ1 (r s))) * Real.cos (θ s) +
          r s 1 * (-Real.sin (θ s) * rotOmega ρ₀ s))) s := hq0
    have hq2 := hq_d.pow 2
    have hdiv := hq2.div (hg_deriv s hs) (hg_pos s hs).ne'
    refine hdiv.congr_deriv ?_
    rw [hω_eq s hs]
    have hg0 : g s ≠ 0 := (hg_pos s hs).ne'
    have hgsq := hg_eq s
    dsimp [q]
    field_simp
    rw [hgsq]
    ring
  have hr_cont : Continuous r := rotFlow.continuous continuous_id continuous_const
  have hg_cont : Continuous g := hr_cont.norm.pow 2
  have hθ_cont : Continuous θ := continuous_rotTheta ρ₀
  have hq_cont : Continuous q :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hr_cont).neg.mul
      (Real.continuous_sin.comp hθ_cont)).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hr_cont).mul
      (Real.continuous_cos.comp hθ_cont))
  have hp_cont : Continuous p :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hr_cont).mul
      (Real.continuous_cos.comp hθ_cont)).add
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hr_cont).mul
      (Real.continuous_sin.comp hθ_cont))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    (hq_cont.continuousOn.pow 2).div hg_cont.continuousOn fun s hs ↦ (hg_pos s hs).ne'
  have hV_mono : MonotoneOn V (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hV_cont
    (fun s hs ↦ (hV_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [(hV_deriv s (interior_subset hs)).deriv]
  have hV_anti : AntitoneOn V (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) hV_cont
    (fun s hs ↦ (hV_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [(hV_deriv s (interior_subset hs)).deriv]
  have hV_zero : ∀ s ≥ 0, V s = 0 := fun s hs ↦ by
    have h1 := hV_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have h2 := hV_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hV0 : V 0 = 0 := by simp [V, q, r, θ]
    linarith
  have hq_zero : ∀ s ≥ 0, q s = 0 := fun s hs ↦ by
    have hV0 := hV_zero s hs
    have hq2 : q s ^ 2 = 0 := by
      dsimp [V] at hV0; exact (div_eq_zero_iff.mp hV0).resolve_right (hg_pos s hs).ne'
    exact sq_eq_zero_iff.mp hq2
  have hp_sq : ∀ s ≥ 0, p s ^ 2 = g s := fun s hs ↦ by
    have hid : p s ^ 2 + q s ^ 2 = (r s 0 ^ 2 + r s 1 ^ 2) *
        (Real.cos (θ s) ^ 2 + Real.sin (θ s) ^ 2) := by dsimp [p, q]; ring
    rw [Real.cos_sq_add_sin_sq, mul_one, ← hg_eq s, hq_zero s hs, zero_pow two_ne_zero, add_zero]
      at hid
    exact hid
  have hp0_pos : 0 < p 0 := by
    have hp0 : p 0 = ρ₀ := by simp [p, r, θ]
    linarith [hρ₀.1]
  have hp_pos : 0 < p t := by
    by_contra hle
    obtain ⟨s, hs, hs0⟩ :=
      intermediate_value_Icc' ht hp_cont.continuousOn ⟨not_lt.mp hle, hp0_pos.le⟩
    have hps2 := hp_sq s hs.1
    rw [hs0, zero_pow two_ne_zero] at hps2
    exact absurd (hg_pos s hs.1) (by linarith)
  have hp_eq_norm : p t = ‖r t‖ := by
    have hsq : p t ^ 2 = ‖r t‖ ^ 2 := hp_sq t ht
    have h1 : (p t - ‖r t‖) * (p t + ‖r t‖) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hsub | hadd
    · linarith
    · linarith [norm_nonneg (r t)]
  have hqt0 : q t = 0 := hq_zero t ht
  have hcos_sin := Real.cos_sq_add_sin_sq (θ t)
  have hr0_eq : r t 0 = p t * Real.cos (θ t) - q t * Real.sin (θ t) := by
    dsimp [p, q]
    linear_combination -(r t 0) * hcos_sin
  have hr1_eq : r t 1 = p t * Real.sin (θ t) + q t * Real.cos (θ t) := by
    dsimp [p, q]
    linear_combination -(r t 1) * hcos_sin
  rw [hqt0, zero_mul, sub_zero, hp_eq_norm] at hr0_eq
  rw [hqt0, zero_mul, add_zero, hp_eq_norm] at hr1_eq
  exact ⟨hr0_eq, hr1_eq⟩

private lemma exists_unique_rotReturnTime {ρ₀ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10)) :
    ∃! T : ℝ, T ∈ Set.Icc (0 : ℝ) 30 ∧ rotTheta ρ₀ T = 2 * Real.pi := by
  have hmono : StrictMonoOn (rotTheta ρ₀) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_rotTheta ρ₀).continuousOn
      fun t ht ↦ by
        rw [(hasDerivAt_rotTheta ρ₀ t).deriv]
        exact lt_of_lt_of_le (by norm_num) (rotOmega_ge hρ₀ (interior_subset ht))
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (rotTheta ρ₀) (rotOmega ρ₀)
    (by norm_num : (0 : ℝ) < 30) (continuous_rotTheta ρ₀).continuousOn
    fun t _ ↦ hasDerivAt_rotTheta ρ₀ t
  have h30_ge : 81 / 10 ≤ rotTheta ρ₀ 30 := by
    have hω := rotOmega_ge hρ₀ hc_mem.1.le
    rw [rotTheta_zero, sub_zero] at hc
    have hc' : rotTheta ρ₀ 30 = 30 * rotOmega ρ₀ c := by
      rw [hc]; field_simp; ring
    linarith
  have h2pi_lt : 2 * Real.pi < 81 / 10 := by linarith [Real.pi_lt_d2]
  obtain ⟨T, hT, hTeq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 30)
    (continuous_rotTheta ρ₀).continuousOn
    ⟨by rw [rotTheta_zero]; positivity, h2pi_lt.le.trans h30_ge⟩
  refine ⟨T, ⟨hT, hTeq⟩, fun T' ⟨hT', hT'eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hmono (Set.mem_Ici.mpr hT'.1) (Set.mem_Ici.mpr hT.1) hlt)
      (by rw [hT'eq, hTeq]; exact lt_irrefl _)
  · exact absurd (hmono (Set.mem_Ici.mpr hT.1) (Set.mem_Ici.mpr hT'.1) hgt)
      (by rw [hT'eq, hTeq]; exact lt_irrefl _)

private noncomputable def rotReturnTime (ρ₀ : ℝ) : ℝ :=
  @dite _ (ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_rotReturnTime h).exists)
    (fun _ ↦ 1)

private lemma rotReturnTime_spec {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (1 / 10 : ℝ) (7 / 10)) :
    0 < rotReturnTime ρ₀ ∧ rotReturnTime ρ₀ < 30 ∧
      rotTheta ρ₀ (rotReturnTime ρ₀) = 2 * Real.pi := by
  have ⟨hmem, heq⟩ := Classical.choose_spec (exists_unique_rotReturnTime hρ₀).exists
  have hT_eq : rotReturnTime ρ₀ = Classical.choose (exists_unique_rotReturnTime hρ₀).exists := by
    rw [rotReturnTime, dite_eq_left hρ₀]
  rw [hT_eq]
  have h0_lt : 0 < Classical.choose (exists_unique_rotReturnTime hρ₀).exists :=
    lt_of_le_of_ne hmem.1 fun h ↦ by
      rw [← h, rotTheta_zero] at heq; linarith [Real.two_pi_pos]
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (rotTheta ρ₀) (rotOmega ρ₀)
    (by norm_num : (0 : ℝ) < 30) (continuous_rotTheta ρ₀).continuousOn
    fun t _ ↦ hasDerivAt_rotTheta ρ₀ t
  have h30_gt : 2 * Real.pi < rotTheta ρ₀ 30 := by
    have hω := rotOmega_ge hρ₀ hc.1.le
    rw [rotTheta_zero, sub_zero] at hce
    have h30 : rotTheta ρ₀ 30 = 30 * rotOmega ρ₀ c := by rw [hce]; field_simp; ring
    linarith [Real.pi_lt_d2]
  have hlt_30 : Classical.choose (exists_unique_rotReturnTime hρ₀).exists < 30 :=
    lt_of_le_of_ne hmem.2 fun h ↦ by rw [h] at heq; linarith
  exact ⟨h0_lt, hlt_30, heq⟩

private lemma continuousOn_rotReturnTime :
    ContinuousOn rotReturnTime (Set.Icc (1 / 10 : ℝ) (7 / 10)) := by
  rw [Metric.continuousOn_iff]
  intro ρ₀ hρ₀ ε hε
  obtain ⟨hT_pos, hT_lt, hT_eq⟩ := rotReturnTime_spec hρ₀
  let T₀ : ℝ := rotReturnTime ρ₀
  let ε' : ℝ := min (ε / 2) (min (T₀ / 2) ((30 - T₀) / 2))
  have hε' : 0 < ε' := lt_min (half_pos hε) (lt_min (half_pos hT_pos) (half_pos (by linarith)))
  have htL_nonneg : 0 ≤ T₀ - ε' := by
    have := min_le_right (ε / 2) (min (T₀ / 2) ((30 - T₀) / 2))
    have := this.trans (min_le_left _ _); linarith
  have htR_nonneg : 0 ≤ T₀ + ε' := by linarith
  have hmono0 : StrictMonoOn (rotTheta ρ₀) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_rotTheta ρ₀).continuousOn
      fun t ht ↦ by
        rw [(hasDerivAt_rotTheta ρ₀ t).deriv]
        exact lt_of_lt_of_le (by norm_num) (rotOmega_ge hρ₀ (interior_subset ht))
  have hltL : rotTheta ρ₀ (T₀ - ε') < 2 * Real.pi := by
    rw [← hT_eq]; exact hmono0 (Set.mem_Ici.mpr htL_nonneg) (Set.mem_Ici.mpr hT_pos.le)
      (by linarith)
  have hltR : 2 * Real.pi < rotTheta ρ₀ (T₀ + ε') := by
    rw [← hT_eq]; exact hmono0 (Set.mem_Ici.mpr hT_pos.le) (Set.mem_Ici.mpr htR_nonneg)
      (by linarith)
  let η : ℝ := min (2 * Real.pi - rotTheta ρ₀ (T₀ - ε')) (rotTheta ρ₀ (T₀ + ε') - 2 * Real.pi)
  have hη : 0 < η := lt_min (sub_pos.mpr hltL) (sub_pos.mpr hltR)
  obtain ⟨δL, hδL, hcontL⟩ := Metric.continuousOn_iff.mp (continuousOn_rotTheta htL_nonneg)
    ρ₀ hρ₀ η hη
  obtain ⟨δR, hδR, hcontR⟩ := Metric.continuousOn_iff.mp (continuousOn_rotTheta htR_nonneg)
    ρ₀ hρ₀ η hη
  refine ⟨min δL δR, lt_min hδL hδR, fun ρ hρ hdist ↦ ?_⟩
  have hL_lt : rotTheta ρ (T₀ - ε') < 2 * Real.pi := by
    have h := hcontL ρ hρ (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h
    have := min_le_left (2 * Real.pi - rotTheta ρ₀ (T₀ - ε'))
      (rotTheta ρ₀ (T₀ + ε') - 2 * Real.pi)
    linarith
  have hR_lt : 2 * Real.pi < rotTheta ρ (T₀ + ε') := by
    have h := hcontR ρ hρ (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h
    have := min_le_right (2 * Real.pi - rotTheta ρ₀ (T₀ - ε'))
      (rotTheta ρ₀ (T₀ + ε') - 2 * Real.pi)
    linarith
  obtain ⟨hTρ_pos, _, hTρ_eq⟩ := rotReturnTime_spec hρ
  have hmono : StrictMonoOn (rotTheta ρ) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_rotTheta ρ).continuousOn
      fun t ht ↦ by
        rw [(hasDerivAt_rotTheta ρ t).deriv]
        exact lt_of_lt_of_le (by norm_num) (rotOmega_ge hρ (interior_subset ht))
  have hgt_L : T₀ - ε' < rotReturnTime ρ := by
    by_contra hle
    have h := hmono.monotoneOn (Set.mem_Ici.mpr hTρ_pos.le) (Set.mem_Ici.mpr htL_nonneg)
      (not_lt.mp hle)
    rw [hTρ_eq] at h; linarith
  have hlt_R : rotReturnTime ρ < T₀ + ε' := by
    by_contra hle
    have h := hmono.monotoneOn (Set.mem_Ici.mpr htR_nonneg) (Set.mem_Ici.mpr hTρ_pos.le)
      (not_lt.mp hle)
    rw [hTρ_eq] at h; linarith
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

end AnnulusAndLift

/-! ### 2. Complex Floquet Multiplier Pairing and Planar (`N = 2`) Stability -/

section ComplexAndPlanarFloquet

/-- Non-real complex Floquet multipliers of `closedLoopMonodromy` occur in complex-conjugate pairs
(`Im(μ₂) = -Im(μ₃)`, Sec. V.A.4 `MAIN_rev2_2.tex`, line 723). -/
theorem isRoot_charpoly_closedLoopMonodromy_complex_conj {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    {T : ℝ} {μ : ℂ}
    (hμ : ((closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot μ) :
    ((closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ μ) := by
  set p : Polynomial ℝ := (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hμ ⊢
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext x; simp
  have hev : Polynomial.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ μ) p =
      starRingEnd ℂ (Polynomial.eval₂ (algebraMap ℝ ℂ) μ p) := by
    rw [Polynomial.hom_eval₂, hcomp]
  rw [hev, hμ, map_zero]

private lemma charpoly_fin_two_eq (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q.charpoly = Polynomial.X ^ 2 - Polynomial.C Q.trace * Polynomial.X + Polynomial.C Q.det := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, zero_sub, Matrix.trace_fin_two,
    Matrix.det_fin_two, map_add, map_sub, map_mul]
  ring

/-- For `N = 2` along a non-stationary `T`-periodic closed-loop orbit, the monodromy characteristic
polynomial factors as `(X - 1) * (X - C (exp (∫₀ᵀ tr J)))`. -/
theorem charpoly_closedLoopMonodromy_finTwo_eq_mul_of_periodic {D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (Win : Matrix (Fin 2) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin 2 ⊕ Fin 2) ℝ) {r_orbit : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0) :
    (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (Real.exp
        (∫ t in (0 : ℝ)..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace))) := by
  set Q := closedLoopMonodromy γ σ M Win Wout r_orbit T
  have hcont : Continuous r_orbit := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  have hdet : Q.det =
      Real.exp (∫ t in (0 : ℝ)..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace) :=
    det_closedLoopMonodromy γ σ M Win Wout hcont T
  have hcp := charpoly_fin_two_eq Q
  have hroot1 : Q.charpoly.IsRoot 1 :=
    isRoot_charpoly_closedLoopMonodromy_one_of_periodic γ σ M Win Wout hper hsol hne
  have htr : Q.trace = 1 + Q.det := by
    rw [Polynomial.IsRoot.def, hcp] at hroot1
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, one_pow, mul_one] at hroot1
    linarith
  rw [hcp, htr, hdet]; simp only [map_add, map_one]; ring

/-- Planar (`N = 2`) second Floquet multiplier `μ₂ = exp (∫₀ᵀ tr J)`: `μ₂` is a positive root of
`Q(T).charpoly` and satisfies `|μ₂| < 1 ↔ ∫₀ᵀ tr J < 0` (Sec. V.A.4 `MAIN_rev2_2.tex`,
line 712). -/
theorem second_floquetMultiplier_finTwo_of_periodic {D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (Win : Matrix (Fin 2) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin 2 ⊕ Fin 2) ℝ) {r_orbit : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0) :
    let μ₂ : ℝ := Real.exp
      (∫ t in (0 : ℝ)..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace)
    (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.IsRoot μ₂ ∧ 0 < μ₂ ∧
      (|μ₂| < 1 ↔ ∫ t in (0 : ℝ)..T,
        (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace < 0) := by
  intro μ₂
  refine ⟨?_, Real.exp_pos _, ?_⟩
  · rw [Polynomial.IsRoot.def,
      charpoly_closedLoopMonodromy_finTwo_eq_mul_of_periodic γ σ M Win Wout hper hsol hne]
    simp [μ₂]
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]

end ComplexAndPlanarFloquet

/-! ### 3. Main Periodic Orbit and Unit Floquet Multiplier Witness -/

section FloquetWitness

/-- Concrete `N = 2, D = 2` periodic closed-loop witness (`γ = 5`, `σ = 1/5`, `M = (1/2) I₂`,
`Win = (1/2) I₂`, `Wout = [2 rotW1 | 0]`): satisfies Appendix A's single-nonzero-per-row `Win`
bound in `(-1, 1)`, exhibits a non-stationary periodic orbit in `openUnitCube 2` generating a
minimal set (`Flow.IsMinimalSet`), refutes `Flow.HasGlobalESP`, possesses the unit Floquet
multiplier `1`, and verifies the planar monodromy characteristic-polynomial factorization. -/
theorem witness_periodic_floquet_finTwo :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 1 / 5
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Wout : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockReadoutMatrix ((2 : ℝ) • rotW1) 0
    M ≠ 0 ∧ M.realSpectralRadius = 1 / 2 ∧ Win ≠ 0 ∧
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    Wout ≠ 0 ∧ readoutSquare Wout = 0 ∧
    ∃ (r₀ : EuclideanSpace ℝ (Fin 2)) (T : ℝ),
      r₀ ∈ openUnitCube 2 ∧ r₀ ≠ 0 ∧ 0 < T ∧
      closedLoopFlow γ σ M Win Wout T r₀ = r₀ ∧
      closedLoopField γ σ M Win Wout r₀ ≠ 0 ∧
      (∀ t : ℝ, closedLoopFlow γ σ M Win Wout t r₀ ∈ openUnitCube 2) ∧
      (closedLoopFlow γ σ M Win Wout).IsMinimalSet ((closedLoopFlow γ σ M Win Wout).orbit r₀) ∧
      ¬ (closedLoopFlow γ σ M Win Wout).HasGlobalESP ∧
      let r_orbit : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ closedLoopFlow γ σ M Win Wout t r₀
      (∃ x₀ : Fin 2 → ℝ, x₀ ≠ 0 ∧
        closedLoopMonodromy γ σ M Win Wout r_orbit T *ᵥ x₀ = x₀) ∧
      (1 - closedLoopMonodromy γ σ M Win Wout r_orbit T).det = 0 ∧
      (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.IsRoot 1 ∧
      (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly =
        (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (Real.exp
          (∫ t in (0 : ℝ)..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace))) := by
  dsimp only
  have hWin_ne : rotWin ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; simp [rotWin] at h0
  have hWin_row : ∀ i : Fin 2, ∃! j : Fin 2, rotWin i j ≠ 0 ∧ |rotWin i j| < 1 := fun i ↦
    ⟨i, by fin_cases i <;> simp [rotWin] <;> norm_num,
      fun j hj ↦ by fin_cases i <;> fin_cases j <;> simp [rotWin] at hj ⊢⟩
  have hM_ne : rotM ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; simp [rotM] at h0
  have hM_spec : rotM.realSpectralRadius = 1 / 2 := by
    dsimp [rotM]
    rw [realSpectralRadius_smul, realSpectralRadius_one_finTwo, abs_of_pos (by norm_num), mul_one]
  have hWout_ne : rotWout ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inl 0)
    simp [rotWout, blockReadoutMatrix_apply_inl, rotW1_apply] at h0
  have hW2 : readoutSquare rotWout = 0 := readoutSquare_blockReadoutMatrix _ _
  refine ⟨hM_ne, hM_spec, hWin_ne, hWin_row, hWout_ne, hW2, ?_⟩
  let R : ℝ → ℝ := fun ρ ↦ ‖rotFlow (rotReturnTime ρ) (vec2 ρ 0)‖
  have hR_cont : ContinuousOn R (Set.Icc (1 / 10 : ℝ) (7 / 10)) := by
    have hpair : ContinuousOn (fun ρ ↦ (rotReturnTime ρ, vec2 ρ 0))
        (Set.Icc (1 / 10 : ℝ) (7 / 10)) :=
      continuousOn_rotReturnTime.prodMk
        ((continuous_vec2.comp (continuous_id.prodMk continuous_const)).continuousOn)
    have hfl : ContinuousOn (fun ρ ↦ rotFlow (rotReturnTime ρ) (vec2 ρ 0))
        (Set.Icc (1 / 10 : ℝ) (7 / 10)) :=
      (rotFlow.continuous continuous_fst continuous_snd).comp_continuousOn hpair
    exact continuous_norm.comp_continuousOn hfl
  let F : ℝ → ℝ := fun ρ ↦ R ρ - ρ
  have hF_cont : ContinuousOn F (Set.Icc (1 / 10 : ℝ) (7 / 10)) := hR_cont.sub continuousOn_id
  have hF_lo : 0 ≤ F (1 / 10) := by
    have ⟨hT, _, _⟩ := rotReturnTime_spec (by norm_num : (1 / 10 : ℝ) ∈ Set.Icc (1 / 10) (7 / 10))
    have ⟨hlo, _⟩ := rotFlow_norm_sq_bounds (ρ₀ := 1 / 10) (by norm_num) hT.le
    have hR_ge : (1 / 10 : ℝ) ≤ R (1 / 10) :=
      le_of_sq_le_sq (by dsimp [R]; linarith) (norm_nonneg _)
    dsimp [F]; linarith
  have hF_hi : F (7 / 10) ≤ 0 := by
    have ⟨hT, _, _⟩ := rotReturnTime_spec (by norm_num : (7 / 10 : ℝ) ∈ Set.Icc (1 / 10) (7 / 10))
    have ⟨_, hhi⟩ := rotFlow_norm_sq_bounds (ρ₀ := 7 / 10) (by norm_num) hT.le
    have hR_le : R (7 / 10) ≤ 7 / 10 :=
      le_of_sq_le_sq (by dsimp [R]; linarith) (by norm_num)
    dsimp [F]; linarith
  obtain ⟨ρStar, hρStar_mem, hρStar_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 10 : ℝ) ≤ 7 / 10) hF_cont ⟨hF_hi, hF_lo⟩
  have hR_fix : R ρStar = ρStar := by dsimp [F] at hρStar_eq; linarith
  obtain ⟨hT_pos, _, hθ_eq⟩ := rotReturnTime_spec hρStar_mem
  let TStar : ℝ := rotReturnTime ρStar
  let r₀ : EuclideanSpace ℝ (Fin 2) := vec2 ρStar 0
  have hr₀_open : r₀ ∈ openUnitCube 2 := vec2_mem_openUnitCube_iff.mpr
    ⟨abs_lt.mpr ⟨by linarith [hρStar_mem.1], by linarith [hρStar_mem.2]⟩, by norm_num⟩
  have hr₀_ne : r₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [r₀] at h0; linarith [hρStar_mem.1]
  have hper : rotFlow TStar r₀ = r₀ := by
    obtain ⟨hc0, hc1⟩ := rotFlow_polar_eq hρStar_mem hT_pos.le
    change rotFlow TStar (vec2 ρStar 0) 0 = _ at hc0
    change rotFlow TStar (vec2 ρStar 0) 1 = _ at hc1
    rw [hθ_eq, Real.cos_two_pi, mul_one] at hc0
    rw [hθ_eq, Real.sin_two_pi, mul_zero] at hc1
    change rotFlow TStar r₀ 0 = R ρStar at hc0
    rw [hR_fix] at hc0
    ext i; fin_cases i
    · simpa [r₀] using hc0
    · simpa [r₀] using hc1
  have hfield_ne : closedLoopField rcDecayRate (1 / 5) rotM rotWin rotWout r₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [rot_closedLoopField_apply] at h1
    simp only [Fin.reduceEq, ↓reduceIte, r₀, vec2_zero, vec2_one, rotZ1, neg_zero, zero_add,
      mul_zero, add_zero] at h1
    have htanh : 0 < Real.tanh (1 / 4 * ρStar) := by
      simpa using Real.tanh_strictMono (by linarith [hρStar_mem.1] : (0 : ℝ) < 1 / 4 * ρStar)
    rw [PiLp.zero_apply] at h1
    linarith
  obtain ⟨hf1, hf2, hf3⟩ := exists_unit_floquetMultiplier_closedLoopFlow rcDecayRate (1 / 5)
    rotM rotWin rotWout hper hfield_ne
  have hcp := charpoly_closedLoopMonodromy_finTwo_eq_mul_of_periodic rcDecayRate (1 / 5)
    rotM rotWin rotWout (periodic_closedLoopFlow_of_apply_eq rcDecayRate (1 / 5)
      rotM rotWin rotWout hper)
    (hasDerivAt_closedLoopFlow rcDecayRate (1 / 5) rotM rotWin rotWout r₀)
    ⟨0, by simpa using hfield_ne⟩
  exact ⟨r₀, TStar, hr₀_open, hr₀_ne, hT_pos, hper, hfield_ne,
    closedLoopFlow_mem_openUnitCube_of_pos_period rcDecayRate_pos (1 / 5) rotM rotWin rotWout
      hr₀_open hT_pos hper,
    isMinimalSet_orbit_closedLoopFlow_of_pos_period rcDecayRate (1 / 5) rotM rotWin rotWout
      hT_pos hper,
    (not_hasGlobalESP_closedLoopFlow_of_pos_period_ne_zero rcDecayRate (1 / 5) rotM rotWin rotWout
      hT_pos hper hr₀_ne).2,
    hf1, hf2, hf3, hcp⟩

end FloquetWitness

end Papers.arxiv_2305_05799
