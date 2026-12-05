module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Counterexample to $\mathrm{SQ}_{\aleph_0} \implies \mathrm{1\text{-}ASSD2P}_{\aleph_0}$

This module formalizes the counterexample showing that the top-left horizontal implication
$\mathrm{SQ}_\kappa \implies \mathrm{1\text{-}ASSD2P}_\kappa$ in Figure 1 of Section 1
(`\label{section: introduction}`, `main.tex:75, 102, 104–122`) of Stefano Ciaci,
*On the transfinite symmetric strong diameter two property* (`arXiv:2302.14414v1`), fails at
$\kappa = \aleph_0$ on the infinite-dimensional real Banach space
$X = \ell_\infty(\mathbb{N}, c_0(\mathbb{N}))$:

- `Papers.arxiv_2302_14414.sq_aleph0_not_imp_assd2p_aleph0`:
  `X := lp (fun _ : ℕ ↦ C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) ∞` is complete, infinite-dimensional,
  satisfies $\mathrm{SQ}_{\aleph_0}$ (`IsTransfiniteSQ X ℵ₀`), and fails
  $\mathrm{1\text{-}ASSD2P}_{\aleph_0}$ (`¬ HasTransfiniteASSD2P X ℵ₀`).

## Source correspondence

- `main.tex`, `\label{section: introduction}` (lines 75, 102,
  104–122, Figure 1).

## Formalization notes

- Section 1 (`main.tex:75, 102, 104–122`, Figure 1, `arXiv:2302.14414v1`) states the implication
  $\mathrm{SQ}_\kappa \implies \mathrm{1\text{-}ASSD2P}_\kappa$ for every infinite cardinal
  $\kappa$, whereas the proof uses a countable union over rational thresholds and therefore
  requires uncountability `ℵ₀ < κ`. This module supplies the counterexample at
  $\kappa = \aleph_0$, complementing
  `Papers.arxiv_2302_14414.IsTransfiniteSQ.hasTransfiniteASSD2P` in
  `Papers/arxiv_2302_14414/Defs.lean`.
-/

public section

open Filter Metric Set
open scoped Cardinal ENNReal Topology

namespace Papers.arxiv_2302_14414

private noncomputable abbrev SQSpace := lp (fun _ : ℕ ↦ C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) ∞

private lemma sqSpace_not_finiteDimensional : ¬ FiniteDimensional ℝ SQSpace := by
  intro hfin
  let e : ℕ → SQSpace := fun k ↦ lp.single ∞ k (C0DirectSum.single (𝕜 := ℝ) (0 : ℕ) (1 : ℝ))
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hsum k hk
    have hcoord : (∑ i ∈ s, g i • e i) k 0 = 0 := by
      rw [hsum, lp.coeFn_zero, Pi.zero_apply, C0DirectSum.zero_apply]
    rw [lp.coeFn_sum, Finset.sum_apply, C0DirectSum.sum_apply] at hcoord
    have hterm : ∀ i ∈ s, (g i • e i) k 0 = if i = k then g k else 0 := by
      intro i _
      rw [lp.coeFn_smul, Pi.smul_apply, C0DirectSum.smul_apply, smul_eq_mul]
      dsimp [e]
      by_cases hik : i = k
      · subst hik
        simp [Pi.single_eq_same, C0DirectSum.single_eq_same]
      · simp [hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord
    simpa [hk] using hcoord
  have hle : ℵ₀ ≤ Module.rank ℝ SQSpace := hli.aleph0_le_rank
  have hlt : Module.rank ℝ SQSpace < ℵ₀ := Module.rank_lt_aleph0 ℝ SQSpace
  exact not_lt_of_ge hle hlt

private lemma sqSpace_isTransfiniteSQ : IsTransfiniteSQ SQSpace ℵ₀ := by
  classical
  intro A hA hAcard
  have hAfin : A.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hAcard
  have hbad_fin : ∀ k : ℕ, (⋃ x ∈ A, {j : ℕ | 1 / ((k : ℝ) + 1) ≤ |(x k) j|}).Finite := by
    intro k
    refine hAfin.biUnion fun x _ ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hev : ∀ᶠ j in cofinite, ‖(x k) j‖ < 1 / ((k : ℝ) + 1) := by
      have ht := (NormedAddGroup.tendsto_nhds_zero.1 (x k).tendsto_norm_cofinite)
        (1 / ((k : ℝ) + 1)) hpos
      simpa using ht
    refine (eventually_cofinite.1 hev).subset fun j hj ↦ ?_
    have hj' : 1 / ((k : ℝ) + 1) ≤ |(x k) j| := hj
    simpa [Real.norm_eq_abs, one_div] using not_lt.mpr hj'
  choose j hj_notMem using fun k : ℕ ↦
    Infinite.exists_notMem_finset (hbad_fin k).toFinset
  have hj_le : ∀ (k : ℕ) (x : SQSpace), x ∈ A → |(x k) (j k)| ≤ 1 / ((k : ℝ) + 1) := by
    intro k x hxA
    have hnot : j k ∉ ⋃ y ∈ A, {j' : ℕ | 1 / ((k : ℝ) + 1) ≤ |(y k) j'|} := by
      simpa [Set.Finite.mem_toFinset] using hj_notMem k
    by_contra hlt
    push Not at hlt
    exact hnot (mem_biUnion hxA hlt.le)
  let c : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 1)
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by
    dsimp [c]
    have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hc_le_one : ∀ k : ℕ, c k ≤ 1 := fun k ↦ by
    dsimp [c]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  let yRaw : ℕ → C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) :=
    fun k ↦ C0DirectSum.single (𝕜 := ℝ) (j k) (c k)
  have hyRaw_norm : ∀ k : ℕ, ‖yRaw k‖ = c k := fun k ↦ by
    dsimp [yRaw]
    rw [C0DirectSum.norm_single, Real.norm_of_nonneg (hc_nonneg k)]
  have hy_mem : Memℓp yRaw ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hyRaw_norm k]
    exact hc_le_one k
  let y : SQSpace := ⟨yRaw, hy_mem⟩
  have hy_norm : ‖y‖ = 1 := by
    rw [lp.norm_eq_ciSup]
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_
    · intro k
      change ‖yRaw k‖ ≤ 1
      rw [hyRaw_norm k]
      exact hc_le_one k
    · intro w hw
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hw)
      refine ⟨k, ?_⟩
      change w < ‖yRaw k‖
      rw [hyRaw_norm k]
      dsimp [c]
      linarith
  refine ⟨y, mem_sphere_zero_iff_norm.mpr hy_norm, fun x hxA ↦ ?_⟩
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hA hxA)
  have hx_coord : ∀ (k i : ℕ), |(x k) i| ≤ 1 := fun k i ↦ by
    rw [← Real.norm_eq_abs]
    exact (C0DirectSum.norm_apply_le_norm (x k) i).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero x k).trans hx_norm.le)
  refine ⟨lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_,
    lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_⟩
  · rw [lp.coeFn_add, Pi.add_apply, C0DirectSum.norm_le_iff zero_le_one]
    intro i
    rw [C0DirectSum.add_apply, Real.norm_eq_abs]
    by_cases hik : i = j k
    · subst hik
      change |(x k) (j k) + (yRaw k) (j k)| ≤ 1
      dsimp [yRaw]
      rw [C0DirectSum.single_eq_same]
      calc |(x k) (j k) + c k| ≤ |(x k) (j k)| + |c k| := abs_add_le _ _
        _ ≤ 1 / ((k : ℝ) + 1) + (1 - 1 / ((k : ℝ) + 1)) := by
            rw [abs_of_nonneg (hc_nonneg k)]
            dsimp [c]
            linarith [hj_le k x hxA]
        _ = 1 := by ring
    · change |(x k) i + (yRaw k) i| ≤ 1
      dsimp [yRaw]
      rw [C0DirectSum.single_eq_of_ne hik, add_zero]
      exact hx_coord k i
  · rw [lp.coeFn_sub, Pi.sub_apply, C0DirectSum.norm_le_iff zero_le_one]
    intro i
    rw [C0DirectSum.sub_apply, Real.norm_eq_abs]
    by_cases hik : i = j k
    · subst hik
      change |(x k) (j k) - (yRaw k) (j k)| ≤ 1
      dsimp [yRaw]
      rw [C0DirectSum.single_eq_same]
      calc |(x k) (j k) - c k| ≤ |(x k) (j k)| + |c k| := abs_sub _ _
        _ ≤ 1 / ((k : ℝ) + 1) + (1 - 1 / ((k : ℝ) + 1)) := by
            rw [abs_of_nonneg (hc_nonneg k)]
            dsimp [c]
            linarith [hj_le k x hxA]
        _ = 1 := by ring
    · change |(x k) i - (yRaw k) i| ≤ 1
      dsimp [yRaw]
      rw [C0DirectSum.single_eq_of_ne hik, sub_zero]
      exact hx_coord k i

private noncomputable def dyadicWeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

private lemma dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n := by
  dsimp [dyadicWeight]
  positivity

private lemma dyadicWeight_nonneg (n : ℕ) : 0 ≤ dyadicWeight n :=
  (dyadicWeight_pos n).le

private lemma summable_dyadicWeight : Summable dyadicWeight := by
  have h : dyadicWeight = fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
    ext n
    dsimp [dyadicWeight]
    rw [pow_succ']
  rw [h]
  exact summable_geometric_two.mul_left _

private lemma tsum_dyadicWeight : ∑' n : ℕ, dyadicWeight n = 1 := by
  have h : (fun n : ℕ ↦ dyadicWeight n) = fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
    ext n
    dsimp [dyadicWeight]
    rw [pow_succ']
  rw [h, summable_geometric_two.tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma sum_range_dyadicWeight (N : ℕ) :
    ∑ n ∈ Finset.range N, dyadicWeight n = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [dyadicWeight]
      rw [pow_succ]
      ring

private noncomputable def dyadicC0Dual : StrongDual ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :=
  have hterm (z : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) (j : ℕ) :
      ‖dyadicWeight j * z j‖ ≤ dyadicWeight j * ‖z‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm ▸ C0DirectSum.norm_apply_le_norm z j)
      (dyadicWeight_nonneg j)
  have hsumm (z : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) : Summable (fun j : ℕ ↦ dyadicWeight j * z j) :=
    Summable.of_norm_bounded (summable_dyadicWeight.mul_right ‖z‖) (hterm z)
  LinearMap.mkContinuous
    { toFun := fun z ↦ ∑' j : ℕ, dyadicWeight j * z j
      map_add' := fun z₁ z₂ ↦ by
        simp only [C0DirectSum.add_apply, mul_add]
        exact (hsumm z₁).tsum_add (hsumm z₂)
      map_smul' := fun r z ↦ by
        simp only [C0DirectSum.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : ∀ j : ℕ, dyadicWeight j * (r * z j) = r * (dyadicWeight j * z j) :=
          fun j ↦ by ring
        simp_rw [hmul, (hsumm z).tsum_mul_left] }
    1 fun z ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∑' j : ℕ, dyadicWeight j * z j‖
          ≤ ∑' j : ℕ, ‖dyadicWeight j * z j‖ := norm_tsum_le_tsum_norm (hsumm z).norm
        _ ≤ ∑' j : ℕ, dyadicWeight j * ‖z‖ :=
            (hsumm z).norm.tsum_le_tsum (hterm z) (summable_dyadicWeight.mul_right ‖z‖)
        _ = (∑' j : ℕ, dyadicWeight j) * ‖z‖ := summable_dyadicWeight.tsum_mul_right ‖z‖
        _ = ‖z‖ := by rw [tsum_dyadicWeight, one_mul]

private lemma dyadicC0Dual_apply (z : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) :
    dyadicC0Dual z = ∑' j : ℕ, dyadicWeight j * z j :=
  rfl

private lemma norm_dyadicC0Dual_le : ‖dyadicC0Dual‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [dyadicC0Dual_apply, one_mul]
  have hterm (j : ℕ) : ‖dyadicWeight j * z j‖ ≤ dyadicWeight j * ‖z‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm ▸ C0DirectSum.norm_apply_le_norm z j)
      (dyadicWeight_nonneg j)
  have hsumm : Summable (fun j : ℕ ↦ dyadicWeight j * z j) :=
    Summable.of_norm_bounded (summable_dyadicWeight.mul_right ‖z‖) hterm
  calc ‖∑' j : ℕ, dyadicWeight j * z j‖
      ≤ ∑' j : ℕ, ‖dyadicWeight j * z j‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' j : ℕ, dyadicWeight j * ‖z‖ :=
        hsumm.norm.tsum_le_tsum hterm (summable_dyadicWeight.mul_right ‖z‖)
    _ = (∑' j : ℕ, dyadicWeight j) * ‖z‖ := summable_dyadicWeight.tsum_mul_right ‖z‖
    _ = ‖z‖ := by rw [tsum_dyadicWeight, one_mul]

private noncomputable def doubleDyadicDual : StrongDual ℝ SQSpace :=
  have hterm (x : SQSpace) (k : ℕ) :
      ‖dyadicWeight k * dyadicC0Dual (x k)‖ ≤ dyadicWeight k * ‖x‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg k)]
    have hinner : |dyadicC0Dual (x k)| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (dyadicC0Dual.le_opNorm (x k)).trans
        ((mul_le_mul_of_nonneg_right norm_dyadicC0Dual_le (norm_nonneg _)).trans
          (by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k))
    exact mul_le_mul_of_nonneg_left hinner (dyadicWeight_nonneg k)
  have hsumm (x : SQSpace) : Summable (fun k : ℕ ↦ dyadicWeight k * dyadicC0Dual (x k)) :=
    Summable.of_norm_bounded (summable_dyadicWeight.mul_right ‖x‖) (hterm x)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ, dyadicWeight k * dyadicC0Dual (x k)
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, map_add, mul_add]
        exact (hsumm x).tsum_add (hsumm y)
      map_smul' := fun r x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        have hmul : ∀ k : ℕ, dyadicWeight k * (r * dyadicC0Dual (x k)) =
            r * (dyadicWeight k * dyadicC0Dual (x k)) := fun k ↦ by ring
        simp_rw [hmul, (hsumm x).tsum_mul_left] }
    1 fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∑' k : ℕ, dyadicWeight k * dyadicC0Dual (x k)‖
          ≤ ∑' k : ℕ, ‖dyadicWeight k * dyadicC0Dual (x k)‖ :=
            norm_tsum_le_tsum_norm (hsumm x).norm
        _ ≤ ∑' k : ℕ, dyadicWeight k * ‖x‖ :=
            (hsumm x).norm.tsum_le_tsum (hterm x) (summable_dyadicWeight.mul_right ‖x‖)
        _ = (∑' k : ℕ, dyadicWeight k) * ‖x‖ := summable_dyadicWeight.tsum_mul_right ‖x‖
        _ = ‖x‖ := by rw [tsum_dyadicWeight, one_mul]

private lemma doubleDyadicDual_apply (x : SQSpace) :
    doubleDyadicDual x = ∑' k : ℕ, dyadicWeight k * dyadicC0Dual (x k) :=
  rfl

private lemma norm_doubleDyadicDual : ‖doubleDyadicDual‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [doubleDyadicDual_apply, one_mul]
    have hterm (k : ℕ) : ‖dyadicWeight k * dyadicC0Dual (x k)‖ ≤ dyadicWeight k * ‖x‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg k)]
      have hinner : |dyadicC0Dual (x k)| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (dyadicC0Dual.le_opNorm (x k)).trans
          ((mul_le_mul_of_nonneg_right norm_dyadicC0Dual_le (norm_nonneg _)).trans
            (by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x k))
      exact mul_le_mul_of_nonneg_left hinner (dyadicWeight_nonneg k)
    have hsumm : Summable (fun k : ℕ ↦ dyadicWeight k * dyadicC0Dual (x k)) :=
      Summable.of_norm_bounded (summable_dyadicWeight.mul_right ‖x‖) hterm
    calc ‖∑' k : ℕ, dyadicWeight k * dyadicC0Dual (x k)‖
        ≤ ∑' k : ℕ, ‖dyadicWeight k * dyadicC0Dual (x k)‖ := norm_tsum_le_tsum_norm hsumm.norm
      _ ≤ ∑' k : ℕ, dyadicWeight k * ‖x‖ :=
          hsumm.norm.tsum_le_tsum hterm (summable_dyadicWeight.mul_right ‖x‖)
      _ = (∑' k : ℕ, dyadicWeight k) * ‖x‖ := summable_dyadicWeight.tsum_mul_right ‖x‖
      _ = ‖x‖ := by rw [tsum_dyadicWeight, one_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let uN : C0DirectSum ℝ (fun _ : ℕ ↦ ℝ) :=
    ∑ j ∈ Finset.range N, C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) j (1 : ℝ)
  have huN_norm : ‖uN‖ ≤ 1 := by
    refine (C0DirectSum.norm_le_iff zero_le_one).2 fun m ↦ ?_
    dsimp [uN]
    rw [C0DirectSum.sum_apply]
    by_cases hm : m ∈ Finset.range N
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        exact C0DirectSum.single_eq_of_ne (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) (Ne.symm hjm) (1 : ℝ)
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero fun j hj ↦
          C0DirectSum.single_eq_of_ne (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ)
            (fun h : m = j ↦ hm (h ▸ hj)) (1 : ℝ)]
      simp
  let xN : SQSpace := ⟨fun _ ↦ uN, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; exact huN_norm⟩⟩
  have hxN_norm : ‖xN‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ huN_norm
  have huN_eval : dyadicC0Dual uN = 1 - (1 / 2 : ℝ) ^ N := by
    dsimp [uN]
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range N,
        dyadicC0Dual (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) j (1 : ℝ)) =
          dyadicWeight j := by
      intro j _
      rw [dyadicC0Dual_apply]
      have hsingle : ∀ m : ℕ,
          dyadicWeight m * (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) j (1 : ℝ)) m =
            if m = j then dyadicWeight j else 0 := fun m ↦ by
        by_cases hmj : m = j
        · subst hmj; simp
        · simp [hmj, C0DirectSum.single_eq_of_ne (𝕜 := ℝ) (X := fun _ : ℕ ↦ ℝ) hmj]
      simp_rw [hsingle, tsum_ite_eq]
    rw [Finset.sum_congr rfl hterm, sum_range_dyadicWeight]
  have hxN_eval : doubleDyadicDual xN = 1 - (1 / 2 : ℝ) ^ N := by
    rw [doubleDyadicDual_apply]
    change ∑' k : ℕ, dyadicWeight k * dyadicC0Dual uN = 1 - (1 / 2 : ℝ) ^ N
    rw [summable_dyadicWeight.tsum_mul_right, tsum_dyadicWeight, one_mul, huN_eval]
  have hle : doubleDyadicDual xN ≤ ‖doubleDyadicDual‖ :=
    (Real.le_norm_self _).trans ((doubleDyadicDual.le_opNorm xN).trans
      (mul_le_of_le_one_right (norm_nonneg _) hxN_norm))
  linarith

private lemma sqSpace_not_hasTransfiniteASSD2P : ¬ HasTransfiniteASSD2P SQSpace ℵ₀ := by
  intro hassd
  let A : Set (StrongDual ℝ SQSpace) := {doubleDyadicDual}
  have hA : A ⊆ Metric.sphere 0 1 := by
    rintro _ rfl
    exact mem_sphere_zero_iff_norm.mpr norm_doubleDyadicDual
  have hAcard : #A < ℵ₀ :=
    Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_singleton doubleDyadicDual)
  obtain ⟨B, y, hBsph, hBnorms, hySph, hBySph⟩ := hassd A hA hAcard
  have hy0 : y = 0 := by
    ext k j
    rw [lp.coeFn_zero, Pi.zero_apply, C0DirectSum.zero_apply, ← norm_eq_zero, Real.norm_eq_abs]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
    rw [zero_add]
    let δ' : ℝ := min δ (1 / 2)
    have hδ' : 0 < δ' := lt_min hδ (by norm_num)
    have hδ'_lt : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let ckj : ℝ := dyadicWeight k * dyadicWeight j
    have hckj_pos : 0 < ckj := mul_pos (dyadicWeight_pos k) (dyadicWeight_pos j)
    have hckj_le : ckj ≤ 1 := by
      dsimp [ckj, dyadicWeight]
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith)
    let r : ℝ := 1 - δ' * ckj
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp [r]; nlinarith
      · dsimp [r]; linarith [mul_pos hδ' hckj_pos]
    obtain ⟨x, hxB, hrx⟩ := hBnorms r hr_mem doubleDyadicDual (mem_singleton _)
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hBsph hxB)
    have hx_coord : ∀ (k' j' : ℕ), |(x k') j'| ≤ 1 := fun k' j' ↦ by
      rw [← Real.norm_eq_abs]
      exact (C0DirectSum.norm_apply_le_norm (x k') j').trans
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero x k').trans hx_norm.le)
    have hinner_summ : ∀ k' : ℕ, Summable (fun j' : ℕ ↦ dyadicWeight j' * (1 - (x k') j')) := by
      intro k'
      refine Summable.of_norm_bounded (summable_dyadicWeight.mul_right 2) fun j' ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg j')]
      have hbd : |1 - (x k') j'| ≤ 2 := by
        have := abs_le.mp (hx_coord k' j')
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul_of_nonneg_left hbd (dyadicWeight_nonneg j')
    have hinner_nonneg : ∀ k' j' : ℕ, 0 ≤ dyadicWeight j' * (1 - (x k') j') := fun k' j' ↦
      mul_nonneg (dyadicWeight_nonneg j') (sub_nonneg.mpr (le_abs_self _ |>.trans (hx_coord k' j')))
    have hinner_eq : ∀ k' : ℕ,
        1 - dyadicC0Dual (x k') = ∑' j' : ℕ, dyadicWeight j' * (1 - (x k') j') := by
      intro k'
      have hx_summ : Summable (fun j' : ℕ ↦ dyadicWeight j' * (x k') j') := by
        refine Summable.of_norm_bounded (summable_dyadicWeight.mul_right 1) fun j' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg j')]
        exact mul_le_mul_of_nonneg_left (hx_coord k' j') (dyadicWeight_nonneg j')
      have hsub_eq : (fun j' : ℕ ↦ dyadicWeight j' * (1 - (x k') j')) =
          fun j' ↦ dyadicWeight j' - dyadicWeight j' * (x k') j' := by
        ext j'; ring
      rw [hsub_eq, summable_dyadicWeight.tsum_sub hx_summ, tsum_dyadicWeight, dyadicC0Dual_apply]
    have hxk_le1 : ∀ k' : ℕ, |dyadicC0Dual (x k')| ≤ 1 := fun k' ↦ by
      rw [← Real.norm_eq_abs]
      have hkx : ‖x k'‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero x k').trans hx_norm.le
      exact (dyadicC0Dual.le_opNorm (x k')).trans
        ((mul_le_mul_of_nonneg_right norm_dyadicC0Dual_le (norm_nonneg _)).trans
          (by rw [one_mul]; exact hkx))
    have houter_summ : Summable (fun k' : ℕ ↦ dyadicWeight k' * (1 - dyadicC0Dual (x k'))) := by
      refine Summable.of_norm_bounded (summable_dyadicWeight.mul_right 2) fun k' ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg k')]
      have hbd : |1 - dyadicC0Dual (x k')| ≤ 2 := by
        have := abs_le.mp (hxk_le1 k')
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul_of_nonneg_left hbd (dyadicWeight_nonneg k')
    have houter_nonneg : ∀ k' : ℕ, 0 ≤ dyadicWeight k' * (1 - dyadicC0Dual (x k')) := fun k' ↦ by
      rw [hinner_eq k']
      exact mul_nonneg (dyadicWeight_nonneg k') (tsum_nonneg (hinner_nonneg k'))
    have houter_eq :
        1 - doubleDyadicDual x = ∑' k' : ℕ, dyadicWeight k' * (1 - dyadicC0Dual (x k')) := by
      have hx_summ : Summable (fun k' : ℕ ↦ dyadicWeight k' * dyadicC0Dual (x k')) := by
        refine Summable.of_norm_bounded (summable_dyadicWeight.mul_right 1) fun k' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dyadicWeight_nonneg k')]
        exact mul_le_mul_of_nonneg_left (hxk_le1 k') (dyadicWeight_nonneg k')
      have hsub_eq : (fun k' : ℕ ↦ dyadicWeight k' * (1 - dyadicC0Dual (x k'))) =
          fun k' ↦ dyadicWeight k' - dyadicWeight k' * dyadicC0Dual (x k') := by
        ext k'; ring
      rw [hsub_eq, summable_dyadicWeight.tsum_sub hx_summ, tsum_dyadicWeight,
        doubleDyadicDual_apply]
    have hterm_le : ckj * (1 - (x k) j) ≤ δ' * ckj := by
      have h1 : dyadicWeight j * (1 - (x k) j) ≤ 1 - dyadicC0Dual (x k) := by
        rw [hinner_eq k]
        exact (hinner_summ k).le_tsum j fun j' _ ↦ hinner_nonneg k j'
      have h2 : dyadicWeight k * (dyadicWeight j * (1 - (x k) j)) ≤
          dyadicWeight k * (1 - dyadicC0Dual (x k)) :=
        mul_le_mul_of_nonneg_left h1 (dyadicWeight_nonneg k)
      have h3 : dyadicWeight k * (1 - dyadicC0Dual (x k)) ≤ 1 - doubleDyadicDual x := by
        rw [houter_eq]
        exact houter_summ.le_tsum k fun k' _ ↦ houter_nonneg k'
      have h4 : 1 - doubleDyadicDual x ≤ δ' * ckj := by dsimp [r] at hrx; linarith
      dsimp [ckj]
      linarith
    have hxkj : 1 - δ' ≤ (x k) j := by
      have h1 : 1 - (x k) j ≤ δ' := le_of_mul_le_mul_left (by simpa [mul_comm] using hterm_le)
        hckj_pos
      linarith
    have hadd_norm : ‖x + y‖ = 1 := mem_sphere_zero_iff_norm.mp (hBySph x hxB).1
    have hsub_norm : ‖x - y‖ = 1 := mem_sphere_zero_iff_norm.mp (hBySph x hxB).2
    have hadd_le : |(x k) j + (y k) j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖(x k) j + (y k) j‖ = ‖((x + y) k) j‖ := rfl
        _ ≤ ‖(x + y) k‖ := C0DirectSum.norm_apply_le_norm _ j
        _ ≤ ‖x + y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x + y) k
        _ = 1 := hadd_norm
    have hsub_le : |(x k) j - (y k) j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖(x k) j - (y k) j‖ = ‖((x - y) k) j‖ := rfl
        _ ≤ ‖(x - y) k‖ := C0DirectSum.norm_apply_le_norm _ j
        _ ≤ ‖x - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) k
        _ = 1 := hsub_norm
    have hadd_upper : (x k) j + (y k) j ≤ 1 := (abs_le.mp hadd_le).2
    have hsub_upper : (x k) j - (y k) j ≤ 1 := (abs_le.mp hsub_le).2
    have hy_abs : |(y k) j| ≤ δ' := by
      rw [abs_le]
      constructor <;> linarith
    exact hy_abs.trans (min_le_left _ _)
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hySph
  rw [hy0, norm_zero] at hy1
  norm_num at hy1

/-- Section 1 Figure 1 (`\label{section: introduction}`, `main.tex:75, 102, 104–122`) states
$\mathrm{SQ}_\kappa \implies \mathrm{1\text{-}ASSD2P}_\kappa$ for every infinite cardinal
$\kappa$, which fails at $\kappa = \aleph_0$: the infinite-dimensional real Banach space
$\ell_\infty(\mathbb{N}, c_0(\mathbb{N}))$ satisfies $\mathrm{SQ}_{\aleph_0}$ yet fails
$\mathrm{1\text{-}ASSD2P}_{\aleph_0}$. -/
theorem sq_aleph0_not_imp_assd2p_aleph0 :
    let X := lp (fun _ : ℕ ↦ C0DirectSum ℝ (fun _ : ℕ ↦ ℝ)) ∞
    CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
      IsTransfiniteSQ X ℵ₀ ∧ ¬ HasTransfiniteASSD2P X ℵ₀ :=
  ⟨inferInstance, sqSpace_not_finiteDimensional,
    sqSpace_isTransfiniteSQ, sqSpace_not_hasTransfiniteASSD2P⟩

end Papers.arxiv_2302_14414
