module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17574.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Symmetry Conditions, Quasi-Symmetry, and Interior-Ball Convergence

This module formalizes the Definition 1 equivalence remark (`main.tex:195`), Remark 2
(`\label{quasisym}`, `main.tex:393-434`), and Remark 3 (`\label{ball}`, `main.tex:499-572`) of
Borodin and Kopecká (*Convergence of remote projections onto convex sets*, `arXiv:2312.17574`):

* `isQuasiSymmetric_iff_exists_radius`, `isUniformlyQuasiSymmetric_iff_exists_radius`:
  equivalence of `∀ r > 0` and `∃ r > 0` in Definition 1 (`main.tex:195`).
* `remark_quasisym`: equivalence of weak internal points and quasi-symmetry for closed convex sets
  in a real Banach space (Remark 2, `\label{quasisym}`).
* `remark_ball_norm_converges`, `remark_ball_limit_mem_and_rate`: norm convergence for arbitrary
  projection sequences and convergence rate when `∑ t_n^2 = ∞` under a common interior ball
  (Remark 3, `\label{ball}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Definition 1 Equivalence (`main.tex:195`) -/

private lemma neg_smul_mem_of_radius_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hconv : Convex ℝ C) (h0 : (0 : X) ∈ C) {r₀ θ₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hC : ∀ x ∈ C ∩ Metric.closedBall 0 r₀, -θ₀ • x ∈ C)
    {x : X} (hx : x ∈ C ∩ Metric.closedBall 0 r) : -(θ₀ * min 1 (r₀ / r)) • x ∈ C := by
  set s : ℝ := min 1 (r₀ / r)
  have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hr₀ hr)
  have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hsx_C : s • x ∈ C := by
    have h1 : (1 - s) • (0 : X) + s • x ∈ C :=
      hconv h0 hx.1 (by linarith [min_le_left 1 (r₀ / r)]) hs_pos.le (by ring)
    simpa using h1
  have hsx_B : s • x ∈ Metric.closedBall (0 : X) r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
    calc s * ‖x‖ ≤ (r₀ / r) * r :=
          mul_le_mul (min_le_right _ _) hnorm (norm_nonneg x) (div_pos hr₀ hr).le
      _ = r₀ := div_mul_cancel₀ r₀ hr.ne'
  simpa [neg_smul, smul_smul, mul_assoc] using hC (s • x) ⟨hsx_C, hsx_B⟩

/-- For a convex set `C` containing `0` in a real normed space, quasi-symmetry (`∀ r > 0`) is
equivalent to the existence of a single radius `r > 0` (`main.tex:195`). -/
theorem isQuasiSymmetric_iff_exists_radius {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hconv : Convex ℝ C) (h0 : (0 : X) ∈ C) :
    IsQuasiSymmetric C ↔
      ∃ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ C ∩ Metric.closedBall 0 r, -θ • x ∈ C := by
  rw [isQuasiSymmetric_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩, fun ⟨r₀, hr₀, θ₀, hθ₀, hC⟩ ↦
    ⟨h0, fun r hr ↦ ⟨θ₀ * min 1 (r₀ / r), ⟨mul_pos hθ₀.1 (lt_min zero_lt_one (div_pos hr₀ hr)),
      by nlinarith only [hθ₀.1, hθ₀.2, lt_min zero_lt_one (div_pos hr₀ hr),
        min_le_left 1 (r₀ / r)]⟩, fun _ hx ↦ neg_smul_mem_of_radius_scale hconv h0 hr₀ hr hC hx⟩⟩⟩

/-- For a family of convex sets `{C_α}` all containing `0`, uniform quasi-symmetry (`∀ r > 0`)
is equivalent to the existence of a single radius `r > 0` (`main.tex:195`). -/
theorem isUniformlyQuasiSymmetric_iff_exists_radius {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Type*} {C : Ω → Set X}
    (hconv : ∀ α, Convex ℝ (C α)) (h0 : ∀ α, (0 : X) ∈ C α) :
    IsUniformlyQuasiSymmetric C ↔
      ∃ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ α, ∀ x ∈ C α ∩ Metric.closedBall 0 r, -θ • x ∈ C α := by
  rw [isUniformlyQuasiSymmetric_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨1, zero_lt_one, h 1 zero_lt_one⟩, fun ⟨r₀, hr₀, θ₀, hθ₀, hC⟩ ↦
    ⟨h0, fun r hr ↦ ⟨θ₀ * min 1 (r₀ / r), ⟨mul_pos hθ₀.1 (lt_min zero_lt_one (div_pos hr₀ hr)),
      by nlinarith only [hθ₀.1, hθ₀.2, lt_min zero_lt_one (div_pos hr₀ hr),
        min_le_left 1 (r₀ / r)]⟩,
      fun α _ hx ↦ neg_smul_mem_of_radius_scale (hconv α) (h0 α) hr₀ hr (hC α) hx⟩⟩⟩

/-! ### 2. Remark 2 (`\label{quasisym}`, `main.tex:393-434`) -/

private lemma convex_closed_tsum_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hcl : IsClosed C) (hconv : Convex ℝ C) (h0 : (0 : X) ∈ C)
    {w : ℕ → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hw_sum : Summable w) (hw_le : ∑' n, w n ≤ 1)
    {f : ℕ → X} (hf : ∀ n, f n ∈ C) (hs : Summable (fun n ↦ w n • f n)) :
    (∑' n, w n • f n) ∈ C := by
  refine hcl.mem_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  set S : ℝ := ∑ n ∈ Finset.range N, w n
  have hS_le : S ≤ 1 := (hw_sum.sum_le_tsum (Finset.range N) (fun n _ ↦ hw0 n)).trans hw_le
  let w' : Fin (N + 1) → ℝ := fun i ↦ if h : i.val < N then w i.val else 1 - S
  let f' : Fin (N + 1) → X := fun i ↦ if h : i.val < N then f i.val else 0
  have hcomb := hconv.sum_mem (w := w') (z := f') (t := Finset.univ)
    (fun i _ ↦ by
      dsimp only [w']; split_ifs
      · exact hw0 _
      · linarith)
    (by
      rw [Fin.sum_univ_castSucc]
      simp only [w', Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      rw [Fin.sum_univ_eq_sum_range w N]; ring)
    (fun i _ ↦ by
      dsimp only [f']; split_ifs
      · exact hf _
      · exact h0)
  have heq : ∑ i : Fin (N + 1), w' i • f' i = ∑ n ∈ Finset.range N, w n • f n := by
    rw [Fin.sum_univ_castSucc]
    simp only [w', f', Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
      smul_zero, add_zero]
    exact Fin.sum_univ_eq_sum_range (fun n ↦ w n • f n) N
  rwa [heq] at hcomb

private lemma isClosed_image_sub {X : Type*} [NormedAddCommGroup X] {C : Set X}
    (hcl : IsClosed C) (a : X) : IsClosed ((fun x ↦ x - a) '' C) := by
  have heq : (fun x ↦ x - a) '' C = (fun y ↦ y + a) ⁻¹' C := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx, fun hy ↦ ⟨y + a, hy, by abel⟩⟩
  rw [heq]; exact hcl.preimage (continuous_id.add continuous_const)

private lemma convex_image_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hconv : Convex ℝ C) (a : X) : Convex ℝ ((fun x ↦ x - a) '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, hconv hx hy hs ht hst, ?_⟩
  dsimp only; have h1 : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
  rw [smul_sub, smul_sub]
  calc s • x + t • y - a = s • x + t • y - (s • a + t • a) := by rw [h1]
    _ = s • x - s • a + (t • y - t • a) := by abel

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
  ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 2 : ℝ)).congr fun n ↦ by simp [pow_succ']

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    rw [← tsum_mul_left]; congr 1; ext n; simp [pow_succ']
  rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma remark_quasisym_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {C' : Set X} (hC'_cl : IsClosed C') (hC'_conv : Convex ℝ C')
    (h0 : (0 : X) ∈ C') {e : ℕ → X} (he_C : ∀ n, e n ∈ C') (he_norm : ∀ n, ‖e n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hneg_ev : -(δ • ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • e n) ∈ C') (k : ℕ) :
    -((δ * (1 / 2 : ℝ) ^ (k + 1)) / (1 + δ * (1 - (1 / 2 : ℝ) ^ (k + 1)))) • e k ∈ C' := by
  set ev : X := ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • e n
  set pk : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  have hpk_le : pk ≤ 1 / 2 := by
    dsimp only [pk]; rw [pow_succ]
    nlinarith only [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  set c : ℝ := 1 - pk
  have hc_pos : 0 < c := by linarith
  set D : ℝ := 1 + δ * c
  have hD_pos : 0 < D := by nlinarith only [hδ, hc_pos]
  let w_drop : ℕ → ℝ := fun n ↦ if n = k then 0 else (1 / 2 : ℝ) ^ (n + 1)
  have hw_nn : ∀ n, 0 ≤ w_drop n := fun n ↦ by
    dsimp only [w_drop]; split_ifs <;> positivity
  have hw_sum : Summable w_drop := Summable.of_nonneg_of_le hw_nn (fun n ↦ by
    dsimp only [w_drop]; split_ifs
    · positivity
    · exact le_rfl) summable_half_pow_succ
  have hw_tsum : ∑' n, w_drop n = c := by
    have hadd := (hasSum_ite_eq k pk).summable.tsum_add hw_sum
    have hsum_eq : ∑' n, ((if n = k then pk else (0 : ℝ)) + w_drop n) = 1 := by
      rw [← tsum_half_pow_succ]
      refine tsum_congr fun n ↦ ?_
      dsimp only [w_drop]
      split_ifs with h
      · rw [add_zero, h]
      · rw [zero_add]
    rw [hsum_eq, tsum_ite_eq] at hadd; linarith
  let s_drop : ℕ → X := fun n ↦ w_drop n • e n
  have hs_drop_sum : Summable s_drop := Summable.of_norm_bounded hw_sum fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hw_nn n)]; nlinarith only [he_norm n, hw_nn n]
  have hs_drop_tsum : ∑' n, s_drop n = ev - pk • e k := by
    have hadd := (hasSum_ite_eq k (pk • e k)).summable.tsum_add hs_drop_sum
    have hsplit : ∀ n, (if n = k then pk • e k else (0 : X)) + s_drop n =
        ((1 / 2 : ℝ) ^ (n + 1)) • e n := fun n ↦ by
      dsimp only [s_drop, w_drop]
      split_ifs with h
      · rw [zero_smul, add_zero, h]
      · rw [zero_add]
    have htsum_eq : ∑' n, ((if n = k then pk • e k else (0 : X)) + s_drop n) = ev :=
      tsum_congr hsplit
    rw [htsum_eq, tsum_ite_eq] at hadd
    exact eq_sub_of_add_eq' hadd.symm
  have hy_mem : c⁻¹ • ∑' n, s_drop n ∈ C' := by
    have hsmul_sum : Summable (fun n ↦ (c⁻¹ * w_drop n) • e n) :=
      (hs_drop_sum.const_smul c⁻¹).congr fun n ↦ by simp only [s_drop, smul_smul]
    have h1 : (∑' n, (c⁻¹ * w_drop n) • e n) ∈ C' :=
      convex_closed_tsum_mem hC'_cl hC'_conv h0 (w := fun n ↦ c⁻¹ * w_drop n)
        (fun n ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hw_nn n)) (hw_sum.mul_left c⁻¹)
        (by rw [tsum_mul_left, hw_tsum, inv_mul_cancel₀ hc_pos.ne']) he_C hsmul_sum
    have htsum_smul : c⁻¹ • ∑' n, s_drop n = ∑' n, (c⁻¹ * w_drop n) • e n := by
      rw [← hs_drop_sum.tsum_const_smul c⁻¹]
      exact tsum_congr fun n ↦ by simp only [s_drop, smul_smul]
    rw [htsum_smul]
    exact h1
  have hcomb : (1 / D) • -(δ • ev) + ((δ * c) / D) • (c⁻¹ • ∑' n, s_drop n) ∈ C' :=
    hC'_conv hneg_ev hy_mem (a := 1 / D) (b := (δ * c) / D)
      (by positivity) (by positivity) (by dsimp only [D]; field_simp [hD_pos.ne'])
  rw [hs_drop_tsum] at hcomb
  have hsimp : (1 / D) • -(δ • ev) + ((δ * c) / D) • (c⁻¹ • (ev - pk • e k)) =
      -((δ * pk) / D) • e k := by
    have hcoef1 : (δ * c) / D * c⁻¹ = δ / D := by field_simp [hc_pos.ne', hD_pos.ne']
    have hcoef2 : (1 / D) * δ = δ / D := by ring
    have hcoef3 : (δ / D) * pk = (δ * pk) / D := by ring
    rw [smul_neg, smul_smul, smul_smul, hcoef1, smul_sub, smul_smul, hcoef2, hcoef3, neg_smul]
    abel
  rwa [hsimp] at hcomb

/-- **Remark 2 (`\label{quasisym}`, `main.tex:393-434`)**: For a closed convex set `C` in a real
Banach space `X`, a point `a ∈ X` is a weak internal point of `C` if and only if `C` is
quasi-symmetric with respect to `a`. -/
theorem remark_quasisym {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {C : Set X} (hclosed : IsClosed C) (hconv : Convex ℝ C) (a : X) :
    IsWeakInternalPoint C a ↔ IsQuasiSymmetricAt C a := by
  let C' : Set X := (fun x ↦ x - a) '' C
  have hC'_cl : IsClosed C' := isClosed_image_sub hclosed a
  have hC'_conv : Convex ℝ C' := convex_image_sub hconv a
  have hwip_iff : IsWeakInternalPoint C a ↔ IsWeakInternalPoint C' 0 := by
    simp only [isWeakInternalPoint_iff, C', Set.mem_image]
    refine ⟨fun ⟨ha, h⟩ ↦ ⟨⟨a, ha, sub_self a⟩, fun _ ⟨x, hx, hx'⟩ ↦ ?_⟩,
      fun ⟨⟨x₀, hx₀, hx₀0⟩, h⟩ ↦ ⟨sub_eq_zero.mp hx₀0 ▸ hx₀, fun x hx ↦ ?_⟩⟩
    · subst hx'; obtain ⟨δ, hδ, hmem⟩ := h x hx
      refine ⟨δ, hδ, a - δ • (x - a), hmem, ?_⟩; simp only [zero_sub, sub_zero]; abel
    · obtain ⟨δ, hδ, y, hy, hyeq⟩ := h (x - a) ⟨x, hx, rfl⟩
      have h1 : y - a = -(δ • (x - a)) := by simpa using hyeq
      have heq : a - δ • (x - a) = y := by rw [sub_eq_add_neg, ← h1]; abel
      exact ⟨δ, hδ, heq ▸ hy⟩
  rw [hwip_iff, isQuasiSymmetricAt_iff]
  change IsWeakInternalPoint C' 0 ↔ IsQuasiSymmetric C'
  constructor
  · intro hwip; rw [isWeakInternalPoint_iff] at hwip
    have h0 : (0 : X) ∈ C' := hwip.1
    by_contra hnot; rw [isQuasiSymmetric_iff_exists_radius hC'_conv h0] at hnot; push Not at hnot
    choose e he_mem he_not using fun n : ℕ ↦ hnot 1 zero_lt_one ((1 : ℝ) / 3 ^ (n + 1))
      ⟨by positivity, (div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.one_le_pow (n + 1) 3 (by omega))⟩
    have he_norm : ∀ n, ‖e n‖ ≤ 1 := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (he_mem n).2
    have hs_sum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) • e n) :=
      Summable.of_norm_bounded summable_half_pow_succ fun n ↦ by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        rw [norm_smul, Real.norm_of_nonneg hpos.le]; nlinarith only [he_norm n, hpos]
    set ev : X := ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • e n
    obtain ⟨δ, hδ, hneg_ev⟩ := hwip.2 ev (convex_closed_tsum_mem hC'_cl hC'_conv h0
      (fun _ ↦ by positivity) summable_half_pow_succ tsum_half_pow_succ.le
      (fun n ↦ (he_mem n).1) hs_sum)
    have hneg_ev' : -(δ • ev) ∈ C' := by simpa using hneg_ev
    obtain ⟨k, hk⟩ := eventually_atTop.mp (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2)).comp (tendsto_add_atTop_nat 1)) ((1 + δ) / δ))
    set pk : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hpk_pos : 0 < pk := by positivity
    have hD_pos : 0 < 1 + δ * (1 - pk) := by
      have : pk ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [hδ, this]
    have hcoef_ge : (1 : ℝ) / 3 ^ (k + 1) ≤ (δ * pk) / (1 + δ * (1 - pk)) := by
      have h1 : (1 + δ) / δ ≤ (3 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1) := by
        simpa [div_pow] using hk k le_rfl
      rw [div_le_div_iff₀ hδ (by positivity)] at h1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hle_delta : 1 + δ * (1 - pk) ≤ 1 + δ := by nlinarith only [hδ, hpk_pos]
      have h3 : (1 + δ * (1 - pk)) * (2 : ℝ) ^ (k + 1) ≤ δ * (3 : ℝ) ^ (k + 1) := by
        nlinarith only [h1, hle_delta, h2pos]
      have hpk_mul : pk * (2 : ℝ) ^ (k + 1) = 1 := by
        dsimp only [pk]; rw [← mul_pow]; norm_num
      have h4 : (1 + δ * (1 - pk)) * (2 : ℝ) ^ (k + 1) ≤
          (δ * pk * (3 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1) := by
        calc (1 + δ * (1 - pk)) * (2 : ℝ) ^ (k + 1)
            ≤ δ * (3 : ℝ) ^ (k + 1) := h3
          _ = (δ * pk * (3 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1) := by
              linear_combination -(δ * (3 : ℝ) ^ (k + 1) * hpk_mul)
      rw [div_le_div_iff₀ (by positivity) hD_pos, one_mul]
      exact le_of_mul_le_mul_right h4 h2pos
    set c : ℝ := (δ * pk) / (1 + δ * (1 - pk))
    have hc_pos : 0 < c := by positivity
    set t : ℝ := ((1 : ℝ) / 3 ^ (k + 1)) / c
    have hscaled : (1 - t) • (0 : X) + t • (-c • e k) ∈ C' :=
      hC'_conv h0 (remark_quasisym_step hC'_cl hC'_conv h0 (fun n ↦ (he_mem n).1) he_norm hδ
        hneg_ev' k) (by linarith [(div_le_one hc_pos).mpr hcoef_ge]) (by positivity) (by ring)
    exact he_not k <| by
      rwa [show (1 - t) • (0 : X) + t • (-c • e k) = -((1 : ℝ) / 3 ^ (k + 1)) • e k by
        rw [smul_zero, zero_add, neg_smul, smul_neg, smul_smul, neg_smul]
        congr 2; exact div_mul_cancel₀ _ hc_pos.ne'] at hscaled
  · intro hqs; rw [isQuasiSymmetric_iff] at hqs; rw [isWeakInternalPoint_iff]
    refine ⟨hqs.1, fun x hx ↦ ?_⟩
    obtain ⟨θ, hθ, hmem⟩ := hqs.2 (max 1 ‖x‖) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact ⟨θ, hθ.1, by simpa [neg_smul] using hmem x ⟨hx, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _⟩⟩

/-! ### 3. Remark 3 (`\label{ball}`, `main.tex:499-572`) -/

/-- **Remark 3(a) (`\label{ball}`, `main.tex:502`)**: If all closed convex sets `C_β` contain a
common closed ball `B(a, r)` with `r > 0`, then every remote projection sequence (for any
sequence `t_n`) converges in norm. -/
theorem remark_ball_norm_converges
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {C : Ω → Set H} {a : H} {r : ℝ} (hr : 0 < r)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hball : ∀ β, Metric.closedBall a r ⊆ C β)
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α) :
    ∃ w : H, Tendsto x atTop (𝓝 w) := by
  classical
  have hne : ∀ β, (C β).Nonempty := fun β ↦ ⟨a, hball β (Metric.mem_closedBall_self hr.le)⟩
  let C' : Ω → Set H := fun β ↦ (fun z ↦ z - a) '' C β
  let x' : ℕ → H := fun n ↦ x n - a
  have hcl' : ∀ β, IsClosed (C' β) := fun β ↦ isClosed_image_sub (hclosed β) a
  have hconv' : ∀ β, Convex ℝ (C' β) := fun β ↦ convex_image_sub (hconv β) a
  have hball' : ∀ β, Metric.closedBall (0 : H) r ⊆ C' β := fun β z hz ↦
    ⟨z + a, hball β (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz), by simp⟩
  have hne' : ∀ β, (C' β).Nonempty := fun β ↦ ⟨0, hball' β (Metric.mem_closedBall_self hr.le)⟩
  have hrem' := isRemoteProjectionSeq_iff.mp (hrem.translate hclosed hconv hne a)
  have hstep : ∀ n : ℕ, 2 * r * ‖x' n - x' (n + 1)‖ ≤ ‖x' n‖ ^ 2 - ‖x' (n + 1)‖ ^ 2 := fun n ↦ by
    set y : H := x' n - x' (n + 1)
    let z : H := if y = 0 then 0 else (r / ‖y‖) • y
    have hz_mem : z ∈ C' (α n) := hball' (α n) <| by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [z]; split_ifs with hy
      · rw [norm_zero]; exact hr.le
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg y)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
    have hproj : ⟪y, z - x' (n + 1)⟫_ℝ ≤ 0 := by
      dsimp only [y, x']
      rw [(hrem'.2 n).1]
      exact convexProjection_inner_le_zero (hne' (α n)) (hcl' (α n)) (hconv' (α n)) (x n - a) hz_mem
    have hyz : ⟪y, z⟫_ℝ = r * ‖y‖ := by
      dsimp only [z]; split_ifs with hy
      · simp [hy]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr hy]
    have hnorm_sq : ‖x' n‖ ^ 2 = ‖x' (n + 1)‖ ^ 2 + 2 * ⟪y, x' (n + 1)⟫_ℝ + ‖y‖ ^ 2 := by
      conv_lhs => rw [show x' n = x' (n + 1) + y by dsimp only [y]; abel]
      rw [norm_add_sq_real, real_inner_comm (x' (n + 1)) y]
    rw [inner_sub_right, hyz] at hproj; nlinarith only [hproj, hnorm_sq, sq_nonneg ‖y‖]
  have hsum_scaled : Summable (fun n ↦ 2 * r * ‖x' n - x' (n + 1)‖) := by
    refine summable_of_sum_range_le (c := ‖x₀ - a‖ ^ 2)
      (fun n ↦ mul_nonneg (by positivity) (norm_nonneg _)) fun N ↦ ?_
    have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M, (2 * r * ‖x' n - x' (n + 1)‖) ≤
        ‖x' 0‖ ^ 2 - ‖x' M‖ ^ 2 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ]; linarith [hstep M]
    have hN := htel N; rw [show x' 0 = x₀ - a from hrem'.1] at hN; linarith [sq_nonneg ‖x' N‖]
  exact cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist <|
    (hsum_scaled.mul_left (2 * r)⁻¹).congr fun n ↦ by
      rw [inv_mul_cancel_left₀ (by positivity), dist_eq_norm]; congr 1; dsimp only [x']; abel

/-- **Remark 3(b) (`\label{ball}`, `main.tex:503-506`)**: Under the hypotheses of Remark 3(a)
together with `t_n ∈ [0, 1]` and `∑ t_n^2 = ∞`, the norm limit `w` belongs to `⋂_β C_β`, the
sequence is stationary if `x₀ ∈ ⋂_β C_β`, and whenever `r ≤ ‖x₀ - a‖` (in particular whenever
`x₀ ∉ ⋂_β C_β`) the convergence rate `(\ref{rate})` holds. -/
theorem remark_ball_limit_mem_and_rate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} {C : Ω → Set H} {a : H} {r : ℝ} (hr : 0 < r)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hball : ∀ β, Metric.closedBall a r ⊆ C β)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun n ↦ t n ^ 2))
    {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    {w : H} (hw : Tendsto x atTop (𝓝 w)) :
    w ∈ (⋂ β, C β) ∧
    (x₀ ∈ (⋂ β, C β) → (∀ n, x n = x₀) ∧ w = x₀) ∧
    (r ≤ ‖x₀ - a‖ →
      (∀ k, 0 ≤ 1 - t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) ∧
      ∀ n : ℕ, ‖x n - w‖ ≤ 2 * ‖x₀ - a‖ *
        ∏ k ∈ Finset.range n, Real.sqrt (1 - t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2)) := by
  have hrem_unp := isRemoteProjectionSeq_iff.mp hrem
  have ha_mem : a ∈ ⋂ β, C β :=
    Set.mem_iInter.mpr fun β ↦ hball β (Metric.mem_closedBall_self hr.le)
  have hne : ∀ β, (C β).Nonempty := fun β ↦ ⟨a, Set.mem_iInter.mp ha_mem β⟩
  let K : Set H := ⋂ β, C β
  have hKcl : IsClosed K := isClosed_iInter hclosed
  have hKconv : Convex ℝ K := convex_iInter hconv
  have hKne : K.Nonempty := ⟨a, ha_mem⟩
  let d : ℕ → ℝ := fun n ↦ ⨆ β : Ω, Metric.infDist (x n) (C β)
  have hbdd := fun n ↦ bddAbove_range_infDist_of_mem_iInter ha_mem (x n)
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ Metric.infDist_nonneg.trans (le_ciSup (hbdd n) (α 0))
  have hw_mem : w ∈ K := Set.mem_iInter.mpr fun β₀ ↦ by
    by_contra hw_not
    set δ : ℝ := Metric.infDist w (C β₀)
    have hδ_pos : 0 < δ := lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm fun h0 ↦ hw_not (((hclosed β₀).mem_iff_infDist_zero (hne β₀)).mpr h0))
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      ((Metric.continuous_infDist_pt (C β₀)).continuousAt.tendsto.comp hw).eventually
        (Ici_mem_nhds (by linarith : δ / 2 < δ))
    have htail : Summable (fun k ↦ (δ / 2) ^ 2 * t (k + N) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
        have h1 : δ / 2 ≤ d (k + N) :=
          (hN (k + N) (Nat.le_add_left N k)).trans (le_ciSup (hbdd (k + N)) β₀)
        have h2 : t (k + N) * (δ / 2) ≤ ‖x (k + N) - x (k + N + 1)‖ := by
          rw [hrem.norm_step_eq_infDist hclosed hconv hne (k + N)]
          exact (mul_le_mul_of_nonneg_left h1 (ht (k + N)).1).trans (hrem_unp.2 (k + N)).2
        have hsq := pow_le_pow_left₀ (mul_nonneg (ht (k + N)).1 (by linarith)) h2 2
        linarith [show (t (k + N) * (δ / 2)) ^ 2 = (δ / 2) ^ 2 * t (k + N) ^ 2 by ring])
        ((summable_nat_add_iff N).mpr (hrem.summable_step_norm_sq hclosed hconv ha_mem))
    exact hdiv ((summable_nat_add_iff N).mp <|
      (htail.mul_left ((δ / 2) ^ 2)⁻¹).congr fun k ↦ by rw [inv_mul_cancel_left₀ (by positivity)])
  have hstat : x₀ ∈ K → (∀ n, x n = x₀) ∧ w = x₀ := fun hx₀ ↦ by
    have hconst : ∀ n, x n = x₀ := fun n ↦ by
      induction n with
      | zero => exact hrem_unp.1
      | succ n ih =>
        rw [(hrem_unp.2 n).1, ih]
        exact convexProjection_eq_self_of_mem (hne (α n)) (hclosed (α n)) (hconv (α n))
          (Set.mem_iInter.mp hx₀ (α n))
    exact ⟨hconst, tendsto_nhds_unique (hw.congr hconst) tendsto_const_nhds⟩
  refine ⟨hw_mem, hstat, fun hr_le ↦ ?_⟩
  have hx₀a_pos : 0 < ‖x₀ - a‖ := lt_of_lt_of_le hr hr_le
  have hfac_nn : ∀ k, 0 ≤ 1 - t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2 := fun k ↦ by
    have ht2 : t k ^ 2 ≤ 1 := by nlinarith only [(ht k).1, (ht k).2]
    have hr2 : r ^ 2 ≤ ‖x₀ - a‖ ^ 2 := by nlinarith only [hr, hr_le]
    have hdiv_le : t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith only [ht2, hr2, sq_nonneg (t k), sq_nonneg r])
    linarith
  refine ⟨hfac_nn, fun n ↦ ?_⟩
  have hest_dist : ∀ m : ℕ, ‖x m - w‖ ≤ 2 * Metric.infDist (x m) K := fun m ↦ by
    set b : H := convexProjection K (x m)
    have hwb_le : ‖w - b‖ ≤ ‖x m - b‖ := le_of_tendsto (hw.sub_const b).norm
      (eventually_atTop.mpr ⟨m, fun k hk ↦
        hrem.antitone_norm_sub hclosed hconv (convexProjection_mem hKne hKcl hKconv (x m)) hk⟩)
    have htri := norm_sub_le_norm_sub_add_norm_sub (x m) b w
    rw [norm_sub_rev b w] at htri
    linarith [infDist_eq_norm_sub_convexProjection hKne hKcl hKconv (x m)]
  have hdn_ge : ∀ m : ℕ, r * Metric.infDist (x m) K ≤ ‖x₀ - a‖ * d m := fun m ↦ by
    have hdm_nn := hd_nn m; have hden_pos : 0 < d m + r := by linarith
    set u : H := (d m / (d m + r)) • a + (r / (d m + r)) • x m
    have hu_K : u ∈ K := Set.mem_iInter.mpr fun β ↦ by
      by_cases hdm0 : d m = 0
      · have hdist0 : Metric.infDist (x m) (C β) = 0 :=
          le_antisymm ((le_ciSup (hbdd m) β).trans hdm0.le) Metric.infDist_nonneg
        have hu_eq : u = x m := by
          dsimp only [u]; rw [hdm0, zero_div, zero_smul, zero_add, zero_add, div_self hr.ne',
            one_smul]
        exact hu_eq ▸ ((hclosed β).mem_iff_infDist_zero (hne β)).mpr hdist0
      · have hdm_pos : 0 < d m := lt_of_le_of_ne hdm_nn (Ne.symm hdm0)
        set p : H := convexProjection (C β) (x m)
        have hp_dist : ‖x m - p‖ ≤ d m := by
          rw [← infDist_eq_norm_sub_convexProjection (hne β) (hclosed β) (hconv β)]
          exact le_ciSup (hbdd m) β
        set q : H := a + (r / d m) • (x m - p)
        have hq_mem : q ∈ C β := hball β <| by
          rw [Metric.mem_closedBall, dist_eq_norm, show q - a = (r / d m) • (x m - p) by
              dsimp only [q]; abel,
            norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hdm_pos.le)]
          exact (mul_le_mul_of_nonneg_left hp_dist (div_nonneg hr.le hdm_pos.le)).trans
            (by rw [div_mul_cancel₀ r hdm_pos.ne'])
        have hu_eq : (r / (d m + r)) • p + (d m / (d m + r)) • q = u := by
          dsimp only [q, u]; rw [smul_add, smul_smul, smul_sub,
            show d m / (d m + r) * (r / d m) = r / (d m + r) by
              field_simp [hdm_pos.ne', hden_pos.ne']]; abel
        rw [← hu_eq]
        exact hconv β (convexProjection_mem (hne β) (hclosed β) (hconv β) (x m)) hq_mem
          (div_nonneg hr.le hden_pos.le) (div_nonneg hdm_nn hden_pos.le)
          (by field_simp [hden_pos.ne']; ring)
    have hdist_u : Metric.infDist (x m) K ≤ (d m / (d m + r)) * ‖x m - a‖ :=
      (Metric.infDist_le_dist_of_mem hu_K).trans <| by
        rw [dist_eq_norm, show x m - u = (d m / (d m + r)) • (x m - a) by
            dsimp only [u]; rw [show (d m / (d m + r)) • (x m - a) =
              (1 - r / (d m + r)) • x m - (d m / (d m + r)) • a by
              rw [show (1 : ℝ) - r / (d m + r) = d m / (d m + r) by
                field_simp [hden_pos.ne']; ring, smul_sub], sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (div_nonneg hdm_nn hden_pos.le)]
    have hmul : (d m + r) * Metric.infDist (x m) K ≤ d m * ‖x m - a‖ := by
      have h1 := mul_le_mul_of_nonneg_left hdist_u hden_pos.le
      rwa [show (d m + r) * ((d m / (d m + r)) * ‖x m - a‖) = d m * ‖x m - a‖ by
        field_simp [hden_pos.ne']] at h1
    have hnorm_le : ‖x m - a‖ ≤ ‖x₀ - a‖ := by
      simpa [hrem_unp.1] using hrem.antitone_norm_sub hclosed hconv ha_mem (Nat.zero_le m)
    nlinarith only [hmul, hnorm_le, hdm_nn, Metric.infDist_nonneg (x := x m) (s := K)]
  have hcontract : ∀ m : ℕ, Metric.infDist (x (m + 1)) K ≤
      Metric.infDist (x m) K * Real.sqrt (1 - t m ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) := fun m ↦ by
    set b : H := convexProjection K (x m)
    have hbK : b ∈ K := convexProjection_mem hKne hKcl hKconv (x m)
    have hb_step := norm_convexProjection_sub_sq_add_sq_le (hne (α m)) (hclosed (α m))
      (hconv (α m)) (x m) (Set.mem_iInter.mp hbK (α m))
    rw [← (hrem_unp.2 m).1,
      ← infDist_eq_norm_sub_convexProjection hKne hKcl hKconv (x m)] at hb_step
    have hdist_succ : Metric.infDist (x (m + 1)) K ^ 2 ≤ ‖x (m + 1) - b‖ ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg
        (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hbK) 2
    have hstep_sq : (t m * d m) ^ 2 ≤ ‖x m - x (m + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (ht m).1 (hd_nn m))
        (by rw [hrem.norm_step_eq_infDist hclosed hconv hne m]; exact (hrem_unp.2 m).2) 2
    have hdm_sq : (r / ‖x₀ - a‖ * Metric.infDist (x m) K) ^ 2 ≤ d m ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (div_nonneg hr.le hx₀a_pos.le) Metric.infDist_nonneg)
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hx₀a_pos]; linarith [hdn_ge m]) 2
    have hsq_le : Metric.infDist (x (m + 1)) K ^ 2 ≤
        Metric.infDist (x m) K ^ 2 * (1 - t m ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) := by
      have hdm_sq' : r ^ 2 / ‖x₀ - a‖ ^ 2 * Metric.infDist (x m) K ^ 2 ≤ d m ^ 2 := by
        rw [show (r / ‖x₀ - a‖ * Metric.infDist (x m) K) ^ 2 =
          r ^ 2 / ‖x₀ - a‖ ^ 2 * Metric.infDist (x m) K ^ 2 by ring] at hdm_sq
        exact hdm_sq
      have h2 := mul_le_mul_of_nonneg_left hdm_sq' (sq_nonneg (t m))
      linarith [show (t m * d m) ^ 2 = t m ^ 2 * d m ^ 2 by ring,
        show Metric.infDist (x m) K ^ 2 * (1 - t m ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) =
          Metric.infDist (x m) K ^ 2 -
            t m ^ 2 * (r ^ 2 / ‖x₀ - a‖ ^ 2 * Metric.infDist (x m) K ^ 2) by ring]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq Metric.infDist_nonneg] at hsqrt
  have hind : ∀ m : ℕ, Metric.infDist (x m) K ≤
      Metric.infDist x₀ K *
        ∏ k ∈ Finset.range m, Real.sqrt (1 - t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) := fun m ↦ by
    induction m with
    | zero => simp [hrem_unp.1]
    | succ m ih =>
      rw [Finset.prod_range_succ, ← mul_assoc]
      exact (hcontract m).trans (mul_le_mul_of_nonneg_right ih (Real.sqrt_nonneg _))
  have hdist0 : Metric.infDist x₀ K ≤ ‖x₀ - a‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ha_mem
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range n, Real.sqrt (1 - t k ^ 2 * r ^ 2 / ‖x₀ - a‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  nlinarith only [hest_dist n, hind n, hdist0, hprod_nn]

end Papers.arxiv_2312_17574
end
end
