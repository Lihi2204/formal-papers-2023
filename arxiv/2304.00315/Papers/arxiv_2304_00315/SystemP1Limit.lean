module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2304_00315.GammaConv
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey
import Papers.arxiv_2304_00315.SystemP1
import Papers.arxiv_2304_00315.ViscosityLimit
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Limiting Eigenvalues, Eigenfunctions, and Viscosity Equations for System $(P_p^1)$

Proves Theorem 3 (`\label{thm3}`), Proposition `visc`, and Theorem 4 (`\label{thm4}`) for
system $(P_p^1)$ in `arXiv:2304.00315` under standard Lean axioms.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Section 1: Asymptotic Helpers and Theorem 3 -/

private theorem memC0_sub {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    MemC0 Ω (fun x ↦ u x - v x) :=
  (memC0_iff ..).mpr ⟨((memC0_iff ..).mp hu).1.sub ((memC0_iff ..).mp hv).1,
    fun x hx ↦ by rw [((memC0_iff ..).mp hu).2 x hx, ((memC0_iff ..).mp hv).2 x hx, sub_self]⟩

private theorem memC0Holder_smul {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) {u : Rn N → ℝ}
    (hu : MemC0Holder Ω σ u) : MemC0Holder Ω σ (fun x ↦ c * u x) ∧
      holderSeminorm σ (fun x ↦ c * u x) ≤ c * holderSeminorm σ u := by
  obtain ⟨huC, huH⟩ := (memC0Holder_iff ..).mp hu
  obtain ⟨hH, hle⟩ := holderSeminorm_le_of_bound hσ (mul_nonneg hc (holderSeminorm_nonneg σ u))
    (fun x y ↦ by rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]; exact
      mul_le_mul_of_nonneg_left (abs_sub_le_holderSeminorm hσ huH x y) hc)
  rw [memC0_iff] at huC
  exact ⟨(memC0Holder_iff ..).mpr ⟨(memC0_iff ..).mpr
    ⟨continuous_const.mul huC.1, fun x hx ↦ by rw [huC.2 x hx, mul_zero]⟩, hH⟩, hle⟩

private theorem tendsto_eval_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {W : ℕ → Rn N → ℝ} {wInf : Rn N → ℝ} (hWC : ∀ᶠ m in atTop, MemC0 Ω (W m))
    (hwInf : MemC0 Ω wInf) (hWunif : Tendsto (fun m ↦ supNorm fun x ↦ W m x - wInf x) atTop (𝓝 0))
    {z : ℕ → Rn N} {z₀ : Rn N} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun m ↦ W m (z m)) atTop (𝓝 (wInf z₀)) := by
  have hdiff : Tendsto (fun m ↦ W m (z m) - wInf (z m)) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hWC.mono fun m hm ↦ by
        simpa [Real.norm_eq_abs] using abs_le_supNorm_of_memC0 hΩb (memC0_sub hm hwInf) (z m))
      hWunif)
  simpa using hdiff.add (((memC0_iff ..).mp hwInf).1.continuousAt.tendsto.comp hz)

private theorem tendsto_self_rpow_one_div : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / x)) atTop (𝓝 1) :=
  (show Tendsto (fun x : ℝ ↦ Real.exp (Real.log x / x)) atTop (𝓝 1) by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp
      (by simpa [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)).congr'
    (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ by
      dsimp only; rw [Real.rpow_def_of_pos hx, mul_one_div])

private theorem tendsto_beta_div {s : ℝ} {α β : ℝ → ℝ} {θ : ℝ}
    (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n ↦ β (p n) / p n) atTop (𝓝 (1 - θ)) := by
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  refine (tendsto_const_nhds.sub (hE.2.2.2.comp hp)).congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 0))] with n hn
  have hsum := (hE.2.2.1 (p n) ((le_max_left _ _).trans_lt hn)).2.2
  dsimp only [Function.comp_def]
  rw [show β (p n) = p n - α (p n) by linarith, sub_div,
    div_self ((le_max_right _ _).trans_lt hn).ne']

private theorem memXstpStar_of_memSp {s t p : ℝ} {α β : ℝ → ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (hβ : 0 < β p) (hsp : MemSp Ω s t p α β x₀ u v) : MemXstpStar Ω s t p α x₀ u v := by
  obtain ⟨hx, hden⟩ := (memSp_iff ..).mp hsp
  exact (memXstpStar_iff ..).mpr ⟨hx, mul_ne_zero
    (fun h0 ↦ by rw [denomP1_apply, h0, zero_mul] at hden; exact zero_ne_one hden)
    (fun h0 ↦ by rw [denomP1_apply, h0, abs_zero, Real.zero_rpow hβ.ne', mul_zero] at hden
                 exact zero_ne_one hden)⟩

private theorem memXstInfStar_of_memSInf {s t θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {x₀ : Rn N}
    {u v : Rn N → ℝ} (hS : MemSInf Ω s t θ x₀ u v) : MemXstInfStar Ω s t x₀ u v := by
  obtain ⟨hx, hnorm⟩ := (memSInf_iff ..).mp hS
  exact (memXstInfStar_iff ..).mpr ⟨hx,
    fun h0 ↦ by rw [h0, Real.zero_rpow hθ0.ne', zero_mul] at hnorm; exact zero_ne_one hnorm,
    fun h0 ↦ by
      rw [h0, abs_zero, Real.zero_rpow (sub_pos.mpr hθ1).ne', mul_zero] at hnorm
      exact zero_ne_one hnorm⟩

private theorem Qstp_nonneg {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} {x₀ : Rn N} {u v : Rn N → ℝ} :
    0 ≤ Qstp Ω s t p α β x₀ u v := by
  rw [Qstp_apply, denomP1_apply]
  exact div_nonneg (add_nonneg
    (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _))
    (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)))
    (mul_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))

private theorem GInf_nonneg {s t θ : ℝ} {x₀ : Rn N} {u v : Rn N → ℝ} : 0 ≤ GInf s t θ x₀ u v := by
  rw [GInf_apply]; exact div_nonneg (le_max_of_le_left (holderSeminorm_nonneg _ _))
    (mul_nonneg (Real.rpow_nonneg (supNorm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

private theorem memSInf_and_lambda1Inf_le_of_FInf_le {s t θ B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hB : 0 ≤ B) {x₀ : Rn N} {u v : Rn N → ℝ} (hF : FInf Ω s t θ x₀ u v ≤ ENNReal.ofReal B) :
    MemSInf Ω s t θ x₀ u v ∧ Lambda1Inf Ω s t θ x₀ ≤ GInf s t θ x₀ u v ∧
      GInf s t θ x₀ u v ≤ B := by
  have hS : MemSInf Ω s t θ x₀ u v := by
    by_contra hnot
    rw [FInf_of_not_memSInf hnot] at hF
    exact absurd hF ENNReal.ofReal_lt_top.not_ge
  rw [FInf_of_memSInf hS] at hF; refine ⟨hS, ?_, (ENNReal.ofReal_le_ofReal_iff hB).mp hF⟩
  rw [Lambda1Inf_def]; exact csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact GInf_nonneg⟩
    ⟨u, v, memXstInfStar_of_memSInf hθ0 hθ1 hS, rfl⟩

private theorem exists_memSInf_eq_lambda1Inf [NeZero N] (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    ∃ u₀ v₀ : Rn N → ℝ, MemSInf Ω s t θ x₀ u₀ v₀ ∧
      GInf s t θ x₀ u₀ v₀ = Lambda1Inf Ω s t θ x₀ := by
  have ht0 := hs0.trans_le hst; have hs1 := hst.trans_lt ht1
  have hR := inradius_pos hΩo hΩb hΩne; have hd₀ := distBoundary_pos_of_mem hΩo hΩb hx₀
  obtain ⟨xStar, -, hxStar_eq⟩ := exists_incenter hΩo hΩb hΩne; let L := Lambda1Inf Ω s t θ x₀
  have hL_eq := lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀
  have hL : 0 < L := by dsimp [L]; rw [hL_eq]; positivity
  let w := coneFun xStar (inradius Ω) s; let z := coneFun x₀ (distBoundary Ω x₀) t
  have hwH := memC0Holder_coneFun hs0 hs1.le (ball_subset_of_le_distBoundary hxStar_eq.ge)
  have hzH := memC0Holder_coneFun ht0 ht1.le (ball_subset_of_le_distBoundary (Ω := Ω) (x :=
    x₀) le_rfl)
  have hnorm1 : supNorm (fun x ↦ L * w x) ^ θ * |L * z x₀| ^ (1 - θ) = 1 := by
    rw [supNorm_smul L (bddAbove_range_abs_of_memC0 hΩb ((memC0Holder_iff ..).mp hwH).1),
      abs_of_pos hL, supNorm_coneFun hR hs0, show |L * z x₀| = L * distBoundary Ω x₀ ^ t by
        dsimp [z]; rw [coneFun_center hd₀, abs_of_pos (by positivity)],
      Real.mul_rpow hL.le (Real.rpow_nonneg hR.le _), Real.mul_rpow hL.le
        (Real.rpow_nonneg hd₀.le _), ← Real.rpow_mul hR.le, ← Real.rpow_mul hd₀.le,
      mul_comm t (1 - θ), show (L ^ θ * inradius Ω ^ (s * θ)) * (L ^ (1 - θ) *
        distBoundary Ω x₀ ^ ((1 - θ) * t)) = (L ^ θ * L ^ (1 - θ)) * (inradius Ω ^ (s * θ) *
        distBoundary Ω x₀ ^ ((1 - θ) * t)) by ring, ← Real.rpow_add hL, add_sub_cancel,
      Real.rpow_one]
    dsimp [L]; rw [hL_eq, one_div_mul_cancel (by positivity)]
  have hwS := memC0Holder_smul hs0 hL.le hwH; have hzS := memC0Holder_smul ht0 hL.le hzH
  have hS : MemSInf Ω s t θ x₀ (fun x ↦ L * w x) (fun x ↦ L * z x) :=
    (memSInf_iff ..).mpr ⟨(memXstInf_iff ..).mpr ⟨hwS.1, hzS.1⟩, hnorm1⟩
  refine ⟨_, _, hS, le_antisymm ?_ ?_⟩
  · rw [GInf_apply, hnorm1, div_one]; exact max_le
      (hwS.2.trans_eq (by rw [holderSeminorm_coneFun hR hs0 hs1.le, mul_one]))
      (hzS.2.trans_eq (by rw [holderSeminorm_coneFun hd₀ ht0 ht1.le, mul_one]))
  · nth_rw 1 [Lambda1Inf_def]; exact csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact GInf_nonneg⟩
      ⟨_, _, memXstInfStar_of_memSInf hθ0 hθ1 hS, rfl⟩

private theorem extract_limit_of_memSp_bdd [NeZero N] (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {s t θ M : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} {q : ℕ → ℝ}
    (hq : Tendsto q atTop atTop) {U V : ℕ → Rn N → ℝ}
    (hsp : ∀ᶠ n in atTop, MemSp Ω s t (q n) α β x₀ (U n) (V n))
    (hnn : ∀ᶠ n in atTop, ∀ x, 0 ≤ U n x ∧ 0 ≤ V n x)
    (hbdd : ∀ᶠ n in atTop, (Qstp Ω s t (q n) α β x₀ (U n) (V n)) ^ ((1 : ℝ) / q n) ≤ M) :
    ∃ (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono g ∧ MemC0 Ω uInf ∧ MemC0 Ω vInf ∧
      Tendsto (fun k ↦ supNorm fun x ↦ U (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ V (g k) x - vInf x) atTop (𝓝 0) ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧ FInf Ω s t θ x₀ uInf vInf ≤
        liminf (fun k ↦ Fp Ω s t (q (g k)) α β x₀ (U (g k)) (V (g k))) atTop := by
  have ht0 := hs0.trans_le hst; have hs1 := hst.trans_lt ht1; let p₀ : ℝ := max ((N : ℝ) / s + 1) 2
  have hp₀ : (N : ℝ) / s < p₀ := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hp₀t : (N : ℝ) / t < p₀ := (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt
    hp₀
  obtain ⟨N₀, hN₀⟩ :=
    ((hq.eventually (eventually_ge_atTop p₀)).and (((tendsto_self_rpow_one_div.comp
      hq).eventually (gt_mem_nhds one_lt_two)).and (hsp.and (hnn.and hbdd)))).exists_forall_of_atTop
  let sh : ℕ → ℕ := fun k ↦ N₀ + k
  have hM0 : 0 ≤ M := by obtain ⟨hq0, _, _, _, hb⟩ := hN₀ N₀ le_rfl; exact (Real.rpow_nonneg
    (Qstp_nonneg (zero_lt_two.trans_le ((le_max_right _ _).trans hq0))) _).trans hb
  have hgag : ∀ k, gagliardoReal s (q (sh k)) (U (sh k)) ≤ 2 * M ∧
      gagliardoReal t (q (sh k)) (V (sh k)) ≤ 2 * M := fun k ↦ by
    obtain ⟨hqk, hqr, hspk, _, hbk⟩ := hN₀ (sh k) (Nat.le_add_right N₀ k)
    have hq0 : 0 < q (sh k) := zero_lt_two.trans_le ((le_max_right _ _).trans hqk)
    have hQ0 := Qstp_nonneg (Ω := Ω) (s := s) (t := t) (α := α) (β := β) (x₀ := x₀)
      (u := U (sh k)) (v := V (sh k)) hq0
    have hq_eq : (1 / q (sh k)) * gagliardoReal s (q (sh k)) (U (sh k)) ^ q (sh k) +
        (1 / q (sh k)) * gagliardoReal t (q (sh k)) (V (sh k)) ^ q (sh k) ≤ M ^ q (sh k) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hQ0 _) hbk hq0.le
      rw [← Real.rpow_mul hQ0, one_div_mul_cancel hq0.ne', Real.rpow_one] at h1
      rwa [Qstp_apply, ((memSp_iff ..).mp hspk).2, div_one] at h1
    have hle : ∀ {a : ℝ}, 0 ≤ a → (1 / q (sh k)) * a ^ q (sh k) ≤ M ^ q (sh k) → a ≤ 2 * M :=
      fun {a} ha h ↦ by
        have hap := (mul_le_mul_of_nonneg_left h hq0.le).trans_eq' (by rw [← mul_assoc,
          mul_one_div_cancel hq0.ne', one_mul])
        have hr : (a ^ q (sh k)) ^ ((1 : ℝ) / q (sh k)) ≤ 2 * M :=
          (Real.rpow_le_rpow (Real.rpow_nonneg ha _) hap (one_div_nonneg.mpr hq0.le)).trans (by
            rw [Real.mul_rpow hq0.le (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0,
              mul_one_div_cancel hq0.ne',
                Real.rpow_one]; exact mul_le_mul_of_nonneg_right hqr.le hM0)
        rwa [← Real.rpow_mul ha, mul_one_div_cancel hq0.ne', Real.rpow_one] at hr
    have hna := mul_nonneg (one_div_nonneg.mpr hq0.le) (Real.rpow_nonneg (gagliardoReal_nonneg s
      (q (sh k)) (U (sh k))) (q (sh k)))
    have hnb := mul_nonneg (one_div_nonneg.mpr hq0.le) (Real.rpow_nonneg (gagliardoReal_nonneg t
      (q (sh k)) (V (sh k))) (q (sh k)))
    exact ⟨hle (gagliardoReal_nonneg _ _ _) (by linarith), hle (gagliardoReal_nonneg _ _ _)
      (by linarith)⟩
  have hU := fun k ↦ ((memXstp_iff ..).mp ((memSp_iff ..).mp (hN₀ (sh k)
    (Nat.le_add_right _ _)).2.2.1).1).1
  have hV := fun k ↦ ((memXstp_iff ..).mp ((memSp_iff ..).mp (hN₀ (sh k)
    (Nat.le_add_right _ _)).2.2.1).1).2
  obtain ⟨uInf, φ₁, hφ₁, huInf, _, hu_unif⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb hs0 hs1
    hp₀ (fun k ↦ (hN₀ (sh k) (Nat.le_add_right _ _)).1) hU (fun k ↦ (hgag k).1)
  obtain ⟨vInf, φ₂, hφ₂, hvInf, _, hv_unif⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb ht0 ht1
    hp₀t (fun m ↦ (hN₀ (sh (φ₁ m)) (Nat.le_add_right _ _)).1) (fun m ↦ hV (φ₁ m))
    (fun m ↦ (hgag (φ₁ m)).2)
  let g : ℕ → ℕ := fun m ↦ sh (φ₁ (φ₂ m))
  have hu' : Tendsto (fun m ↦ supNorm fun x ↦ U (g m) x - uInf x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, g] using hu_unif.comp hφ₂.tendsto_atTop
  have hv' : Tendsto (fun m ↦ supNorm fun x ↦ V (g m) x - vInf x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, g] using hv_unif
  have huC : ∀ m, MemC0 Ω (U (g m)) := fun m ↦ ((memW0sp_iff ..).mp (hU (φ₁ (φ₂ m)))).1
  have hvC : ∀ m, MemC0 Ω (V (g m)) := fun m ↦ ((memW0sp_iff ..).mp (hV (φ₁ (φ₂ m)))).1
  have hg_mono : StrictMono g := (show StrictMono sh from fun _ _ h ↦ Nat.add_lt_add_left h N₀).comp
    (hφ₁.comp hφ₂)
  exact ⟨g, uInf, vInf, hg_mono, huInf, hvInf, hu', hv', fun x ↦
    ⟨ge_of_tendsto (tendsto_eval_of_tendsto_supNorm hΩb (Eventually.of_forall huC) huInf hu'
        tendsto_const_nhds)
          (Eventually.of_forall fun m ↦ ((hN₀ (g m) (Nat.le_add_right _ _)).2.2.2.1 x).1),
     ge_of_tendsto (tendsto_eval_of_tendsto_supNorm hΩb (Eventually.of_forall hvC) hvInf hv'
        tendsto_const_nhds)
          (Eventually.of_forall fun m ↦ ((hN₀ (g m) (Nat.le_add_right _ _)).2.2.2.1 x).2)⟩,
    thm2_liminf hΩo hΩb hs0 hs1 ht0 ht1 hExp (hq.comp hg_mono.tendsto_atTop)
      huC hvC huInf hvInf hu' hv'⟩

private theorem exists_nonneg_memSp_lt {s t p B : ℝ} (hp1 : 1 < p) (hB : 0 < B) {α β : ℝ → ℝ}
    (hsum : α p + β p = p) {x₀ : Rn N} (hlam_lt : Lambda1 Ω s t p α β x₀ < B ^ p)
    (hne : {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧
      r = Qstp Ω s t p α β x₀ u v}.Nonempty) :
    ∃ u v : Rn N → ℝ, MemSp Ω s t p α β x₀ u v ∧ (∀ x, 0 ≤ u x ∧ 0 ≤ v x) ∧
      (Qstp Ω s t p α β x₀ u v) ^ ((1 : ℝ) / p) < B := by
  have hp0 := zero_lt_one.trans hp1; rw [Lambda1_def] at hlam_lt
  obtain ⟨_, ⟨w₁, w₂, hadm, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne hlam_lt
  obtain ⟨hw₁₂, hnz⟩ := (memXstpStar_iff ..).mp hadm; obtain ⟨hw₁, hw₂⟩ := (memXstp_iff ..).mp hw₁₂
  have hden_pos : 0 < denomP1 Ω p α β x₀ w₁ w₂ := by
    rw [denomP1_apply]; exact mul_pos (lt_of_le_of_ne (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) (left_ne_zero_of_mul hnz).symm)
      (Real.rpow_pos_of_pos (abs_pos.mpr (right_ne_zero_of_mul hnz)) _)
  let c : ℝ := denomP1 Ω p α β x₀ w₁ w₂ ^ (-(1 / p)); have hc : 0 < c := by positivity
  have hcp : c ^ p = (denomP1 Ω p α β x₀ w₁ w₂)⁻¹ := by
    dsimp only [c]; rw [← Real.rpow_mul hden_pos.le, neg_mul, one_div_mul_cancel hp0.ne',
      Real.rpow_neg_one]
  have hden_abs : denomP1 Ω p α β x₀ (fun x ↦ c * |w₁ x|) (fun x ↦ c * |w₂ x|) = 1 := by
    rw [denomP1_apply, show ∫ x in Ω, |(c * |w₁ x|)| ^ α p = c ^ α p * ∫ x in Ω, |w₁ x| ^ α p by
        rw [← integral_const_mul]; congr 1 with x
        rw [abs_mul, abs_of_pos hc, abs_abs, Real.mul_rpow hc.le (abs_nonneg _)],
      show |(c * |w₂ x₀|)| ^ β p = c ^ β p * |w₂ x₀| ^ β p by
        rw [abs_mul, abs_of_pos hc, abs_abs, Real.mul_rpow hc.le (abs_nonneg _)],
      show (c ^ α p * ∫ x in Ω, |w₁ x| ^ α p) * (c ^ β p * |w₂ x₀| ^ β p) =
        (c ^ α p * c ^ β p) * denomP1 Ω p α β x₀ w₁ w₂ by rw [denomP1_apply]; ring,
      ← Real.rpow_add hc, hsum, hcp, inv_mul_cancel₀ hden_pos.ne']
  have hq_le : Qstp Ω s t p α β x₀ (fun x ↦ c * |w₁ x|) (fun x ↦ c * |w₂ x|) ≤
      Qstp Ω s t p α β x₀ w₁ w₂ := by
    rw [Qstp_apply, Qstp_apply, hden_abs, div_one, gagliardoReal_smul hp0 c _, gagliardoReal_smul
      hp0 c _, abs_of_pos hc, Real.mul_rpow hc.le (gagliardoReal_nonneg _ _ _), Real.mul_rpow hc.le
      (gagliardoReal_nonneg _ _ _), show (1 / p) * (c ^ p * gagliardoReal s p (fun x ↦ |w₁ x|) ^ p)
      + (1 / p) * (c ^ p * gagliardoReal t p (fun x ↦ |w₂ x|) ^ p) = c ^ p * ((1 / p) *
      gagliardoReal s p (fun x ↦ |w₁ x|) ^ p + (1 / p) * gagliardoReal t p (fun x ↦ |w₂ x|) ^ p)
      by ring, hcp, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hu := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) (gagliardoReal_abs_le hp0
      ((memW0sp_iff ..).mp hw₁).2) hp0.le
    have hv := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) (gagliardoReal_abs_le hp0
      ((memW0sp_iff ..).mp hw₂).2) hp0.le
    gcongr
  refine ⟨_, _, (memSp_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨memW0sp_smul hp0 c (memW0sp_abs hp0 hw₁),
    memW0sp_smul hp0 c (memW0sp_abs hp0 hw₂)⟩, hden_abs⟩, fun _ ↦ ⟨mul_nonneg hc.le (abs_nonneg _),
    mul_nonneg hc.le (abs_nonneg _)⟩, ?_⟩
  have hqr := Real.rpow_lt_rpow (Qstp_nonneg (Ω := Ω) (s := s) (t := t) (α := α) (β := β)
    (x₀ := x₀) (u := fun x ↦ c * |w₁ x|) (v := fun x ↦ c * |w₂ x|) hp0) (hq_le.trans_lt hr_lt)
    (one_div_pos.mpr hp0)
  rwa [← Real.rpow_mul hB.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hqr

/-- Convergence of the $p_n$-th root of the principal eigenvalue:
$\Lambda_1(p_n)^{1/p_n} \to \Lambda_{1,\infty}$ as $p_n \to \infty$. -/
theorem lambda1_rpow_tendsto [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n ↦ (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n))
      atTop (𝓝 (Lambda1Inf Ω s t θ x₀)) := by
  have ht0 := hs0.trans_le hst; have hs1 := hst.trans_lt ht1
  have hE := (isExponentPair_iff N s α β θ).mp hExp; let L := Lambda1Inf Ω s t θ x₀
  obtain ⟨u₀, v₀, hSInf, hG₀⟩ := exists_memSInf_eq_lambda1Inf hΩo hΩb hΩne hs0 hst ht1 hE.1
    hE.2.1 hx₀
  have hL_pos : 0 < L := by
    dsimp [L]; rw [lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hE.1 hE.2.1 hx₀]
    have hR := inradius_pos hΩo hΩb hΩne; have hd := distBoundary_pos_of_mem hΩo hΩb hx₀; positivity
  obtain ⟨U, V, _, _, _, hF_limsup⟩ := thm2_limsup hΩo hΩb hs0 hs1 ht0 ht1 hExp hp
    ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).1).1
    ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).2).1
  rw [FInf_of_memSInf hSInf, hG₀] at hF_limsup
  have h_ub_ev : ∀ ε > 0, ∀ᶠ n in atTop, MemSp Ω s t (p n) α β x₀ (U n) (V n) ∧
      (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n) < L + ε := fun ε hε ↦ by
    have hev := Filter.eventually_lt_of_limsup_lt (hF_limsup.trans_lt (show
      ENNReal.ofReal L < ENNReal.ofReal (L + ε) from
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)))
    filter_upwards [hev, hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))] with n hFn hpn
    have hpn_ns := (le_max_left _ _).trans_lt hpn
    have hpn0 := zero_lt_one.trans ((le_max_right _ _).trans_lt hpn)
    have hsp : MemSp Ω s t (p n) α β x₀ (U n) (V n) := by
      by_contra hnot; rw [Fp_of_not_memSp hnot] at hFn; exact absurd hFn (not_lt_of_ge le_top)
    rw [Fp_of_memSp hsp] at hFn
    have hlam_le : Lambda1 Ω s t (p n) α β x₀ ≤ Qstp Ω s t (p n) α β x₀ (U n) (V n) := by
      rw [Lambda1_def]; exact csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact Qstp_nonneg hpn0⟩
        ⟨U n, V n, memXstpStar_of_memSp (zero_lt_one.trans (hE.2.2.1 (p n) hpn_ns).2.1) hsp, rfl⟩
    exact ⟨hsp, (Real.rpow_le_rpow (lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hpn_ns hx₀).le
      hlam_le (one_div_nonneg.mpr hpn0.le)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hFn)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have h_lb : ∀ᶠ n in atTop, L - ε < (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n) := by
    by_contra hnot; simp only [Filter.not_eventually, not_lt] at hnot
    have hfreq : ∃ᶠ n in atTop, (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n) ≤ L - ε / 2 ∧
        (N : ℝ) / s < p n ∧ 1 < p n ∧ MemSp Ω s t (p n) α β x₀ (U n) (V n) :=
      ((hnot.and_eventually ((hp.eventually (eventually_gt_atTop ((N : ℝ) / s))).and
        (hp.eventually (eventually_gt_atTop 1)))).and_eventually ((h_ub_ev 1 one_pos).mono
        fun _ h ↦ h.1)).mono fun _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1.trans (by linarith), h2, h3, h4⟩
    obtain ⟨φ, hφ_mono, hφ_spec⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hLε0 : 0 < L - ε / 2 := lt_of_lt_of_le (Real.rpow_pos_of_pos
      (lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp (hφ_spec 0).2.1 hx₀) _) (hφ_spec 0).1
    have hex_pair : ∀ k, ∃ Uk Vk : Rn N → ℝ, MemSp Ω s t (p (φ k)) α β x₀ Uk Vk ∧
        (∀ x, 0 ≤ Uk x ∧ 0 ≤ Vk x) ∧ (Qstp Ω s t (p (φ k)) α β x₀ Uk Vk) ^ ((1 : ℝ) / p (φ k)) <
        L - ε / 4 := fun k ↦ by
      have hpk_ns := (hφ_spec k).2.1; have hpk1 := (hφ_spec k).2.2.1
      have hpk0 := zero_lt_one.trans hpk1
      have hlam_pos := lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hpk_ns hx₀
      have hlam_lt : Lambda1 Ω s t (p (φ k)) α β x₀ < (L - ε / 4) ^ (p (φ k)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hlam_pos.le _) (hφ_spec k).1 hpk0.le
        rw [← Real.rpow_mul hlam_pos.le, one_div_mul_cancel hpk0.ne', Real.rpow_one] at h1
        exact h1.trans_lt (Real.rpow_lt_rpow hLε0.le (by linarith) hpk0)
      exact exists_nonneg_memSp_lt hpk1 (by linarith) (hE.2.2.1 _ hpk_ns).2.2 hlam_lt
        ⟨_, U (φ k), V (φ k), memXstpStar_of_memSp (zero_lt_one.trans (hE.2.2.1 _ hpk_ns).2.1)
          (hφ_spec k).2.2.2, rfl⟩
    choose Uk Vk hUV_sp hUV_nn hUV_lt using hex_pair
    obtain ⟨g, uInf, vInf, _, _, _, _, _, _, hliminf⟩ := extract_limit_of_memSp_bdd hΩo hΩb hs0 hst
      ht1 hExp (hp.comp hφ_mono.tendsto_atTop) (Eventually.of_forall hUV_sp)
      (Eventually.of_forall hUV_nn) (Eventually.of_forall fun k ↦ (hUV_lt k).le)
    have hF_le : FInf Ω s t θ x₀ uInf vInf ≤ ENNReal.ofReal (L - ε / 4) := hliminf.trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨m, hm1, hm2⟩ := (hb.and (Eventually.of_forall fun m ↦ (show Fp Ω s t
            (p (φ (g m))) α β x₀ (Uk (g m)) (Vk (g m)) ≤ ENNReal.ofReal (L - ε / 4) from by
          rw [Fp_of_memSp (hUV_sp (g m))]
          exact ENNReal.ofReal_le_ofReal (hUV_lt (g m)).le))).exists
        exact hm1.trans hm2)
    obtain ⟨_, h1, h2⟩ := memSInf_and_lambda1Inf_le_of_FInf_le hE.1 hE.2.1 (by linarith) hF_le
    linarith
  obtain ⟨N₀, hN₀⟩ := ((h_ub_ev ε hε).and h_lb).exists_forall_of_atTop
  exact ⟨N₀, fun n hn ↦ by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [(hN₀ n hn).1.2],
    by linarith [(hN₀ n hn).2]⟩⟩

/-- Repaired Theorem 3 (`\label{thm3}`, `main.tex:319-326`): convergence of
$\Lambda_1(p_n)^{1/p_n} \to \Lambda_{1,\infty}$ and uniform subsequence convergence of normalized
nonnegative minimizers $(u_n, v_n)$ to $(u_\infty, v_\infty) \in S_\infty$. -/
theorem thm3_repaired [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {u_n v_n : ℕ → Rn N → ℝ}
    (hsp : ∀ᶠ n in atTop, MemSp Ω s t (p n) α β x₀ (u_n n) (v_n n))
    (hmin : ∀ᶠ n in atTop, Qstp Ω s t (p n) α β x₀ (u_n n) (v_n n) = Lambda1 Ω s t (p n) α β x₀)
    (hnn : ∀ᶠ n in atTop, ∀ x, 0 ≤ u_n n x ∧ 0 ≤ v_n n x) :
    Tendsto (fun n ↦ (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n))
        atTop (𝓝 (Lambda1Inf Ω s t θ x₀)) ∧
      Lambda1Inf Ω s t θ x₀ = inradius Ω ^ (-s * θ) * distBoundary Ω x₀ ^ (-(1 - θ) * t) ∧
      ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ uInf vInf : Rn N → ℝ,
        Tendsto (fun k ↦ supNorm fun x ↦ u_n (g k) x - uInf x) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ supNorm fun x ↦ v_n (g k) x - vInf x) atTop (𝓝 0) ∧
        MemSInf Ω s t θ x₀ uInf vInf ∧ GInf s t θ x₀ uInf vInf = Lambda1Inf Ω s t θ x₀ ∧
        max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf Ω s t θ x₀ ∧
        (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧ supNorm uInf ^ θ * vInf x₀ ^ (1 - θ) = 1 ∧
        holderSeminorm s uInf ≤ Lambda1Inf Ω s t θ x₀ ∧
        holderSeminorm t vInf ≤ Lambda1Inf Ω s t θ x₀ ∧
        (∀ x, uInf x ≤ Lambda1Inf Ω s t θ x₀ * distBoundary Ω x ^ s) ∧
        (∀ x, vInf x ≤ Lambda1Inf Ω s t θ x₀ * distBoundary Ω x ^ t) := by
  have ht0 := hs0.trans_le hst; have hE := (isExponentPair_iff N s α β θ).mp hExp
  have hlam_lim := lambda1_rpow_tendsto hΩo hΩb hΩne hs0 hst ht1 hExp hx₀ hp
  have hL_eq : Lambda1Inf Ω s t θ x₀ =
      inradius Ω ^ (-s * θ) * distBoundary Ω x₀ ^ (-(1 - θ) * t) := by
    rw [lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hE.1 hE.2.1 hx₀, one_div, mul_inv,
      ← Real.rpow_neg (inradius_nonneg Ω), ← Real.rpow_neg (distBoundary_nonneg Ω x₀)]
    congr 2 <;> ring
  have hL_pos : 0 < Lambda1Inf Ω s t θ x₀ := by
    rw [hL_eq]; have hR := inradius_pos hΩo hΩb hΩne; have hd := distBoundary_pos_of_mem hΩo hΩb hx₀
    positivity
  obtain ⟨g, uInf, vInf, hg_mono, _, _, hu_unif, hv_unif, hnnInf, hliminf⟩ :=
    extract_limit_of_memSp_bdd hΩo hΩb hs0 hst ht1 hExp hp hsp hnn
      (by filter_upwards [hmin, hlam_lim.eventually (gt_mem_nhds (lt_add_one _))] with n hmn hlt
          rw [hmn]; exact hlt.le)
  have hF_lim : Tendsto (fun k ↦ Fp Ω s t (p (g k)) α β x₀ (u_n (g k)) (v_n (g k))) atTop
      (𝓝 (ENNReal.ofReal (Lambda1Inf Ω s t θ x₀))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlam_lim.comp
      hg_mono.tendsto_atTop)).congr' (by
        filter_upwards [hg_mono.tendsto_atTop.eventually hsp,
          hg_mono.tendsto_atTop.eventually hmin] with k hspk hmk
        dsimp only [Function.comp_def]; rw [Fp_of_memSp hspk, hmk])
  obtain ⟨hSInf, hL_le, hG_le⟩ := memSInf_and_lambda1Inf_le_of_FInf_le hE.1 hE.2.1 hL_pos.le
    (hliminf.trans_eq hF_lim.liminf_eq)
  have hG_eq := le_antisymm hG_le hL_le
  have hnorm1 : supNorm uInf ^ θ * vInf x₀ ^ (1 - θ) = 1 := by
    have h1 := ((memSInf_iff ..).mp hSInf).2; rwa [abs_of_nonneg (hnnInf x₀).2] at h1
  have hmax_eq : max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf Ω s t θ x₀ := by
    rwa [GInf_apply, ((memSInf_iff ..).mp hSInf).2, div_one] at hG_eq
  have hs_le := (le_max_left (holderSeminorm s uInf) (holderSeminorm t vInf)).trans_eq hmax_eq
  have ht_le := (le_max_right (holderSeminorm s uInf) (holderSeminorm t vInf)).trans_eq hmax_eq
  refine ⟨hlam_lim, hL_eq, g, hg_mono, uInf, vInf, hu_unif, hv_unif, hSInf, hG_eq, hmax_eq,
    hnnInf, hnorm1, hs_le, ht_le, fun x ↦ (abs_of_nonneg (hnnInf x).1).symm.trans_le
      ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb hs0
        ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).1 x).trans
        (mul_le_mul_of_nonneg_right hs_le (Real.rpow_nonneg (distBoundary_nonneg Ω x) _))),
    fun x ↦ (abs_of_nonneg (hnnInf x).2).symm.trans_le
      ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb ht0
        ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).2 x).trans
        (mul_le_mul_of_nonneg_right ht_le (Real.rpow_nonneg (distBoundary_nonneg Ω x) _)))⟩

/-- Specialization of Theorem 3 when $x_0$ is an incenter of $\Omega$. -/
theorem thm3_of_incenter [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    (hx₀_eq : distBoundary Ω x₀ = inradius Ω) :
    Lambda1Inf Ω s t θ x₀ = inradius Ω ^ (-(s * θ + (1 - θ) * t)) := by
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  rw [lemma_prop1_of_incenter hΩo hΩb hΩne hs0 hst ht1 hE.1 hE.2.1 hx₀ hx₀_eq, one_div,
    Real.rpow_neg (inradius_nonneg Ω)]

/-- End-to-end instantiation of repaired Theorem 3 constructing $(u_{p_n}, v_{p_n})$ from
Theorem 1 (`thm1`) directly from the standing hypotheses. -/
theorem thm3_exists [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) (hΩconn : IsConnected Ω) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (ht1 : t < 1) {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    ∃ (g : ℕ → ℕ) (u_n v_n : ℕ → Rn N → ℝ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      (∀ᶠ n in atTop, MemSp Ω s t (p n) α β x₀ (u_n n) (v_n n) ∧
        Qstp Ω s t (p n) α β x₀ (u_n n) (v_n n) = Lambda1 Ω s t (p n) α β x₀ ∧
        (∀ x ∈ Ω, 0 < u_n n x ∧ 0 < v_n n x) ∧
        IsWeakSolP1 Ω s t (p n) α β x₀ (Lambda1 Ω s t (p n) α β x₀) (u_n n) (v_n n)) ∧
      Tendsto (fun n ↦ (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n))
        atTop (𝓝 (Lambda1Inf Ω s t θ x₀)) ∧
      Lambda1Inf Ω s t θ x₀ = inradius Ω ^ (-s * θ) * distBoundary Ω x₀ ^ (-(1 - θ) * t) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u_n (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v_n (g k) x - vInf x) atTop (𝓝 0) ∧
      MemSInf Ω s t θ x₀ uInf vInf ∧
      max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf Ω s t θ x₀ ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧ supNorm uInf ^ θ * vInf x₀ ^ (1 - θ) = 1 := by
  classical
  have hex : ∀ n : ℕ, ∃ u v : Rn N → ℝ, ((N : ℝ) / s < p n → MemSp Ω s t (p n) α β x₀ u v ∧
      Qstp Ω s t (p n) α β x₀ u v = Lambda1 Ω s t (p n) α β x₀ ∧ (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
      IsWeakSolP1 Ω s t (p n) α β x₀ (Lambda1 Ω s t (p n) α β x₀) u v) := fun n ↦ by
    by_cases h : (N : ℝ) / s < p n
    · obtain ⟨_, u, v, h1, h2, h3, h4⟩ := thm1 hΩo hΩb hΩne hΩconn hs0 hst ht1 hExp h hx₀
      exact ⟨u, v, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, fun h' ↦ absurd h' h⟩
  choose u_n v_n h_n using hex
  have hev : ∀ᶠ n in atTop, MemSp Ω s t (p n) α β x₀ (u_n n) (v_n n) ∧
      Qstp Ω s t (p n) α β x₀ (u_n n) (v_n n) = Lambda1 Ω s t (p n) α β x₀ ∧
      (∀ x ∈ Ω, 0 < u_n n x ∧ 0 < v_n n x) ∧
      IsWeakSolP1 Ω s t (p n) α β x₀ (Lambda1 Ω s t (p n) α β x₀) (u_n n) (v_n n) :=
    (hp.eventually (eventually_gt_atTop ((N : ℝ) / s))).mono fun n hn ↦ h_n n hn
  have hnn : ∀ᶠ n in atTop, ∀ x, 0 ≤ u_n n x ∧ 0 ≤ v_n n x := hev.mono fun n hn x ↦ by
    by_cases hx : x ∈ Ω
    · exact ⟨(hn.2.2.1 x hx).1.le, (hn.2.2.1 x hx).2.le⟩
    · have hxst := ((memSp_iff ..).mp hn.1).1
      rw [((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).1).1).2 x hx,
        ((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).2).1).2 x hx]
      exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hlam, hL, g, hg, uInf, vInf, hu_u, hv_u, hS, _, hmax, hnnInf, hnorm, _⟩ :=
    thm3_repaired hΩo hΩb hΩne hs0 hst ht1 hExp hx₀ hp (hev.mono fun _ h ↦ h.1)
      (hev.mono fun _ h ↦ h.2.1) hnn
  exact ⟨g, u_n, v_n, uInf, vInf, hg, hev, hlam, hL, hu_u, hv_u, hS, hmax, hnnInf, hnorm⟩

/-! ### Section 2: Proposition `visc` (Weak-to-Viscosity Translation) -/

/-- Repaired Proposition `visc` (`\label{visc}`, `main.tex:597-613`) for $p > 1/(1 - t)$. -/
theorem prop_visc_repaired [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p lam : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp : 1 / (1 - t) < p)
    {α β : ℝ → ℝ} (hα1 : 1 < α p) {x₀ : Rn N} {u v : Rn N → ℝ}
    (hsol : IsWeakSolP1 Ω s t p α β x₀ lam u v) :
    IsViscSol Ω Ω (LSp s p) (fun x ↦ -(lam * α p * signedPow (α p) (u x) * |v x₀| ^ (β p))) u ∧
      IsViscSol Ω (Ω \ {x₀}) (LSp t p) (fun _ ↦ 0) v ∧
      (0 ≤ lam → 0 ≤ β p → 0 ≤ v x₀ → IsViscSupersol Ω Ω (LSp t p) (fun _ ↦ 0) v) := by
  have ht0 := hs0.trans_le hst; have hs1 := hst.trans_lt ht1
  have hps : 1 / (1 - s) < p := (one_div_le_one_div_of_le (sub_pos.mpr ht1)
    (sub_le_sub_left hst 1)).trans_lt hp
  have hp0 : 0 < p := (one_div_pos.mpr (sub_pos.mpr ht1)).trans hp
  obtain ⟨hX, hweak⟩ := (isWeakSolP1_def ..).mp hsol; obtain ⟨huW, hvW⟩ := (memXstp_iff ..).mp hX
  have hf_cont : ContinuousOn (fun x ↦ lam * α p * signedPow (α p) (u x) * |v x₀| ^ (β p)) Ω :=
    ((continuous_const.mul ((continuous_signedPow hα1).comp
      ((memC0_iff ..).mp ((memW0sp_iff ..).mp huW).1).1)).mul continuous_const).continuousOn
  have hf_eq : ∀ φ, MemW0sp Ω s p φ → ∫ x in Ω, (lam * α p * signedPow (α p) (u x) *
      |v x₀| ^ (β p)) * φ x = fracPLapPairing s p u φ := fun φ hφ ↦ by
    have heq := hweak φ (fun _ ↦ 0) ((memXstp_iff ..).mpr ⟨hφ, memW0sp_zero hp0⟩)
    rw [fracPLapPairing_zero_right, add_zero] at heq; simp only [mul_zero, add_zero] at heq
    rw [show ∫ x in Ω, (lam * α p * signedPow (α p) (u x) * |v x₀| ^ (β p)) * φ x =
        (lam * α p * |v x₀| ^ (β p)) * ∫ x in Ω, signedPow (α p) (u x) * φ x by
      rw [← integral_const_mul]; congr 1 with x; ring, heq]; ring
  have hv_pair : ∀ ψ, MemW0sp Ω t p ψ → fracPLapPairing t p v ψ =
      lam * (β p * ∫ x in Ω, |u x| ^ α p) * signedPow (β p) (v x₀) * ψ x₀ := fun ψ hψ ↦ by
    have heq := hweak (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψ⟩)
    rw [fracPLapPairing_zero_right, zero_add] at heq
    simp only [mul_zero, integral_zero, zero_mul, zero_add] at heq; rw [heq]; ring
  have hv_punct : ∀ ψ, MemW0sp Ω t p ψ → (∀ x, x ∉ Ω \ {x₀} → ψ x = 0) →
      fracPLapPairing t p v ψ = ∫ x in Ω \ {x₀}, (0 : ℝ) * ψ x := fun ψ hψ hsupp ↦ by
    rw [hv_pair ψ hψ, hsupp x₀ (by simp)]; simp
  have hUo : IsOpen (Ω \ {x₀}) := hΩo.sdiff isClosed_singleton
  have hsup_v : IsViscSupersol Ω (Ω \ {x₀}) (LSp t p) (fun _ ↦ 0) v := by
    simpa only [neg_zero] using weak_supersol_imp_visc_supersol hΩo hΩb hUo Set.sdiff_subset ht0
      ht1 hp hvW continuousOn_const (fun ψ hψ _ hs ↦ (hv_punct ψ hψ hs).ge)
  have hsub_v : IsViscSubsol Ω (Ω \ {x₀}) (LSp t p) (fun _ ↦ 0) v := by
    simpa only [neg_zero] using weak_subsol_imp_visc_subsol hΩo hΩb hUo Set.sdiff_subset ht0 ht1
      hp hvW continuousOn_const (fun ψ hψ _ hs ↦ (hv_punct ψ hψ hs).le)
  refine ⟨(isViscSol_iff ..).mpr ⟨weak_supersol_imp_visc_supersol hΩo hΩb hΩo Subset.rfl hs0 hs1
      hps huW hf_cont (fun φ hφ _ _ ↦ (hf_eq φ hφ).le),
    weak_subsol_imp_visc_subsol hΩo hΩb hΩo Subset.rfl hs0 hs1 hps huW hf_cont
      (fun φ hφ _ _ ↦ (hf_eq φ hφ).ge)⟩,
    (isViscSol_iff ..).mpr ⟨hsup_v, hsub_v⟩, fun hlam hβ hv₀ ↦ by
      simpa only [neg_zero] using weak_supersol_imp_visc_supersol hΩo hΩb hΩo Subset.rfl ht0 ht1
        hp hvW (continuousOn_const (c := (0 : ℝ))) fun ψ hψ hψ_nn _ ↦ by
          rw [hv_pair ψ hψ]; simp only [zero_mul, integral_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg hlam (mul_nonneg hβ (integral_nonneg fun _ ↦
            Real.rpow_nonneg (abs_nonneg _) _))) ((signedPow_nonneg_iff (v x₀)).mpr hv₀))
            (hψ_nn x₀)⟩

/-! ### Section 3: Theorem 4 (Limiting Viscosity System as $p \to \infty$) -/

private theorem holderQuot_bdd {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {g : Rn N → ℝ} (hg : IsC01 g) (z₀ : Rn N) :
    BddBelow ((fun y ↦ (g y - g z₀) / ‖z₀ - y‖ ^ σ) '' {y : Rn N | y ≠ z₀}) ∧
    BddAbove ((fun y ↦ (g y - g z₀) / ‖z₀ - y‖ ^ σ) '' {y : Rn N | y ≠ z₀}) := by
  obtain ⟨L, M, hL, hM⟩ := isC01_exists_lip_bound hg; let K := max L 0 + 2 * max M 0
  have hK : ∀ y ≠ z₀, |(g y - g z₀) / ‖z₀ - y‖ ^ σ| ≤ K := fun y hy ↦ by
    have hpos : 0 < ‖z₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos σ)]
    rcases le_or_gt ‖z₀ - y‖ 1 with h1 | h1
    · have hnum : |g y - g z₀| ≤ max L 0 * ‖z₀ - y‖ :=
        (hL y z₀).trans (by rw [norm_sub_rev]; gcongr; exact le_max_left L 0)
      calc |g y - g z₀| / ‖z₀ - y‖ ^ σ ≤ (max L 0 * ‖z₀ - y‖) / ‖z₀ - y‖ ^ σ := by gcongr
        _ = max L 0 * ‖z₀ - y‖ ^ (1 - σ) := by
            rw [mul_div_assoc]; nth_rw 1 [← Real.rpow_one ‖z₀ - y‖]; rw [← Real.rpow_sub hpos]
        _ ≤ max L 0 * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one hpos.le h1 (sub_pos.mpr hσ1).le) (le_max_right _ _)
        _ ≤ K := by dsimp [K]; linarith [le_max_right M 0]
    · calc |g y - g z₀| / ‖z₀ - y‖ ^ σ ≤ (2 * max M 0) / 1 := div_le_div₀ (by positivity)
            ((abs_sub _ _).trans (by linarith [hM y, hM z₀, le_max_left M 0])) one_pos
            (Real.one_le_rpow h1.le hσ0.le)
        _ ≤ K := by rw [div_one]; dsimp [K]; linarith [le_max_right L 0]
  exact ⟨⟨-K, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hK y hy)).1⟩,
    ⟨K, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hK y hy)).2⟩⟩

private theorem visc_supersol_limit_zero [NeZero N] (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {pseq : ℕ → ℝ} (hp : Tendsto pseq atTop atTop) {u : ℕ → Rn N → ℝ} {uInf : Rn N → ℝ}
    (huInf : MemC0 Ω uInf) (huC0 : ∀ᶠ n in atTop, MemC0 Ω (u n))
    (hunif : Tendsto (fun n ↦ supNorm fun x ↦ u n x - uInf x) atTop (𝓝 0))
    (hsol : ∀ᶠ n in atTop, IsViscSupersol Ω Ω (LSp σ (pseq n)) (fun _ ↦ 0) (u n)) :
    IsViscSupersol Ω Ω (LInf σ) (fun _ ↦ 0) uInf := by
  classical
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : Rn N)
  let χ : ContDiffBump (0 : Rn N) := ⟨max R₀ 1, max R₀ 1 + 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  have hχ_one : ∀ x ∈ closure Ω, χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall (closure_minimal
    (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))) isClosed_closedBall hx)
  have hχ_C01 : IsC01 (fun x ↦ χ x) := (isC01_iff _).mpr ⟨χ.contDiff, χ.hasCompactSupport⟩
  rw [isViscSupersol_def]; refine ⟨huInf, fun z₀ hz₀ φ hφ hφz hφle ↦ le_of_forall_pos_le_add
    fun δ hδ ↦ ?_⟩
  let Rb : ℝ := χ.rOut + ‖z₀‖ + 1; have hRb : 0 < Rb := by linarith [χ.rOut_pos, norm_nonneg z₀]
  let C : ℝ := Rb ^ (2 - σ); let ε : ℝ := δ / (2 * (C + 1)); have hε : 0 < ε := by positivity
  let φε : Rn N → ℝ := fun x ↦ φ x - ε * χ x * ‖x - z₀‖ ^ 2
  have hφε_C01 : IsC01 φε := (isC01_iff φε).mpr ⟨((isC01_iff φ).mp hφ).1.sub ((contDiff_const.mul
    (χ.contDiff (n := 1))).mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)),
    ((isC01_iff φ).mp hφ).2.sub (χ.hasCompactSupport.mul_left.mul_right)⟩
  have hφε_c : Continuous φε := ((isC01_iff φε).mp hφε_C01).1.continuous
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hΩo z₀ hz₀
  let η : ContDiffBump z₀ := ⟨rU / 4, rU / 2, by positivity, by linarith⟩
  have hη_C01 : IsC01 (fun x ↦ η x) := (isC01_iff _).mpr ⟨η.contDiff, η.hasCompactSupport⟩
  have hη_supp : ∀ x ∉ Ω, η x = 0 := fun x hx ↦ η.zero_of_le_dist (by
    by_contra hlt; push Not at hlt; exact hx (hballU (lt_trans hlt (by dsimp [η]; linarith))))
  have hunif_pt : ∀ η' > 0, ∀ᶠ n in atTop, ∀ x, |u n x - uInf x| ≤ η' := fun η' hη' ↦ by
    filter_upwards [huC0, hunif.eventually (gt_mem_nhds hη')] with n hun hsup x
    exact (abs_le_supNorm_of_memC0 hΩb (memC0_sub hun huInf) x).trans hsup.le
  have hex_min : ∀ n, ∃ w ∈ closure Ω, IsMinOn (fun x ↦ if MemC0 Ω (u n) then u n x - φε x else 0)
      (closure Ω) w := fun n ↦ by
    by_cases hn : MemC0 Ω (u n)
    · obtain ⟨w, hwK, hwMin⟩ := hΩb.isCompact_closure.exists_isMinOn ⟨z₀, subset_closure hz₀⟩
        (((memC0_iff ..).mp hn).1.sub hφε_c).continuousOn
      exact ⟨w, hwK, fun x hx ↦ by simp only [hn, ↓reduceIte]; exact hwMin hx⟩
    · exact ⟨z₀, subset_closure hz₀, fun x _ ↦ by simp only [hn, ↓reduceIte]; exact le_rfl⟩
  choose z hzK hzMin using hex_min; let m : ℕ → ℝ := fun n ↦ u n (z n) - φε (z n)
  have hm_tend : Tendsto m atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun η' hη' ↦ by
    obtain ⟨N₀, hN₀⟩ := (huC0.and (hunif_pt (η' / 2) (half_pos hη'))).exists_forall_of_atTop
    refine ⟨N₀, fun n hn ↦ ?_⟩; obtain ⟨hun, hpt⟩ := hN₀ n hn
    have hmin_n : ∀ x ∈ closure Ω, m n ≤ u n x - φε x := fun x hx ↦ by
      have := hzMin n hx; simp only [hun, ↓reduceIte] at this; exact this
    have hm_ub : m n ≤ η' / 2 := (hmin_n z₀ (subset_closure hz₀)).trans
      (by rw [show φε z₀ = uInf z₀ by simp [φε, hφz]]; exact (le_abs_self _).trans (hpt z₀))
    have h1 : φε (z n) ≤ uInf (z n) := by
      dsimp [φε]; linarith [hφle (z n), mul_nonneg (mul_nonneg hε.le (χ.nonneg' (z n)))
        (sq_nonneg ‖z n - z₀‖)]
    rw [Real.dist_eq, sub_zero, abs_lt]; dsimp [m] at *
    exact ⟨by linarith [(abs_le.mp (hpt (z n))).1], by linarith⟩
  have hz_tend : Tendsto z atTop (𝓝 z₀) := Metric.tendsto_atTop.mpr fun η' hη' ↦ by
    let S : Set (Rn N) := closure Ω \ ball z₀ η'
    rcases S.eq_empty_or_nonempty with hSempty | hSne
    · exact ⟨0, fun n _ ↦ by by_contra hnot; have hmem : z n ∈ S := ⟨hzK n, by simpa using hnot⟩
                             rw [hSempty] at hmem; exact hmem⟩
    · obtain ⟨w₀, hw₀S, hw₀min⟩ := (hΩb.isCompact_closure.diff isOpen_ball).exists_isMinOn hSne
        (((memC0_iff ..).mp huInf).1.sub hφε_c).continuousOn
      set cδ : ℝ := uInf w₀ - φε w₀
      have hcδ : 0 < cδ := by
        have hpos : 0 < ‖w₀ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦
          hw₀S.2 (by subst h; simpa using hη')))
        dsimp [cδ, φε]; rw [hχ_one w₀ hw₀S.1]; nlinarith [hφle w₀, sq_pos_of_pos hpos]
      obtain ⟨N₀, hN₀⟩ := (huC0.and ((hunif_pt (cδ / 3) (by positivity)).and (hm_tend.eventually
        (gt_mem_nhds (show (0 : ℝ) < cδ / 3 by positivity))))).exists_forall_of_atTop
      refine ⟨N₀, fun n hn ↦ ?_⟩; obtain ⟨_, hpt, hmn⟩ := hN₀ n hn; by_contra hnot
      have hge := hw₀min ⟨hzK n, by simpa [mem_ball] using hnot⟩
      simp only [Pi.sub_apply] at hge; dsimp [cδ,
        m] at hmn hge; linarith [(abs_le.mp (hpt (z n))).1]
  let κ : ℕ → ℝ := fun n ↦ if |m n| ≤ 1 then m n else 0
  let b : ℕ → Rn N → ℝ := fun n x ↦ if 0 ≤ m n then η x else χ x
  let Ψ : ℕ → Rn N → ℝ := fun n x ↦ φε x + κ n * b n x
  obtain ⟨Lφ, Mφ, hLφ, hMφ⟩ := isC01_exists_lip_bound hφε_C01
  obtain ⟨Lη, _, hLη, _⟩ := isC01_exists_lip_bound hη_C01
  obtain ⟨Lχ, _, hLχ, _⟩ := isC01_exists_lip_bound hχ_C01
  have hκ_le : ∀ n, |κ n| ≤ 1 := fun n ↦ by dsimp [κ]; split_ifs with h <;> simp [h]
  have hb_bnd : ∀ n x, 0 ≤ b n x ∧ b n x ≤ 1 := fun n x ↦ by
    dsimp [b]; split_ifs <;> [exact ⟨η.nonneg' x, η.le_one⟩; exact ⟨χ.nonneg' x, χ.le_one⟩]
  have hΨc : ∀ n, Continuous (Ψ n) := fun n ↦ hφε_c.add (continuous_const.mul (by
    dsimp [b]; split_ifs <;> [exact η.continuous; exact χ.continuous]))
  have hΨL : ∀ n x y, |Ψ n x - Ψ n y| ≤ (Lφ + max Lη Lχ) * ‖x - y‖ := fun n x y ↦ by
    have hbL : |b n x - b n y| ≤ max Lη Lχ * ‖x - y‖ := by
      dsimp [b]; split_ifs
      · exact (hLη x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · exact (hLχ x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc |(φε x + κ n * b n x) - (φε y + κ n * b n y)|
        = |(φε x - φε y) + κ n * (b n x - b n y)| := by ring_nf
      _ ≤ |φε x - φε y| + |κ n| * |b n x - b n y| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Lφ * ‖x - y‖ + 1 * (max Lη Lχ * ‖x - y‖) :=
          add_le_add (hLφ x y) (mul_le_mul (hκ_le n) hbL (abs_nonneg _) zero_le_one)
      _ = (Lφ + max Lη Lχ) * ‖x - y‖ := by ring
  have hΨM : ∀ n x, |Ψ n x| ≤ Mφ + 1 := fun n x ↦ by
    have hb1 : |b n x| ≤ 1 := by rw [abs_of_nonneg (hb_bnd n x).1]; exact (hb_bnd n x).2
    calc |φε x + κ n * b n x| ≤ |φε x| + |κ n| * |b n x| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mφ + 1 * 1 := add_le_add (hMφ x) (mul_le_mul (hκ_le n) hb1 (abs_nonneg _) zero_le_one)
      _ = Mφ + 1 := by ring
  have hΨu : ∀ η' > 0, ∀ᶠ n in atTop, ∀ x, |Ψ n x - φε x| ≤ η' := fun η' hη' ↦ by
    filter_upwards [hm_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min hη' one_pos))]
      with n hn x
    have hmn : |m n| < min η' 1 := by simpa [Real.dist_eq] using mem_ball.mp hn
    dsimp [Ψ, κ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmn.trans_le (min_le_right _ _)).le h,
      add_sub_cancel_left, abs_mul, abs_of_nonneg (hb_bnd n x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb_bnd n x).2).trans
      (hmn.trans_le (min_le_left _ _)).le
  have hφε_neg : ∀ x ∉ Ω, φε x ≤ 0 := fun x hx ↦ by
    have h0 := ((memC0_iff ..).mp huInf).2 x hx; dsimp [φε]
    linarith [hφle x, mul_nonneg (mul_nonneg hε.le (χ.nonneg' x)) (sq_nonneg ‖x - z₀‖)]
  have htouch : ∀ᶠ n in atTop, z n ∈ Ω ∧ IsC01 (Ψ n) ∧ Ψ n (z n) = u n (z n) ∧
      ∀ x, Ψ n x ≤ u n x := by
    filter_upwards [huC0, hz_tend.eventually (Metric.ball_mem_nhds z₀ (show 0 < η.rIn by
      dsimp [η]; positivity)), hm_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)]
      with n hun hzn_in hmn_lt
    have hmn1 : |m n| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball.mp hmn_lt).le
    have hmin_n : ∀ x ∈ closure Ω, m n ≤ u n x - φε x := fun x hx ↦ by
      have := hzMin n hx; simp only [hun, ↓reduceIte] at this; exact this
    have hb_C01 : IsC01 (b n) := by dsimp [b]; split_ifs <;> [exact hη_C01; exact hχ_C01]
    have hb_z : b n (z n) = 1 := by
      dsimp [b]; split_ifs
      · exact η.one_of_mem_closedBall (ball_subset_closedBall hzn_in)
      · exact hχ_one (z n) (hzK n)
    refine ⟨hballU (lt_trans (mem_ball.mp hzn_in) (by dsimp [η]; linarith)),
      (isC01_iff _).mpr ⟨((isC01_iff _).mp hφε_C01).1.add (contDiff_const.mul ((isC01_iff _).mp
        hb_C01).1), ((isC01_iff _).mp hφε_C01).2.add ((isC01_iff _).mp hb_C01).2.mul_left⟩,
      by dsimp [Ψ, κ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn1 h, hb_z,
        mul_one]; dsimp [m]; ring,
      fun x ↦ ?_⟩
    dsimp [Ψ, κ, b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hmn1 h]; split_ifs with hm0
    · by_cases hxK : x ∈ closure Ω
      · linarith [hmin_n x hxK, mul_le_of_le_one_right hm0 (η.le_one (x := x))]
      · have hxΩ : x ∉ Ω := fun h ↦ hxK (subset_closure h)
        rw [hη_supp x hxΩ, mul_zero, add_zero, ((memC0_iff ..).mp hun).2 x hxΩ]
        exact hφε_neg x hxΩ
    · push Not at hm0; by_cases hxK : x ∈ closure Ω
      · rw [hχ_one x hxK, mul_one]; linarith [hmin_n x hxK]
      · have hxΩ : x ∉ Ω := fun h ↦ hxK (subset_closure h)
        rw [((memC0_iff ..).mp hun).2 x hxΩ]
        linarith [hφε_neg x hxΩ, mul_nonpos_of_nonpos_of_nonneg hm0.le (χ.nonneg' x)]
  have hP := tendsto_posPartInt hσ0 hσ1 hp hz_tend hΨc hΨL hΨM hΨu
  have hQ := tendsto_negPartInt hσ0 hσ1 hp hz_tend hΨc hΨL hΨM hΨu
  have hineq : ∀ᶠ n in atTop,
      negPartInt σ (pseq n) (Ψ n) (z n) ≤ posPartInt σ (pseq n) (Ψ n) (z n) := by
    filter_upwards [hsol, htouch, hp.eventually (eventually_gt_atTop (1 / (1 - σ)))]
      with n hsoln ⟨hznΩ, hΨC01, hΨeq, hΨle⟩ hpn
    have hpn1 : 1 < pseq n := ((one_lt_div (sub_pos.mpr hσ1)).mpr (by linarith)).trans hpn
    have hvisc := ((isViscSupersol_def ..).mp hsoln).2 (z n) hznΩ (Ψ n) hΨC01 hΨeq hΨle
    rw [LSp_apply, fracPLapPointwise_eq_posPartInt_sub_negPartInt hσ0 hσ1 hpn (hΨc n) (hΨL n)
      (hΨM n) (z n)] at hvisc
    set Pn := posPartInt σ (pseq n) (Ψ n) (z n); set Qn := negPartInt σ (pseq n) (Ψ n) (z n)
    have hPn0 : 0 ≤ Pn := by dsimp only [Pn]; rw [posPartInt_apply]; positivity
    have hQn0 : 0 ≤ Qn := by dsimp only [Qn]; rw [negPartInt_apply]; positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hQn0 _) (by linarith : Qn ^ (pseq n - 1) ≤
      Pn ^ (pseq n - 1)) (by positivity : 0 ≤ 1 / (pseq n - 1))
    simp only [← Real.rpow_mul hQn0, ← Real.rpow_mul hPn0,
      mul_one_div_cancel (by linarith : pseq n - 1 ≠ 0), Real.rpow_one] at h2
    exact h2
  have hLφε_le : LInf σ φε z₀ ≤ 0 := by
    rw [LInf_def]; linarith [le_of_tendsto_of_tendsto hQ hP hineq]
  have hdiff_pt : ∀ y ≠ z₀,
      (φ y - φ z₀) / ‖z₀ - y‖ ^ σ - (φε y - φε z₀) / ‖z₀ - y‖ ^ σ ≤ ε * C := fun y hy ↦ by
    have hpos : 0 < ‖z₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    rw [show (φ y - φ z₀) / ‖z₀ - y‖ ^ σ - (φε y - φε z₀) / ‖z₀ - y‖ ^ σ =
      ε * χ y * ‖y - z₀‖ ^ 2 / ‖z₀ - y‖ ^ σ by dsimp [φε]; simp [sub_self]; ring]
    by_cases hχ0 : χ y = 0
    · rw [hχ0, mul_zero, zero_mul, zero_div]; positivity
    · have hy_ball : ‖y‖ < χ.rOut := by
        by_contra hge; push Not at hge
        exact hχ0 (χ.zero_of_le_dist (by simpa [dist_eq_norm] using hge))
      have hny : ‖z₀ - y‖ ≤ Rb := (norm_sub_le _ _).trans (by dsimp [Rb]; linarith)
      rw [norm_sub_rev y z₀, mul_div_assoc, show ‖z₀ - y‖ ^ 2 / ‖z₀ - y‖ ^ σ =
        ‖z₀ - y‖ ^ (2 - σ) by rw [← Real.rpow_natCast ‖z₀ - y‖ 2, ← Real.rpow_sub hpos]; norm_num]
      calc ε * χ y * ‖z₀ - y‖ ^ (2 - σ) ≤ ε * 1 * Rb ^ (2 - σ) := by
            gcongr <;> [exact χ.le_one; linarith]
        _ = ε * C := by ring
  have hne : ({y : Rn N | y ≠ z₀}).Nonempty :=
    ⟨z₀ + EuclideanSpace.single 0 1, fun h ↦ by simp at h⟩
  have hplus_le : LInfPlus σ φ z₀ ≤ LInfPlus σ φε z₀ + ε * C := by
    rw [LInfPlus_def, LInfPlus_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    linarith [hdiff_pt y hy, le_csSup (holderQuot_bdd hσ0 hσ1 hφε_C01 z₀).2 ⟨y, hy, rfl⟩]
  have hminus_le : LInfMinus σ φ z₀ ≤ LInfMinus σ φε z₀ + ε * C := by
    rw [LInfMinus_def, LInfMinus_def]
    have h1 : LInfMinus σ φ z₀ - ε * C ≤ sInf ((fun y ↦ (φε y - φε z₀) / ‖z₀ - y‖ ^ σ) ''
        {y : Rn N | y ≠ z₀}) := by
      refine le_csInf (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
      have h2 := csInf_le (holderQuot_bdd hσ0 hσ1 hφ z₀).1 ⟨y, hy, rfl⟩; rw [← LInfMinus_def] at h2
      linarith [hdiff_pt y hy]
    rw [LInfMinus_def] at h1; linarith
  have hεC : 2 * (ε * C) ≤ δ := by
    rw [show 2 * (ε * C) = δ * (C / (C + 1)) by dsimp [ε]; field_simp]
    exact (mul_le_mul_of_nonneg_left ((div_le_one
      (by linarith [Real.rpow_nonneg hRb.le (2 - σ)])).mpr (by linarith)) hδ.le).trans_eq
        (mul_one _)
  rw [LInf_def] at hLφε_le ⊢; linarith

/-- Equivalence between the absolute-value and nonnegative forms of the limiting viscosity
eigenvalue equation on $\Omega$. -/
theorem isViscSol_limP1_abs_iff_nonneg {s θ c0 : ℝ} {uInf : Rn N → ℝ} (hu_nn : ∀ x, 0 ≤ uInf x) :
    IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x + c0 * |φ x| ^ θ))
        (fun _ ↦ 0) uInf ↔
      IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x + c0 * uInf x ^ θ))
        (fun _ ↦ 0) uInf := by
  simp only [isViscSol_iff, isViscSupersol_def, isViscSubsol_def]
  constructor <;> rintro ⟨⟨hC, hsup⟩, ⟨_, hsub⟩⟩ <;> refine ⟨⟨hC, fun z hz φ hφ hφz hφle ↦ ?_⟩,
      ⟨hC, fun z hz φ hφ hφz hφge ↦ ?_⟩⟩
  · have h := hsup z hz φ hφ hφz hφle; rwa [hφz, abs_of_nonneg (hu_nn z)] at h
  · have h := hsub z hz φ hφ hφz hφge; rwa [hφz, abs_of_nonneg (hu_nn z)] at h
  · rw [hφz, abs_of_nonneg (hu_nn z)]; exact hsup z hz φ hφ hφz hφle
  · rw [hφz, abs_of_nonneg (hu_nn z)]; exact hsub z hz φ hφ hφz hφge

/-- Repaired Theorem 4 (`\label{thm4,Pvis3}`, `main.tex:375-386`) for $(P_p^1)$ as $p \to
\infty$. -/
theorem thm4_repaired [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) (hΩconn : IsConnected Ω) {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (ht1 : t < 1) {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    ∃ (g : ℕ → ℕ) (u_n v_n : ℕ → Rn N → ℝ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      (∀ᶠ n in atTop, MemSp Ω s t (p n) α β x₀ (u_n n) (v_n n) ∧
        Qstp Ω s t (p n) α β x₀ (u_n n) (v_n n) = Lambda1 Ω s t (p n) α β x₀ ∧
        (∀ x ∈ Ω, 0 < u_n n x ∧ 0 < v_n n x) ∧
        IsWeakSolP1 Ω s t (p n) α β x₀ (Lambda1 Ω s t (p n) α β x₀) (u_n n) (v_n n)) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ u_n (g k) x - uInf x) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm fun x ↦ v_n (g k) x - vInf x) atTop (𝓝 0) ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧
      IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
        Lambda1Inf Ω s t θ x₀ * |φ x| ^ θ * |vInf x₀| ^ (1 - θ))) (fun _ ↦ 0) uInf ∧
      IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
        Lambda1Inf Ω s t θ x₀ * uInf x ^ θ * vInf x₀ ^ (1 - θ))) (fun _ ↦ 0) uInf ∧
      IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf ∧
      IsViscSol Ω (Ω \ {x₀}) (LInf t) (fun _ ↦ 0) vInf := by
  classical
  have ht0 := hs0.trans_le hst; have hs1 := hst.trans_lt ht1
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  have hex : ∀ n : ℕ, ∃ u v : Rn N → ℝ, ((N : ℝ) / s < p n → MemSp Ω s t (p n) α β x₀ u v ∧
      Qstp Ω s t (p n) α β x₀ u v = Lambda1 Ω s t (p n) α β x₀ ∧ (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
      IsWeakSolP1 Ω s t (p n) α β x₀ (Lambda1 Ω s t (p n) α β x₀) u v) := fun n ↦ by
    by_cases h : (N : ℝ) / s < p n
    · obtain ⟨_, u, v, h1, h2, h3, h4⟩ := thm1 hΩo hΩb hΩne hΩconn hs0 hst ht1 hExp h hx₀
      exact ⟨u, v, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, 0, fun h' ↦ absurd h' h⟩
  choose u_n v_n h_n using hex
  have hev_thm1 := (hp.eventually (eventually_gt_atTop ((N : ℝ) / s))).mono fun n hn ↦ h_n n hn
  have hev_nn : ∀ᶠ n in atTop, ∀ x, 0 ≤ u_n n x ∧ 0 ≤ v_n n x := hev_thm1.mono fun n hn x ↦ by
    by_cases hx : x ∈ Ω
    · exact ⟨(hn.2.2.1 x hx).1.le, (hn.2.2.1 x hx).2.le⟩
    · have hxst := ((memSp_iff ..).mp hn.1).1
      rw [((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).1).1).2 x hx,
        ((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).2).1).2 x hx]
      exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hlam_lim, hL_eq, g, hg_mono, uInf, vInf, hu_unif, hv_unif, hSInf, _, _, hnnInf, _⟩ :=
    thm3_repaired hΩo hΩb hΩne hs0 hst ht1 hExp hx₀ hp (hev_thm1.mono fun _ h ↦ h.1)
      (hev_thm1.mono fun _ h ↦ h.2.1) hev_nn
  have hL_pos : 0 < Lambda1Inf Ω s t θ x₀ := by
    rw [hL_eq]; have hR := inradius_pos hΩo hΩb hΩne; have hd := distBoundary_pos_of_mem hΩo hΩb hx₀
    positivity
  have huInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).1).1
  have hvInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hSInf).1).2).1
  have hp_g : Tendsto (fun k ↦ p (g k)) atTop atTop := hp.comp hg_mono.tendsto_atTop
  have hev_visc : ∀ᶠ k in atTop, IsViscSol Ω Ω (LSp s (p (g k))) (fun x ↦ -(Lambda1 Ω s t (p (g k))
      α β x₀ * α (p (g k)) * signedPow (α (p (g k))) (u_n (g k) x) *
        |v_n (g k) x₀| ^ (β (p (g k))))) (u_n (g k)) ∧
      IsViscSol Ω (Ω \ {x₀}) (LSp t (p (g k))) (fun _ ↦ 0) (v_n (g k)) ∧
      IsViscSupersol Ω Ω (LSp t (p (g k))) (fun _ ↦ 0) (v_n (g k)) := by
    filter_upwards [hg_mono.tendsto_atTop.eventually hev_thm1, hg_mono.tendsto_atTop.eventually
      hev_nn, hp_g.eventually (eventually_gt_atTop (max ((N : ℝ) / s) (1 / (1 - t))))] with
      k hk hk_nn hpk
    have hpk_ns := (le_max_left _ _).trans_lt hpk
    obtain ⟨hα1, hβ1, _⟩ := hE.2.2.1 (p (g k)) hpk_ns
    obtain ⟨h1, h2, h3⟩ := prop_visc_repaired hΩo hΩb hs0 hst ht1 ((le_max_right _ _).trans_lt hpk)
      hα1 hk.2.2.2
    exact ⟨h1, h2, h3 (lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hpk_ns hx₀).le
      (zero_lt_one.trans hβ1).le (hk_nn x₀).2⟩
  let c : ℕ → Rn N → ℝ := fun k x ↦ Lambda1 Ω s t (p (g k)) α β x₀ * α (p (g k)) *
    signedPow (α (p (g k))) (u_n (g k) x) * |v_n (g k) x₀| ^ (β (p (g k)))
  let cInf : Rn N → ℝ := fun x ↦ Lambda1Inf Ω s t θ x₀ * |uInf x| ^ θ * |vInf x₀| ^ (1 - θ)
  have hc_lim : ∀ (z : ℕ → Rn N) (z₀ : Rn N), z₀ ∈ Ω → Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun k ↦ (c k (z k)) ^ (1 / (p (g k) - 1))) atTop (𝓝 (cInf z₀)) := fun z z₀ _ hz ↦ by
    have hinv : Tendsto (fun k ↦ (1 : ℝ) / (p (g k) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hp_g.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun k ↦ p (g k) / (p (g k) - 1)) atTop (𝓝 1) :=
      (show Tendsto (fun k ↦ 1 + (1 : ℝ) / (p (g k) - 1)) atTop (𝓝 1) by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv).congr'
        ((hp_g.eventually (eventually_gt_atTop 1)).mono fun k hk ↦ by
          dsimp only; rw [one_add_div (by linarith : p (g k) - 1 ≠ 0)]; ring)
    have hlam_f : Tendsto (fun k ↦ (Lambda1 Ω s t (p (g k)) α β x₀) ^ (1 / (p (g k) - 1)))
        atTop (𝓝 (Lambda1Inf Ω s t θ x₀)) := by
      have h1 : Tendsto (fun k ↦ ((Lambda1 Ω s t (p (g k)) α β x₀) ^ (1 / p (g k))) ^
          (p (g k) / (p (g k) - 1))) atTop (𝓝 (Lambda1Inf Ω s t θ x₀)) := by
        simpa only [Function.comp_def, Real.rpow_one] using
          (hlam_lim.comp hg_mono.tendsto_atTop).rpow hratio (Or.inl hL_pos.ne')
      refine h1.congr' ((hp_g.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))).mono
        fun k hpk ↦ ?_)
      have hlam_nn := (lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp
        ((le_max_left _ _).trans_lt hpk) hx₀).le
      rw [← Real.rpow_mul hlam_nn,
        div_mul_div_cancel₀ (zero_lt_one.trans ((le_max_right _ _).trans_lt hpk)).ne']
    have hα_f : Tendsto (fun k ↦ (α (p (g k))) ^ (1 / (p (g k) - 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k ↦ (α (p (g k)) / p (g k)) ^ (1 / (p (g k) - 1))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.rpow_zero] using
          (hE.2.2.2.comp hp_g).rpow hinv (Or.inl hE.1.ne')
      have h2 : Tendsto (fun k ↦ (p (g k)) ^ (1 / (p (g k) - 1))) atTop (𝓝 1) :=
        (show Tendsto (fun k ↦ (p (g k) ^ (1 / p (g k))) ^ (p (g k) / (p (g k) - 1)))
            atTop (𝓝 1) by
          simpa only [Function.comp_def, Real.one_rpow] using
            (tendsto_self_rpow_one_div.comp hp_g).rpow hratio (Or.inl one_ne_zero)).congr'
          ((hp_g.eventually (eventually_gt_atTop 1)).mono fun k hk ↦ by
            have hp0 : 0 < p (g k) := by linarith
            rw [← Real.rpow_mul hp0.le, div_mul_div_cancel₀ hp0.ne'])
      have h12 : Tendsto (fun k ↦ (α (p (g k)) / p (g k)) ^ (1 / (p (g k) - 1)) *
          (p (g k)) ^ (1 / (p (g k) - 1))) atTop (𝓝 1) := by simpa only [one_mul] using h1.mul h2
      refine h12.congr' ((hp_g.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 1))).mono
        fun k hpk ↦ ?_)
      have hα0 := zero_lt_one.trans (hE.2.2.1 (p (g k)) ((le_max_left _ _).trans_lt hpk)).1
      have hp0 : 0 < p (g k) := zero_lt_one.trans ((le_max_right _ _).trans_lt hpk)
      rw [← Real.mul_rpow (div_nonneg hα0.le hp0.le) hp0.le, div_mul_cancel₀ _ hp0.ne']
    have hu_pt := (tendsto_eval_of_tendsto_supNorm hΩb ((hg_mono.tendsto_atTop.eventually
      hev_thm1).mono fun _ hk ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp
        ((memSp_iff ..).mp hk.1).1).1).1) huInfC hu_unif hz).abs
    have hv_pt := (tendsto_eval_of_tendsto_supNorm hΩb ((hg_mono.tendsto_atTop.eventually
      hev_thm1).mono fun _ hk ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp
        ((memSp_iff ..).mp hk.1).1).2).1) hvInfC hv_unif (tendsto_const_nhds (x := x₀))).abs
    have hu_exp : Tendsto (fun k ↦ (α (p (g k)) - 1) / (p (g k) - 1)) atTop (𝓝 θ) :=
      (show Tendsto (fun k ↦ (α (p (g k)) / p (g k) - 1 / p (g k)) *
          (p (g k) / (p (g k) - 1))) atTop (𝓝 θ) by
        simpa only [Function.comp_def, sub_zero, mul_one] using
          ((hE.2.2.2.comp hp_g).sub (tendsto_const_nhds.div_atTop hp_g)).mul hratio).congr'
        ((hp_g.eventually (eventually_gt_atTop 1)).mono fun k hk ↦ by
          have hp0 : 0 < p (g k) := by linarith
          rw [← sub_div, div_mul_div_cancel₀ hp0.ne'])
    have hv_exp : Tendsto (fun k ↦ β (p (g k)) / (p (g k) - 1)) atTop (𝓝 (1 - θ)) :=
      (show Tendsto (fun k ↦ (β (p (g k)) / p (g k)) * (p (g k) / (p (g k) - 1))) atTop
          (𝓝 (1 - θ)) by simpa only [mul_one] using (tendsto_beta_div hExp hp_g).mul hratio).congr'
        ((hp_g.eventually (eventually_gt_atTop 1)).mono fun k hk ↦ by
          have hp0 : 0 < p (g k) := by linarith
          rw [div_mul_div_cancel₀ hp0.ne'])
    have hc0 : Tendsto (fun k ↦
        ((Lambda1 Ω s t (p (g k)) α β x₀) ^ (1 / (p (g k) - 1)) *
          (α (p (g k))) ^ (1 / (p (g k) - 1))) *
        (|u_n (g k) (z k)| ^ ((α (p (g k)) - 1) / (p (g k) - 1))) *
        (|v_n (g k) x₀| ^ (β (p (g k)) / (p (g k) - 1)))) atTop (𝓝 (cInf z₀)) := by
      simpa only [mul_one] using ((hlam_f.mul hα_f).mul (hu_pt.rpow hu_exp
        (Or.inr hE.1))).mul (hv_pt.rpow hv_exp (Or.inr (sub_pos.mpr hE.2.1)))
    refine hc0.congr' (by
      filter_upwards [hg_mono.tendsto_atTop.eventually hev_nn, hp_g.eventually (eventually_gt_atTop
        (max ((N : ℝ) / s) 1))] with k hknn hpk
      have hpk_ns := (le_max_left _ _).trans_lt hpk
      have hα_sub := sub_pos.mpr (hE.2.2.1 (p (g k)) hpk_ns).1
      have hlam_pos := lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hpk_ns hx₀
      have hα0 := (zero_lt_one.trans (hE.2.2.1 (p (g k)) hpk_ns).1).le
      have hspow : signedPow (α (p (g k))) (u_n (g k) (z k)) =
          |u_n (g k) (z k)| ^ (α (p (g k)) - 1) := by
        rcases (hknn (z k)).1.eq_or_lt with h0 | hpos
        · rw [← h0, signedPow_zero, abs_zero, Real.zero_rpow hα_sub.ne']
        · rw [signedPow_of_pos hpos, abs_of_pos hpos]
      dsimp only [c]; rw [hspow, Real.mul_rpow (mul_nonneg (mul_nonneg hlam_pos.le hα0)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow (mul_nonneg hlam_pos.le hα0) (Real.rpow_nonneg (abs_nonneg _) _),
        Real.mul_rpow hlam_pos.le hα0, ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_mul (abs_nonneg _), mul_one_div, mul_one_div])
  have hsol_eig := visc_limit_eigenvalue hΩo hΩb hΩo Subset.rfl hs0 hs1 hp_g huInfC
    (by simpa only [supNorm_apply] using hu_unif) (c := c) (cInf := cInf)
    (by filter_upwards [hg_mono.tendsto_atTop.eventually hev_nn,
      hp_g.eventually (eventually_gt_atTop ((N : ℝ) / s))] with k hknn hpk x _
        have hlam := (lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hpk hx₀).le
        have hα0 := (zero_lt_one.trans (hE.2.2.1 (p (g k)) hpk).1).le
        exact mul_nonneg (mul_nonneg (mul_nonneg hlam hα0) ((signedPow_nonneg_iff _).mpr
          (hknn x).1)) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun x _ ↦ mul_nonneg (mul_nonneg hL_pos.le (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _))
    ((continuous_const.mul ((((memC0_iff ..).mp huInfC).1.abs).rpow_const fun _ ↦
      Or.inr hE.1.le)).mul continuous_const).continuousOn hc_lim (hev_visc.mono fun _ h ↦ h.1)
  have hsol_nonneg : IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
      Lambda1Inf Ω s t θ x₀ * uInf x ^ θ * vInf x₀ ^ (1 - θ))) (fun _ ↦ 0) uInf := by
    rwa [show (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
        Lambda1Inf Ω s t θ x₀ * |uInf x| ^ θ * |vInf x₀| ^ (1 - θ))) = fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x + Lambda1Inf Ω s t θ x₀ * uInf x ^ θ * vInf x₀ ^ (1 - θ)) by
      ext φ x; rw [abs_of_nonneg (hnnInf x).1, abs_of_nonneg (hnnInf x₀).2]] at hsol_eig
  have hsol_abs : IsViscSol Ω Ω (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
      Lambda1Inf Ω s t θ x₀ * |φ x| ^ θ * |vInf x₀| ^ (1 - θ))) (fun _ ↦ 0) uInf := by
    rw [show (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
        Lambda1Inf Ω s t θ x₀ * |φ x| ^ θ * |vInf x₀| ^ (1 - θ))) = fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x + (Lambda1Inf Ω s t θ x₀ * |vInf x₀| ^ (1 - θ)) * |φ x| ^ θ) by
      ext φ x; ring_nf]
    exact (isViscSol_limP1_abs_iff_nonneg (fun x ↦ (hnnInf x).1)).mpr (by
      rw [show (fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x + (Lambda1Inf Ω s t θ x₀ *
          |vInf x₀| ^ (1 - θ)) * uInf x ^ θ)) = fun φ x ↦ max (LInf s φ x) (LInfMinus s φ x +
          Lambda1Inf Ω s t θ x₀ * uInf x ^ θ * vInf x₀ ^ (1 - θ)) by
        ext φ x; rw [abs_of_nonneg (hnnInf x₀).2]; ring_nf]; exact hsol_nonneg)
  exact ⟨g, u_n, v_n, uInf, vInf, hg_mono, hev_thm1, hu_unif, hv_unif, hnnInf,
    hsol_abs, hsol_nonneg, visc_supersol_limit_zero hΩo hΩb ht0 ht1 hp_g hvInfC
      ((hg_mono.tendsto_atTop.eventually hev_thm1).mono fun _ h ↦
        ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp_iff ..).mp h.1).1).2).1)
      hv_unif (hev_visc.mono fun _ h ↦ h.2.2),
    visc_limit_harmonic hΩo hΩb (hΩo.sdiff isClosed_singleton) Set.sdiff_subset ht0 ht1 hp_g hvInfC
      (by simpa only [supNorm_apply] using hv_unif) (hev_visc.mono fun _ h ↦ h.2.1)⟩

end

end Papers.arxiv_2304_00315
