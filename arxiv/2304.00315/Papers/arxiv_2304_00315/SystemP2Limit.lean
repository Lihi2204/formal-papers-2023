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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2304_00315.GammaConv
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey
import Papers.arxiv_2304_00315.SystemP2
import Papers.arxiv_2304_00315.ViscosityLimit
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Limiting Eigenvalue, Asymptotic Minimizers, and Viscosity PDEs for System $(P_p^2)$

Asymptotic analysis as $p \to \infty$ for system $(P_p^2)$ in H. Bueno and A. H. S. Medeiros,
*On the limiting problems for two eigenvalue systems and variations* (`arXiv:2304.00315`),
proved under standard Lean axioms: `lambda1_2_rpow_tendsto`, `thm32_repaired`,
`thm32_of_incenters`, `prop_visc_P2_repaired`, and `thm42`.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Private Helpers -/

private theorem memW0sp_zero' {r p : ℝ} (hp : 0 < p) : MemW0sp Ω r p (0 : Rn N → ℝ) := by
  rw [memW0sp_iff, memC0_iff]
  refine ⟨⟨continuous_const, fun _ _ ↦ rfl⟩, fun htop ↦ ?_⟩
  have hpow : gagliardo r p (0 : Rn N → ℝ) ^ p = 0 := by
    rw [gagliardo_pow_eq_lintegral hp]
    exact (lintegral_congr fun _ ↦ by simp [ENNReal.zero_rpow_of_pos hp]).trans lintegral_zero
  rw [htop, ENNReal.top_rpow_of_pos hp] at hpow; exact ENNReal.top_ne_zero hpow

private theorem fracPLapPairing_zero_right' (r p : ℝ) (u : Rn N → ℝ) :
    fracPLapPairing r p u 0 = 0 := by rw [fracPLapPairing_def]; simp

private theorem Qstp2_nonneg' (s t : ℝ) {p : ℝ} (hp : 0 < p) (α β : ℝ → ℝ) (x₁ x₂ : Rn N)
    (u v : Rn N → ℝ) : 0 ≤ Qstp2 s t p α β x₁ x₂ u v := by
  rw [Qstp2_apply, denomP2_apply]
  exact div_nonneg (add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg s p u) p))
    (mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg t p v) p)))
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

private theorem gagliardoReal_le_of_Qstp2_rpow_le {s t p B : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ} (hSp : MemSp2 Ω s t p α β x₁ x₂ u v)
    (hQ : (Qstp2 s t p α β x₁ x₂ u v) ^ ((1 : ℝ) / p) ≤ B) :
    gagliardoReal s p u ≤ Real.exp 1 * B ∧ gagliardoReal t p v ≤ Real.exp 1 * B := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hQnn := Qstp2_nonneg' s t hp0 α β x₁ x₂ u v
  have hQle : (1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p ≤ B ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hQnn _) hQ hp0.le
    rwa [← Real.rpow_mul hQnn, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Qstp2_apply, ((memSp2_iff ..).mp hSp).2, div_one] at h1
  have hp_exp : p ^ ((1 : ℝ) / p) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp0, mul_one_div]
    exact Real.exp_le_exp.mpr ((div_le_one hp0).mpr (by linarith [Real.log_le_sub_one_of_pos hp0]))
  have hbd : ∀ {a : ℝ}, 0 ≤ a → (1 / p) * a ^ p ≤ B ^ p → a ≤ Real.exp 1 * B := fun {a} ha0 h1 ↦ by
    have h2 : a ^ p ≤ p * B ^ p := by
      have := mul_le_mul_of_nonneg_left h1 hp0.le
      rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at this
    have h3 := Real.rpow_le_rpow (Real.rpow_nonneg ha0 p) h2 (by positivity : 0 ≤ (1 : ℝ) / p)
    rw [← Real.rpow_mul ha0, mul_one_div_cancel hp0.ne', Real.rpow_one, Real.mul_rpow hp0.le
      (Real.rpow_nonneg hB p), ← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hp_exp hB)
  have h1p : 0 ≤ 1 / p := by positivity
  exact ⟨hbd (gagliardoReal_nonneg s p u)
      (by linarith [mul_nonneg h1p (Real.rpow_nonneg (gagliardoReal_nonneg t p v) p)]),
    hbd (gagliardoReal_nonneg t p v)
      (by linarith [mul_nonneg h1p (Real.rpow_nonneg (gagliardoReal_nonneg s p u) p)])⟩

private theorem pointwise_tendsto_of_supNorm_ev (hΩb : Bornology.IsBounded Ω)
    {w : ℕ → Rn N → ℝ} {wInf : Rn N → ℝ} (hw : ∀ᶠ k in atTop, MemC0 Ω (w k))
    (hwInf : MemC0 Ω wInf)
    (hunif : Tendsto (fun k ↦ supNorm (fun x ↦ w k x - wInf x)) atTop (𝓝 0)) (x : Rn N) :
    Tendsto (fun k ↦ w k x) atTop (𝓝 (wInf x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hunif
  filter_upwards [hw] with k hwk
  obtain ⟨hc1, hz1⟩ := (memC0_iff Ω (w k)).mp hwk; obtain ⟨hc2, hz2⟩ := (memC0_iff Ω wInf).mp hwInf
  rw [Real.norm_eq_abs]; exact abs_le_supNorm_of_memC0 hΩb ((memC0_iff ..).mpr
    ⟨hc1.sub hc2, fun y hy ↦ by rw [Pi.sub_apply, hz1 y hy, hz2 y hy, sub_self]⟩) x

private theorem memSInf2_of_FInf2_le {s t θ c : ℝ} (hc : 0 ≤ c) {x₁ x₂ : Rn N}
    {u v : Rn N → ℝ} (hF : FInf2 Ω s t θ x₁ x₂ u v ≤ ENNReal.ofReal c) :
    MemSInf2 Ω s t θ x₁ x₂ u v ∧ GInf2 s t θ x₁ x₂ u v ≤ c := by
  have hS : MemSInf2 Ω s t θ x₁ x₂ u v := by
    by_contra hnot; rw [FInf2_of_not_memSInf2 hnot] at hF
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hF)
  rw [FInf2_of_memSInf2 hS] at hF; exact ⟨hS, (ENNReal.ofReal_le_ofReal_iff hc).mp hF⟩

private theorem lambda1Inf_2_le_GInf2_of_memSInf2 {s t θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₁ x₂ : Rn N} {u v : Rn N → ℝ} (hS : MemSInf2 Ω s t θ x₁ x₂ u v) :
    Lambda1Inf_2 Ω s t θ x₁ x₂ ≤ GInf2 s t θ x₁ x₂ u v := by
  obtain ⟨hX, hnorm⟩ := (memSInf2_iff ..).mp hS
  rw [Lambda1Inf_2_def]
  exact csInf_le ⟨0, fun _ ⟨u', v', _, hr⟩ ↦ hr ▸ by
    rw [GInf2_apply]; exact div_nonneg (le_max_of_le_left (holderSeminorm_nonneg s u'))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))⟩
    ⟨u, v, (memXstInfStar2_iff ..).mpr ⟨hX,
      fun h0 ↦ by simp [h0, Real.zero_rpow hθ0.ne'] at hnorm,
      fun h0 ↦ by simp [h0, Real.zero_rpow (sub_pos.mpr hθ1).ne'] at hnorm⟩, rfl⟩

private theorem memC0Holder_smul_bound {σ c : ℝ} (hσ0 : 0 < σ) (hc : 0 < c) {u : Rn N → ℝ}
    (hu : MemC0Holder Ω σ u) (hH : holderSeminorm σ u = 1) :
    MemC0Holder Ω σ (fun x ↦ c * u x) ∧ holderSeminorm σ (fun x ↦ c * u x) ≤ c := by
  obtain ⟨⟨huc, huz⟩, huH⟩ := by simpa only [memC0Holder_iff, memC0_iff] using hu
  have h := holderSeminorm_le_of_bound hσ0 hc.le (u := fun x ↦ c * u x) fun x y ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    have hb := abs_sub_le_holderSeminorm hσ0 huH x y; rw [hH, one_mul] at hb
    exact mul_le_mul_of_nonneg_left hb hc.le
  exact ⟨(memC0Holder_iff ..).mpr ⟨(memC0_iff ..).mpr
    ⟨continuous_const.mul huc, fun x hx ↦ by rw [huz x hx, mul_zero]⟩, h.1⟩, h.2⟩

private theorem exists_subseq_liminf_P2 [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {s t θ B : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) (hB : 0 ≤ B) {x₁ x₂ : Rn N}
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hp₀ : ∀ n, (N : ℝ) / s + 1 ≤ p n)
    {u v : ℕ → Rn N → ℝ} (hSp : ∀ n, MemSp2 Ω s t (p n) α β x₁ x₂ (u n) (v n))
    (hQ : ∀ n, (Qstp2 s t (p n) α β x₁ x₂ (u n) (v n)) ^ ((1 : ℝ) / p n) ≤ B) :
    ∃ (ψ : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono ψ ∧ MemC0 Ω uInf ∧ MemC0 Ω vInf ∧
      Tendsto (fun m ↦ supNorm (fun x ↦ u (ψ m) x - uInf x)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ supNorm (fun x ↦ v (ψ m) x - vInf x)) atTop (𝓝 0) ∧
      FInf2 Ω s t θ x₁ x₂ uInf vInf ≤
        liminf (fun m ↦ Fp2 Ω s t (p (ψ m)) α β x₁ x₂ (u (ψ m)) (v (ψ m))) atTop := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  have hM : ∀ n, gagliardoReal s (p n) (u n) ≤ Real.exp 1 * B ∧
      gagliardoReal t (p n) (v n) ≤ Real.exp 1 * B := fun n ↦ gagliardoReal_le_of_Qstp2_rpow_le
    (by linarith [hp₀ n, div_nonneg (Nat.cast_nonneg N) hs0.le]) hB (hSp n) (hQ n)
  obtain ⟨uInf, φ₁, hφ₁, huInf, -, hu_u⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb hs0 hs1
    (lt_add_one _) hp₀ (fun n ↦ ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp n)).1).1)
    (fun n ↦ (hM n).1)
  obtain ⟨vInf, φ₂, hφ₂, hvInf, -, hv_u⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb ht0 ht1
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt (lt_add_one _))
    (pseq := fun k ↦ p (φ₁ k)) (fun k ↦ hp₀ (φ₁ k))
    (fun k ↦ ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp (φ₁ k))).1).2) (fun k ↦ (hM (φ₁ k)).2)
  have hu_sup : Tendsto (fun m ↦ supNorm (fun x ↦ u (φ₁ (φ₂ m)) x - uInf x)) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def] using hu_u.comp hφ₂.tendsto_atTop
  have hv_sup : Tendsto (fun m ↦ supNorm (fun x ↦ v (φ₁ (φ₂ m)) x - vInf x)) atTop (𝓝 0) := by
    simpa only [supNorm_apply] using hv_u
  exact ⟨fun m ↦ φ₁ (φ₂ m), uInf, vInf, hφ₁.comp hφ₂, huInf, hvInf, hu_sup, hv_sup,
    thm2_P2_liminf hΩb hs0 hs1 ht0 ht1 hExp (hp.comp (hφ₁.comp hφ₂).tendsto_atTop)
      (fun m ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp
        (hSp (φ₁ (φ₂ m)))).1).1).1)
      (fun m ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp
        (hSp (φ₁ (φ₂ m)))).1).2).1) huInf hvInf hu_sup hv_sup⟩

private theorem exists_almost_min_memSp2 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ p : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    ∃ u v : Rn N → ℝ, MemSp2 Ω s t p α β x₁ x₂ u v ∧
      Qstp2 s t p α β x₁ x₂ u v < 2 * Lambda1_2 Ω s t p α β x₁ x₂ := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  have hp1 : 1 < p := ((one_lt_div hs0).mpr (hs1.trans_le hN1)).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨-, -, hαβ⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hlam := lambda1_2_pos hΩo hΩb hs0 hst ht1 hExp hp hx₁ hx₂
  have hneS : {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧
      r = Qstp2 s t p α β x₁ x₂ u v}.Nonempty := by
    obtain ⟨u, hu, -, hu_pos⟩ := exists_pos_memW0sp_at hΩo hΩb hs0 hs1 hp1.le hx₁
    obtain ⟨v, hv, -, hv_pos⟩ := exists_pos_memW0sp_at hΩo hΩb ht0 ht1 hp1.le hx₂
    exact ⟨_, u, v, (memXstpStar2_iff ..).mpr
      ⟨(memXstp_iff ..).mpr ⟨hu, hv⟩, hu_pos.ne', hv_pos.ne'⟩, rfl⟩
  obtain ⟨_, ⟨u₀, v₀, huv₀, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hneS
    (show sInf _ < 2 * Lambda1_2 Ω s t p α β x₁ x₂ by rw [← Lambda1_2_def]; linarith)
  obtain ⟨⟨hu₀, hv₀⟩, hu1, hv2⟩ := by simpa only [memXstpStar2_iff, memXstp_iff] using huv₀
  set d : ℝ := denomP2 p α β x₁ x₂ u₀ v₀
  have hd_pos : 0 < d := by
    dsimp [d]; rw [denomP2_apply]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu1) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv2) _)
  set c : ℝ := d ^ (-(1 / p)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hd_pos _
  have hcp : c ^ p = d⁻¹ := by
    dsimp [c]; rw [← Real.rpow_mul hd_pos.le,
      show -(1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
  have hden_c : denomP2 p α β x₁ x₂ (fun x ↦ c * u₀ x) (fun x ↦ c * v₀ x) = 1 := by
    rw [denomP2_apply, abs_mul, abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _),
      Real.mul_rpow hc_pos.le (abs_nonneg _)]
    have hcab : c ^ (α p) * c ^ (β p) = c ^ p := by rw [← Real.rpow_add hc_pos, hαβ]
    have hre : c ^ (α p) * |u₀ x₁| ^ (α p) * (c ^ (β p) * |v₀ x₂| ^ (β p)) =
        (c ^ (α p) * c ^ (β p)) * d := by dsimp [d]; rw [denomP2_apply]; ring
    rw [hre, hcab, hcp, inv_mul_cancel₀ hd_pos.ne']
  have hsmul : ∀ {r : ℝ} {w : Rn N → ℝ}, MemW0sp Ω r p w → MemW0sp Ω r p (fun x ↦ c * w x) := by
    intro r w hw; rw [memW0sp_iff, memC0_iff] at hw ⊢
    exact ⟨⟨continuous_const.mul hw.1.1, fun x hx ↦ by rw [hw.1.2 x hx, mul_zero]⟩,
      by rw [gagliardo_smul hp0 c _]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.2⟩
  refine ⟨fun x ↦ c * u₀ x, fun x ↦ c * v₀ x, (memSp2_iff ..).mpr
    ⟨(memXstp_iff ..).mpr ⟨hsmul hu₀, hsmul hv₀⟩, hden_c⟩, ?_⟩
  rw [Qstp2_apply] at hr_lt; rw [Qstp2_apply, hden_c, div_one, gagliardoReal_smul hp0 c u₀,
    gagliardoReal_smul hp0 c v₀, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le
    (gagliardoReal_nonneg s p u₀), Real.mul_rpow hc_pos.le (gagliardoReal_nonneg t p v₀), hcp]
  rwa [show (1 / p) * (d⁻¹ * gagliardoReal s p u₀ ^ p) + (1 / p) * (d⁻¹ * gagliardoReal t p v₀ ^ p)
    = ((1 / p) * gagliardoReal s p u₀ ^ p + (1 / p) * gagliardoReal t p v₀ ^ p) / d by
    field_simp [hd_pos.ne']]

/-! ### Eigenvalue Limit -/

/-- Convergence of the $p_n$-th root of the principal eigenvalue $\Lambda_1^{(2)}(p_n)$ to
$\Lambda_{1,\infty}^{(2)}$ as $p_n \to \infty$. -/
theorem lambda1_2_rpow_tendsto [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) atTop
      (𝓝 (Lambda1Inf_2 Ω s t θ x₁ x₂)) := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  obtain ⟨hθ0, hθ1, hαβ_all, -⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hd₁ := distBoundary_pos_of_mem hΩo hΩb hx₁; have hd₂ := distBoundary_pos_of_mem hΩo hΩb hx₂
  set LInf : ℝ := Lambda1Inf_2 Ω s t θ x₁ x₂
  have hLInf_eq : LInf = 1 / (distBoundary Ω x₁ ^ (s * θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) :=
    lambda1Inf_2_eq hΩo hΩb hs0 hst ht1 hθ0 hθ1 hx₁ hx₂
  have hLInf_pos : 0 < LInf := by rw [hLInf_eq]; positivity
  have hupper : ∀ ε > 0, ∀ᶠ n in atTop,
      (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n) < LInf + ε := fun ε hε ↦ by
    let u₀ : Rn N → ℝ := coneFun x₁ (distBoundary Ω x₁) s
    let v₀ : Rn N → ℝ := coneFun x₂ (distBoundary Ω x₂) t
    have hu_h := memC0Holder_smul_bound hs0 hLInf_pos
      (memC0Holder_coneFun (c := x₁) hs0 hs1.le (ball_subset_of_le_distBoundary le_rfl))
      (holderSeminorm_coneFun hd₁ hs0 hs1.le)
    have hv_h := memC0Holder_smul_bound ht0 hLInf_pos
      (memC0Holder_coneFun (c := x₂) ht0 ht1.le (ball_subset_of_le_distBoundary le_rfl))
      (holderSeminorm_coneFun hd₂ ht0 ht1.le)
    have hnorm : |LInf * u₀ x₁| ^ θ * |LInf * v₀ x₂| ^ (1 - θ) = 1 := by
      dsimp only [u₀, v₀]
      rw [coneFun_center hd₁, coneFun_center hd₂, abs_of_pos (mul_pos hLInf_pos (by positivity)),
        abs_of_pos (mul_pos hLInf_pos (by positivity)), Real.mul_rpow hLInf_pos.le (by positivity),
        Real.mul_rpow hLInf_pos.le (by positivity), ← Real.rpow_mul hd₁.le, ← Real.rpow_mul hd₂.le,
        mul_comm t (1 - θ)]
      have hre : LInf ^ θ * distBoundary Ω x₁ ^ (s * θ) *
          (LInf ^ (1 - θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) = (LInf ^ θ * LInf ^ (1 - θ)) *
          (distBoundary Ω x₁ ^ (s * θ) * distBoundary Ω x₂ ^ ((1 - θ) * t)) := by ring
      rw [hre, ← Real.rpow_add hLInf_pos, add_sub_cancel, Real.rpow_one, hLInf_eq,
        one_div_mul_cancel (by positivity)]
    have hSInf : MemSInf2 Ω s t θ x₁ x₂ (fun x ↦ LInf * u₀ x) (fun x ↦ LInf * v₀ x) :=
      (memSInf2_iff ..).mpr ⟨(memXstInf_iff ..).mpr ⟨hu_h.1, hv_h.1⟩, hnorm⟩
    obtain ⟨U, V, -, -, -, hlimsup⟩ := thm2_P2_limsup hΩo hΩb hs0 hs1 ht0 ht1 hExp hp
      ((memC0Holder_iff ..).mp hu_h.1).1 ((memC0Holder_iff ..).mp hv_h.1).1
    have hFInf_le : FInf2 Ω s t θ x₁ x₂ (fun x ↦ LInf * u₀ x) (fun x ↦ LInf * v₀ x) ≤
        ENNReal.ofReal LInf := by
      rw [FInf2_of_memSInf2 hSInf, GInf2_apply, hnorm, div_one]
      exact ENNReal.ofReal_le_ofReal (max_le hu_h.2 hv_h.2)
    have hle_ev : ∀ᶠ n in atTop,
        ENNReal.ofReal ((Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) ≤
          Fp2 Ω s t (p n) α β x₁ x₂ (U n) (V n) := by
      filter_upwards [hp.eventually (eventually_gt_atTop ((N : ℝ) / s))] with n hpn
      by_cases hSp : MemSp2 Ω s t (p n) α β x₁ x₂ (U n) (V n)
      · rw [Fp2_of_memSp2 hSp]; obtain ⟨hα1, hβ1, -⟩ := hαβ_all (p n) hpn
        have hpn0 : 0 < p n :=
          (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hs0).trans hpn
        obtain ⟨hX, hden⟩ := (memSp2_iff ..).mp hSp; rw [denomP2_apply] at hden
        have hStar : MemXstpStar2 Ω s t (p n) x₁ x₂ (U n) (V n) := (memXstpStar2_iff ..).mpr ⟨hX,
          fun h0 ↦ by simp [h0, Real.zero_rpow (zero_lt_one.trans hα1).ne'] at hden,
          fun h0 ↦ by simp [h0, Real.zero_rpow (zero_lt_one.trans hβ1).ne'] at hden⟩
        have hleQ : Lambda1_2 Ω s t (p n) α β x₁ x₂ ≤ Qstp2 s t (p n) α β x₁ x₂ (U n) (V n) := by
          rw [Lambda1_2_def]
          exact csInf_le ⟨0, fun _ ⟨u', v', _, hr⟩ ↦ hr ▸ Qstp2_nonneg' s t hpn0 α β x₁ x₂ u' v'⟩
            ⟨U n, V n, hStar, rfl⟩
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (lambda1_2_pos hΩo hΩb hs0 hst ht1 hExp hpn hx₁ hx₂).le hleQ (by positivity))
      · rw [Fp2_of_not_memSp2 hSp]; exact le_top
    have hls_lt := lt_of_le_of_lt ((limsup_le_limsup hle_ev).trans (hlimsup.trans hFInf_le))
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith : LInf < LInf + ε))
    filter_upwards [Filter.eventually_lt_of_limsup_lt hls_lt] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hn
  have hlower : ∀ ε > 0, ∀ᶠ n in atTop,
      LInf - ε < (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n) := fun ε hε ↦ by
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨g, hg_mono, hg_prop⟩ := Filter.extraction_of_frequently_atTop
      ((hnot.mono fun _ h ↦ not_lt.mp h).and_eventually
        (hp.eventually (eventually_ge_atTop ((N : ℝ) / s + 1))))
    have hq_lim : Tendsto (fun k ↦ p (g k)) atTop atTop := hp.comp hg_mono.tendsto_atTop
    have hq_s : ∀ k, (N : ℝ) / s < p (g k) := fun k ↦ (lt_add_one _).trans_le (hg_prop k).2
    have hq_ge1 : ∀ k, 1 ≤ p (g k) := fun k ↦ by
      linarith [(hg_prop k).2, div_nonneg (Nat.cast_nonneg N) hs0.le]
    choose u_k v_k hSp_k hQ_k using fun k ↦
      exists_almost_min_memSp2 hΩo hΩb hs0 hst ht1 hExp (hq_s k) hx₁ hx₂
    have hQ_rpow : ∀ k, (Qstp2 s t (p (g k)) α β x₁ x₂ (u_k k) (v_k k)) ^ ((1 : ℝ) / p (g k)) ≤
        (2 : ℝ) ^ ((1 : ℝ) / p (g k)) * (LInf - ε) := fun k ↦ by
      have hlam_pos := lambda1_2_pos hΩo hΩb hs0 hst ht1 hExp (hq_s k) hx₁ hx₂
      have hqk0 : 0 < p (g k) := zero_lt_one.trans_le (hq_ge1 k)
      exact (Real.rpow_le_rpow (Qstp2_nonneg' s t hqk0 α β x₁ x₂ _ _)
        (hQ_k k).le (by positivity)).trans
        ((Real.mul_rpow zero_le_two hlam_pos.le).trans_le
          (mul_le_mul_of_nonneg_left (hg_prop k).1 (Real.rpow_nonneg zero_le_two _)))
    have hLε_nn : 0 ≤ LInf - ε :=
      (Real.rpow_nonneg (lambda1_2_pos hΩo hΩb hs0 hst ht1 hExp (hq_s 0) hx₁ hx₂).le _).trans
        (hg_prop 0).1
    obtain ⟨ψ, uInf, vInf, hψ_mono, -, -, -, -, hlsc⟩ := exists_subseq_liminf_P2 hΩb hs0 hst ht1
      hExp (B := 2 * LInf) (by positivity) hq_lim (fun k ↦ (hg_prop k).2) hSp_k (fun k ↦
        (hQ_rpow k).trans (by
          have h2 : (2 : ℝ) ^ ((1 : ℝ) / p (g k)) ≤ 2 := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
              (div_le_one_of_le₀ (hq_ge1 k) (zero_lt_one.trans_le (hq_ge1 k)).le)
          nlinarith))
    have h2_lim : Tendsto (fun m ↦ ENNReal.ofReal
        ((2 : ℝ) ^ ((1 : ℝ) / p (g (ψ m))) * (LInf - ε))) atTop
        (𝓝 (ENNReal.ofReal (LInf - ε))) := (ENNReal.continuous_ofReal.tendsto _).comp (by
      have hdiv : Tendsto (fun m ↦ (1 : ℝ) / p (g (ψ m))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hq_lim.comp hψ_mono.tendsto_atTop)
      simpa only [Function.comp_apply, Real.rpow_zero, one_mul] using
        ((Real.continuousAt_const_rpow (two_ne_zero : (2 : ℝ) ≠ 0)).tendsto.comp hdiv).mul_const _)
    obtain ⟨hSInf, hG_le⟩ := memSInf2_of_FInf2_le hLε_nn
      ((hlsc.trans (liminf_le_liminf (Eventually.of_forall fun m ↦ by
        rw [Fp2_of_memSp2 (hSp_k (ψ m))]
        exact ENNReal.ofReal_le_ofReal (hQ_rpow (ψ m))))).trans_eq h2_lim.liminf_eq)
    linarith [lambda1Inf_2_le_GInf2_of_memSInf2 hθ0 hθ1 hSInf]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hupper ε hε).and (hlower ε hε))
  refine ⟨K, fun n hn ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hK n hn).2], by linarith [(hK n hn).1]⟩

/-! ### Repaired Asymptotic Behavior of Minimizers -/

/-- Repaired asymptotic convergence of ground states of system $(P_{p_n}^2)$ as $p_n \to \infty$,
replacing the literal inradius denominator with exact boundary distances at $x_1$ and $x_2$. -/
theorem thm32_repaired [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hp_gt : ∀ n, (N : ℝ) / s < p n)
    {u_n v_n : ℕ → Rn N → ℝ}
    (hSp : ∀ n, MemSp2 Ω s t (p n) α β x₁ x₂ (u_n n) (v_n n))
    (hmin : ∀ n, Qstp2 s t (p n) α β x₁ x₂ (u_n n) (v_n n) = Lambda1_2 Ω s t (p n) α β x₁ x₂)
    (hu_nn : ∀ n x, 0 ≤ u_n n x) (hv_nn : ∀ n x, 0 ≤ v_n n x)
    (hsol : ∀ n, IsWeakSolP2 Ω s t (p n) α β x₁ x₂
      (Lambda1_2 Ω s t (p n) α β x₁ x₂) (u_n n) (v_n n)) :
    Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) atTop
        (𝓝 (Lambda1Inf_2 Ω s t θ x₁ x₂)) ∧
    Lambda1Inf_2 Ω s t θ x₁ x₂ =
        distBoundary Ω x₁ ^ (-s * θ) * distBoundary Ω x₂ ^ (-(1 - θ) * t) ∧
    ∃ (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ u_n (g k) x - uInf x)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ v_n (g k) x - vInf x)) atTop (𝓝 0) ∧
      MemSInf2 Ω s t θ x₁ x₂ uInf vInf ∧
      GInf2 s t θ x₁ x₂ uInf vInf = Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      holderSeminorm s uInf ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      holderSeminorm t vInf ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧ uInf x₁ ^ θ * vInf x₂ ^ (1 - θ) = 1 ∧
      (∀ x, uInf x ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ * distBoundary Ω x ^ s) ∧
      (∀ x, vInf x ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ * distBoundary Ω x ^ t) ∧
      (∀ x, uInf x ≤ uInf x₁ ∧ vInf x ≤ vInf x₂) := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  obtain ⟨hθ0, hθ1, -, -⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hlam_lim := lambda1_2_rpow_tendsto hΩo hΩb hs0 hst ht1 hExp hx₁ hx₂ hp
  have hLInf_eq : Lambda1Inf_2 Ω s t θ x₁ x₂ =
      distBoundary Ω x₁ ^ (-s * θ) * distBoundary Ω x₂ ^ (-(1 - θ) * t) := by
    rw [lambda1Inf_2_eq hΩo hΩb hs0 hst ht1 hθ0 hθ1 hx₁ hx₂, show -s * θ = -(s * θ) by ring,
      show -(1 - θ) * t = -((1 - θ) * t) by ring, Real.rpow_neg (distBoundary_nonneg Ω x₁),
      Real.rpow_neg (distBoundary_nonneg Ω x₂), one_div, mul_inv]
  set LInf : ℝ := Lambda1Inf_2 Ω s t θ x₁ x₂
  have hLInf_nn : 0 ≤ LInf := hLInf_eq ▸ mul_nonneg
    (Real.rpow_nonneg (distBoundary_nonneg Ω x₁) _) (Real.rpow_nonneg (distBoundary_nonneg Ω x₂) _)
  refine ⟨hlam_lim, hLInf_eq, ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp ((hp.eventually (eventually_ge_atTop ((N : ℝ) / s + 1))).and
    (hlam_lim.eventually (gt_mem_nhds (lt_add_one LInf))))
  obtain ⟨ψ, uInf, vInf, hψ_mono, huInf_C0, hvInf_C0, hu_sup, hv_sup, hlsc⟩ :=
    exists_subseq_liminf_P2 hΩb hs0 hst ht1 hExp (B := LInf + 1) (by linarith)
      (p := fun m ↦ p (m + N₀)) (hp.comp (tendsto_add_atTop_nat N₀))
      (fun m ↦ (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).1) (fun m ↦ hSp (m + N₀))
      (fun m ↦ by rw [hmin (m + N₀)]; exact (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).2.le)
  let g : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hg_mono : StrictMono g := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
  have hFp_lim : Tendsto (fun k ↦ Fp2 Ω s t (p (g k)) α β x₁ x₂ (u_n (g k)) (v_n (g k))) atTop
      (𝓝 (ENNReal.ofReal LInf)) :=
    ((ENNReal.continuous_ofReal.tendsto LInf).comp (hlam_lim.comp hg_mono.tendsto_atTop)).congr
      fun k ↦ by simp only [Function.comp_apply, Fp2_of_memSp2 (hSp (g k)), hmin (g k)]
  obtain ⟨hSInf, hG_le⟩ := memSInf2_of_FInf2_le hLInf_nn (hlsc.trans_eq hFp_lim.liminf_eq)
  have hG_eq : GInf2 s t θ x₁ x₂ uInf vInf = LInf :=
    le_antisymm hG_le (lambda1Inf_2_le_GInf2_of_memSInf2 hθ0 hθ1 hSInf)
  obtain ⟨⟨huH, hvH⟩, hnorm_abs⟩ := by simpa only [memSInf2_iff, memXstInf_iff] using hSInf
  have hmax_eq : max (holderSeminorm s uInf) (holderSeminorm t vInf) = LInf := by
    rwa [GInf2_apply, hnorm_abs, div_one] at hG_eq
  have hHu_le : holderSeminorm s uInf ≤ LInf := hmax_eq ▸ le_max_left _ _
  have hHv_le : holderSeminorm t vInf ≤ LInf := hmax_eq ▸ le_max_right _ _
  have hu_pt := pointwise_tendsto_of_supNorm_ev hΩb (Eventually.of_forall fun k ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp (g k))).1).1).1)
    huInf_C0 hu_sup
  have hv_pt := pointwise_tendsto_of_supNorm_ev hΩb (Eventually.of_forall fun k ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp (g k))).1).2).1)
    hvInf_C0 hv_sup
  have huInf_nn : ∀ x, 0 ≤ uInf x := fun x ↦
    ge_of_tendsto (hu_pt x) (Eventually.of_forall fun k ↦ hu_nn (g k) x)
  have hvInf_nn : ∀ x, 0 ≤ vInf x := fun x ↦
    ge_of_tendsto (hv_pt x) (Eventually.of_forall fun k ↦ hv_nn (g k) x)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  have hle_k : ∀ k, (∀ x, u_n (g k) x ≤ u_n (g k) x₁) ∧ (∀ x, v_n (g k) x ≤ v_n (g k) x₂) :=
    fun k ↦ weakSolP2_le_at_point hΩb
      (((one_lt_div hs0).mpr (hs1.trans_le hN1)).trans (hp_gt (g k)))
      (hsol (g k)) (hu_nn (g k)) (hv_nn (g k))
  exact ⟨g, uInf, vInf, hg_mono, hu_sup, hv_sup, hSInf, hG_eq, hmax_eq, hHu_le, hHv_le,
    fun x ↦ ⟨huInf_nn x, hvInf_nn x⟩,
    by rwa [abs_of_nonneg (huInf_nn x₁), abs_of_nonneg (hvInf_nn x₂)] at hnorm_abs,
    fun x ↦ (abs_of_nonneg (huInf_nn x)).symm.trans_le
      ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb hs0 huH x).trans
        (mul_le_mul_of_nonneg_right hHu_le (Real.rpow_nonneg (distBoundary_nonneg Ω x) s))),
    fun x ↦ (abs_of_nonneg (hvInf_nn x)).symm.trans_le
      ((abs_le_holderSeminorm_mul_distBoundary hΩo hΩb ht0 hvH x).trans
        (mul_le_mul_of_nonneg_right hHv_le (Real.rpow_nonneg (distBoundary_nonneg Ω x) t))),
    fun x ↦
      ⟨le_of_tendsto_of_tendsto (hu_pt x) (hu_pt x₁) (Eventually.of_forall fun k ↦ (hle_k k).1 x),
       le_of_tendsto_of_tendsto (hv_pt x) (hv_pt x₂) (Eventually.of_forall fun k ↦ (hle_k k).2 x)⟩⟩

/-- Specialization of `thm32_repaired` when both $x_1$ and $x_2$ are incenters of $\Omega$. -/
theorem thm32_of_incenters [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hx₁_eq : distBoundary Ω x₁ = inradius Ω) (hx₂_eq : distBoundary Ω x₂ = inradius Ω)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) (hp_gt : ∀ n, (N : ℝ) / s < p n)
    {u_n v_n : ℕ → Rn N → ℝ} (hSp : ∀ n, MemSp2 Ω s t (p n) α β x₁ x₂ (u_n n) (v_n n))
    (hmin : ∀ n, Qstp2 s t (p n) α β x₁ x₂ (u_n n) (v_n n) = Lambda1_2 Ω s t (p n) α β x₁ x₂)
    (hu_nn : ∀ n x, 0 ≤ u_n n x) (hv_nn : ∀ n x, 0 ≤ v_n n x)
    (hsol : ∀ n, IsWeakSolP2 Ω s t (p n) α β x₁ x₂ (Lambda1_2 Ω s t (p n) α β x₁ x₂)
      (u_n n) (v_n n)) :
    Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) atTop
        (𝓝 (1 / inradius Ω ^ (s * θ + (1 - θ) * t))) ∧
    ∃ (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ u_n (g k) x - uInf x)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ v_n (g k) x - vInf x)) atTop (𝓝 0) ∧
      MemSInf2 Ω s t θ x₁ x₂ uInf vInf ∧ (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧
      uInf x₁ ^ θ * vInf x₂ ^ (1 - θ) = 1 ∧
      max (holderSeminorm s uInf) (holderSeminorm t vInf) =
        1 / inradius Ω ^ (s * θ + (1 - θ) * t) ∧
      (s = t → ∀ x, uInf x ≤ distBoundary Ω x ^ s / inradius Ω ^ s ∧
        vInf x ≤ distBoundary Ω x ^ s / inradius Ω ^ s) := by
  obtain ⟨hθ0, hθ1, -, -⟩ := (isExponentPair_iff N s α β θ).mp hExp
  have hL_eq : Lambda1Inf_2 Ω s t θ x₁ x₂ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) := by
    rw [lambda1Inf_2_eq hΩo hΩb hs0 hst ht1 hθ0 hθ1 hx₁ hx₂, hx₁_eq, hx₂_eq,
      ← Real.rpow_add (inradius_pos hΩo hΩb ⟨x₁, hx₁⟩)]
  obtain ⟨hlim, -, g, uInf, vInf, hg_mono, hu_sup, hv_sup, hSInf, -, hmax, -, -, hnn, hnorm,
    hu_bd, hv_bd, -⟩ :=
    thm32_repaired hΩo hΩb hs0 hst ht1 hExp hx₁ hx₂ hp hp_gt hSp hmin hu_nn hv_nn hsol
  rw [hL_eq] at hlim hmax hu_bd hv_bd
  refine ⟨hlim, g, uInf, vInf, hg_mono, hu_sup, hv_sup, hSInf, hnn, hnorm, hmax, fun hst_eq x ↦ ?_⟩
  subst hst_eq; rw [show s * θ + (1 - θ) * s = s by ring] at hu_bd hv_bd
  exact ⟨by have h := hu_bd x; rwa [one_div_mul_eq_div] at h,
    by have h := hv_bd x; rwa [one_div_mul_eq_div] at h⟩

/-! ### Weak-to-Viscosity Bridge and Limiting Viscosity System -/

/-- Sign-consistent weak-to-viscosity bridge for system $(P_p^2)$ when $p > 1/(1 - t)$. -/
theorem prop_visc_P2_repaired [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p lam : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp : 1 / (1 - t) < p)
    (hsol : IsWeakSolP2 Ω s t p α β x₁ x₂ lam u v) :
    IsViscSol Ω (Ω \ {x₁}) (LSp s p) (fun _ ↦ 0) u ∧
    IsViscSol Ω (Ω \ {x₂}) (LSp t p) (fun _ ↦ 0) v ∧
    (0 ≤ lam → 0 ≤ α p → 0 ≤ u x₁ → IsViscSupersol Ω Ω (LSp s p) (fun _ ↦ 0) u) ∧
    (0 ≤ lam → 0 ≤ β p → 0 ≤ v x₂ → IsViscSupersol Ω Ω (LSp t p) (fun _ ↦ 0) v) := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  have hps : 1 / (1 - s) < p :=
    (one_div_le_one_div_of_le (sub_pos.mpr ht1) (sub_le_sub_left hst 1)).trans_lt hp
  have hp0 : 0 < p := (one_div_pos.mpr (sub_pos.mpr ht1)).trans hp
  obtain ⟨hX, heq⟩ := (isWeakSolP2_def ..).mp hsol; obtain ⟨hu, hv⟩ := (memXstp_iff ..).mp hX
  have hsgn_nn : ∀ {q a : ℝ}, 0 ≤ a → 0 ≤ signedPow q a := fun ha ↦ by
    rw [signedPow_def]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ha
  have hzero_visc : ∀ {σ : ℝ} {x₀ : Rn N} {w : Rn N → ℝ}, 0 < σ → σ < 1 → 1 / (1 - σ) < p →
      MemW0sp Ω σ p w → (∀ ψ, MemW0sp Ω σ p ψ → (∀ x, x ∉ Ω \ {x₀} → ψ x = 0) →
        fracPLapPairing σ p w ψ = 0) → IsViscSol Ω (Ω \ {x₀}) (LSp σ p) (fun _ ↦ 0) w :=
    fun hσ0 hσ1 hpσ hw hpair ↦ (isViscSol_iff ..).mpr
      ⟨by simpa only [neg_zero] using weak_supersol_imp_visc_supersol hΩo hΩb
            (hΩo.sdiff isClosed_singleton) sdiff_subset hσ0 hσ1 hpσ hw (f := fun _ ↦ 0)
            continuousOn_const fun ψ hψ _ hsupp ↦ by
              simp only [zero_mul, integral_zero, hpair ψ hψ hsupp, le_rfl],
       by simpa only [neg_zero] using weak_subsol_imp_visc_subsol hΩo hΩb
            (hΩo.sdiff isClosed_singleton) sdiff_subset hσ0 hσ1 hpσ hw (f := fun _ ↦ 0)
            continuousOn_const fun ψ hψ _ hsupp ↦ by
              simp only [zero_mul, integral_zero, hpair ψ hψ hsupp, le_rfl]⟩
  have hsup_visc : ∀ {σ : ℝ} {w : Rn N → ℝ}, 0 < σ → σ < 1 → 1 / (1 - σ) < p → MemW0sp Ω σ p w →
      (∀ ψ, MemW0sp Ω σ p ψ → (∀ x, 0 ≤ ψ x) → 0 ≤ fracPLapPairing σ p w ψ) →
      IsViscSupersol Ω Ω (LSp σ p) (fun _ ↦ 0) w := fun hσ0 hσ1 hpσ hw hnn ↦ by
    simpa only [neg_zero] using weak_supersol_imp_visc_supersol hΩo hΩb hΩo Subset.rfl hσ0 hσ1 hpσ
      hw (f := fun _ ↦ 0) continuousOn_const fun ψ hψ hψ_nn _ ↦ by
        simp only [zero_mul, integral_zero]; exact hnn ψ hψ hψ_nn
  refine ⟨hzero_visc hs0 hs1 hps hu fun ψ hψ hsupp ↦ by
      simpa [fracPLapPairing_zero_right', hsupp x₁ (by simp)] using
        heq ψ 0 ((memXstp_iff ..).mpr ⟨hψ, memW0sp_zero' hp0⟩),
    hzero_visc ht0 ht1 hp hv fun ψ hψ hsupp ↦ by
      simpa [fracPLapPairing_zero_right', hsupp x₂ (by simp)] using
        heq 0 ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero' hp0, hψ⟩),
    fun hlam hα hu1 ↦ hsup_visc hs0 hs1 hps hu fun ψ hψ hψ_nn ↦ by
      have h := heq ψ 0 ((memXstp_iff ..).mpr ⟨hψ, memW0sp_zero' hp0⟩)
      rw [fracPLapPairing_zero_right', add_zero, Pi.zero_apply, mul_zero, add_zero] at h; rw [h]
      exact mul_nonneg hlam (mul_nonneg (mul_nonneg (mul_nonneg hα (hsgn_nn hu1))
        (Real.rpow_nonneg (abs_nonneg _) _)) (hψ_nn x₁)),
    fun hlam hβ hv2 ↦ hsup_visc ht0 ht1 hp hv fun ψ hψ hψ_nn ↦ by
      have h := heq 0 ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero' hp0, hψ⟩)
      rw [fracPLapPairing_zero_right', zero_add, Pi.zero_apply, mul_zero, zero_add] at h; rw [h]
      exact mul_nonneg hlam (mul_nonneg (mul_nonneg (mul_nonneg hβ
        (Real.rpow_nonneg (abs_nonneg _) _)) (hsgn_nn hv2)) (hψ_nn x₂))⟩

private theorem viscSupersol_extend_at_max [NeZero N] {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {x₀ : Rn N} {w : Rn N → ℝ} (hw : MemC0 Ω w)
    (hvisc : IsViscSol Ω (Ω \ {x₀}) (LInf σ) (fun _ ↦ 0) w) (hmax : ∀ x, w x ≤ w x₀) :
    IsViscSupersol Ω Ω (LInf σ) (fun _ ↦ 0) w := by
  rw [isViscSupersol_def]; refine ⟨hw, fun z hz φ hφ hφz hφle ↦ ?_⟩
  by_cases hzx : z = x₀
  · subst hzx
    let S : Set ℝ := (fun y ↦ (φ y - φ z) / ‖z - y‖ ^ σ) '' {y : Rn N | y ≠ z}
    have hS_le : ∀ r ∈ S, r ≤ 0 := fun _ ⟨y, _, hr⟩ ↦ hr ▸ div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((hφle y).trans ((hmax y).trans hφz.symm.le)))
      (Real.rpow_nonneg (norm_nonneg _) _)
    have hPlus : LInfPlus σ φ z ≤ 0 := by rw [LInfPlus_def]; exact Real.sSup_le hS_le le_rfl
    obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφ
    let e : Rn N := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ (1 : ℝ)
    have hL_nn : 0 ≤ L := (abs_nonneg _).trans (by simpa [e] using hφL (z + e) z)
    have hM_nn : 0 ≤ M := (abs_nonneg (φ z)).trans (hφM z)
    have hS_bdd : BddBelow S := ⟨-max L (2 * M), fun _ ⟨y, hy, hr⟩ ↦ hr ▸ by
      have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      have habs : |(φ y - φ z) / ‖z - y‖ ^ σ| ≤ max L (2 * M) := by
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos σ)]
        rcases le_total ‖z - y‖ 1 with hle | hge
        · have h1 : |φ y - φ z| ≤ L * ‖z - y‖ := by rw [norm_sub_rev]; exact hφL y z
          have h2 : ‖z - y‖ / ‖z - y‖ ^ σ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hpos σ)).mpr
            (by simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge' hpos.le hle hσ0.le hσ1.le)
          exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans_eq (mul_div_assoc ..)).trans
            ((mul_le_mul_of_nonneg_left h2 hL_nn).trans (by rw [mul_one]; exact le_max_left _ _))
        · have hdiff : |φ y - φ z| ≤ 2 * M :=
            (abs_sub (φ y) (φ z)).trans (by linarith [hφM y, hφM z])
          exact (div_le_div₀ (by linarith) hdiff one_pos
            (Real.one_le_rpow hge hσ0.le)).trans (by rw [div_one]; exact le_max_right _ _)
      linarith [(abs_le.mp habs).1]⟩
    have hy₀ : z + e ≠ z := fun h ↦ by
      have h0 := congrArg (fun v : Rn N ↦ v.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) h
      simp [e] at h0
    have hMinus : LInfMinus σ φ z ≤ 0 := by
      rw [LInfMinus_def]; exact (csInf_le hS_bdd ⟨_, hy₀, rfl⟩).trans (hS_le _ ⟨_, hy₀, rfl⟩)
    rw [LInf_def]; linarith
  · exact ((isViscSupersol_def ..).mp ((isViscSol_iff ..).mp hvisc).1).2 z ⟨hz, hzx⟩ φ hφ hφz hφle

/-- Limiting viscosity PDEs for system $(P_p^2)$: any uniform limit $(u_\infty, v_\infty)$ of
nonnegative weak solutions satisfies $L_{s,\infty} u_\infty = 0$ in $\Omega \setminus \{x_1\}$
and $L_{t,\infty} v_\infty = 0$ in $\Omega \setminus \{x_2\}$, is a global viscosity supersolution
on $\Omega$, and attains its global maxima at $x_1$ and $x_2$. -/
theorem thm42 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {p lam : ℕ → ℝ} (hp : Tendsto p atTop atTop) {u_n v_n : ℕ → Rn N → ℝ} {uInf vInf : Rn N → ℝ}
    (huInf : MemC0 Ω uInf) (hvInf : MemC0 Ω vInf)
    (hunif_u : Tendsto (fun n ↦ supNorm (fun x ↦ u_n n x - uInf x)) atTop (𝓝 0))
    (hunif_v : Tendsto (fun n ↦ supNorm (fun x ↦ v_n n x - vInf x)) atTop (𝓝 0))
    (hsol : ∀ᶠ n in atTop, IsWeakSolP2 Ω s t (p n) α β x₁ x₂ (lam n) (u_n n) (v_n n))
    (hu_nn : ∀ᶠ n in atTop, ∀ x, 0 ≤ u_n n x) (hv_nn : ∀ᶠ n in atTop, ∀ x, 0 ≤ v_n n x) :
    IsViscSol Ω (Ω \ {x₁}) (LInf s) (fun _ ↦ 0) uInf ∧
    IsViscSol Ω (Ω \ {x₂}) (LInf t) (fun _ ↦ 0) vInf ∧
    IsViscSupersol Ω Ω (LInf s) (fun _ ↦ 0) uInf ∧
    IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf ∧
    (∀ x, 0 ≤ uInf x ∧ uInf x ≤ uInf x₁) ∧ (∀ x, 0 ≤ vInf x ∧ vInf x ≤ vInf x₂) := by
  have hs1 : s < 1 := hst.trans_lt ht1; have ht0 : 0 < t := hs0.trans_le hst
  have hvisc_ev : ∀ᶠ n in atTop, IsViscSol Ω (Ω \ {x₁}) (LSp s (p n)) (fun _ ↦ 0) (u_n n) ∧
      IsViscSol Ω (Ω \ {x₂}) (LSp t (p n)) (fun _ ↦ 0) (v_n n) := by
    filter_upwards [hsol, hp.eventually (eventually_gt_atTop (1 / (1 - t)))] with n hsn hpn
    have h := prop_visc_P2_repaired hΩo hΩb hs0 hst ht1 hpn hsn; exact ⟨h.1, h.2.1⟩
  have hu_visc := visc_limit_harmonic hΩo hΩb (hΩo.sdiff isClosed_singleton) sdiff_subset hs0 hs1
    hp huInf (by simpa only [supNorm_apply] using hunif_u) (hvisc_ev.mono fun _ h ↦ h.1)
  have hv_visc := visc_limit_harmonic hΩo hΩb (hΩo.sdiff isClosed_singleton) sdiff_subset ht0 ht1
    hp hvInf (by simpa only [supNorm_apply] using hunif_v) (hvisc_ev.mono fun _ h ↦ h.2)
  have hu_pt := pointwise_tendsto_of_supNorm_ev hΩb (hsol.mono fun _ h ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((isWeakSolP2_def ..).mp h).1).1).1) huInf hunif_u
  have hv_pt := pointwise_tendsto_of_supNorm_ev hΩb (hsol.mono fun _ h ↦
    ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((isWeakSolP2_def ..).mp h).1).2).1) hvInf hunif_v
  have hle_ev : ∀ᶠ n in atTop, (∀ x, u_n n x ≤ u_n n x₁) ∧ (∀ x, v_n n x ≤ v_n n x₂) := by
    filter_upwards [hsol, hu_nn, hv_nn, hp.eventually (eventually_gt_atTop 1)] with n hs hu hv hp1
    exact weakSolP2_le_at_point hΩb hp1 hs hu hv
  have hu_bds : ∀ x, 0 ≤ uInf x ∧ uInf x ≤ uInf x₁ := fun x ↦
    ⟨ge_of_tendsto (hu_pt x) (hu_nn.mono fun _ h ↦ h x),
      le_of_tendsto_of_tendsto (hu_pt x) (hu_pt x₁) (hle_ev.mono fun _ h ↦ h.1 x)⟩
  have hv_bds : ∀ x, 0 ≤ vInf x ∧ vInf x ≤ vInf x₂ := fun x ↦
    ⟨ge_of_tendsto (hv_pt x) (hv_nn.mono fun _ h ↦ h x),
      le_of_tendsto_of_tendsto (hv_pt x) (hv_pt x₂) (hle_ev.mono fun _ h ↦ h.2 x)⟩
  exact ⟨hu_visc, hv_visc, viscSupersol_extend_at_max hs0 hs1 huInf hu_visc (fun x ↦ (hu_bds x).2),
    viscSupersol_extend_at_max ht0 ht1 hvInf hv_visc (fun x ↦ (hv_bds x).2), hu_bds, hv_bds⟩

/-- End-to-end instantiation of repaired Theorem `thm32` (`main.tex:777-785`) constructing the
ground-state sequence $(u_{p_n}, v_{p_n})$ from `thm12` directly from standing hypotheses. -/
theorem thm32_exists [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩconn : IsConnected Ω) {s t θ : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (ht1 : t < 1) (hExp : IsExponentPair N s α β θ) {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω)
    (hx₂ : x₂ ∈ Ω) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hp_gt : ∀ n, (N : ℝ) / s < p n) :
    ∃ (u_n v_n : ℕ → Rn N → ℝ) (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      (∀ n, MemSp2 Ω s t (p n) α β x₁ x₂ (u_n n) (v_n n) ∧
        Qstp2 s t (p n) α β x₁ x₂ (u_n n) (v_n n) = Lambda1_2 Ω s t (p n) α β x₁ x₂ ∧
        (∀ x ∈ Ω, 0 < u_n n x ∧ 0 < v_n n x) ∧
        IsWeakSolP2 Ω s t (p n) α β x₁ x₂ (Lambda1_2 Ω s t (p n) α β x₁ x₂) (u_n n) (v_n n)) ∧
      Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) atTop
        (𝓝 (Lambda1Inf_2 Ω s t θ x₁ x₂)) ∧
      Lambda1Inf_2 Ω s t θ x₁ x₂ =
        distBoundary Ω x₁ ^ (-s * θ) * distBoundary Ω x₂ ^ (-(1 - θ) * t) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ u_n (g k) x - uInf x)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ v_n (g k) x - vInf x)) atTop (𝓝 0) ∧
      MemSInf2 Ω s t θ x₁ x₂ uInf vInf ∧
      max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      (∀ x, 0 ≤ uInf x ∧ 0 ≤ vInf x) ∧ uInf x₁ ^ θ * vInf x₂ ^ (1 - θ) = 1 ∧
      (∀ x, uInf x ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ * distBoundary Ω x ^ s) ∧
      (∀ x, vInf x ≤ Lambda1Inf_2 Ω s t θ x₁ x₂ * distBoundary Ω x ^ t) ∧
      (∀ x, uInf x ≤ uInf x₁ ∧ vInf x ≤ vInf x₂) := by
  classical
  have hex : ∀ n : ℕ, ∃ u v : Rn N → ℝ,
      MemSp2 Ω s t (p n) α β x₁ x₂ u v ∧
      Qstp2 s t (p n) α β x₁ x₂ u v = Lambda1_2 Ω s t (p n) α β x₁ x₂ ∧
      (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
      IsWeakSolP2 Ω s t (p n) α β x₁ x₂ (Lambda1_2 Ω s t (p n) α β x₁ x₂) u v := fun n ↦ by
    obtain ⟨_, u, v, h1, h2, h3, h4⟩ := thm12 hΩo hΩb hΩconn hs0 hst ht1 hExp (hp_gt n) hx₁ hx₂
    exact ⟨u, v, h1, h2, h3, h4⟩
  choose u_n v_n h_n using hex
  have hnn : ∀ n x, 0 ≤ u_n n x ∧ 0 ≤ v_n n x := fun n x ↦ by
    by_cases hx : x ∈ Ω
    · exact ⟨((h_n n).2.2.1 x hx).1.le, ((h_n n).2.2.1 x hx).2.le⟩
    · have hxst := ((memSp2_iff ..).mp (h_n n).1).1
      rw [((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).1).1).2 x hx,
        ((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).2).1).2 x hx]
      exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hlam, hL, g, uInf, vInf, hg, hu_s, hv_s, hS, _, hmax, _, _, hnnInf, hnorm, hu_b,
    hv_b, hmax_pt⟩ := thm32_repaired hΩo hΩb hs0 hst ht1 hExp hx₁ hx₂ hp hp_gt
      (fun n ↦ (h_n n).1) (fun n ↦ (h_n n).2.1) (fun n x ↦ (hnn n x).1)
      (fun n x ↦ (hnn n x).2) (fun n ↦ (h_n n).2.2.2)
  exact ⟨u_n, v_n, g, uInf, vInf, hg, h_n, hlam, hL, hu_s, hv_s, hS, hmax, hnnInf, hnorm, hu_b,
    hv_b, hmax_pt⟩

/-- End-to-end instantiation of the final Theorem (`main.tex:789-803`) constructing $(u_n, v_n)$
via `thm12`, passing to the uniform limit $(u_\infty, v_\infty)$ via `thm32_repaired`, and proving
the limiting viscosity system via `thm42`. -/
theorem thm42_exists [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩconn : IsConnected Ω) {s t θ : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (ht1 : t < 1) (hExp : IsExponentPair N s α β θ) {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω)
    (hx₂ : x₂ ∈ Ω) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hp_gt : ∀ n, (N : ℝ) / s < p n) :
    ∃ (u_n v_n : ℕ → Rn N → ℝ) (g : ℕ → ℕ) (uInf vInf : Rn N → ℝ), StrictMono g ∧
      (∀ n, MemSp2 Ω s t (p n) α β x₁ x₂ (u_n n) (v_n n) ∧
        Qstp2 s t (p n) α β x₁ x₂ (u_n n) (v_n n) = Lambda1_2 Ω s t (p n) α β x₁ x₂ ∧
        (∀ x ∈ Ω, 0 < u_n n x ∧ 0 < v_n n x) ∧
        IsWeakSolP2 Ω s t (p n) α β x₁ x₂ (Lambda1_2 Ω s t (p n) α β x₁ x₂) (u_n n) (v_n n)) ∧
      Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n)) atTop
        (𝓝 (Lambda1Inf_2 Ω s t θ x₁ x₂)) ∧
      Lambda1Inf_2 Ω s t θ x₁ x₂ =
        distBoundary Ω x₁ ^ (-s * θ) * distBoundary Ω x₂ ^ (-(1 - θ) * t) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ u_n (g k) x - uInf x)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ supNorm (fun x ↦ v_n (g k) x - vInf x)) atTop (𝓝 0) ∧
      MemSInf2 Ω s t θ x₁ x₂ uInf vInf ∧
      max (holderSeminorm s uInf) (holderSeminorm t vInf) = Lambda1Inf_2 Ω s t θ x₁ x₂ ∧
      uInf x₁ ^ θ * vInf x₂ ^ (1 - θ) = 1 ∧
      IsViscSol Ω (Ω \ {x₁}) (LInf s) (fun _ ↦ 0) uInf ∧
      IsViscSol Ω (Ω \ {x₂}) (LInf t) (fun _ ↦ 0) vInf ∧
      IsViscSupersol Ω Ω (LInf s) (fun _ ↦ 0) uInf ∧
      IsViscSupersol Ω Ω (LInf t) (fun _ ↦ 0) vInf ∧
      (∀ x, 0 ≤ uInf x ∧ uInf x ≤ uInf x₁) ∧ (∀ x, 0 ≤ vInf x ∧ vInf x ≤ vInf x₂) := by
  obtain ⟨u_n, v_n, g, uInf, vInf, hg, h_n, hlam, hL, hu_s, hv_s, hS, hmax, _, hnorm, _, _,
    _⟩ := thm32_exists hΩo hΩb hΩconn hs0 hst ht1 hExp hx₁ hx₂ hp hp_gt
  have huInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf2_iff ..).mp hS).1).1).1
  have hvInfC := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf2_iff ..).mp hS).1).2).1
  have hu_nn : ∀ᶠ n in atTop, ∀ x, 0 ≤ u_n n x := Eventually.of_forall fun n x ↦ by
    by_cases hx : x ∈ Ω
    · exact ((h_n n).2.2.1 x hx).1.le
    · have hxst := ((memSp2_iff ..).mp (h_n n).1).1
      rw [((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).1).1).2 x hx]
  have hv_nn : ∀ᶠ n in atTop, ∀ x, 0 ≤ v_n n x := Eventually.of_forall fun n x ↦ by
    by_cases hx : x ∈ Ω
    · exact ((h_n n).2.2.1 x hx).2.le
    · have hxst := ((memSp2_iff ..).mp (h_n n).1).1
      rw [((memC0_iff ..).mp ((memW0sp_iff ..).mp ((memXstp_iff ..).mp hxst).2).1).2 x hx]
  have h1 := thm42 hΩo hΩb hs0 hst ht1 (hp.comp hg.tendsto_atTop) huInfC hvInfC hu_s hv_s
    (Eventually.of_forall fun k ↦ (h_n (g k)).2.2.2)
    (hg.tendsto_atTop.eventually hu_nn) (hg.tendsto_atTop.eventually hv_nn)
  exact ⟨u_n, v_n, g, uInf, vInf, hg, h_n, hlam, hL, hu_s, hv_s, hS, hmax, hnorm, h1⟩
end
end Papers.arxiv_2304_00315
