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

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2304_00315.Gateaux
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey
import Papers.arxiv_2304_00315.StrongMinPrinciple

/-!
# Existence, Euler–Lagrange Equation, and Pointwise Bounds for System $(P_p^2)$

Variational existence and qualitative properties of ground-state solutions for the two-point
fractional $p$-Laplacian eigenvalue system $(P_p^2)$ in H. Bueno and A. H. S. Medeiros,
*On the limiting problems for two eigenvalue systems and variations* (`arXiv:2304.00315`),
proved under standard Lean axioms.

## Main results

- `lambda1_2_pos`: strict positivity of the principal eigenvalue $\Lambda_1^{(2)}(p)$.
- `weakSolP2_of_minimizer`: normalized minimizers of $Q_{s,t,p}^{(2)}$ are weak solutions of
  $(P_p^2)$ with eigenvalue $\Lambda_1^{(2)}(p)$.
- `thm12`: existence of a strictly positive normalized minimizer and weak solution of $(P_p^2)$.
- `weakSolP2_le_at_point`: nonnegative weak solutions of $(P_p^2)$ attain their global maxima at
  the prescribed points $x_1$ and $x_2$.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Private Algebraic and Space Helpers -/

private theorem one_lt_p_of_div_lt [NeZero N] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : (N : ℝ) / s < p) : 1 < p := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  exact ((one_lt_div hs0).mpr (hs1.trans_le h1)).trans hp

private theorem memW0sp_zero {r p : ℝ} (hp : 0 < p) : MemW0sp Ω r p (0 : Rn N → ℝ) := by
  rw [memW0sp_iff, memC0_iff]
  refine ⟨⟨continuous_const, fun _ _ ↦ rfl⟩, fun htop ↦ ?_⟩
  have hpow : gagliardo r p (0 : Rn N → ℝ) ^ p = 0 := by
    rw [gagliardo_pow_eq_lintegral hp]
    exact (lintegral_congr fun _ ↦ by simp [ENNReal.zero_rpow_of_pos hp]).trans lintegral_zero
  rw [htop, ENNReal.top_rpow_of_pos hp] at hpow
  exact ENNReal.top_ne_zero hpow

private theorem memW0sp_abs {r p : ℝ} (hp : 0 < p) {u : Rn N → ℝ} (hu : MemW0sp Ω r p u) :
    MemW0sp Ω r p (fun x ↦ |u x|) := by
  rw [memW0sp_iff, memC0_iff] at hu ⊢
  exact ⟨⟨hu.1.1.abs, fun x hx ↦ by rw [hu.1.2 x hx, abs_zero]⟩,
    ne_top_of_le_ne_top hu.2 (gagliardo_abs_le hp u)⟩

private theorem memW0sp_smul {r p : ℝ} (hp : 0 < p) (c : ℝ) {u : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) : MemW0sp Ω r p (fun x ↦ c * u x) := by
  rw [memW0sp_iff, memC0_iff] at hu ⊢
  refine ⟨⟨continuous_const.mul hu.1.1, fun x hx ↦ by rw [hu.1.2 x hx, mul_zero]⟩, ?_⟩
  rw [gagliardo_smul hp c u]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2

private theorem memW0sp_add {r p : ℝ} (hp : 1 ≤ p) {u φ : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) (hφ : MemW0sp Ω r p φ) : MemW0sp Ω r p (fun x ↦ u x + φ x) := by
  rw [memW0sp_iff, memC0_iff] at hu hφ ⊢
  exact ⟨⟨hu.1.1.add hφ.1.1, fun x hx ↦ by rw [hu.1.2 x hx, hφ.1.2 x hx, add_zero]⟩,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.2, hφ.2⟩) (gagliardo_add_le hp hu.1.1 hφ.1.1)⟩

private theorem fracPLapPairing_zero_right (r p : ℝ) (u : Rn N → ℝ) :
    fracPLapPairing r p u 0 = 0 := by
  rw [fracPLapPairing_def]; simp

private theorem denomP2_nonneg (p : ℝ) (α β : ℝ → ℝ) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    0 ≤ denomP2 p α β x₁ x₂ u v := by
  rw [denomP2_apply]
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem denomP2_pos {p : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (hu : u x₁ ≠ 0) (hv : v x₂ ≠ 0) : 0 < denomP2 p α β x₁ x₂ u v := by
  rw [denomP2_apply]
  exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv) _)

private theorem denomP2_smul {p c : ℝ} (hc : 0 < c) {α β : ℝ → ℝ}
    (hαβ : α p + β p = p) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    denomP2 p α β x₁ x₂ (fun x ↦ c * u x) (fun x ↦ c * v x) =
      c ^ p * denomP2 p α β x₁ x₂ u v := by
  rw [denomP2_apply, denomP2_apply, abs_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _), Real.mul_rpow hc.le (abs_nonneg _)]
  have hcp : c ^ (α p) * c ^ (β p) = c ^ p := by rw [← Real.rpow_add hc, hαβ]
  linear_combination |u x₁| ^ (α p) * |v x₂| ^ (β p) * hcp

private theorem Qstp2_nonneg {s t p : ℝ} (hp : 0 < p) (α β : ℝ → ℝ) (x₁ x₂ : Rn N)
    (u v : Rn N → ℝ) : 0 ≤ Qstp2 s t p α β x₁ x₂ u v := by
  rw [Qstp2_apply]
  exact div_nonneg (add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg s p u) p))
    (mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg t p v) p)))
    (denomP2_nonneg p α β x₁ x₂ u v)

private theorem Qstp2_smul {s t p c : ℝ} (hp : 0 < p) (hc : 0 < c) {α β : ℝ → ℝ}
    (hαβ : α p + β p = p) (x₁ x₂ : Rn N) (u v : Rn N → ℝ) :
    Qstp2 s t p α β x₁ x₂ (fun x ↦ c * u x) (fun x ↦ c * v x) =
      Qstp2 s t p α β x₁ x₂ u v := by
  rw [Qstp2_apply, Qstp2_apply, gagliardoReal_smul hp c u, gagliardoReal_smul hp c v,
    abs_of_pos hc, Real.mul_rpow hc.le (gagliardoReal_nonneg s p u),
    Real.mul_rpow hc.le (gagliardoReal_nonneg t p v), denomP2_smul hc hαβ]
  rw [show (1 / p) * (c ^ p * gagliardoReal s p u ^ p) +
      (1 / p) * (c ^ p * gagliardoReal t p v ^ p) =
      c ^ p * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) by ring,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne']

private theorem Qstp2_abs_le {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} {x₁ x₂ : Rn N}
    {u v : Rn N → ℝ} (hu : gagliardo s p u ≠ ⊤) (hv : gagliardo t p v ≠ ⊤) :
    Qstp2 s t p α β x₁ x₂ (fun x ↦ |u x|) (fun x ↦ |v x|) ≤
      Qstp2 s t p α β x₁ x₂ u v := by
  rw [Qstp2_apply, Qstp2_apply, denomP2_apply, denomP2_apply, abs_abs, abs_abs]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_)
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (gagliardoReal_nonneg s p _) (gagliardoReal_abs_le hp hu) hp.le)
      (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (gagliardoReal_nonneg t p _) (gagliardoReal_abs_le hp hv) hp.le)
      (by positivity)

private theorem memXstpStar2_of_memSp2 {s t p : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N}
    {u v : Rn N → ℝ} (hα : 0 < α p) (hβ : 0 < β p) (hSp : MemSp2 Ω s t p α β x₁ x₂ u v) :
    MemXstpStar2 Ω s t p x₁ x₂ u v := by
  rw [memSp2_iff, denomP2_apply] at hSp
  rw [memXstpStar2_iff]
  refine ⟨hSp.1, fun hu0 ↦ ?_, fun hv0 ↦ ?_⟩
  · have h := hSp.2; rw [hu0, abs_zero, Real.zero_rpow hα.ne', zero_mul] at h; exact zero_ne_one h
  · have h := hSp.2; rw [hv0, abs_zero, Real.zero_rpow hβ.ne', mul_zero] at h; exact zero_ne_one h

private theorem exists_memXstpStar2 (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) (hp : 1 ≤ p)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    ∃ u v : Rn N → ℝ, MemXstpStar2 Ω s t p x₁ x₂ u v := by
  obtain ⟨u, hu, -, hu_pos⟩ := exists_pos_memW0sp_at hΩo hΩb hs0 hs1 hp hx₁
  obtain ⟨v, hv, -, hv_pos⟩ := exists_pos_memW0sp_at hΩo hΩb ht0 ht1 hp hx₂
  exact ⟨u, v, (memXstpStar2_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨hu, hv⟩, hu_pos.ne', hv_pos.ne'⟩⟩

private theorem lambda1_2_le_of_memXstpStar2 {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ}
    {x₁ x₂ : Rn N} {u v : Rn N → ℝ} (h : MemXstpStar2 Ω s t p x₁ x₂ u v) :
    Lambda1_2 Ω s t p α β x₁ x₂ ≤ Qstp2 s t p α β x₁ x₂ u v := by
  rw [Lambda1_2_def]
  exact csInf_le ⟨0, fun r ⟨u', v', _, hr⟩ ↦ hr ▸ Qstp2_nonneg hp α β x₁ x₂ u' v'⟩ ⟨u, v, h, rfl⟩

/-! ### Principal Eigenvalue Positivity -/

/-- Strict positivity of the principal eigenvalue $\Lambda_1^{(2)}(p)$ for system $(P_p^2)$
when $p > N/s$ on a bounded open domain $\Omega \subset \mathbb{R}^N$. -/
theorem lambda1_2_pos [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ p : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    0 < Lambda1_2 Ω s t p α β x₁ x₂ := by
  have hs1 : s < 1 := hst.trans_lt ht1
  have ht0 : 0 < t := hs0.trans_le hst
  have hpt : (N : ℝ) / t < p :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp
  have hp1 : 1 < p := one_lt_p_of_div_lt hs0 hs1 hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨-, -, hαβ_all, -⟩ := (isExponentPair_iff N s α β θ).mp hExp
  obtain ⟨hα1, hβ1, hαβ⟩ := hαβ_all p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1
  have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  obtain ⟨y₀, hy₀⟩ := compl_nonempty_of_isBounded hΩb
  set C₁ : ℝ := morreyConst N s p * ‖x₁ - y₀‖ ^ (s - (N : ℝ) / p)
  set C₂ : ℝ := morreyConst N t p * ‖x₂ - y₀‖ ^ (t - (N : ℝ) / p)
  set C : ℝ := max 1 (max C₁ C₂)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  have hne : {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧
      r = Qstp2 s t p α β x₁ x₂ u v}.Nonempty := by
    obtain ⟨u, v, huv⟩ := exists_memXstpStar2 hΩo hΩb hs0 hs1 ht0 ht1 hp1.le hx₁ hx₂
    exact ⟨Qstp2 s t p α β x₁ x₂ u v, u, v, huv, rfl⟩
  have hlb : 1 / (p * C ^ p) ≤ Lambda1_2 Ω s t p α β x₁ x₂ := by
    rw [Lambda1_2_def]
    refine le_csInf hne fun _ ⟨u, v, huv, hr⟩ ↦ hr ▸ ?_
    obtain ⟨hX, hu1, hv2⟩ := (memXstpStar2_iff ..).mp huv
    obtain ⟨hu, hv⟩ := (memXstp_iff ..).mp hX
    obtain ⟨⟨huc, hu0⟩, hug⟩ := by simpa only [memW0sp_iff, memC0_iff] using hu
    obtain ⟨⟨hvc, hv0⟩, hvg⟩ := by simpa only [memW0sp_iff, memC0_iff] using hv
    set Gs : ℝ := gagliardoReal s p u; set Gt : ℝ := gagliardoReal t p v; set M : ℝ := max Gs Gt
    have hGs0 : 0 ≤ Gs := gagliardoReal_nonneg s p u
    have hGt0 : 0 ≤ Gt := gagliardoReal_nonneg t p v
    have hM0 : 0 ≤ M := le_max_of_le_left hGs0
    have hux₁ : |u x₁| ≤ C * M := by
      have hm := morrey_inequality hs0 hs1 hp huc hug x₁ y₀
      rw [hu0 y₀ hy₀, sub_zero] at hm
      calc |u x₁| ≤ C₁ * Gs := by dsimp [C₁, Gs]; linarith
        _ ≤ C * M := mul_le_mul hC₁ (le_max_left Gs Gt) hGs0 hCpos.le
    have hvx₂ : |v x₂| ≤ C * M := by
      have hm := morrey_inequality ht0 ht1 hpt hvc hvg x₂ y₀
      rw [hv0 y₀ hy₀, sub_zero] at hm
      calc |v x₂| ≤ C₂ * Gt := by dsimp [C₂, Gt]; linarith
        _ ≤ C * M := mul_le_mul hC₂ (le_max_right Gs Gt) hGt0 hCpos.le
    have hMp_le : M ^ p ≤ Gs ^ p + Gt ^ p := by
      rcases le_total Gs Gt with hle | hge
      · rw [show M = Gt from max_eq_right hle]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hGs0 p)
      · rw [show M = Gs from max_eq_left hge]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hGt0 p)
    have hCM_pow : (C * M) ^ (α p) * (C * M) ^ (β p) = (C * M) ^ p := by
      rcases eq_or_lt_of_le (mul_nonneg hCpos.le hM0) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα0.ne', Real.zero_rpow hβ0.ne', zero_mul, Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_add hpos, hαβ]
    have hden_le : denomP2 p α β x₁ x₂ u v ≤
        (p * C ^ p) * ((1 / p) * Gs ^ p + (1 / p) * Gt ^ p) := by
      rw [denomP2_apply]
      calc |u x₁| ^ (α p) * |v x₂| ^ (β p)
          ≤ (C * M) ^ (α p) * (C * M) ^ (β p) :=
            mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hux₁ hα0.le)
              (Real.rpow_le_rpow (abs_nonneg _) hvx₂ hβ0.le)
              (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
        _ = C ^ p * M ^ p := by rw [hCM_pow, Real.mul_rpow hCpos.le hM0]
        _ ≤ C ^ p * (Gs ^ p + Gt ^ p) :=
            mul_le_mul_of_nonneg_left hMp_le (Real.rpow_nonneg hCpos.le p)
        _ = (p * C ^ p) * ((1 / p) * Gs ^ p + (1 / p) * Gt ^ p) := by field_simp [hp0.ne']
    have hden_pos : 0 < denomP2 p α β x₁ x₂ u v := denomP2_pos hu1 hv2
    have hpCp_pos : 0 < p * C ^ p := mul_pos hp0 (Real.rpow_pos_of_pos hCpos p)
    rw [Qstp2_apply, div_le_div_iff₀ hpCp_pos hden_pos, one_mul]; linarith
  exact lt_of_lt_of_le (by positivity) hlb

/-! ### Euler–Lagrange Equation for Normalized Minimizers -/

/-- Any normalized minimizer of $Q_{s,t,p}^{(2)}$ on $S_p^{(2)}$ is a weak solution of system
$(P_p^2)$ with eigenvalue $\Lambda_1^{(2)}(p)$. -/
theorem weakSolP2_of_minimizer {s t p : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (hp : 1 < p) (hα : 1 < α p) (hβ : 1 < β p)
    (hSp : MemSp2 Ω s t p α β x₁ x₂ u v)
    (hmin : Qstp2 s t p α β x₁ x₂ u v = Lambda1_2 Ω s t p α β x₁ x₂) :
    IsWeakSolP2 Ω s t p α β x₁ x₂ (Lambda1_2 Ω s t p α β x₁ x₂) u v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hStar : MemXstpStar2 Ω s t p x₁ x₂ u v :=
    memXstpStar2_of_memSp2 (zero_lt_one.trans hα) (zero_lt_one.trans hβ) hSp
  obtain ⟨hX, hu1, hv2⟩ := (memXstpStar2_iff ..).mp hStar
  obtain ⟨hu, hv⟩ := (memXstp_iff ..).mp hX
  have hD0 : denomP2 p α β x₁ x₂ u v = 1 := ((memSp2_iff ..).mp hSp).2
  set lam : ℝ := Lambda1_2 Ω s t p α β x₁ x₂
  rw [isWeakSolP2_def]
  refine ⟨hX, fun φ ψ hφψ ↦ ?_⟩
  obtain ⟨hφ, hψ⟩ := (memXstp_iff ..).mp hφψ
  let N_fn : ℝ → ℝ := fun τ ↦
    (1 / p) * gagliardoReal s p (fun x ↦ u x + τ * φ x) ^ p +
      (1 / p) * gagliardoReal t p (fun x ↦ v x + τ * ψ x) ^ p
  let D_fn : ℝ → ℝ := fun τ ↦ |u x₁ + τ * φ x₁| ^ (α p) * |v x₂ + τ * ψ x₂| ^ (β p)
  let F : ℝ → ℝ := fun τ ↦ N_fn τ - lam * D_fn τ
  have hF0 : F 0 = 0 := by
    have hN0 : N_fn 0 = Qstp2 s t p α β x₁ x₂ u v := by
      simp only [N_fn, zero_mul, add_zero, Qstp2_apply, hD0, div_one]
    have hD0' : D_fn 0 = 1 := by simpa [D_fn, denomP2_apply] using hD0
    simp only [F, hN0, hD0', mul_one, hmin, sub_self]
  have hloc : IsLocalMin F 0 := by
    have hev₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), u x₁ + τ * φ x₁ ≠ 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa using hu1))
    have hev₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), v x₂ + τ * ψ x₂ ≠ 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
        (isOpen_ne.mem_nhds (by simpa using hv2))
    filter_upwards [hev₁, hev₂] with τ hτ₁ hτ₂
    rw [hF0]
    have hStarτ : MemXstpStar2 Ω s t p x₁ x₂ (fun x ↦ u x + τ * φ x) (fun x ↦ v x + τ * ψ x) :=
      (memXstpStar2_iff ..).mpr ⟨(memXstp_iff ..).mpr
        ⟨memW0sp_add hp.le hu (memW0sp_smul hp0 τ hφ),
          memW0sp_add hp.le hv (memW0sp_smul hp0 τ hψ)⟩, hτ₁, hτ₂⟩
    have hle := lambda1_2_le_of_memXstpStar2 (α := α) (β := β) hp0 hStarτ
    have hDτ : 0 < D_fn τ := mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hτ₁) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hτ₂) _)
    rw [Qstp2_apply, denomP2_apply] at hle
    exact sub_nonneg.mpr ((le_div_iff₀ hDτ).mp hle)
  have hdN : HasDerivAt N_fn (fracPLapPairing s p u φ + fracPLapPairing t p v ψ) 0 :=
    (hasDerivAt_gagliardoReal_pow hp hu hφ).add (hasDerivAt_gagliardoReal_pow hp hv hψ)
  have hdD : HasDerivAt D_fn
      (α p * signedPow (α p) (u x₁) * |v x₂| ^ (β p) * φ x₁ +
        β p * |u x₁| ^ (α p) * signedPow (β p) (v x₂) * ψ x₂) 0 := by
    refine ((hasDerivAt_abs_rpow hα (u x₁) (φ x₁)).mul
      (hasDerivAt_abs_rpow hβ (v x₂) (ψ x₂))).congr_deriv ?_
    simp only [zero_mul, add_zero]; ring
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero (hdN.sub (hdD.const_mul lam)))

/-! ### Existence of Positive Minimizers and Weak Solutions -/

private theorem liminf_sum_le_of_gagliardo_liminf {s t p lam M : ℝ} (hp : 0 < p)
    {u v : ℕ → Rn N → ℝ} {uInf vInf : Rn N → ℝ}
    (hu_lsc : gagliardo s p uInf ≤ liminf (fun k ↦ gagliardo s p (u k)) atTop)
    (hv_lsc : gagliardo t p vInf ≤ liminf (fun k ↦ gagliardo t p (v k)) atTop)
    (hu_bdd : ∀ k, gagliardoReal s p (u k) ≤ M) (hv_bdd : ∀ k, gagliardoReal t p (v k) ≤ M)
    (hu_fin : ∀ k, gagliardo s p (u k) ≠ ⊤) (hv_fin : ∀ k, gagliardo t p (v k) ≠ ⊤)
    (hsum : ∀ ε > 0, ∀ᶠ k in atTop,
      (1 / p) * gagliardoReal s p (u k) ^ p + (1 / p) * gagliardoReal t p (v k) ^ p < lam + ε) :
    gagliardo s p uInf ≠ ⊤ ∧ gagliardo t p vInf ≠ ⊤ ∧
      (1 / p) * gagliardoReal s p uInf ^ p + (1 / p) * gagliardoReal t p vInf ^ p ≤ lam := by
  have hfin_of : ∀ {r : ℝ} {w : ℕ → Rn N → ℝ} {wInf : Rn N → ℝ},
      gagliardo r p wInf ≤ liminf (fun k ↦ gagliardo r p (w k)) atTop →
      (∀ k, gagliardoReal r p (w k) ≤ M) → (∀ k, gagliardo r p (w k) ≠ ⊤) →
      gagliardo r p wInf ≠ ⊤ := fun hlsc hbdd hfin ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hlsc.trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ by
        rw [← ENNReal.ofReal_toReal (hfin k), ← gagliardoReal_apply]
        exact ENNReal.ofReal_le_ofReal (hbdd k))))
  have huInf_ne_top : gagliardo s p uInf ≠ ⊤ := hfin_of hu_lsc hu_bdd hu_fin
  have hvInf_ne_top : gagliardo t p vInf ≠ ⊤ := hfin_of hv_lsc hv_bdd hv_fin
  refine ⟨huInf_ne_top, hvInf_ne_top, ?_⟩
  have hev_of : ∀ {r : ℝ} {w : ℕ → Rn N → ℝ} {wInf : Rn N → ℝ} {ε : ℝ},
      0 < ε → gagliardo r p wInf ≠ ⊤ →
      gagliardo r p wInf ≤ liminf (fun k ↦ gagliardo r p (w k)) atTop →
      (∀ k, gagliardo r p (w k) ≠ ⊤) →
      ∀ᶠ k in atTop, max (gagliardoReal r p wInf - ε) 0 ≤ gagliardoReal r p (w k) := by
    intro r w wInf ε hε hne hlsc hfin
    rcases le_or_gt (gagliardoReal r p wInf - ε) 0 with hle | hpos
    · rw [max_eq_right hle]; exact Eventually.of_forall fun k ↦ gagliardoReal_nonneg r p (w k)
    · rw [max_eq_left hpos.le]
      have hlt : ENNReal.ofReal (gagliardoReal r p wInf - ε) <
          liminf (fun k ↦ gagliardo r p (w k)) atTop := by
        refine lt_of_lt_of_le ?_ hlsc
        rw [← ENNReal.ofReal_toReal hne, ← gagliardoReal_apply]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with k hk
      have h' := (ENNReal.ofReal_le_iff_le_toReal (hfin k)).mp hk.le
      rwa [← gagliardoReal_apply] at h'
  set Gs := gagliardoReal s p uInf; set Gt := gagliardoReal t p vInf
  have hGs0 : 0 ≤ Gs := gagliardoReal_nonneg s p uInf
  have hGt0 : 0 ≤ Gt := gagliardoReal_nonneg t p vInf
  have hbound : ∀ ε > 0,
      (1 / p) * (max (Gs - ε) 0) ^ p + (1 / p) * (max (Gt - ε) 0) ^ p ≤ lam + ε := fun ε hε ↦ by
    obtain ⟨k, hku, hkv, hksum⟩ := ((hev_of hε huInf_ne_top hu_lsc hu_fin).and
      ((hev_of hε hvInf_ne_top hv_lsc hv_fin).and (hsum ε hε))).exists
    have h1 := Real.rpow_le_rpow (le_max_right _ _) hku hp.le
    have h2 := Real.rpow_le_rpow (le_max_right _ _) hkv hp.le
    nlinarith [one_div_pos.mpr hp]
  have hcont_lhs : Continuous (fun ε : ℝ ↦
      (1 / p) * (max (Gs - ε) 0) ^ p + (1 / p) * (max (Gt - ε) 0) ^ p) :=
    (continuous_const.mul
      (((continuous_const.sub continuous_id).max continuous_const).rpow_const
        fun _ ↦ Or.inr hp.le)).add
    (continuous_const.mul
      (((continuous_const.sub continuous_id).max continuous_const).rpow_const
        fun _ ↦ Or.inr hp.le))
  have hle := le_of_tendsto_of_tendsto
    ((hcont_lhs.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((continuous_const.add continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε; exact hbound ε hε)
  simpa [max_eq_left hGs0, max_eq_left hGt0] using hle

private theorem pointwise_tendsto_of_uniform_memC0 (hΩb : Bornology.IsBounded Ω)
    {w : ℕ → Rn N → ℝ} {wInf : Rn N → ℝ} (hw : ∀ k, MemC0 Ω (w k)) (hwInf : MemC0 Ω wInf)
    (hunif : Tendsto (fun k ↦ sSup (Set.range fun x ↦ |w k x - wInf x|)) atTop (𝓝 0)) (x : Rn N) :
    Tendsto (fun k ↦ w k x) atTop (𝓝 (wInf x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hunif
  rw [Real.norm_eq_abs]
  have hwk := (memC0_iff Ω (w k)).mp (hw k)
  have hwi := (memC0_iff Ω wInf).mp hwInf
  have hsubC0 : MemC0 Ω (fun y ↦ w k y - wInf y) :=
    (memC0_iff ..).mpr ⟨hwk.1.sub hwi.1, fun y hy ↦ by rw [hwk.2 y hy, hwi.2 y hy, sub_self]⟩
  exact le_csSup (bddAbove_range_abs_of_memC0 hΩb hsubC0) ⟨x, rfl⟩

/-- Existence of a strictly positive normalized minimizer and weak solution for system $(P_p^2)$
when $p > N/s$ on a bounded connected open domain $\Omega \subset \mathbb{R}^N$. -/
theorem thm12 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩconn : IsConnected Ω)
    {s t θ p : ℝ} {α β : ℝ → ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    0 < Lambda1_2 Ω s t p α β x₁ x₂ ∧
      ∃ u v : Rn N → ℝ,
        MemSp2 Ω s t p α β x₁ x₂ u v ∧
        Qstp2 s t p α β x₁ x₂ u v = Lambda1_2 Ω s t p α β x₁ x₂ ∧
        (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
        IsWeakSolP2 Ω s t p α β x₁ x₂ (Lambda1_2 Ω s t p α β x₁ x₂) u v := by
  have hs1 : s < 1 := hst.trans_lt ht1
  have ht0 : 0 < t := hs0.trans_le hst
  have hpt : (N : ℝ) / t < p :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp
  have hp1 : 1 < p := one_lt_p_of_div_lt hs0 hs1 hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨-, -, hαβ_all, -⟩ := (isExponentPair_iff N s α β θ).mp hExp
  obtain ⟨hα1, hβ1, hαβ⟩ := hαβ_all p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1
  have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  set lam : ℝ := Lambda1_2 Ω s t p α β x₁ x₂
  have hlam_pos : 0 < lam := lambda1_2_pos hΩo hΩb hs0 hst ht1 hExp hp hx₁ hx₂
  refine ⟨hlam_pos, ?_⟩
  have hneS : {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧
      r = Qstp2 s t p α β x₁ x₂ u v}.Nonempty := by
    obtain ⟨u, v, huv⟩ := exists_memXstpStar2 hΩo hΩb hs0 hs1 ht0 ht1 hp1.le hx₁ hx₂
    exact ⟨Qstp2 s t p α β x₁ x₂ u v, u, v, huv, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ u v : Rn N → ℝ,
      MemSp2 Ω s t p α β x₁ x₂ u v ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, 0 ≤ v x) ∧
      Qstp2 s t p α β x₁ x₂ u v < lam + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : sInf {r : ℝ | ∃ u v, MemXstpStar2 Ω s t p x₁ x₂ u v ∧
        r = Qstp2 s t p α β x₁ x₂ u v} < lam + 1 / ((n : ℝ) + 1) := by
      rw [← Lambda1_2_def]; exact lt_add_of_pos_right lam (by positivity)
    obtain ⟨_, ⟨u₀, v₀, huv₀, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hneS hlt
    obtain ⟨hX₀, hu₀1, hv₀2⟩ := (memXstpStar2_iff ..).mp huv₀
    obtain ⟨hu₀, hv₀⟩ := (memXstp_iff ..).mp hX₀
    set d : ℝ := denomP2 p α β x₁ x₂ u₀ v₀
    have hd_pos : 0 < d := denomP2_pos hu₀1 hv₀2
    set c : ℝ := d ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hd_pos _
    have hcp : c ^ p = d⁻¹ := by
      dsimp [c]
      rw [← Real.rpow_mul hd_pos.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
        Real.rpow_neg_one]
    refine ⟨fun x ↦ c * |u₀ x|, fun x ↦ c * |v₀ x|, ?_, fun _ ↦ by positivity,
      fun _ ↦ by positivity, ?_⟩
    · rw [memSp2_iff, memXstp_iff]
      refine ⟨⟨memW0sp_smul hp0 c (memW0sp_abs hp0 hu₀),
        memW0sp_smul hp0 c (memW0sp_abs hp0 hv₀)⟩, ?_⟩
      rw [denomP2_smul hc_pos hαβ, denomP2_apply, abs_abs, abs_abs, ← denomP2_apply, hcp]
      exact inv_mul_cancel₀ hd_pos.ne'
    · rw [Qstp2_smul hp0 hc_pos hαβ]
      exact (Qstp2_abs_le hp0 ((memW0sp_iff ..).mp hu₀).2
        ((memW0sp_iff ..).mp hv₀).2).trans_lt hr_lt
  choose u v hSp_n hu_nn hv_nn hQ_n using hex_seq
  set M : ℝ := (p * (lam + 1)) ^ (1 / p)
  have hM_le : ∀ {a : ℝ}, 0 ≤ a → (1 / p) * a ^ p ≤ lam + 1 → a ≤ M := fun {a} ha0 h1 ↦ by
    have h2 : a ^ p ≤ p * (lam + 1) := by
      have := mul_le_mul_of_nonneg_left h1 hp0.le
      rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at this
    calc a = (a ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ha0, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ M := Real.rpow_le_rpow (Real.rpow_nonneg ha0 p) h2 (by positivity)
  have hsum_le : ∀ n, (1 / p) * gagliardoReal s p (u n) ^ p +
      (1 / p) * gagliardoReal t p (v n) ^ p ≤ lam + 1 := fun n ↦ by
    have hQn := hQ_n n
    rw [Qstp2_apply, ((memSp2_iff ..).mp (hSp_n n)).2, div_one] at hQn
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hM_u : ∀ n, gagliardoReal s p (u n) ≤ M := fun n ↦ hM_le (gagliardoReal_nonneg s p (u n))
    (by
      have h0 : 0 ≤ (1 / p) * gagliardoReal t p (v n) ^ p :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg t p (v n)) p)
      linarith [hsum_le n])
  have hM_v : ∀ n, gagliardoReal t p (v n) ≤ M := fun n ↦ hM_le (gagliardoReal_nonneg t p (v n))
    (by
      have h0 : 0 ≤ (1 / p) * gagliardoReal s p (u n) ^ p :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (gagliardoReal_nonneg s p (u n)) p)
      linarith [hsum_le n])
  obtain ⟨uInf, φ₁, hφ₁_mono, huInf_C0, -, hu_unif⟩ :=
    exists_uniform_subseq_of_gagliardo_bdd hΩb hs0 hs1 hp (pseq := fun _ ↦ p)
      (fun _ ↦ le_rfl) (fun n ↦ ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n n)).1).1) hM_u
  obtain ⟨vInf, φ₂, hφ₂_mono, hvInf_C0, -, hv_unif⟩ :=
    exists_uniform_subseq_of_gagliardo_bdd hΩb ht0 ht1 hpt (pseq := fun _ ↦ p)
      (fun _ ↦ le_rfl)
      (fun k ↦ ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ₁ k))).1).2)
      (fun k ↦ hM_v (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hu_pt : ∀ x, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (uInf x)) := fun x ↦
    pointwise_tendsto_of_uniform_memC0 hΩb
      (fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).1).1)
      huInf_C0 (hu_unif.comp hφ₂_mono.tendsto_atTop) x
  have hv_pt : ∀ x, Tendsto (fun k ↦ v (φ k) x) atTop (𝓝 (vInf x)) := fun x ↦
    pointwise_tendsto_of_uniform_memC0 hΩb
      (fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).2).1)
      hvInf_C0 hv_unif x
  have huInf_nn : ∀ x, 0 ≤ uInf x := fun x ↦
    ge_of_tendsto (hu_pt x) (Eventually.of_forall fun k ↦ hu_nn (φ k) x)
  have hvInf_nn : ∀ x, 0 ≤ vInf x := fun x ↦
    ge_of_tendsto (hv_pt x) (Eventually.of_forall fun k ↦ hv_nn (φ k) x)
  have hD_inf : denomP2 p α β x₁ x₂ uInf vInf = 1 := by
    have hD_lim : Tendsto (fun k ↦ denomP2 p α β x₁ x₂ (u (φ k)) (v (φ k))) atTop
        (𝓝 (denomP2 p α β x₁ x₂ uInf vInf)) := by
      simpa only [denomP2_apply, Function.comp_apply] using
        (((continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le).tendsto (uInf x₁)).comp
          (hu_pt x₁)).mul
        (((continuous_abs.rpow_const fun _ ↦ Or.inr hβ0.le).tendsto (vInf x₂)).comp (hv_pt x₂))
    rw [show (fun k ↦ denomP2 p α β x₁ x₂ (u (φ k)) (v (φ k))) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ ((memSp2_iff ..).mp (hSp_n (φ k))).2] at hD_lim
    exact tendsto_nhds_unique hD_lim tendsto_const_nhds
  have hu_lsc := gagliardo_le_liminf_of_tendsto (r := s) hp0
    (fun k ↦ ((memC0_iff ..).mp ((memW0sp_iff ..).mp
      ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).1).1).1.measurable.aemeasurable)
    hu_pt
  have hv_lsc := gagliardo_le_liminf_of_tendsto (r := t) hp0
    (fun k ↦ ((memC0_iff ..).mp ((memW0sp_iff ..).mp
      ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).2).1).1.measurable.aemeasurable)
    hv_pt
  have hsum_ev : ∀ ε > 0, ∀ᶠ k in atTop,
      (1 / p) * gagliardoReal s p (u (φ k)) ^ p +
        (1 / p) * gagliardoReal t p (v (φ k)) ^ p < lam + ε := fun ε hε ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp
          (hφ₁_mono.comp hφ₂_mono).tendsto_atTop).atTop_add tendsto_const_nhds)
    filter_upwards [hinv.eventually (gt_mem_nhds hε)] with k hk
    have hQk := hQ_n (φ k)
    rw [Qstp2_apply, ((memSp2_iff ..).mp (hSp_n (φ k))).2, div_one] at hQk; linarith
  obtain ⟨huInf_fin, hvInf_fin, hQ_le⟩ := liminf_sum_le_of_gagliardo_liminf hp0 hu_lsc hv_lsc
    (fun k ↦ hM_u (φ k)) (fun k ↦ hM_v (φ k))
    (fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).1).2)
    (fun k ↦ ((memW0sp_iff ..).mp ((memXstp_iff ..).mp ((memSp2_iff ..).mp (hSp_n (φ k))).1).2).2)
    hsum_ev
  have huInf_W : MemW0sp Ω s p uInf := (memW0sp_iff ..).mpr ⟨huInf_C0, huInf_fin⟩
  have hvInf_W : MemW0sp Ω t p vInf := (memW0sp_iff ..).mpr ⟨hvInf_C0, hvInf_fin⟩
  have hSp_inf : MemSp2 Ω s t p α β x₁ x₂ uInf vInf :=
    (memSp2_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨huInf_W, hvInf_W⟩, hD_inf⟩
  have hStar_inf := memXstpStar2_of_memSp2 hα0 hβ0 hSp_inf
  have hQ_eq : Qstp2 s t p α β x₁ x₂ uInf vInf = lam :=
    le_antisymm (by rwa [Qstp2_apply, hD_inf, div_one])
      (lambda1_2_le_of_memXstpStar2 hp0 hStar_inf)
  have hsol := weakSolP2_of_minimizer hp1 hα1 hβ1 hSp_inf hQ_eq
  have hu1_pos : 0 < uInf x₁ :=
    lt_of_le_of_ne (huInf_nn x₁) ((memXstpStar2_iff ..).mp hStar_inf).2.1.symm
  have hv2_pos : 0 < vInf x₂ :=
    lt_of_le_of_ne (hvInf_nn x₂) ((memXstpStar2_iff ..).mp hStar_inf).2.2.symm
  have hsuper_u : ∀ ψ, MemW0sp Ω s p ψ → (∀ x, 0 ≤ ψ x) → 0 ≤ fracPLapPairing s p uInf ψ := by
    intro ψ hψ hψ_nn
    have htest := ((isWeakSolP2_def ..).mp hsol).2 ψ 0 ((memXstp_iff ..).mpr ⟨hψ, memW0sp_zero hp0⟩)
    rw [fracPLapPairing_zero_right, add_zero, Pi.zero_apply, mul_zero, add_zero] at htest
    rw [htest, signedPow_def, ite_eq_right_iff.mpr fun h ↦ (hu1_pos.ne' h).elim]
    exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hα0.le
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hu1_pos.le))
      (Real.rpow_nonneg (abs_nonneg _) _)) (hψ_nn x₁))
  have hsuper_v : ∀ ψ, MemW0sp Ω t p ψ → (∀ x, 0 ≤ ψ x) → 0 ≤ fracPLapPairing t p vInf ψ := by
    intro ψ hψ hψ_nn
    have htest := ((isWeakSolP2_def ..).mp hsol).2 0 ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψ⟩)
    rw [fracPLapPairing_zero_right, zero_add, Pi.zero_apply, mul_zero, zero_add] at htest
    rw [htest, signedPow_def, ite_eq_right_iff.mpr fun h ↦ (hv2_pos.ne' h).elim]
    exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le
      (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv2_pos.le)) (hψ_nn x₂))
  exact ⟨uInf, vInf, hSp_inf, hQ_eq, fun x hx ↦
    ⟨strong_min_principle_weak_supersol hΩo hΩb hΩconn.isPreconnected hs0 hs1 hp
      huInf_W huInf_nn ⟨x₁, hx₁, hu1_pos⟩ hsuper_u x hx,
     strong_min_principle_weak_supersol hΩo hΩb hΩconn.isPreconnected ht0 ht1 hpt
      hvInf_W hvInf_nn ⟨x₂, hx₂, hv2_pos⟩ hsuper_v x hx⟩, hsol⟩

/-! ### Pointwise Upper Bound for Nonnegative Weak Solutions -/

private theorem le_of_fracPLapPairing_posPart_eq_zero [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {r p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {w : Rn N → ℝ} (hw : MemW0sp Ω r p w)
    (hpair : fracPLapPairing r p w (fun x ↦ max (w x - c) 0) = 0) :
    ∀ x, w x ≤ c := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let φ : Rn N → ℝ := fun x ↦ max (w x - c) 0
  have hφ : MemW0sp Ω r p φ := memW0sp_posPart_sub hp0 hc hw
  have hle : gagliardoReal r p φ ^ p ≤ 0 := by
    rw [← fracPLapPairing_self_eq_gagliardoReal_pow hp hφ]
    exact (fracPLapPairing_posPart_sub_le hp hc hw).trans_eq hpair
  have hG0 : gagliardoReal r p φ = 0 := by
    by_contra hne
    exact not_lt_of_ge hle (Real.rpow_pos_of_pos
      (lt_of_le_of_ne (gagliardoReal_nonneg r p φ) (Ne.symm hne)) p)
  have hφ0 := eq_zero_of_gagliardoReal_eq_zero hΩb hp0 hφ hG0
  intro x
  linarith [(le_max_left (w x - c) 0).trans_eq (hφ0 x)]

/-- Any nonnegative weak solution $(u, v)$ of system $(P_p^2)$ with $p > 1$ on a bounded domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$) attains its global maxima at $x_1$ and $x_2$:
$u(x) \le u(x_1)$ and $v(x) \le v(x_2)$ for all $x \in \mathbb{R}^N$. -/
theorem weakSolP2_le_at_point [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {s t p lam : ℝ} {α β : ℝ → ℝ} {x₁ x₂ : Rn N} {u v : Rn N → ℝ}
    (hp : 1 < p) (hsol : IsWeakSolP2 Ω s t p α β x₁ x₂ lam u v)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hv_nonneg : ∀ x, 0 ≤ v x) :
    (∀ x, u x ≤ u x₁) ∧ (∀ x, v x ≤ v x₂) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hX, heq⟩ := (isWeakSolP2_def ..).mp hsol
  obtain ⟨hu, hv⟩ := (memXstp_iff ..).mp hX
  constructor
  · refine le_of_fracPLapPairing_posPart_eq_zero hΩb hp (hu_nonneg x₁) hu ?_
    simpa [fracPLapPairing_zero_right] using heq (fun x ↦ max (u x - u x₁) 0) 0
      ((memXstp_iff ..).mpr ⟨memW0sp_posPart_sub hp0 (hu_nonneg x₁) hu, memW0sp_zero hp0⟩)
  · refine le_of_fracPLapPairing_posPart_eq_zero hΩb hp (hv_nonneg x₂) hv ?_
    simpa [fracPLapPairing_zero_right] using heq 0 (fun x ↦ max (v x - v x₂) 0)
      ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, memW0sp_posPart_sub hp0 (hv_nonneg x₂) hv⟩)

end

end Papers.arxiv_2304_00315
