module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.CoexistenceInvariantBox

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bistable Basins of Attraction for $E_3$ and $E_4$ ($\alpha - \beta > 1$)

This module proves the bistable basin invariance and convergence theorems of Section 4.4 of
C. Kariyapperuma and K. De Silva, *Bilingualism beyond a transitional state and its societal
stability* (`arXiv:2306.09041v1`), for $\alpha - \beta > 1$ ($k = \alpha - \beta - 1 > 0$,
$\rho_i = (s_{M_i}/s_B)^\delta = (s_B/s_{M_i})^{1/k}$):

1. **Basin of $E_3$ and monotone expansion with $s_B$** (`basinE3`, `basinE3_mono_sB`,
   `tendsto_eqE3_of_mem_basinE3`):
   every global forward trajectory starting in
   $R_3 = \{x \in \Delta_2^\circ \mid m_1 < \rho_1 b,\; m_2 < \rho_2 b\}$ remains in $R_3$ for
   all $t \ge 0$, has $m_1(t), m_2(t)$ antitone and $b(t)$ monotone increasing, and converges to
   $E_3 = (0, 0, 1)$ as $t \to \infty$; moreover $R_3$ strictly expands as $s_B$ increases.
2. **Basin of $E_4$** (`basinE4`, `exists_limit_eqE4_of_mem_basinE4`):
   every global forward trajectory starting in
   $R_4 = \{x \in \Delta_2^\circ \mid \rho_1 b < m_1,\; \rho_2 b < m_2\}$ remains in $R_4$ for
   all $t \ge 0$, has $m_1(t), m_2(t)$ monotone increasing and $b(t)$ antitone, and converges to
   $E_4(m_1^*)$ for some $m_1^* \in (m_1(0), 1 - m_2(0))$.

Global existence corollaries, distinct limits on $E_4$, the global monotone Lyapunov functional
$W_{\mathrm{bi}}$, and the Figure 8 witness are formalized in
`Papers.arxiv_2306_09041.BistableLyapunov`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Section 4.4: `basinE3`, `basinE4`,
  `basinE3_mono_sB`, `tendsto_eqE3_of_mem_basinE3`,
  `exists_limit_eqE4_of_mem_basinE4`.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

section BistableHelpers

private lemma continuousOn_coord {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ContinuousOn x D) (i : Fin n) : ContinuousOn (fun t ↦ x t i) D :=
  (continuous_apply i).comp_continuousOn hx

private lemma hasDerivWithinAt_coord {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivWithinAt x v D t) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) D t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hx

private lemma hasDerivAt_coord {n : ℕ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivAt x v t) (i : Fin n) :
    HasDerivAt (fun u ↦ x u i) (v i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

private lemma antitoneOn_Icc_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hle s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

private lemma monotoneOn_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Ioo a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hge s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

private lemma strictMonoOn_Icc_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Ioo a b, 0 < f' s) : StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hf
    (fun s hs ↦ (hd s ((interior_Icc (a := a) (b := b)).symm ▸ hs)).hasDerivWithinAt)
    (fun s hs ↦ hpos s ((interior_Icc (a := a) (b := b)).symm ▸ hs))

end BistableHelpers

section BistableBasins

/-- Interior sub-nullcline region $R_3(p) = \{x \in \Delta_2^\circ \mid
x_0 < (s_{M_1}/s_B)^\delta x_2 \;\wedge\; x_1 < (s_{M_2}/s_B)^\delta x_2\}$, proved below to lie
inside the basin of attraction of the purely bilingual equilibrium $E_3 = (0, 0, 1)$ when
$\alpha - \beta > 1$. -/
@[expose] def basinE3 (p : ModelParams) : Set (Fin 3 → ℝ) :=
  {x ∈ openSimplex |
    x 0 < (p.sM1 / p.sB) ^ deltaExp p * x 2 ∧ x 1 < (p.sM2 / p.sB) ^ deltaExp p * x 2}

/-- Interior super-nullcline region $R_4(p) = \{x \in \Delta_2^\circ \mid
(s_{M_1}/s_B)^\delta x_2 < x_0 \;\wedge\; (s_{M_2}/s_B)^\delta x_2 < x_1\}$, proved below to lie
inside the basin of attraction of the bilingual-extinction manifold $E_4$ when
$\alpha - \beta > 1$. -/
@[expose] def basinE4 (p : ModelParams) : Set (Fin 3 → ℝ) :=
  {x ∈ openSimplex |
    (p.sM1 / p.sB) ^ deltaExp p * x 2 < x 0 ∧ (p.sM2 / p.sB) ^ deltaExp p * x 2 < x 1}

theorem basinE3_def (p : ModelParams) :
    basinE3 p = {x ∈ openSimplex |
      x 0 < (p.sM1 / p.sB) ^ deltaExp p * x 2 ∧ x 1 < (p.sM2 / p.sB) ^ deltaExp p * x 2} := rfl

theorem basinE4_def (p : ModelParams) :
    basinE4 p = {x ∈ openSimplex |
      (p.sM1 / p.sB) ^ deltaExp p * x 2 < x 0 ∧ (p.sM2 / p.sB) ^ deltaExp p * x 2 < x 1} := rfl

@[simp, grind =]
theorem mem_basinE3_iff {p : ModelParams} {x : Fin 3 → ℝ} :
    x ∈ basinE3 p ↔ x ∈ openSimplex ∧
      x 0 < (p.sM1 / p.sB) ^ deltaExp p * x 2 ∧ x 1 < (p.sM2 / p.sB) ^ deltaExp p * x 2 :=
  Iff.rfl

@[simp, grind =]
theorem mem_basinE4_iff {p : ModelParams} {x : Fin 3 → ℝ} :
    x ∈ basinE4 p ↔ x ∈ openSimplex ∧
      (p.sM1 / p.sB) ^ deltaExp p * x 2 < x 0 ∧ (p.sM2 / p.sB) ^ deltaExp p * x 2 < x 1 :=
  Iff.rfl

private lemma rpow_div_strictMono_of_neg {a u v δ : ℝ} (ha : 0 < a) (hu : 0 < u)
    (huv : u < v) (hδ : δ < 0) :
    (a / u) ^ δ < (a / v) ^ δ := by
  have hv : 0 < v := hu.trans huv
  have hlt : a / v < a / u := div_lt_div_of_pos_left ha hu huv
  have hpos_neg : 0 < -δ := neg_pos.mpr hδ
  have hpow : (a / v) ^ (-δ) < (a / u) ^ (-δ) :=
    Real.rpow_lt_rpow (div_pos ha hv).le hlt hpos_neg
  have heq1 : (a / u) ^ δ = ((a / u) ^ (-δ))⁻¹ := by
    rw [← Real.rpow_neg (div_pos ha hu).le, neg_neg]
  have heq2 : (a / v) ^ δ = ((a / v) ^ (-δ))⁻¹ := by
    rw [← Real.rpow_neg (div_pos ha hv).le, neg_neg]
  rw [heq1, heq2]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos (div_pos ha hv) _) hpow

/-- For fixed $s_{M_1}, s_{M_2}, \alpha, \beta$ with $\alpha - \beta > 1$, as the bilingual status
$s_B$ increases ($p_1.s_B < p_2.s_B$), the basin region `basinE3` of $E_3$ strictly expands
(`basinE3 p₁ ⊂ basinE3 p₂`). -/
theorem basinE3_mono_sB {p₁ p₂ : ModelParams}
    (hs1 : p₁.sM1 = p₂.sM1) (hs2 : p₁.sM2 = p₂.sM2)
    (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta)
    (hαβ : 1 < p₁.alpha - p₁.beta) (hsB : p₁.sB < p₂.sB) :
    basinE3 p₁ ⊆ basinE3 p₂ ∧ ∃ x, x ∈ basinE3 p₂ ∧ x ∉ basinE3 p₁ := by
  have hδ : deltaExp p₁ < 0 := deltaExp_neg hαβ
  have hδ_eq : deltaExp p₁ = deltaExp p₂ := by simp only [deltaExp_def, hα, hβ]
  have hρ1 : (p₁.sM1 / p₁.sB) ^ deltaExp p₁ < (p₂.sM1 / p₂.sB) ^ deltaExp p₂ := by
    rw [← hs1, ← hδ_eq]
    exact rpow_div_strictMono_of_neg p₁.sM1_pos p₁.sB_pos hsB hδ
  have hρ2 : (p₁.sM2 / p₁.sB) ^ deltaExp p₁ < (p₂.sM2 / p₂.sB) ^ deltaExp p₂ := by
    rw [← hs2, ← hδ_eq]
    exact rpow_div_strictMono_of_neg p₁.sM2_pos p₁.sB_pos hsB hδ
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hx_op, h0, h1⟩ := hx
    have hx2 : 0 < x 2 := (mem_openSimplex_iff.mp hx_op).2.2.1
    exact ⟨hx_op, h0.trans (mul_lt_mul_of_pos_right hρ1 hx2),
      h1.trans (mul_lt_mul_of_pos_right hρ2 hx2)⟩
  · set a := ((p₁.sM1 / p₁.sB) ^ deltaExp p₁ + (p₂.sM1 / p₂.sB) ^ deltaExp p₂) / 2
    set c := (p₁.sM2 / p₁.sB) ^ deltaExp p₁ / 2
    have hρ1_pos : 0 < (p₁.sM1 / p₁.sB) ^ deltaExp p₁ :=
      Real.rpow_pos_of_pos (div_pos p₁.sM1_pos p₁.sB_pos) _
    have hρ2_pos : 0 < (p₁.sM2 / p₁.sB) ^ deltaExp p₁ :=
      Real.rpow_pos_of_pos (div_pos p₁.sM2_pos p₁.sB_pos) _
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hc_pos : 0 < c := half_pos hρ2_pos
    have ha_gt : (p₁.sM1 / p₁.sB) ^ deltaExp p₁ < a := by dsimp only [a]; linarith
    have ha_lt : a < (p₂.sM1 / p₂.sB) ^ deltaExp p₂ := by dsimp only [a]; linarith
    have hc_lt : c < (p₂.sM2 / p₂.sB) ^ deltaExp p₂ := by dsimp only [c]; linarith
    set D := 1 + a + c
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    let w : Fin 3 → ℝ := ![a / D, c / D, 1 / D]
    refine ⟨w, ⟨?_, ?_, ?_⟩, fun hw1 ↦ ?_⟩
    · simp only [w, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨div_pos ha_pos hD_pos, div_pos hc_pos hD_pos, div_pos one_pos hD_pos, ?_⟩
      dsimp only [D]; field_simp [hD_pos.ne']; ring
    · simp only [w, Matrix.cons_val_zero, Matrix.cons_val]
      rw [mul_one_div]
      exact div_lt_div_of_pos_right ha_lt hD_pos
    · simp only [w, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_one_div]
      exact div_lt_div_of_pos_right hc_lt hD_pos
    · have h0 := hw1.2.1
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val, mul_one_div] at h0
      have := (div_lt_div_iff_of_pos_right hD_pos).mp h0
      linarith

private lemma power_decay_to_zero {u u' : ℝ → ℝ} {β A : ℝ} (hβ : 0 < β) (hA : 0 < A)
    (hu_pos : ∀ t ≥ 0, 0 < u t)
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (u' t) (Ici t) t)
    (hu_le : ∀ t ≥ 0, u' t ≤ -A * (u t) ^ (β + 1)) :
    Tendsto u atTop (𝓝 0) := by
  let ψ : ℝ → ℝ := fun t ↦ (u t) ^ (-β) - (u 0) ^ (-β) - β * A * t
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    have h1 : ContinuousOn (fun t ↦ (u t) ^ (-β)) (Ici 0) :=
      hu_cont.rpow_const fun s hs ↦ Or.inl (hu_pos s hs).ne'
    exact (h1.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)
  have hψ_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t ↦ -ψ t) (β * (u s) ^ (-β - 1) * u' s + β * A) (Ici s) s :=
    fun s hs ↦ by
      have hp := (Real.hasDerivAt_rpow_const (x := u s) (p := -β)
        (Or.inl (hu_pos s hs).ne')).comp_hasDerivWithinAt s (hu_deriv s hs)
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ β * A * t) (β * A) (Ici s) s :=
        (((hasDerivAt_id' s).const_mul (β * A)).congr_deriv (by ring)).hasDerivWithinAt
      have hd := ((hp.sub_const ((u 0) ^ (-β))).fun_sub hlin).fun_neg
      have hfun : (fun t ↦ -((u t) ^ (-β) - (u 0) ^ (-β) - β * A * t)) = fun t ↦ -ψ t := rfl
      have hd' : HasDerivWithinAt (fun t ↦ -ψ t)
          (-(-β * u s ^ (-β - 1) * u' s - β * A)) (Ici s) s :=
        hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (congrFun hfun t).symm) rfl
      exact hd'.congr_deriv (by ring)
  have hψ_ineq : ∀ s ∈ Ici (0 : ℝ),
      β * (u s) ^ (-β - 1) * u' s + β * A ≤ -0 * (-ψ s) := fun s hs ↦ by
    have hus := hu_pos s hs
    have hpow_pos : 0 < (u s) ^ (-β - 1) := Real.rpow_pos_of_pos hus _
    have hm := mul_le_mul_of_nonneg_left (hu_le s hs) (mul_pos hβ hpow_pos).le
    have hprod : (u s) ^ (-β - 1) * (u s) ^ (β + 1) = 1 := by
      rw [← Real.rpow_add hus]
      have : -β - 1 + (β + 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hcalc : β * (u s) ^ (-β - 1) * (-A * (u s) ^ (β + 1)) = -(β * A) := by
      calc
        β * (u s) ^ (-β - 1) * (-A * (u s) ^ (β + 1))
            = -(β * A * ((u s) ^ (-β - 1) * (u s) ^ (β + 1))) := by ring
        _ = -(β * A) := by rw [hprod, mul_one]
    simp only [neg_zero, zero_mul]
    linarith
  have hge : ∀ t ≥ 0, (u 0) ^ (-β) + β * A * t ≤ (u t) ^ (-β) := fun t ht ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hψ_cont.neg hψ_deriv hψ_ineq ht
    have hneg_val : (-fun s ↦ ψ s) 0 = -ψ 0 := rfl
    have hneg_t : (-fun s ↦ ψ s) t = -ψ t := rfl
    rw [hneg_val, hneg_t] at h
    have h0 : ψ 0 = 0 := by dsimp only [ψ]; ring
    rw [h0, neg_zero, zero_mul] at h
    dsimp only [ψ] at h
    linarith
  have htop : Tendsto (fun t : ℝ ↦ (u 0) ^ (-β) + β * A * t) atTop atTop :=
    tendsto_atTop_add_const_left atTop ((u 0) ^ (-β))
      (Tendsto.const_mul_atTop (mul_pos hβ hA) tendsto_id)
  have hu_pow_top : Tendsto (fun t : ℝ ↦ (u t) ^ (-β)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hge) htop
  have hinv_zero : Tendsto (fun y : ℝ ↦ y ^ (-(1 / β))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (one_div_pos.mpr hβ)
  have hcomp := hinv_zero.comp hu_pow_top
  refine hcomp.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (hu_pos t ht).le]
  have hexp : -β * -(1 / β) = 1 := by field_simp [hβ.ne']
  rw [hexp, Real.rpow_one]

/-- Local/basin stability of $E_3$ for $\alpha - \beta > 1$:
every global forward ODE solution starting in `basinE3 p` remains in `basinE3 p` for all $t \ge 0$,
has $m_1(t), m_2(t)$ antitone and $b(t)$ monotone increasing on $[0, \infty)$, and converges to
$E_3 = (0, 0, 1)$ as $t \to \infty$. -/
theorem tendsto_eqE3_of_mem_basinE3 {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ basinE3 p) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    (∀ t ≥ 0, x t ∈ basinE3 p) ∧
      AntitoneOn (fun t ↦ x t 0) (Ici 0) ∧
      AntitoneOn (fun t ↦ x t 1) (Ici 0) ∧
      MonotoneOn (fun t ↦ x t 2) (Ici 0) ∧
      Tendsto x atTop (𝓝 eqE3) := by
  obtain ⟨hx₀_op, h0_lt, h1_lt⟩ := hx₀
  obtain ⟨hx₀0, _, hx₀2, hx₀sum⟩ := mem_openSimplex_iff.mp hx₀_op
  set k := p.alpha - p.beta - 1
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  set ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
  set ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  set θ := max (x₀ 0 / (ρ₁ * x₀ 2)) (x₀ 1 / (ρ₂ * x₀ 2))
  have hθ_lt : θ < 1 := max_lt
    ((div_lt_one (mul_pos hρ₁_pos hx₀2)).mpr h0_lt)
    ((div_lt_one (mul_pos hρ₂_pos hx₀2)).mpr h1_lt)
  have hθ_pos : 0 < θ := lt_max_of_lt_left (div_pos hx₀0 (mul_pos hρ₁_pos hx₀2))
  set θ' := (θ + 1) / 2
  have hθ'_gt : θ < θ' := by dsimp only [θ']; linarith
  have hθ'_lt : θ' < 1 := by dsimp only [θ']; linarith
  have hopen_all := globalSol_mem_openSimplex hx₀_op hx
  -- Barrier invariance: x t 0 < θ' * ρ₁ * x t 2 and x t 1 < θ' * ρ₂ * x t 2 for all t ≥ 0
  have hbarrier : ∀ T ≥ 0,
      x T 0 < θ' * ρ₁ * x T 2 ∧ x T 1 < θ' * ρ₂ * x T 2 := by
    intro T hT
    by_contra hnot
    push Not at hnot
    let bad : Set ℝ := {t ∈ Icc 0 T | θ' * ρ₁ * x t 2 ≤ x t 0 ∨ θ' * ρ₂ * x t 2 ≤ x t 1}
    have hc0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 0).mono Icc_subset_Ici_self
    have hc1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 1).mono Icc_subset_Ici_self
    have hc2 : ContinuousOn (fun t ↦ x t 2) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 2).mono Icc_subset_Ici_self
    have hclosed : IsClosed bad := by
      have hsub : bad =
          (Icc 0 T ∩ (fun t ↦ x t 0 - θ' * ρ₁ * x t 2) ⁻¹' Ici 0) ∪
          (Icc 0 T ∩ (fun t ↦ x t 1 - θ' * ρ₂ * x t 2) ⁻¹' Ici 0) := by
        ext t
        simp only [bad, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
        tauto
      rw [hsub]
      exact ((hc0.sub (continuousOn_const.mul hc2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).union
        ((hc1.sub (continuousOn_const.mul hc2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici)
    have hne : bad.Nonempty := ⟨T, ⟨hT, le_rfl⟩, by
      by_contra hok; push Not at hok; exact hnot hok.1 |>.not_gt hok.2⟩
    have hbdd : BddBelow bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tstar := sInf bad
    have htstar_mem : tstar ∈ bad := hclosed.csInf_mem hne hbdd
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 (fun h0 ↦ ?_)
      have hbad0 := htstar_mem.2
      rw [← h0, hx.apply_zero] at hbad0
      have h00 : x₀ 0 ≤ θ * (ρ₁ * x₀ 2) :=
        (div_le_iff₀ (mul_pos hρ₁_pos hx₀2)).mp (le_max_left _ _)
      have h10 : x₀ 1 ≤ θ * (ρ₂ * x₀ 2) :=
        (div_le_iff₀ (mul_pos hρ₂_pos hx₀2)).mp (le_max_right _ _)
      rcases hbad0 with h | h
      · nlinarith [mul_pos hρ₁_pos hx₀2]
      · nlinarith [mul_pos hρ₂_pos hx₀2]
    have hneg_flow : ∀ s ∈ Ioo 0 tstar,
        vecField p (x s) 0 < 0 ∧ vecField p (x s) 1 < 0 ∧ 0 < vecField p (x s) 2 := fun s hs ↦ by
      have hnotbad : s ∉ bad := fun hmem ↦ not_lt_of_ge (csInf_le hbdd hmem) hs.2
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩
      have hok : ¬ (θ' * ρ₁ * x s 2 ≤ x s 0 ∨ θ' * ρ₂ * x s 2 ≤ x s 1) :=
        fun h ↦ hnotbad ⟨hsIcc, h⟩
      push Not at hok
      obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all s hs.1.le)
      have hf0 : vecField p (x s) 0 < 0 := by
        rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
        have hlt_k : (x s 0) ^ k < (ρ₁ * x s 2) ^ k :=
          Real.rpow_lt_rpow p0.le (hok.1.trans (by nlinarith [mul_pos hρ₁_pos p2])) hk_pos
        have hfac : 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
          have : 0 < (x s 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
          have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
          positivity [p.rate_pos, p.sM1_pos]
        change p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
            ((x s 0) ^ k - (ρ₁ * x s 2) ^ k) < 0
        nlinarith
      have hf1 : vecField p (x s) 1 < 0 := by
        rw [vecField_one, rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
        have hlt_k : (x s 1) ^ k < (ρ₂ * x s 2) ^ k :=
          Real.rpow_lt_rpow p1.le (hok.2.trans (by nlinarith [mul_pos hρ₂_pos p2])) hk_pos
        have hfac : 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
          have : 0 < (x s 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
          have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
          positivity [p.rate_pos, p.sM2_pos]
        change p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
            ((x s 1) ^ k - (ρ₂ * x s 2) ^ k) < 0
        nlinarith
      exact ⟨hf0, hf1, by linarith [vecField_sum_zero p (x s)]⟩
    have hm0_le : x tstar 0 ≤ x₀ 0 := by
      have h := antitoneOn_Icc_of_deriv_nonpos (hc0.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 0)
        (fun s hs ↦ (hneg_flow s hs).1.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have hm1_le : x tstar 1 ≤ x₀ 1 := by
      have h := antitoneOn_Icc_of_deriv_nonpos (hc1.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 1)
        (fun s hs ↦ (hneg_flow s hs).2.1.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have hb_ge : x₀ 2 ≤ x tstar 2 := by
      have h := monotoneOn_Icc_of_deriv_nonneg (hc2.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 2)
        (fun s hs ↦ (hneg_flow s hs).2.2.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have h00 : x₀ 0 ≤ θ * (ρ₁ * x₀ 2) :=
      (div_le_iff₀ (mul_pos hρ₁_pos hx₀2)).mp (le_max_left _ _)
    have h10 : x₀ 1 ≤ θ * (ρ₂ * x₀ 2) :=
      (div_le_iff₀ (mul_pos hρ₂_pos hx₀2)).mp (le_max_right _ _)
    rcases htstar_mem.2 with h | h
    · have : θ * (ρ₁ * x₀ 2) < θ' * ρ₁ * x tstar 2 := by
        have hstep1 : θ * (ρ₁ * x₀ 2) < θ' * (ρ₁ * x₀ 2) :=
          mul_lt_mul_of_pos_right hθ'_gt (mul_pos hρ₁_pos hx₀2)
        have hstep2 : θ' * (ρ₁ * x₀ 2) ≤ θ' * (ρ₁ * x tstar 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_ge hρ₁_pos.le)
            (hθ_pos.trans hθ'_gt).le
        linarith
      linarith
    · have : θ * (ρ₂ * x₀ 2) < θ' * ρ₂ * x tstar 2 := by
        have hstep1 : θ * (ρ₂ * x₀ 2) < θ' * (ρ₂ * x₀ 2) :=
          mul_lt_mul_of_pos_right hθ'_gt (mul_pos hρ₂_pos hx₀2)
        have hstep2 : θ' * (ρ₂ * x₀ 2) ≤ θ' * (ρ₂ * x tstar 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_ge hρ₂_pos.le)
            (hθ_pos.trans hθ'_gt).le
        linarith
      linarith
  have hbasin_all : ∀ t ≥ 0, x t ∈ basinE3 p := fun t ht ↦ by
    obtain ⟨_, _, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    obtain ⟨hb0, hb1⟩ := hbarrier t ht
    exact ⟨hopen_all t ht,
      hb0.trans (by nlinarith [mul_pos hρ₁_pos p2]),
      hb1.trans (by nlinarith [mul_pos hρ₂_pos p2])⟩
  have hflow_sign : ∀ s ≥ 0,
      vecField p (x s) 0 < 0 ∧ vecField p (x s) 1 < 0 ∧ 0 < vecField p (x s) 2 := fun s hs ↦ by
    obtain ⟨hop, hb0, hb1⟩ := hbasin_all s hs
    obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp hop
    have hf0 : vecField p (x s) 0 < 0 := by
      rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
      have hlt_k : (x s 0) ^ k < (ρ₁ * x s 2) ^ k := Real.rpow_lt_rpow p0.le hb0 hk_pos
      have hfac : 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
        have : 0 < (x s 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
        have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        positivity [p.rate_pos, p.sM1_pos]
      change p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
          ((x s 0) ^ k - (ρ₁ * x s 2) ^ k) < 0
      nlinarith
    have hf1 : vecField p (x s) 1 < 0 := by
      rw [vecField_one, rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
      have hlt_k : (x s 1) ^ k < (ρ₂ * x s 2) ^ k := Real.rpow_lt_rpow p1.le hb1 hk_pos
      have hfac : 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
        have : 0 < (x s 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
        have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        positivity [p.rate_pos, p.sM2_pos]
      change p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
          ((x s 1) ^ k - (ρ₂ * x s 2) ^ k) < 0
      nlinarith
    exact ⟨hf0, hf1, by linarith [vecField_sum_zero p (x s)]⟩
  have hanti0 : AntitoneOn (fun t ↦ x t 0) (Ici 0) := fun s hs t _ hst ↦
    antitoneOn_Icc_of_deriv_nonpos ((continuousOn_coord hx.continuousOn 0).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 0)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).1.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hanti1 : AntitoneOn (fun t ↦ x t 1) (Ici 0) := fun s hs t _ hst ↦
    antitoneOn_Icc_of_deriv_nonpos ((continuousOn_coord hx.continuousOn 1).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 1)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).2.1.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hmono2 : MonotoneOn (fun t ↦ x t 2) (Ici 0) := fun s hs t _ hst ↦
    monotoneOn_Icc_of_deriv_nonneg ((continuousOn_coord hx.continuousOn 2).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 2)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).2.2.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  -- Algebraic power decay of x t 0 and x t 1 via power_decay_to_zero
  have hθ'_pow_lt : θ' ^ k < 1 := Real.rpow_lt_one (hθ_pos.trans hθ'_gt).le hθ'_lt hk_pos
  have hb_ge0 : ∀ t ≥ 0, x₀ 2 ≤ x t 2 := fun t ht ↦ by
    simpa only [hx.apply_zero] using hmono2 le_rfl ht ht
  set A₀ := p.rate * p.sM1 * (x₀ 2) ^ (p.beta + 1 + k) * ρ₁ ^ k * (1 - θ' ^ k)
  set A₁ := p.rate * p.sM2 * (x₀ 2) ^ (p.beta + 1 + k) * ρ₂ ^ k * (1 - θ' ^ k)
  have hA₀_pos : 0 < A₀ := by
    dsimp only [A₀]
    have : 0 < (x₀ 2) ^ (p.beta + 1 + k) := Real.rpow_pos_of_pos hx₀2 _
    have : 0 < ρ₁ ^ k := Real.rpow_pos_of_pos hρ₁_pos _
    have : 0 < 1 - θ' ^ k := sub_pos.mpr hθ'_pow_lt
    positivity [p.rate_pos, p.sM1_pos]
  have hA₁_pos : 0 < A₁ := by
    dsimp only [A₁]
    have : 0 < (x₀ 2) ^ (p.beta + 1 + k) := Real.rpow_pos_of_pos hx₀2 _
    have : 0 < ρ₂ ^ k := Real.rpow_pos_of_pos hρ₂_pos _
    have : 0 < 1 - θ' ^ k := sub_pos.mpr hθ'_pow_lt
    positivity [p.rate_pos, p.sM2_pos]
  have ht0_zero : Tendsto (fun t ↦ x t 0) atTop (𝓝 0) := by
    refine power_decay_to_zero (β := p.beta) (by linarith [p.one_le_beta]) hA₀_pos
      (fun t ht ↦ (mem_openSimplex_iff.mp (hopen_all t ht)).1)
      (continuousOn_coord hx.continuousOn 0)
      (fun t ht ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici ht) 0)
      (fun t ht ↦ ?_)
    obtain ⟨p0, _, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    obtain ⟨hb0, _⟩ := hbarrier t ht
    rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
    change p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
        ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) ≤ -A₀ * (x t 0) ^ (p.beta + 1)
    have hpow_le : (x t 0) ^ k ≤ θ' ^ k * (ρ₁ * x t 2) ^ k := by
      rw [← Real.mul_rpow (hθ_pos.trans hθ'_gt).le (mul_pos hρ₁_pos p2).le]
      exact Real.rpow_le_rpow p0.le (by linarith) hk_pos.le
    have hdiff_ge : (1 - θ' ^ k) * ρ₁ ^ k * (x t 2) ^ k ≤ (ρ₁ * x t 2) ^ k - (x t 0) ^ k := by
      rw [Real.mul_rpow hρ₁_pos.le p2.le] at hpow_le ⊢
      linarith
    have hb_pow : (x₀ 2) ^ (p.beta + 1 + k) ≤ (x t 2) ^ (p.beta + 1) * (x t 2) ^ k := by
      rw [← Real.rpow_add p2]
      exact Real.rpow_le_rpow hx₀2.le (hb_ge0 t ht)
        (by linarith [p.one_le_beta, hk_pos])
    have hprod_ge : A₀ ≤ p.rate * p.sM1 * (x t 2) ^ (p.beta + 1) *
        ((ρ₁ * x t 2) ^ k - (x t 0) ^ k) := by
      have h1 : p.rate * p.sM1 * (1 - θ' ^ k) * ρ₁ ^ k * (x₀ 2) ^ (p.beta + 1 + k) ≤
          p.rate * p.sM1 * (1 - θ' ^ k) * ρ₁ ^ k * ((x t 2) ^ (p.beta + 1) * (x t 2) ^ k) :=
        mul_le_mul_of_nonneg_left hb_pow (by
          have : 0 ≤ 1 - θ' ^ k := (sub_pos.mpr hθ'_pow_lt).le
          have : 0 ≤ ρ₁ ^ k := Real.rpow_nonneg hρ₁_pos.le _
          positivity [p.rate_pos, p.sM1_pos])
      have h2 : p.rate * p.sM1 * (x t 2) ^ (p.beta + 1) *
            ((1 - θ' ^ k) * ρ₁ ^ k * (x t 2) ^ k) ≤
          p.rate * p.sM1 * (x t 2) ^ (p.beta + 1) * ((ρ₁ * x t 2) ^ k - (x t 0) ^ k) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by
          have : 0 ≤ (x t 2) ^ (p.beta + 1) := Real.rpow_nonneg p2.le _
          positivity [p.rate_pos, p.sM1_pos])
      dsimp only [A₀]; linarith
    have hm_nn : 0 ≤ (x t 0) ^ (p.beta + 1) := Real.rpow_nonneg p0.le _
    have hm := mul_le_mul_of_nonneg_right hprod_ge hm_nn
    linarith
  have ht1_zero : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    refine power_decay_to_zero (β := p.beta) (by linarith [p.one_le_beta]) hA₁_pos
      (fun t ht ↦ (mem_openSimplex_iff.mp (hopen_all t ht)).2.1)
      (continuousOn_coord hx.continuousOn 1)
      (fun t ht ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici ht) 1)
      (fun t ht ↦ ?_)
    obtain ⟨_, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    obtain ⟨_, hb1⟩ := hbarrier t ht
    rw [vecField_one, rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
    change p.rate * p.sM2 * (x t 1) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
        ((x t 1) ^ k - (ρ₂ * x t 2) ^ k) ≤ -A₁ * (x t 1) ^ (p.beta + 1)
    have hpow_le : (x t 1) ^ k ≤ θ' ^ k * (ρ₂ * x t 2) ^ k := by
      rw [← Real.mul_rpow (hθ_pos.trans hθ'_gt).le (mul_pos hρ₂_pos p2).le]
      exact Real.rpow_le_rpow p1.le (by linarith) hk_pos.le
    have hdiff_ge : (1 - θ' ^ k) * ρ₂ ^ k * (x t 2) ^ k ≤ (ρ₂ * x t 2) ^ k - (x t 1) ^ k := by
      rw [Real.mul_rpow hρ₂_pos.le p2.le] at hpow_le ⊢
      linarith
    have hb_pow : (x₀ 2) ^ (p.beta + 1 + k) ≤ (x t 2) ^ (p.beta + 1) * (x t 2) ^ k := by
      rw [← Real.rpow_add p2]
      exact Real.rpow_le_rpow hx₀2.le (hb_ge0 t ht)
        (by linarith [p.one_le_beta, hk_pos])
    have hprod_ge : A₁ ≤ p.rate * p.sM2 * (x t 2) ^ (p.beta + 1) *
        ((ρ₂ * x t 2) ^ k - (x t 1) ^ k) := by
      have h1 : p.rate * p.sM2 * (1 - θ' ^ k) * ρ₂ ^ k * (x₀ 2) ^ (p.beta + 1 + k) ≤
          p.rate * p.sM2 * (1 - θ' ^ k) * ρ₂ ^ k * ((x t 2) ^ (p.beta + 1) * (x t 2) ^ k) :=
        mul_le_mul_of_nonneg_left hb_pow (by
          have : 0 ≤ 1 - θ' ^ k := (sub_pos.mpr hθ'_pow_lt).le
          have : 0 ≤ ρ₂ ^ k := Real.rpow_nonneg hρ₂_pos.le _
          positivity [p.rate_pos, p.sM2_pos])
      have h2 : p.rate * p.sM2 * (x t 2) ^ (p.beta + 1) *
            ((1 - θ' ^ k) * ρ₂ ^ k * (x t 2) ^ k) ≤
          p.rate * p.sM2 * (x t 2) ^ (p.beta + 1) * ((ρ₂ * x t 2) ^ k - (x t 1) ^ k) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by
          have : 0 ≤ (x t 2) ^ (p.beta + 1) := Real.rpow_nonneg p2.le _
          positivity [p.rate_pos, p.sM2_pos])
      dsimp only [A₁]; linarith
    have hm_nn : 0 ≤ (x t 1) ^ (p.beta + 1) := Real.rpow_nonneg p1.le _
    have hm := mul_le_mul_of_nonneg_right hprod_ge hm_nn
    linarith
  refine ⟨hbasin_all, hanti0, hanti1, hmono2, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · change Tendsto (fun t ↦ x t 0) atTop (𝓝 (eqE3 0))
    simpa only [eqE3_zero] using ht0_zero
  · change Tendsto (fun t ↦ x t 1) atTop (𝓝 (eqE3 1))
    simpa only [eqE3_one] using ht1_zero
  · change Tendsto (fun t ↦ x t 2) atTop (𝓝 (eqE3 2))
    rw [eqE3_two]
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0_zero).sub ht1_zero
    rw [sub_zero, sub_zero] at hsub
    refine hsub.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    linarith [globalSol_sum_one hx hx₀sum ht]

/-- Local/basin stability of the manifold $E_4$ for $\alpha - \beta > 1$:
every global forward ODE solution starting in `basinE4 p` remains in `basinE4 p` for all $t \ge 0$,
has $m_1(t), m_2(t)$ monotone increasing and $b(t)$ antitone on $[0, \infty)$, and converges to a
point $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ on the bilingual-extinction manifold with
$m_1(0) < m_1^* < 1 - m_2(0)$. -/
theorem exists_limit_eqE4_of_mem_basinE4 {p : ModelParams} (hαβ : 1 < p.alpha - p.beta)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ basinE4 p) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    (∀ t ≥ 0, x t ∈ basinE4 p) ∧
      MonotoneOn (fun t ↦ x t 0) (Ici 0) ∧
      MonotoneOn (fun t ↦ x t 1) (Ici 0) ∧
      AntitoneOn (fun t ↦ x t 2) (Ici 0) ∧
      ∃ m₁star ∈ Ioo (x₀ 0) (1 - x₀ 1), Tendsto x atTop (𝓝 (eqE4 m₁star)) := by
  obtain ⟨hx₀_op, h0_gt, h1_gt⟩ := hx₀
  obtain ⟨hx₀0, _, hx₀2, hx₀sum⟩ := mem_openSimplex_iff.mp hx₀_op
  set k := p.alpha - p.beta - 1
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  set ρ₁ := (p.sM1 / p.sB) ^ deltaExp p
  set ρ₂ := (p.sM2 / p.sB) ^ deltaExp p
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hρ₂_pos : 0 < ρ₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  set Θ := min (x₀ 0 / (ρ₁ * x₀ 2)) (x₀ 1 / (ρ₂ * x₀ 2))
  have hΘ_gt : 1 < Θ := lt_min
    ((one_lt_div (mul_pos hρ₁_pos hx₀2)).mpr h0_gt)
    ((one_lt_div (mul_pos hρ₂_pos hx₀2)).mpr h1_gt)
  set Θ' := (1 + Θ) / 2
  have hΘ'_gt1 : 1 < Θ' := by dsimp only [Θ']; linarith
  have hΘ'_lt : Θ' < Θ := by dsimp only [Θ']; linarith
  have hopen_all := globalSol_mem_openSimplex hx₀_op hx
  -- Barrier invariance: Θ' * ρ₁ * x t 2 < x t 0 and Θ' * ρ₂ * x t 2 < x t 1 for all t ≥ 0
  have hbarrier : ∀ T ≥ 0,
      Θ' * ρ₁ * x T 2 < x T 0 ∧ Θ' * ρ₂ * x T 2 < x T 1 := by
    intro T hT
    by_contra hnot
    push Not at hnot
    let bad : Set ℝ := {t ∈ Icc 0 T | x t 0 ≤ Θ' * ρ₁ * x t 2 ∨ x t 1 ≤ Θ' * ρ₂ * x t 2}
    have hc0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 0).mono Icc_subset_Ici_self
    have hc1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 1).mono Icc_subset_Ici_self
    have hc2 : ContinuousOn (fun t ↦ x t 2) (Icc 0 T) :=
      (continuousOn_coord hx.continuousOn 2).mono Icc_subset_Ici_self
    have hclosed : IsClosed bad := by
      have hsub : bad =
          (Icc 0 T ∩ (fun t ↦ x t 0 - Θ' * ρ₁ * x t 2) ⁻¹' Iic 0) ∪
          (Icc 0 T ∩ (fun t ↦ x t 1 - Θ' * ρ₂ * x t 2) ⁻¹' Iic 0) := by
        ext t
        simp only [bad, mem_union, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
        tauto
      rw [hsub]
      exact ((hc0.sub (continuousOn_const.mul hc2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic).union
        ((hc1.sub (continuousOn_const.mul hc2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic)
    have hne : bad.Nonempty := ⟨T, ⟨hT, le_rfl⟩, by
      by_contra hok; push Not at hok; exact (hnot hok.1).not_gt hok.2⟩
    have hbdd : BddBelow bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tstar := sInf bad
    have htstar_mem : tstar ∈ bad := hclosed.csInf_mem hne hbdd
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 (fun h0 ↦ ?_)
      have hbad0 := htstar_mem.2
      rw [← h0, hx.apply_zero] at hbad0
      have h00 : Θ * (ρ₁ * x₀ 2) ≤ x₀ 0 :=
        (le_div_iff₀ (mul_pos hρ₁_pos hx₀2)).mp (min_le_left _ _)
      have h10 : Θ * (ρ₂ * x₀ 2) ≤ x₀ 1 :=
        (le_div_iff₀ (mul_pos hρ₂_pos hx₀2)).mp (min_le_right _ _)
      rcases hbad0 with h | h
      · nlinarith [mul_pos hρ₁_pos hx₀2]
      · nlinarith [mul_pos hρ₂_pos hx₀2]
    have hpos_flow : ∀ s ∈ Ioo 0 tstar,
        0 < vecField p (x s) 0 ∧ 0 < vecField p (x s) 1 ∧ vecField p (x s) 2 < 0 := fun s hs ↦ by
      have hnotbad : s ∉ bad := fun hmem ↦ not_lt_of_ge (csInf_le hbdd hmem) hs.2
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩
      have hok : ¬ (x s 0 ≤ Θ' * ρ₁ * x s 2 ∨ x s 1 ≤ Θ' * ρ₂ * x s 2) :=
        fun h ↦ hnotbad ⟨hsIcc, h⟩
      push Not at hok
      obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all s hs.1.le)
      have hf0 : 0 < vecField p (x s) 0 := by
        rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
        have hgt_k : (ρ₁ * x s 2) ^ k < (x s 0) ^ k :=
          Real.rpow_lt_rpow (mul_pos hρ₁_pos p2).le
            ((by nlinarith [mul_pos hρ₁_pos p2] : ρ₁ * x s 2 < Θ' * ρ₁ * x s 2).trans hok.1) hk_pos
        have hfac : 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
          have : 0 < (x s 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
          have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
          positivity [p.rate_pos, p.sM1_pos]
        change 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
            ((x s 0) ^ k - (ρ₁ * x s 2) ^ k)
        nlinarith
      have hf1 : 0 < vecField p (x s) 1 := by
        rw [vecField_one, rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
        have hgt_k : (ρ₂ * x s 2) ^ k < (x s 1) ^ k :=
          Real.rpow_lt_rpow (mul_pos hρ₂_pos p2).le
            ((by nlinarith [mul_pos hρ₂_pos p2] : ρ₂ * x s 2 < Θ' * ρ₂ * x s 2).trans hok.2) hk_pos
        have hfac : 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
          have : 0 < (x s 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
          have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
          positivity [p.rate_pos, p.sM2_pos]
        change 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
            ((x s 1) ^ k - (ρ₂ * x s 2) ^ k)
        nlinarith
      exact ⟨hf0, hf1, by linarith [vecField_sum_zero p (x s)]⟩
    have hm0_ge : x₀ 0 ≤ x tstar 0 := by
      have h := monotoneOn_Icc_of_deriv_nonneg (hc0.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 0)
        (fun s hs ↦ (hpos_flow s hs).1.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have hm1_ge : x₀ 1 ≤ x tstar 1 := by
      have h := monotoneOn_Icc_of_deriv_nonneg (hc1.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 1)
        (fun s hs ↦ (hpos_flow s hs).2.1.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have hb_le : x tstar 2 ≤ x₀ 2 := by
      have h := antitoneOn_Icc_of_deriv_nonpos (hc2.mono (Icc_subset_Icc_right htstar_mem.1.2))
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 2)
        (fun s hs ↦ (hpos_flow s hs).2.2.le) ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩
        htstar_pos.le
      simpa only [hx.apply_zero] using h
    have h00 : Θ * (ρ₁ * x₀ 2) ≤ x₀ 0 :=
      (le_div_iff₀ (mul_pos hρ₁_pos hx₀2)).mp (min_le_left _ _)
    have h10 : Θ * (ρ₂ * x₀ 2) ≤ x₀ 1 :=
      (le_div_iff₀ (mul_pos hρ₂_pos hx₀2)).mp (min_le_right _ _)
    rcases htstar_mem.2 with h | h
    · have : Θ' * ρ₁ * x tstar 2 < Θ * (ρ₁ * x₀ 2) := by
        have hstep1 : Θ' * (ρ₁ * x tstar 2) ≤ Θ' * (ρ₁ * x₀ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le hρ₁_pos.le)
            (zero_lt_one.trans hΘ'_gt1).le
        have hstep2 : Θ' * (ρ₁ * x₀ 2) < Θ * (ρ₁ * x₀ 2) :=
          mul_lt_mul_of_pos_right hΘ'_lt (mul_pos hρ₁_pos hx₀2)
        linarith
      linarith
    · have : Θ' * ρ₂ * x tstar 2 < Θ * (ρ₂ * x₀ 2) := by
        have hstep1 : Θ' * (ρ₂ * x tstar 2) ≤ Θ' * (ρ₂ * x₀ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_le hρ₂_pos.le)
            (zero_lt_one.trans hΘ'_gt1).le
        have hstep2 : Θ' * (ρ₂ * x₀ 2) < Θ * (ρ₂ * x₀ 2) :=
          mul_lt_mul_of_pos_right hΘ'_lt (mul_pos hρ₂_pos hx₀2)
        linarith
      linarith
  have hbasin_all : ∀ t ≥ 0, x t ∈ basinE4 p := fun t ht ↦ by
    obtain ⟨_, _, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    obtain ⟨hb0, hb1⟩ := hbarrier t ht
    exact ⟨hopen_all t ht,
      (by nlinarith [mul_pos hρ₁_pos p2] : ρ₁ * x t 2 < Θ' * ρ₁ * x t 2).trans hb0,
      (by nlinarith [mul_pos hρ₂_pos p2] : ρ₂ * x t 2 < Θ' * ρ₂ * x t 2).trans hb1⟩
  have hflow_sign : ∀ s ≥ 0,
      0 < vecField p (x s) 0 ∧ 0 < vecField p (x s) 1 ∧ vecField p (x s) 2 < 0 := fun s hs ↦ by
    obtain ⟨hop, hb0, hb1⟩ := hbasin_all s hs
    obtain ⟨p0, p1, p2, _⟩ := mem_openSimplex_iff.mp hop
    have hf0 : 0 < vecField p (x s) 0 := by
      rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le]
      have hgt_k : (ρ₁ * x s 2) ^ k < (x s 0) ^ k :=
        Real.rpow_lt_rpow (mul_pos hρ₁_pos p2).le hb0 hk_pos
      have hfac : 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
        have : 0 < (x s 0) ^ (p.beta + 1) := Real.rpow_pos_of_pos p0 _
        have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        positivity [p.rate_pos, p.sM1_pos]
      change 0 < p.rate * p.sM1 * (x s 0) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
          ((x s 0) ^ k - (ρ₁ * x s 2) ^ k)
      nlinarith
    have hf1 : 0 < vecField p (x s) 1 := by
      rw [vecField_one, rhsM2_def, flow_eq_factor_of_gt hαβ p.sM2_pos p1.le p2.le]
      have hgt_k : (ρ₂ * x s 2) ^ k < (x s 1) ^ k :=
        Real.rpow_lt_rpow (mul_pos hρ₂_pos p2).le hb1 hk_pos
      have hfac : 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) := by
        have : 0 < (x s 1) ^ (p.beta + 1) := Real.rpow_pos_of_pos p1 _
        have : 0 < (x s 2) ^ (p.beta + 1) := Real.rpow_pos_of_pos p2 _
        positivity [p.rate_pos, p.sM2_pos]
      change 0 < p.rate * p.sM2 * (x s 1) ^ (p.beta + 1) * (x s 2) ^ (p.beta + 1) *
          ((x s 1) ^ k - (ρ₂ * x s 2) ^ k)
      nlinarith
    exact ⟨hf0, hf1, by linarith [vecField_sum_zero p (x s)]⟩
  have hmono0 : MonotoneOn (fun t ↦ x t 0) (Ici 0) := fun s hs t _ hst ↦
    monotoneOn_Icc_of_deriv_nonneg ((continuousOn_coord hx.continuousOn 0).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 0)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).1.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hmono1 : MonotoneOn (fun t ↦ x t 1) (Ici 0) := fun s hs t _ hst ↦
    monotoneOn_Icc_of_deriv_nonneg ((continuousOn_coord hx.continuousOn 1).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 1)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).2.1.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hanti2 : AntitoneOn (fun t ↦ x t 2) (Ici 0) := fun s hs t _ hst ↦
    antitoneOn_Icc_of_deriv_nonpos ((continuousOn_coord hx.continuousOn 2).mono
      (fun _ hr ↦ hs.trans hr.1))
      (fun r hr ↦ hasDerivAt_coord (hx.hasDerivAt (hs.trans_lt hr.1)) 2)
      (fun r hr ↦ (hflow_sign r (hs.trans hr.1.le)).2.2.le) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  -- Algebraic decay of b(t) = x t 2 -> 0
  have hm0_ge0 : ∀ t ≥ 0, x₀ 0 ≤ x t 0 := fun t ht ↦ by
    simpa only [hx.apply_zero] using hmono0 le_rfl ht ht
  have hm1_ge0 : ∀ t ≥ 0, x₀ 1 ≤ x t 1 := fun t ht ↦ by
    simpa only [hx.apply_zero] using hmono1 le_rfl ht ht
  have hΘ'_inv_lt : Θ' ^ (-k) < 1 := by
    rw [Real.rpow_neg (zero_lt_one.trans hΘ'_gt1).le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hΘ'_gt1 hk_pos)
  set B := p.rate * p.sM1 * (x₀ 0) ^ (p.beta + 1 + k) * (1 - Θ' ^ (-k))
  have hB_pos : 0 < B := by
    dsimp only [B]
    have : 0 < (x₀ 0) ^ (p.beta + 1 + k) := Real.rpow_pos_of_pos hx₀0 _
    have : 0 < 1 - Θ' ^ (-k) := sub_pos.mpr hΘ'_inv_lt
    positivity [p.rate_pos, p.sM1_pos]
  have ht2_zero : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := by
    refine power_decay_to_zero (β := p.beta) (by linarith [p.one_le_beta]) hB_pos
      (fun t ht ↦ (mem_openSimplex_iff.mp (hopen_all t ht)).2.2.1)
      (continuousOn_coord hx.continuousOn 2)
      (fun t ht ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt_Ici ht) 2)
      (fun t ht ↦ ?_)
    obtain ⟨p0, _, p2, _⟩ := mem_openSimplex_iff.mp (hopen_all t ht)
    obtain ⟨hb0, _⟩ := hbarrier t ht
    have hf1_pos := (hflow_sign t ht).2.1
    have hv2_le : vecField p (x t) 2 ≤ -(vecField p (x t) 0) := by
      linarith [vecField_sum_zero p (x t)]
    rw [vecField_zero, rhsM1_def, flow_eq_factor_of_gt hαβ p.sM1_pos p0.le p2.le] at hv2_le
    change vecField p (x t) 2 ≤
        -(p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * (x t 2) ^ (p.beta + 1) *
          ((x t 0) ^ k - (ρ₁ * x t 2) ^ k)) at hv2_le
    have hρb_le : (ρ₁ * x t 2) ^ k ≤ Θ' ^ (-k) * (x t 0) ^ k := by
      have hdiv : ρ₁ * x t 2 ≤ Θ'⁻¹ * x t 0 := by
        rw [inv_mul_eq_div, le_div_iff₀' (zero_lt_one.trans hΘ'_gt1)]
        linarith
      have hrp := Real.rpow_le_rpow (mul_pos hρ₁_pos p2).le hdiv hk_pos.le
      rw [Real.mul_rpow (inv_pos.mpr (zero_lt_one.trans hΘ'_gt1)).le p0.le,
        Real.inv_rpow (zero_lt_one.trans hΘ'_gt1).le,
        ← Real.rpow_neg (zero_lt_one.trans hΘ'_gt1).le] at hrp
      exact hrp
    have hdiff_ge : (1 - Θ' ^ (-k)) * (x t 0) ^ k ≤ (x t 0) ^ k - (ρ₁ * x t 2) ^ k := by linarith
    have hm0_pow : (x₀ 0) ^ (p.beta + 1 + k) ≤ (x t 0) ^ (p.beta + 1) * (x t 0) ^ k := by
      rw [← Real.rpow_add p0]
      exact Real.rpow_le_rpow hx₀0.le (hm0_ge0 t ht) (by linarith [p.one_le_beta, hk_pos])
    have hB_le : B ≤ p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) *
        ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) := by
      have h1 : p.rate * p.sM1 * (1 - Θ' ^ (-k)) * (x₀ 0) ^ (p.beta + 1 + k) ≤
          p.rate * p.sM1 * (1 - Θ' ^ (-k)) * ((x t 0) ^ (p.beta + 1) * (x t 0) ^ k) :=
        mul_le_mul_of_nonneg_left hm0_pow (by
          have : 0 ≤ 1 - Θ' ^ (-k) := (sub_pos.mpr hΘ'_inv_lt).le
          positivity [p.rate_pos, p.sM1_pos])
      have h2 : p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * ((1 - Θ' ^ (-k)) * (x t 0) ^ k) ≤
          p.rate * p.sM1 * (x t 0) ^ (p.beta + 1) * ((x t 0) ^ k - (ρ₁ * x t 2) ^ k) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by
          have : 0 ≤ (x t 0) ^ (p.beta + 1) := Real.rpow_nonneg p0.le _
          positivity [p.rate_pos, p.sM1_pos])
      dsimp only [B]; linarith
    have hb_nn : 0 ≤ (x t 2) ^ (p.beta + 1) := Real.rpow_nonneg p2.le _
    have hm := mul_le_mul_of_nonneg_right hB_le hb_nn
    linarith
  -- Limit of x t 0 as t -> +∞ via MonotoneOn + BddAbove on Ici 0
  let f₀ : Ici (0 : ℝ) → ℝ := fun t ↦ x t.1 0
  have hf₀_mono : Monotone f₀ := fun s t hst ↦ hmono0 s.2 t.2 hst
  have hf₀_bdd : BddAbove (range f₀) := ⟨1 - x₀ 1, by
    rintro _ ⟨t, rfl⟩
    obtain ⟨_, _, p2, hsum⟩ := mem_openSimplex_iff.mp (hopen_all t.1 t.2)
    have h1 := hm1_ge0 t.1 t.2
    dsimp only [f₀]; linarith⟩
  have hlim_sub := tendsto_atTop_ciSup hf₀_mono hf₀_bdd
  set m₁star := ⨆ t : Ici (0 : ℝ), f₀ t
  have ht0_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 m₁star) := by
    rw [Metric.tendsto_atTop] at hlim_sub ⊢
    intro ε hε
    obtain ⟨⟨T, hT0⟩, hT⟩ := hlim_sub ε hε
    refine ⟨T, fun t ht ↦ hT ⟨t, hT0.trans ht⟩ ht⟩
  -- Strict bounds x₀ 0 < m₁star < 1 - x₀ 1 using strict positivity of derivatives on (0, 1)
  have hx1_gt0 : x₀ 0 < x 1 0 := by
    have hstrict : StrictMonoOn (fun t ↦ x t 0) (Icc 0 1) :=
      strictMonoOn_Icc_of_deriv_pos
        ((continuousOn_coord hx.continuousOn 0).mono Icc_subset_Ici_self)
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 0)
        (fun s hs ↦ (hflow_sign s hs.1.le).1)
    simpa only [hx.apply_zero] using hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_lt_one
  have hx1_gt1 : x₀ 1 < x 1 1 := by
    have hstrict : StrictMonoOn (fun t ↦ x t 1) (Icc 0 1) :=
      strictMonoOn_Icc_of_deriv_pos
        ((continuousOn_coord hx.continuousOn 1).mono Icc_subset_Ici_self)
        (fun s hs ↦ hasDerivAt_coord (hx.hasDerivAt hs.1) 1)
        (fun s hs ↦ (hflow_sign s hs.1.le).2.1)
    simpa only [hx.apply_zero] using hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_lt_one
  have hm₁star_gt : x₀ 0 < m₁star :=
    hx1_gt0.trans_le (le_ciSup hf₀_bdd ⟨1, zero_le_one⟩)
  have hm₁star_lt : m₁star < 1 - x₀ 1 := by
    have hup : ∀ t : Ici (0 : ℝ), f₀ t ≤ 1 - x 1 1 := fun t ↦ by
      rcases le_total t.1 1 with ht1 | h1t
      · have hle0 : x t.1 0 ≤ x 1 0 := hmono0 t.2 zero_le_one ht1
        obtain ⟨_, _, p2, hsum1⟩ := mem_openSimplex_iff.mp (hopen_all 1 zero_le_one)
        dsimp only [f₀]; linarith
      · have hle1 : x 1 1 ≤ x t.1 1 := hmono1 zero_le_one t.2 h1t
        obtain ⟨_, _, p2, hsumt⟩ := mem_openSimplex_iff.mp (hopen_all t.1 t.2)
        dsimp only [f₀]; linarith
    have hsup_le : m₁star ≤ 1 - x 1 1 := ciSup_le hup
    linarith
  refine ⟨hbasin_all, hmono0, hmono1, hanti2, m₁star, ⟨hm₁star_gt, hm₁star_lt⟩, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · change Tendsto (fun t ↦ x t 0) atTop (𝓝 (eqE4 m₁star 0))
    simpa only [eqE4_zero] using ht0_lim
  · change Tendsto (fun t ↦ x t 1) atTop (𝓝 (eqE4 m₁star 1))
    rw [eqE4_one]
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0_lim).sub ht2_zero
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    linarith [globalSol_sum_one hx hx₀sum ht]
  · change Tendsto (fun t ↦ x t 2) atTop (𝓝 (eqE4 m₁star 2))
    simpa only [eqE4_two] using ht2_zero

end BistableBasins

end Papers.arxiv_2306_09041
