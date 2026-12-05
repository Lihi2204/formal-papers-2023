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

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2304_00315.Asymptotics
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey

/-!
# $\Gamma$-Convergence and Limiting Infimum Evaluation

$\Gamma$-convergence of the normalized Rayleigh functionals $F_p \to F_\infty$ for system
$(P_p^1)$ (Theorem 2, `main.tex:298-307`) and $F_p^{(2)} \to F_\infty^{(2)}$ for system
$(P_p^2)$ (`main.tex:769-775`), together with the limiting infimum evaluation connecting to
Lemma `prop1` (`main.tex:457-468`), proved under standard Lean axioms.

## Main results

- `thm2_liminf`: $\Gamma$-$\liminf$ inequality for $(P_p^1)$.
- `thm2_limsup`: $\Gamma$-$\limsup$ recovery sequence for $(P_p^1)$.
- `thm2_P2_liminf`: $\Gamma$-$\liminf$ inequality for $(P_p^2)$.
- `thm2_P2_limsup`: $\Gamma$-$\limsup$ recovery sequence for $(P_p^2)$.
- `lemma_prop1`: exact evaluation and lower bound for $\Lambda_{1,\infty}$ connecting
  `lemma_prop1_repaired` and `lemma_prop1_of_incenter`.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Private Analytical Helpers -/

private theorem memC0_smul {u : Rn N → ℝ} (hu : MemC0 Ω u) (c : ℝ) :
    MemC0 Ω (fun x ↦ c * u x) := by
  rw [memC0_iff] at hu ⊢
  exact ⟨continuous_const.mul hu.1, fun x hx ↦ by rw [hu.2 x hx, mul_zero]⟩

private theorem memC0_sub {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    MemC0 Ω (fun x ↦ u x - v x) := by
  rw [memC0_iff] at hu hv ⊢
  exact ⟨hu.1.sub hv.1, fun x hx ↦ by rw [hu.2 x hx, hv.2 x hx, sub_self]⟩

private theorem supNorm_zero : supNorm (fun _ : Rn N ↦ (0 : ℝ)) = 0 :=
  le_antisymm (supNorm_le_of_forall_le le_rfl fun _ ↦ by simp) (supNorm_nonneg _)

private theorem supNorm_add_le (hΩb : Bornology.IsBounded Ω) {f g : Rn N → ℝ}
    (hf : MemC0 Ω f) (hg : MemC0 Ω g) :
    supNorm (fun x ↦ f x + g x) ≤ supNorm f + supNorm g := by
  refine supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg f) (supNorm_nonneg g)) fun x ↦ ?_
  exact (abs_add_le (f x) (g x)).trans
    (add_le_add (abs_le_supNorm_of_memC0 hΩb hf x) (abs_le_supNorm_of_memC0 hΩb hg x))

private theorem abs_supNorm_sub_supNorm_le (hΩb : Bornology.IsBounded Ω) {f g : Rn N → ℝ}
    (hf : MemC0 Ω f) (hg : MemC0 Ω g) :
    |supNorm f - supNorm g| ≤ supNorm (fun x ↦ f x - g x) := by
  have hfg : MemC0 Ω (fun x ↦ f x - g x) := memC0_sub hf hg
  have h1 : supNorm f ≤ supNorm (fun x ↦ f x - g x) + supNorm g := by
    refine supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun x ↦ ?_
    have htri : |f x| ≤ |f x - g x| + |g x| := by
      simpa [sub_add_cancel] using abs_add_le (f x - g x) (g x)
    exact htri.trans (add_le_add (abs_le_supNorm_of_memC0 hΩb hfg x)
      (abs_le_supNorm_of_memC0 hΩb hg x))
  have h2 : supNorm g ≤ supNorm (fun x ↦ f x - g x) + supNorm f := by
    refine supNorm_le_of_forall_le (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun x ↦ ?_
    have htri : |g x| ≤ |f x - g x| + |f x| := by
      rw [abs_sub_comm]
      simpa [sub_add_cancel] using abs_add_le (g x - f x) (f x)
    exact htri.trans (add_le_add (abs_le_supNorm_of_memC0 hΩb hfg x)
      (abs_le_supNorm_of_memC0 hΩb hf x))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem supNorm_sub_triangle (hΩb : Bornology.IsBounded Ω) {f g h : Rn N → ℝ}
    (hf : MemC0 Ω f) (hg : MemC0 Ω g) (hh : MemC0 Ω h) :
    supNorm (fun x ↦ f x - h x) ≤
      supNorm (fun x ↦ f x - g x) + supNorm (fun x ↦ g x - h x) := by
  have heq : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := by ext x; ring
  rw [heq]
  exact supNorm_add_le hΩb (memC0_sub hf hg) (memC0_sub hg hh)

private theorem tendsto_pointwise_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ}
    (huc : ∀ n, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm (fun x ↦ u n x - u₀ x)) atTop (𝓝 0)) (x : Rn N) :
    Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)) := by
  rw [Metric.tendsto_atTop] at hunif ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hunif ε hε
  refine ⟨K, fun n hn ↦ ?_⟩
  have h1 := hK n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at h1
  rw [Real.dist_eq]
  exact (abs_le_supNorm_of_memC0 hΩb (memC0_sub (huc n) hu₀c) x).trans_lt h1

private theorem tendsto_supNorm_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ}
    (huc : ∀ n, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm (fun x ↦ u n x - u₀ x)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ supNorm (u n)) atTop (𝓝 (supNorm u₀)) := by
  rw [Metric.tendsto_atTop] at hunif ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hunif ε hε
  refine ⟨K, fun n hn ↦ ?_⟩
  have h1 := hK n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at h1
  rw [Real.dist_eq]
  exact (abs_supNorm_sub_supNorm_le hΩb (huc n) hu₀c).trans_lt h1

private theorem tendsto_self_rpow_one_div :
    Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / x)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log x / x)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ ?_)
  dsimp only
  rw [Real.rpow_def_of_pos hx, mul_one_div]

private theorem tendsto_const_div_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (c / x) ^ ((1 : ℝ) / x)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ c ^ ((1 : ℝ) / x)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have h2 : Tendsto (fun x : ℝ ↦ c ^ ((1 : ℝ) / x) / x ^ ((1 : ℝ) / x)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_one] using h1.div tendsto_self_rpow_one_div one_ne_zero
  refine h2.congr' (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ ?_)
  dsimp only
  exact (Real.div_rpow hc.le hx.le _).symm

private theorem tendsto_const_rpow_one_div {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ c ^ ((1 : ℝ) / p n)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp)

private theorem tendsto_rpow_of_pos_exp {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha_nn : ∀ᶠ n in atTop, 0 ≤ a n)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (hb₀ : 0 < b₀) :
    Tendsto (fun n ↦ (a n) ^ (b n)) atTop (𝓝 (a₀ ^ b₀)) := by
  have ha₀ : 0 ≤ a₀ := ge_of_tendsto ha ha_nn
  rcases ha₀.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow hb₀.ne', Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min 1 ((ε / 2) ^ (2 / b₀))
    have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hε) _)
    have hev : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n < δ ∧ b₀ / 2 < b n := by
      filter_upwards [ha_nn, ha.eventually (gt_mem_nhds hδ),
        hb.eventually (lt_mem_nhds (half_lt_self hb₀))] with n h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    refine ⟨K, fun n hn ↦ ?_⟩
    obtain ⟨han, haδ, hbn⟩ := hK n hn
    have hpow_nn : 0 ≤ (a n) ^ (b n) := Real.rpow_nonneg han _
    have hle1 : (a n) ^ (b n) ≤ δ ^ (b n) :=
      Real.rpow_le_rpow han haδ.le ((half_pos hb₀).trans hbn).le
    have hle2 : δ ^ (b n) ≤ δ ^ (b₀ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδ (min_le_left _ _) hbn.le
    have hle3 : δ ^ (b₀ / 2) ≤ ε / 2 := by
      calc δ ^ (b₀ / 2)
          ≤ ((ε / 2) ^ (2 / b₀)) ^ (b₀ / 2) :=
            Real.rpow_le_rpow hδ.le (min_le_right _ _) (half_pos hb₀).le
        _ = ε / 2 := by
            rw [← Real.rpow_mul (half_pos hε).le]
            have hmul : 2 / b₀ * (b₀ / 2) = 1 := by field_simp [hb₀.ne']
            rw [hmul, Real.rpow_one]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_nn]
    linarith [half_lt_self hε]
  · exact ha.rpow hb (Or.inl ha_pos.ne')

private theorem tendsto_beta_div {s : ℝ} {α β : ℝ → ℝ} {θ : ℝ}
    (hExp : IsExponentPair N s α β θ) {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n ↦ β (p n) / p n) atTop (𝓝 (1 - θ)) := by
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  have hα : Tendsto (fun n ↦ α (p n) / p n) atTop (𝓝 θ) := hE.2.2.2.comp hp
  refine (tendsto_const_nhds.sub hα).congr' ?_
  filter_upwards [hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 0))] with n hn
  have hp_ns : (N : ℝ) / s < p n := (le_max_left _ _).trans_lt hn
  have hp0 : 0 < p n := (le_max_right _ _).trans_lt hn
  have hsum : α (p n) + β (p n) = p n := (hE.2.2.1 (p n) hp_ns).2.2
  have hβ : β (p n) = p n - α (p n) := by linarith
  rw [hβ, sub_div, div_self hp0.ne']

private theorem gagliardoReal_le_of_qstp_le {a b p M : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : ((1 / p) * a ^ p + (1 / p) * b ^ p) ^ (1 / p) ≤ M) :
    a ≤ p ^ (1 / p) * M ∧ b ≤ p ^ (1 / p) * M := by
  have hstep : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ((1 / p) * x ^ p + (1 / p) * y ^ p) ^ (1 / p) ≤ M → x ≤ p ^ (1 / p) * M := by
    intro x y hx hy hle
    have h1 : (1 / p) * x ^ p ≤ (1 / p) * x ^ p + (1 / p) * y ^ p :=
      le_add_of_nonneg_right (mul_nonneg (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg hy p))
    have h2 : ((1 / p) * x ^ p) ^ (1 / p) ≤ M :=
      (Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hp.le)).trans hle
    have h3 : (p ^ (1 / p))⁻¹ * x ≤ M := by
      have heq : ((1 / p) * x ^ p) ^ (1 / p) = (p ^ (1 / p))⁻¹ * x := by
        rw [Real.mul_rpow (one_div_nonneg.mpr hp.le) (Real.rpow_nonneg hx p),
          ← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one,
          Real.div_rpow zero_le_one hp.le, Real.one_rpow, one_div]
      rwa [heq] at h2
    have hpos : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp _
    calc x = p ^ (1 / p) * ((p ^ (1 / p))⁻¹ * x) := by field_simp [hpos.ne']
      _ ≤ p ^ (1 / p) * M := mul_le_mul_of_nonneg_left h3 hpos.le
  exact ⟨hstep a b ha hb hM, hstep b a hb ha (by rwa [add_comm])⟩

private theorem qstp_rpow_le_max {a b p : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1 / p) * a ^ p + (1 / p) * b ^ p) ^ (1 / p) ≤ (2 / p) ^ (1 / p) * max a b := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left a b)
  have h1 : (1 / p) * a ^ p + (1 / p) * b ^ p ≤ (2 / p) * (max a b) ^ p := by
    have ha_le : a ^ p ≤ (max a b) ^ p := Real.rpow_le_rpow ha (le_max_left a b) hp.le
    have hb_le : b ^ p ≤ (max a b) ^ p := Real.rpow_le_rpow hb (le_max_right a b) hp.le
    have hinv : 0 ≤ (1 : ℝ) / p := one_div_nonneg.mpr hp.le
    calc (1 / p) * a ^ p + (1 / p) * b ^ p
        ≤ (1 / p) * (max a b) ^ p + (1 / p) * (max a b) ^ p :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le hinv) (mul_le_mul_of_nonneg_left hb_le hinv)
      _ = (2 / p) * (max a b) ^ p := by ring
  calc ((1 / p) * a ^ p + (1 / p) * b ^ p) ^ (1 / p)
      ≤ ((2 / p) * (max a b) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hp.le)
    _ = (2 / p) ^ (1 / p) * max a b := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm p),
          ← Real.rpow_mul hm, mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem tendsto_lp_norm_rpow_one_div
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {α : ℝ → ℝ} {θ : ℝ} (hθ0 : 0 < θ)
    (hα_lim : Tendsto (fun n ↦ α (p n) / p n) atTop (𝓝 θ))
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ}
    (huc : ∀ n, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm (fun x ↦ u n x - u₀ x)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n))
      atTop (𝓝 (supNorm u₀ ^ θ)) := by
  have hvol_pos : 0 < volume.real Ω := by
    obtain ⟨x, hx⟩ := hΩne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (measure_ball_pos volume x hδ) (measure_mono hball)).ne'
      hΩb.measure_lt_top.ne
  have hsup_lim : Tendsto (fun n ↦ supNorm (u n)) atTop (𝓝 (supNorm u₀)) :=
    tendsto_supNorm_of_tendsto_supNorm hΩb huc hu₀c hunif
  have hupper_lim : Tendsto
      (fun n ↦ (volume.real Ω) ^ ((1 : ℝ) / p n) * supNorm (u n) ^ (α (p n) / p n))
      atTop (𝓝 (supNorm u₀ ^ θ)) := by
    simpa [one_mul] using (tendsto_const_rpow_one_div hp hvol_pos).mul
      (tendsto_rpow_of_pos_exp (Eventually.of_forall fun n ↦ supNorm_nonneg (u n))
        hsup_lim hα_lim hθ0)
  have hupper_le : ∀ᶠ n in atTop,
      (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n) ≤
        (volume.real Ω) ^ ((1 : ℝ) / p n) * supNorm (u n) ^ (α (p n) / p n) := by
    filter_upwards [hp.eventually (eventually_gt_atTop 0),
      hα_lim.eventually (lt_mem_nhds hθ0)] with n hpn hαdiv
    have hα_pos : 0 < α (p n) := by
      have := mul_pos hαdiv hpn; rwa [div_mul_cancel₀ _ hpn.ne'] at this
    have hcont : Continuous (fun x ↦ |u n x| ^ (α (p n))) :=
      ((memC0_iff Ω (u n)).mp (huc n)).1.abs.rpow_const fun _ ↦ Or.inr hα_pos.le
    have hint : IntegrableOn (fun x ↦ |u n x| ^ (α (p n))) Ω volume :=
      (hcont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
    have hint_le : ∫ x in Ω, |u n x| ^ (α (p n)) ≤ volume.real Ω * supNorm (u n) ^ (α (p n)) := by
      calc ∫ x in Ω, |u n x| ^ (α (p n))
          ≤ ∫ _ in Ω, supNorm (u n) ^ (α (p n)) :=
            setIntegral_mono_on hint (integrableOn_const hΩb.measure_lt_top.ne)
              hΩo.measurableSet fun x _ ↦
                Real.rpow_le_rpow (abs_nonneg _) (abs_le_supNorm_of_memC0 hΩb (huc n) x) hα_pos.le
        _ = volume.real Ω * supNorm (u n) ^ (α (p n)) := by rw [setIntegral_const, smul_eq_mul]
    have hint_nn : 0 ≤ ∫ x in Ω, |u n x| ^ (α (p n)) :=
      setIntegral_nonneg hΩo.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n)
        ≤ (volume.real Ω * supNorm (u n) ^ (α (p n))) ^ ((1 : ℝ) / p n) :=
          Real.rpow_le_rpow hint_nn hint_le (one_div_nonneg.mpr hpn.le)
      _ = (volume.real Ω) ^ ((1 : ℝ) / p n) * supNorm (u n) ^ (α (p n) / p n) := by
          rw [Real.mul_rpow hvol_pos.le (Real.rpow_nonneg (supNorm_nonneg _) _),
            ← Real.rpow_mul (supNorm_nonneg _), mul_one_div]
  rcases (supNorm_nonneg u₀).eq_or_lt with hsup0 | hsup_pos
  · rw [← hsup0, Real.zero_rpow hθ0.ne'] at hupper_lim ⊢
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Real.rpow_nonneg
      (setIntegral_nonneg hΩo.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      hupper_le hupper_lim
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hpow_close⟩ := Metric.continuousAt_iff.mp
      ((Real.continuous_rpow_const hθ0.le).continuousAt (x := supNorm u₀)) (ε / 2) (half_pos hε)
    let c : ℝ := max (supNorm u₀ / 2) (supNorm u₀ - η / 2)
    have hc_pos : 0 < c := (half_pos hsup_pos).trans_le (le_max_left _ _)
    have hc_lt : c < supNorm u₀ := max_lt (half_lt_self hsup_pos) (by linarith)
    have hc_pow : supNorm u₀ ^ θ - ε / 2 < c ^ θ := by
      have hdist : dist c (supNorm u₀) < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_lt)]
        linarith [le_max_right (supNorm u₀ / 2) (supNorm u₀ - η / 2)]
      have hclose := hpow_close hdist
      rw [Real.dist_eq] at hclose
      linarith [(abs_lt.mp hclose).1]
    obtain ⟨xStar, hxStar_Ω, hxStar_gt⟩ : ∃ xStar ∈ Ω, c < |u₀ xStar| := by
      by_contra hall
      push Not at hall
      have hle : supNorm u₀ ≤ c := supNorm_le_of_forall_le hc_pos.le fun x ↦ by
        by_cases hx : x ∈ Ω
        · exact hall x hx
        · rw [((memC0_iff Ω u₀).mp hu₀c).2 x hx, abs_zero]; exact hc_pos.le
      linarith
    let c' : ℝ := (c + |u₀ xStar|) / 2
    have hcc' : c < c' := by dsimp only [c']; linarith
    have hc'u : c' < |u₀ xStar| := by dsimp only [c']; linarith
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hΩo xStar hxStar_Ω
    obtain ⟨δ₂, hδ₂, hcont_u⟩ := Metric.continuousAt_iff.mp
      ((memC0_iff Ω u₀).mp hu₀c).1.abs.continuousAt (|u₀ xStar| - c') (sub_pos.mpr hc'u)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hball_sub : ball xStar δ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hball₁
    have hvol_ball : 0 < volume.real (ball xStar δ) :=
      ENNReal.toReal_pos (measure_ball_pos volume xStar hδ).ne' measure_ball_lt_top.ne
    have hlower_lim : Tendsto
        (fun n ↦ (volume.real (ball xStar δ)) ^ ((1 : ℝ) / p n) * c ^ (α (p n) / p n))
        atTop (𝓝 (c ^ θ)) := by
      simpa [one_mul] using (tendsto_const_rpow_one_div hp hvol_ball).mul
        ((Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp hα_lim)
    have hlower_le : ∀ᶠ n in atTop,
        (volume.real (ball xStar δ)) ^ ((1 : ℝ) / p n) * c ^ (α (p n) / p n) ≤
          (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n) := by
      filter_upwards [hp.eventually (eventually_gt_atTop 0),
        hα_lim.eventually (lt_mem_nhds hθ0),
        hunif.eventually (gt_mem_nhds (sub_pos.mpr hcc'))] with n hpn hαdiv hun
      have hα_pos : 0 < α (p n) := by
        have := mul_pos hαdiv hpn; rwa [div_mul_cancel₀ _ hpn.ne'] at this
      have hcont : Continuous (fun x ↦ |u n x| ^ (α (p n))) :=
        ((memC0_iff Ω (u n)).mp (huc n)).1.abs.rpow_const fun _ ↦ Or.inr hα_pos.le
      have hint : IntegrableOn (fun x ↦ |u n x| ^ (α (p n))) Ω volume :=
        (hcont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
      have hint_ge : volume.real (ball xStar δ) * c ^ (α (p n)) ≤
          ∫ x in Ω, |u n x| ^ (α (p n)) := by
        calc volume.real (ball xStar δ) * c ^ (α (p n))
            = ∫ _ in ball xStar δ, c ^ (α (p n)) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ x in ball xStar δ, |u n x| ^ (α (p n)) := by
              refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
                (hint.mono_set hball_sub) measurableSet_ball fun x hx ↦ ?_
              have hux₀ : c' < |u₀ x| := by
                have hclose := hcont_u ((mem_ball.mp hx).trans_le (min_le_right _ _))
                rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
              have hdiff : |u n x - u₀ x| < c' - c :=
                (abs_le_supNorm_of_memC0 hΩb (memC0_sub (huc n) hu₀c) x).trans_lt hun
              have hle_c : c ≤ |u n x| := by
                have htri := abs_sub_abs_le_abs_sub (u₀ x) (u n x)
                rw [abs_sub_comm] at htri; linarith
              exact Real.rpow_le_rpow hc_pos.le hle_c hα_pos.le
          _ ≤ ∫ x in Ω, |u n x| ^ (α (p n)) :=
              setIntegral_mono_set hint
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                hball_sub.eventuallySubset
      calc (volume.real (ball xStar δ)) ^ ((1 : ℝ) / p n) * c ^ (α (p n) / p n)
          = (volume.real (ball xStar δ) * c ^ (α (p n))) ^ ((1 : ℝ) / p n) := by
            rw [Real.mul_rpow hvol_ball.le (Real.rpow_nonneg hc_pos.le _),
              ← Real.rpow_mul hc_pos.le, mul_one_div]
        _ ≤ (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n) :=
            Real.rpow_le_rpow (mul_nonneg hvol_ball.le (Real.rpow_nonneg hc_pos.le _))
              hint_ge (one_div_nonneg.mpr hpn.le)
    have hboth : ∀ᶠ n in atTop,
        supNorm u₀ ^ θ - ε < (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n) ∧
        (∫ x in Ω, |u n x| ^ (α (p n))) ^ ((1 : ℝ) / p n) < supNorm u₀ ^ θ + ε := by
      filter_upwards [hupper_le, hlower_le,
        hupper_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
        hlower_lim.eventually (lt_mem_nhds (by linarith : supNorm u₀ ^ θ - ε < c ^ θ))]
        with n hup hlo hup_lt hlo_gt
      exact ⟨hlo_gt.trans_le hlo, hup.trans_lt hup_lt⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp hboth
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have ⟨h1, h2⟩ := hK n hn
    exact ⟨by linarith, by linarith⟩

private theorem memC0Holder_and_memWsp_of_isC01 (hΩb : Bornology.IsBounded Ω)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {w : Rn N → ℝ}
    (hw : IsC01 w) (hsupp : ∀ x, x ∉ Ω → w x = 0) :
    MemC0Holder Ω σ w ∧ MemWsp Ω σ 2 w := by
  have hw' := (isC01_iff w).mp hw
  have hC0 : MemC0 Ω w := (memC0_iff Ω w).mpr ⟨hw'.1.continuous, hsupp⟩
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ w x‖ ≤ L := by
    obtain ⟨C, hC⟩ := hw'.2.exists_bound_of_continuousOn
      (hw'.1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport w
    · exact (hC x hx).trans (le_max_left _ _)
    · have hev : w =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
        Filter.Eventually.mono ((isClosed_tsupport w).isOpen_compl.mem_nhds hx)
          fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |w x| ≤ B := by
    obtain ⟨C, hC⟩ := hw'.2.exists_bound_of_continuousOn hw'.1.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport w
    · rw [← Real.norm_eq_abs]; exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
  have hLip : ∀ x y : Rn N, |w x - w y| ≤ L * ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hw'.1.differentiable one_ne_zero z) (fun z _ ↦ hL z)
      convex_univ (mem_univ y) (mem_univ x)
  have hHold : MemHolder σ.toNNReal w := by
    refine (holderSeminorm_le_of_bound hσ0 (le_max_of_le_left hL0) (C := max L (2 * B))
      fun x y ↦ ?_).1
    rcases le_total ‖x - y‖ 1 with hle | hge
    · have hpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle hσ0.le hσ1.le
      exact (hLip x y).trans (mul_le_mul (le_max_left _ _) hpow (norm_nonneg _)
        (le_max_of_le_left hL0))
    · have hpow : 1 ≤ ‖x - y‖ ^ σ := Real.one_le_rpow hge hσ0.le
      have hdiff : |w x - w y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB x, hB y])
      calc |w x - w y| ≤ 2 * B * 1 := by linarith
        _ ≤ max L (2 * B) * ‖x - y‖ ^ σ :=
            mul_le_mul (le_max_right _ _) hpow zero_le_one (le_max_of_le_left hL0)
  have hW0 : MemW0sp Ω σ 2 w :=
    memW0sp_of_isC01_subset hΩb hσ0 hσ1 (by norm_num) hw hsupp
  have hfin_Ω : MeasureTheory.gagliardoSeminorm N σ 2 Ω volume w ≠ ⊤ := by
    have hle : MeasureTheory.gagliardoSeminorm N σ 2 Ω volume w ≤ gagliardo σ 2 w := by
      rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply,
        MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ]
      exact eLpNorm'_mono_measure _
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) (by norm_num)
    exact ne_top_of_le_ne_top ((memW0sp_iff _ _ _ _).mp hW0).2 hle
  have hMemLp : MemLp w (ENNReal.ofReal 2) (volume.restrict Ω) := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩb.measure_lt_top]⟩
    exact MemLp.of_bound hw'.1.continuous.aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  exact ⟨(memC0Holder_iff Ω σ w).mpr ⟨hC0, hHold⟩, (memWsp_iff Ω σ 2 w).mpr ⟨hMemLp, hfin_Ω⟩⟩

private theorem exists_diagonal_recovery
    {F : ℕ → (Rn N → ℝ) → (Rn N → ℝ) → ℝ≥0∞}
    {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v)
    {U_seq V_seq : ℕ → ℕ → Rn N → ℝ} {b e : ℕ → ℝ} {M : ℝ}
    (hb : Tendsto b atTop (𝓝 M)) (he : Tendsto e atTop (𝓝 0))
    (hstep : ∀ k : ℕ, ∀ᶠ n in atTop,
      (MemC0 Ω (U_seq k n) ∧ MemC0 Ω (V_seq k n)) ∧
      supNorm (fun x ↦ U_seq k n x - u x) ≤ e k ∧
      supNorm (fun x ↦ V_seq k n x - v x) ≤ e k ∧
      F n (U_seq k n) (V_seq k n) ≤ ENNReal.ofReal (b k)) :
    ∃ (U V : ℕ → Rn N → ℝ),
      (∀ n, MemC0 Ω (U n) ∧ MemC0 Ω (V n)) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ U n x - u x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ V n x - v x)) atTop (𝓝 0) ∧
      limsup (fun n ↦ F n (U n) (V n)) atTop ≤ ENNReal.ofReal M := by
  classical
  choose N_thr hN_thr using fun k ↦ eventually_atTop.mp (hstep k)
  let M_seq : ℕ → ℕ := Nat.rec (N_thr 0) (fun k prev ↦ max (prev + 1) (N_thr (k + 1)))
  have hM_strict : StrictMono M_seq := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k, N_thr k ≤ M_seq k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hex : ∀ n : ℕ, ∃ k : ℕ, n < M_seq k := fun n ↦
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦
    @Nat.find (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n) - 1
  have hidx_le : ∀ n, M_seq 0 ≤ n → M_seq (idx n) ≤ n := fun n hn ↦ by
    have hpos : 0 < @Nat.find (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n) := by
      by_contra h0
      have h0' : @Nat.find (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n) = 0 :=
        Nat.eq_zero_of_not_pos h0
      have := @Nat.find_spec (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n)
      rw [h0'] at this; omega
    exact not_lt.mp (@Nat.find_min (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n) _
      (Nat.sub_lt hpos Nat.one_pos))
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨M_seq K, fun n hn ↦ ?_⟩
    exact Nat.le_sub_one_of_lt (hM_strict.lt_iff_lt.mp
      (lt_of_le_of_lt hn (@Nat.find_spec (fun k ↦ n < M_seq k) (Classical.decPred _) (hex n))))
  have hex_UV : ∀ n : ℕ, ∃ u' v' : Rn N → ℝ,
      (MemC0 Ω u' ∧ MemC0 Ω v') ∧
      (M_seq 0 ≤ n →
        supNorm (fun x ↦ u' x - u x) ≤ e (idx n) ∧
        supNorm (fun x ↦ v' x - v x) ≤ e (idx n) ∧
        F n u' v' ≤ ENNReal.ofReal (b (idx n))) := by
    intro n
    rcases lt_or_ge n (M_seq 0) with hlt | hle
    · exact ⟨u, v, ⟨hu, hv⟩, fun h ↦ absurd h hlt.not_ge⟩
    · have h := hN_thr (idx n) n ((hM_ge (idx n)).trans (hidx_le n hle))
      exact ⟨U_seq (idx n) n, V_seq (idx n) n, h.1, fun _ ↦ h.2⟩
  choose U V hUV_mem hUV_bound using hex_UV
  refine ⟨U, V, hUV_mem, ?_, ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ supNorm_nonneg _) ?_ (he.comp hidx_tendsto)
    filter_upwards [eventually_ge_atTop (M_seq 0)] with n hn
    exact (hUV_bound n hn).1
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ supNorm_nonneg _) ?_ (he.comp hidx_tendsto)
    filter_upwards [eventually_ge_atTop (M_seq 0)] with n hn
    exact (hUV_bound n hn).2.1
  · have hlim_b : Tendsto (fun n ↦ ENNReal.ofReal (b (idx n))) atTop (𝓝 (ENNReal.ofReal M)) :=
      (ENNReal.continuous_ofReal.tendsto M).comp (hb.comp hidx_tendsto)
    calc limsup (fun n ↦ F n (U n) (V n)) atTop
        ≤ limsup (fun n ↦ ENNReal.ofReal (b (idx n))) atTop := by
          refine limsup_le_limsup ?_
          filter_upwards [eventually_ge_atTop (M_seq 0)] with n hn
          exact (hUV_bound n hn).2.2
      _ = ENNReal.ofReal M := hlim_b.limsup_eq

/-! ### Shared $\Gamma$-$\liminf$ and $\Gamma$-$\limsup$ Cores -/

private theorem gamma_liminf_core
    (hΩb : Bornology.IsBounded Ω)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {u_n v_n : ℕ → Rn N → ℝ} {u v : Rn N → ℝ}
    (hun : ∀ n, MemC0 Ω (u_n n)) (hvn : ∀ n, MemC0 Ω (v_n n))
    (hu : MemC0 Ω u) (hv : MemC0 Ω v)
    (hunif_u : Tendsto (fun n ↦ supNorm (fun x ↦ u_n n x - u x)) atTop (𝓝 0))
    (hunif_v : Tendsto (fun n ↦ supNorm (fun x ↦ v_n n x - v x)) atTop (𝓝 0))
    {Sp : ℝ → (Rn N → ℝ) → (Rn N → ℝ) → Prop} {SInf : Prop}
    {Fp_fn : ℝ → (Rn N → ℝ) → (Rn N → ℝ) → ℝ≥0∞} {FInf_val : ℝ≥0∞}
    (hFp_mem : ∀ p' u' v', Sp p' u' v' →
      Fp_fn p' u' v' = ENNReal.ofReal
        (((1 / p') * gagliardoReal s p' u' ^ p' +
          (1 / p') * gagliardoReal t p' v' ^ p') ^ (1 / p')))
    (hFp_not : ∀ p' u' v', ¬ Sp p' u' v' → Fp_fn p' u' v' = ⊤)
    (hSp_xstp : ∀ p' u' v', Sp p' u' v' → MemXstp Ω s t p' u' v')
    (hSInf_of : ∀ g : ℕ → ℕ, Tendsto g atTop atTop →
      (∀ᶠ k in atTop, Sp (p (g k)) (u_n (g k)) (v_n (g k))) → MemXstInf Ω s t u v → SInf)
    (hFInf_mem : SInf → FInf_val = ENNReal.ofReal (max (holderSeminorm s u) (holderSeminorm t v))) :
    FInf_val ≤ liminf (fun n ↦ Fp_fn (p n) (u_n n) (v_n n)) atTop := by
  set L_e := liminf (fun n ↦ Fp_fn (p n) (u_n n) (v_n n)) atTop
  by_cases htop : L_e = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨g, hg_lim, hg_top⟩ := exists_seq_tendsto_liminf
      (f := atTop) (u := fun n ↦ Fp_fn (p n) (u_n n) (v_n n))
    let q : ℕ → ℝ := fun k ↦ p (g k)
    let uk : ℕ → Rn N → ℝ := fun k ↦ u_n (g k)
    let vk : ℕ → Rn N → ℝ := fun k ↦ v_n (g k)
    have hq : Tendsto q atTop atTop := hp.comp hg_top
    have huk_c0 : ∀ k, MemC0 Ω (uk k) := fun k ↦ hun (g k)
    have hvk_c0 : ∀ k, MemC0 Ω (vk k) := fun k ↦ hvn (g k)
    have hunif_uk : Tendsto (fun k ↦ sSup (Set.range fun x ↦ |uk k x - u x|)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, supNorm_apply] using hunif_u.comp hg_top
    have hunif_vk : Tendsto (fun k ↦ sSup (Set.range fun x ↦ |vk k x - v x|)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, supNorm_apply] using hunif_v.comp hg_top
    let L : ℝ := L_e.toReal
    have hLe_eq : ENNReal.ofReal L = L_e := ENNReal.ofReal_toReal htop
    have hev_sp : ∀ᶠ k in atTop, Sp (q k) (uk k) (vk k) := by
      filter_upwards [hg_lim.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr htop))] with k hk
      dsimp only [Function.comp_apply] at hk
      by_contra hnot
      rw [hFp_not (q k) (uk k) (vk k) hnot] at hk
      exact lt_irrefl ⊤ hk
    have hfin_u : ∀ᶠ k in atTop, gagliardo s (q k) (uk k) ≠ ⊤ :=
      hev_sp.mono fun k hk ↦ ((memW0sp_iff _ _ _ _).mp
        ((memXstp_iff _ _ _ _ _ _).mp (hSp_xstp _ _ _ hk)).1).2
    have hfin_v : ∀ᶠ k in atTop, gagliardo t (q k) (vk k) ≠ ⊤ :=
      hev_sp.mono fun k hk ↦ ((memW0sp_iff _ _ _ _).mp
        ((memXstp_iff _ _ _ _ _ _).mp (hSp_xstp _ _ _ hk)).2).2
    have hbound_eps : ∀ ε > 0,
        (∀ᶠ k in atTop, gagliardoReal s (q k) (uk k) ≤ L + ε) ∧
        (∀ᶠ k in atTop, gagliardoReal t (q k) (vk k) ≤ L + ε) := fun ε hε ↦ by
      have hLt : L_e < ENNReal.ofReal (L + ε / 2) := by
        rw [← hLe_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := L_e)])).mpr
          (by linarith)
      have hprod_lim : Tendsto (fun k ↦ (q k) ^ ((1 : ℝ) / q k) * (L + ε / 2))
          atTop (𝓝 (L + ε / 2)) := by
        simpa only [Function.comp_def, one_mul] using
          (tendsto_self_rpow_one_div.comp hq).mul_const (L + ε / 2)
      have hev_both : ∀ᶠ k in atTop,
          gagliardoReal s (q k) (uk k) ≤ L + ε ∧ gagliardoReal t (q k) (vk k) ≤ L + ε := by
        filter_upwards [hev_sp, hq.eventually (eventually_gt_atTop 0),
          hg_lim.eventually (gt_mem_nhds hLt),
          hprod_lim.eventually (gt_mem_nhds (by linarith : L + ε / 2 < L + ε))]
          with k hsp hqk hFlt hprod_lt
        dsimp only [Function.comp_apply] at hFlt
        rw [hFp_mem (q k) (uk k) (vk k) hsp] at hFlt
        have hQle : ((1 / q k) * gagliardoReal s (q k) (uk k) ^ (q k) +
            (1 / q k) * gagliardoReal t (q k) (vk k) ^ (q k)) ^ (1 / q k) ≤ L + ε / 2 :=
          ((ENNReal.ofReal_lt_ofReal_iff
            (by linarith [ENNReal.toReal_nonneg (a := L_e)])).mp hFlt).le
        have hpair := gagliardoReal_le_of_qstp_le hqk (gagliardoReal_nonneg s (q k) (uk k))
          (gagliardoReal_nonneg t (q k) (vk k)) hQle
        exact ⟨hpair.1.trans hprod_lt.le, hpair.2.trans hprod_lt.le⟩
      exact ⟨hev_both.mono fun _ h ↦ h.1, hev_both.mono fun _ h ↦ h.2⟩
    have hu_eps : ∀ ε > 0, MemHolder s.toNNReal u ∧ holderSeminorm s u ≤ L + ε := fun ε hε ↦
      holderSeminorm_le_liminf_gagliardo hΩb hs0 hs1 hq huk_c0 hu hunif_uk
        (by linarith [ENNReal.toReal_nonneg (a := L_e)]) (hbound_eps ε hε).1 hfin_u
    have hv_eps : ∀ ε > 0, MemHolder t.toNNReal v ∧ holderSeminorm t v ≤ L + ε := fun ε hε ↦
      holderSeminorm_le_liminf_gagliardo hΩb ht0 ht1 hq hvk_c0 hv hunif_vk
        (by linarith [ENNReal.toReal_nonneg (a := L_e)]) (hbound_eps ε hε).2 hfin_v
    have hXstInf : MemXstInf Ω s t u v :=
      (memXstInf_iff Ω s t u v).mpr
        ⟨(memC0Holder_iff Ω s u).mpr ⟨hu, (hu_eps 1 zero_lt_one).1⟩,
         (memC0Holder_iff Ω t v).mpr ⟨hv, (hv_eps 1 zero_lt_one).1⟩⟩
    have hSInf : SInf := hSInf_of g hg_top hev_sp hXstInf
    rw [hFInf_mem hSInf, ← hLe_eq]
    exact ENNReal.ofReal_le_ofReal
      (max_le (le_of_forall_pos_le_add fun ε hε ↦ (hu_eps ε hε).2)
        (le_of_forall_pos_le_add fun ε hε ↦ (hv_eps ε hε).2))

private theorem gamma_limsup_core [NeZero N]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (_hExp : IsExponentPair N s α β θ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v)
    {SInf : Prop} {FInf_val : ℝ≥0∞}
    {Fp_fn : ℝ → (Rn N → ℝ) → (Rn N → ℝ) → ℝ≥0∞}
    {D_p : ℝ → (Rn N → ℝ) → (Rn N → ℝ) → ℝ}
    (hFInf_not : ¬ SInf → FInf_val = ⊤)
    (hFInf_mem : SInf → MemXstInf Ω s t u v ∧
      FInf_val = ENNReal.ofReal (max (holderSeminorm s u) (holderSeminorm t v)))
    (hFp_of : ∀ p' u' v', MemXstp Ω s t p' u' v' → D_p p' u' v' = 1 →
      Fp_fn p' u' v' = ENNReal.ofReal
        (((1 / p') * gagliardoReal s p' u' ^ p' +
          (1 / p') * gagliardoReal t p' v' ^ p') ^ (1 / p')))
    (hD_hom : ∀ p' r w' z', (N : ℝ) / s < p' → 0 < r → MemC0 Ω w' → MemC0 Ω z' →
      D_p p' (fun x ↦ r * w' x) (fun x ↦ r * z' x) = r ^ p' * D_p p' w' z')
    (hD_nonneg : ∀ p' w' z', 0 < p' → MemC0 Ω w' → MemC0 Ω z' → 0 ≤ D_p p' w' z')
    (happrox : SInf → ∃ (ε : ℕ → ℝ) (w z : ℕ → Rn N → ℝ) (c : ℕ → ℝ),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, IsC01 (w k) ∧ (∀ x, x ∉ Ω → w k x = 0) ∧ (∀ x, |w k x - u x| < ε k) ∧
        holderSeminorm s (w k) ≤ holderSeminorm s u) ∧
      (∀ k, IsC01 (z k) ∧ (∀ x, x ∉ Ω → z k x = 0) ∧ (∀ x, |z k x - v x| < ε k) ∧
        holderSeminorm t (z k) ≤ holderSeminorm t v) ∧
      (∀ k, 0 < c k) ∧ Tendsto c atTop (𝓝 1) ∧
      (∀ k, Tendsto (fun n ↦ (D_p (p n) (w k) (z k)) ^ ((1 : ℝ) / p n)) atTop (𝓝 (c k)))) :
    ∃ (U V : ℕ → Rn N → ℝ),
      (∀ n, MemC0 Ω (U n) ∧ MemC0 Ω (V n)) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ U n x - u x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ V n x - v x)) atTop (𝓝 0) ∧
      limsup (fun n ↦ Fp_fn (p n) (U n) (V n)) atTop ≤ FInf_val := by
  by_cases hS : SInf
  · obtain ⟨_, hFInf_eq⟩ := hFInf_mem hS
    obtain ⟨ε, w, z, c, hε_pos, hε_lim, hw, hz, hc_pos, hc_lim, hlam_lim⟩ := happrox hS
    let M : ℝ := max (holderSeminorm s u) (holderSeminorm t v)
    have hw_c0 : ∀ k, MemC0 Ω (w k) := fun k ↦
      (memC0_iff Ω (w k)).mpr ⟨((isC01_iff _).mp (hw k).1).1.continuous, (hw k).2.1⟩
    have hz_c0 : ∀ k, MemC0 Ω (z k) := fun k ↦
      (memC0_iff Ω (z k)).mpr ⟨((isC01_iff _).mp (hz k).1).1.continuous, (hz k).2.1⟩
    have hw_sup_close : ∀ k, supNorm (fun x ↦ w k x - u x) ≤ ε k := fun k ↦
      supNorm_le_of_forall_le (hε_pos k).le fun x ↦ ((hw k).2.2.1 x).le
    have hz_sup_close : ∀ k, supNorm (fun x ↦ z k x - v x) ≤ ε k := fun k ↦
      supNorm_le_of_forall_le (hε_pos k).le fun x ↦ ((hz k).2.2.1 x).le
    have hw_unif : Tendsto (fun k ↦ supNorm (fun x ↦ w k x - u x)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ supNorm_nonneg _) hw_sup_close hε_lim
    have hz_unif : Tendsto (fun k ↦ supNorm (fun x ↦ z k x - v x)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ supNorm_nonneg _) hz_sup_close hε_lim
    let lam : ℕ → ℕ → ℝ := fun k n ↦ (D_p (p n) (w k) (z k)) ^ ((1 : ℝ) / p n)
    let U_seq : ℕ → ℕ → Rn N → ℝ := fun k n x ↦ (lam k n)⁻¹ * w k x
    let V_seq : ℕ → ℕ → Rn N → ℝ := fun k n x ↦ (lam k n)⁻¹ * z k x
    let b : ℕ → ℝ := fun k ↦ (c k)⁻¹ * M + 1 / ((k : ℝ) + 1)
    let e : ℕ → ℝ := fun k ↦
      (|(c k)⁻¹ - 1| * max (supNorm (w k)) (supNorm (z k)) + 1 / ((k : ℝ) + 1)) + ε k
    have hb_lim : Tendsto b atTop (𝓝 M) := by
      have h1 : Tendsto (fun k ↦ (c k)⁻¹ * M) atTop (𝓝 M) := by
        simpa only [inv_one, one_mul] using (hc_lim.inv₀ one_ne_zero).mul_const M
      have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [add_zero] using h1.add h2
    have he_lim : Tendsto e atTop (𝓝 0) := by
      have hmax_lim : Tendsto (fun k ↦ max (supNorm (w k)) (supNorm (z k))) atTop
          (𝓝 (max (supNorm u) (supNorm v))) :=
        (tendsto_supNorm_of_tendsto_supNorm hΩb hw_c0 hu hw_unif).max
          (tendsto_supNorm_of_tendsto_supNorm hΩb hz_c0 hv hz_unif)
      have hc1 : Tendsto (fun k ↦ |(c k)⁻¹ - 1|) atTop (𝓝 0) := by
        simpa only [inv_one, sub_self, abs_zero] using ((hc_lim.inv₀ one_ne_zero).sub_const 1).abs
      have h1 : Tendsto (fun k ↦ |(c k)⁻¹ - 1| * max (supNorm (w k)) (supNorm (z k)))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using hc1.mul hmax_lim
      have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [add_zero] using (h1.add h2).add hε_lim
    have hstep : ∀ k : ℕ, ∀ᶠ n in atTop,
        (MemC0 Ω (U_seq k n) ∧ MemC0 Ω (V_seq k n)) ∧
        supNorm (fun x ↦ U_seq k n x - u x) ≤ e k ∧
        supNorm (fun x ↦ V_seq k n x - v x) ≤ e k ∧
        Fp_fn (p n) (U_seq k n) (V_seq k n) ≤ ENNReal.ofReal (b k) := fun k ↦ by
      obtain ⟨hwH, hwW⟩ := memC0Holder_and_memWsp_of_isC01 hΩb hs0 hs1 (hw k).1 (hw k).2.1
      obtain ⟨hzH, hzW⟩ := memC0Holder_and_memWsp_of_isC01 hΩb ht0 ht1 (hz k).1 (hz k).2.1
      obtain ⟨hw_w0, hw_asymp⟩ := lemma_asymp hΩo hΩb hs0 hs1 one_lt_two hwH hwW
      obtain ⟨hz_w0, hz_asymp⟩ := lemma_asymp hΩo hΩb ht0 ht1 one_lt_two hzH hzW
      have hlam_inv_lim : Tendsto (fun n ↦ (lam k n)⁻¹) atTop (𝓝 (c k)⁻¹) :=
        (hlam_lim k).inv₀ (hc_pos k).ne'
      have hQ_bound_lim : Tendsto
          (fun n ↦ (lam k n)⁻¹ * ((2 / p n) ^ ((1 : ℝ) / p n) *
            max (gagliardoReal s (p n) (w k)) (gagliardoReal t (p n) (z k))))
          atTop (𝓝 ((c k)⁻¹ * max (holderSeminorm s (w k)) (holderSeminorm t (z k)))) := by
        have hmax := (hw_asymp.comp hp).max (hz_asymp.comp hp)
        simpa only [Function.comp_def, one_mul] using
          hlam_inv_lim.mul ((tendsto_const_div_rpow_one_div zero_lt_two |>.comp hp).mul hmax)
      have hQ_lim_le : (c k)⁻¹ * max (holderSeminorm s (w k)) (holderSeminorm t (z k)) < b k := by
        have hle : max (holderSeminorm s (w k)) (holderSeminorm t (z k)) ≤ M :=
          max_le ((hw k).2.2.2.trans (le_max_left _ _)) ((hz k).2.2.2.trans (le_max_right _ _))
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hc_pos k).le)
        dsimp only [b]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hu_err_lim : Tendsto (fun n ↦ |(lam k n)⁻¹ - 1| * supNorm (w k))
          atTop (𝓝 (|(c k)⁻¹ - 1| * supNorm (w k))) :=
        ((hlam_inv_lim.sub_const 1).abs).mul_const _
      have hv_err_lim : Tendsto (fun n ↦ |(lam k n)⁻¹ - 1| * supNorm (z k))
          atTop (𝓝 (|(c k)⁻¹ - 1| * supNorm (z k))) :=
        ((hlam_inv_lim.sub_const 1).abs).mul_const _
      let bound_e : ℝ := |(c k)⁻¹ - 1| * max (supNorm (w k)) (supNorm (z k)) + 1 / ((k : ℝ) + 1)
      have hu_lt_b : |(c k)⁻¹ - 1| * supNorm (w k) < bound_e := by
        have h1 : |(c k)⁻¹ - 1| * supNorm (w k) ≤
            |(c k)⁻¹ - 1| * max (supNorm (w k)) (supNorm (z k)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
        dsimp only [bound_e]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      have hv_lt_b : |(c k)⁻¹ - 1| * supNorm (z k) < bound_e := by
        have h1 : |(c k)⁻¹ - 1| * supNorm (z k) ≤
            |(c k)⁻¹ - 1| * max (supNorm (w k)) (supNorm (z k)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
        dsimp only [bound_e]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      filter_upwards [hp.eventually (eventually_gt_atTop (max ((N : ℝ) / s) 2)),
        (hlam_lim k).eventually (lt_mem_nhds (hc_pos k)),
        hQ_bound_lim.eventually (gt_mem_nhds hQ_lim_le),
        hu_err_lim.eventually (gt_mem_nhds hu_lt_b),
        hv_err_lim.eventually (gt_mem_nhds hv_lt_b)]
        with n hpn hlam_pos hQ_lt hu_err hv_err
      have hp_ns : (N : ℝ) / s < p n := (le_max_left _ _).trans_lt hpn
      have hp2 : 2 ≤ p n := ((le_max_right _ _).trans_lt hpn).le
      have hp0 : 0 < p n := zero_lt_two.trans_le hp2
      have hD_pos : 0 < D_p (p n) (w k) (z k) := by
        by_contra hle; push Not at hle
        have hD0 : D_p (p n) (w k) (z k) = 0 :=
          le_antisymm hle (hD_nonneg (p n) (w k) (z k) hp0 (hw_c0 k) (hz_c0 k))
        have hlam0 : lam k n = 0 := by
          dsimp only [lam]; rw [hD0, Real.zero_rpow (one_div_pos.mpr hp0).ne']
        linarith
      have hU_c0 : MemC0 Ω (U_seq k n) := memC0_smul (hw_c0 k) (lam k n)⁻¹
      have hV_c0 : MemC0 Ω (V_seq k n) := memC0_smul (hz_c0 k) (lam k n)⁻¹
      have hU_w0 : MemW0sp Ω s (p n) (U_seq k n) := by
        rw [memW0sp_iff]
        refine ⟨hU_c0, ?_⟩
        rw [show U_seq k n = fun x ↦ (lam k n)⁻¹ * w k x from rfl, gagliardo_smul hp0]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((memW0sp_iff _ _ _ _).mp (hw_w0 (p n) hp2)).2
      have hV_w0 : MemW0sp Ω t (p n) (V_seq k n) := by
        rw [memW0sp_iff]
        refine ⟨hV_c0, ?_⟩
        rw [show V_seq k n = fun x ↦ (lam k n)⁻¹ * z k x from rfl, gagliardo_smul hp0]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((memW0sp_iff _ _ _ _).mp (hz_w0 (p n) hp2)).2
      have hden1 : D_p (p n) (U_seq k n) (V_seq k n) = 1 := by
        rw [show U_seq k n = fun x ↦ (lam k n)⁻¹ * w k x from rfl,
          show V_seq k n = fun x ↦ (lam k n)⁻¹ * z k x from rfl,
          hD_hom (p n) (lam k n)⁻¹ (w k) (z k) hp_ns (inv_pos.mpr hlam_pos) (hw_c0 k) (hz_c0 k),
          Real.inv_rpow hlam_pos.le]
        rw [← Real.rpow_mul hD_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
          inv_mul_cancel₀ hD_pos.ne']
      have hU_dist : supNorm (fun x ↦ U_seq k n x - u x) ≤ e k := by
        have h1 : supNorm (fun x ↦ U_seq k n x - w k x) = |(lam k n)⁻¹ - 1| * supNorm (w k) := by
          have heq : (fun x ↦ U_seq k n x - w k x) = fun x ↦ ((lam k n)⁻¹ - 1) * w k x := by
            ext x; simp only [U_seq]; ring
          rw [heq, supNorm_smul _ (bddAbove_range_abs_of_memC0 hΩb (hw_c0 k))]
        calc supNorm (fun x ↦ U_seq k n x - u x)
            ≤ supNorm (fun x ↦ U_seq k n x - w k x) + supNorm (fun x ↦ w k x - u x) :=
              supNorm_sub_triangle hΩb hU_c0 (hw_c0 k) hu
          _ ≤ e k := by rw [h1]; dsimp only [e, bound_e] at hu_err ⊢; linarith [hw_sup_close k]
      have hV_dist : supNorm (fun x ↦ V_seq k n x - v x) ≤ e k := by
        have h1 : supNorm (fun x ↦ V_seq k n x - z k x) = |(lam k n)⁻¹ - 1| * supNorm (z k) := by
          have heq : (fun x ↦ V_seq k n x - z k x) = fun x ↦ ((lam k n)⁻¹ - 1) * z k x := by
            ext x; simp only [V_seq]; ring
          rw [heq, supNorm_smul _ (bddAbove_range_abs_of_memC0 hΩb (hz_c0 k))]
        calc supNorm (fun x ↦ V_seq k n x - v x)
            ≤ supNorm (fun x ↦ V_seq k n x - z k x) + supNorm (fun x ↦ z k x - v x) :=
              supNorm_sub_triangle hΩb hV_c0 (hz_c0 k) hv
          _ ≤ e k := by rw [h1]; dsimp only [e, bound_e] at hv_err ⊢; linarith [hz_sup_close k]
      refine ⟨⟨hU_c0, hV_c0⟩, hU_dist, hV_dist, ?_⟩
      rw [hFp_of (p n) (U_seq k n) (V_seq k n) ((memXstp_iff _ _ _ _ _ _).mpr ⟨hU_w0, hV_w0⟩) hden1]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgs : gagliardoReal s (p n) (U_seq k n) = (lam k n)⁻¹ * gagliardoReal s (p n) (w k) := by
        rw [show U_seq k n = fun x ↦ (lam k n)⁻¹ * w k x from rfl, gagliardoReal_smul hp0,
          abs_of_pos (inv_pos.mpr hlam_pos)]
      have hgt : gagliardoReal t (p n) (V_seq k n) = (lam k n)⁻¹ * gagliardoReal t (p n) (z k) := by
        rw [show V_seq k n = fun x ↦ (lam k n)⁻¹ * z k x from rfl, gagliardoReal_smul hp0,
          abs_of_pos (inv_pos.mpr hlam_pos)]
      rw [hgs, hgt]
      calc ((1 / p n) * ((lam k n)⁻¹ * gagliardoReal s (p n) (w k)) ^ (p n) +
            (1 / p n) * ((lam k n)⁻¹ * gagliardoReal t (p n) (z k)) ^ (p n)) ^ (1 / p n)
          ≤ (2 / p n) ^ (1 / p n) *
              max ((lam k n)⁻¹ * gagliardoReal s (p n) (w k))
                  ((lam k n)⁻¹ * gagliardoReal t (p n) (z k)) :=
            qstp_rpow_le_max hp0
              (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (gagliardoReal_nonneg _ _ _))
              (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (gagliardoReal_nonneg _ _ _))
        _ = (lam k n)⁻¹ * ((2 / p n) ^ (1 / p n) *
              max (gagliardoReal s (p n) (w k)) (gagliardoReal t (p n) (z k))) := by
            rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr hlam_pos.le)]; ring
        _ ≤ b k := hQ_lt.le
    obtain ⟨U, V, hUV_c0, hU_lim, hV_lim, hF_limsup⟩ :=
      exists_diagonal_recovery (F := fun n ↦ Fp_fn (p n)) hu hv hb_lim he_lim hstep
    exact ⟨U, V, hUV_c0, hU_lim, hV_lim, hFInf_eq ▸ hF_limsup⟩
  · refine ⟨fun _ ↦ u, fun _ ↦ v, fun _ ↦ ⟨hu, hv⟩, ?_, ?_, ?_⟩
    · simp [sub_self]
    · simp [sub_self]
    · rw [hFInf_not hS]; exact le_top

/-! ### Theorem 2: $\Gamma$-Convergence for System $(P_p^1)$ -/

/-- $\Gamma$-$\liminf$ inequality for system $(P_p^1)$ (Theorem 2(i)): if $(u_n, v_n) \to (u, v)$
uniformly in $X_0(\Omega)$ and $p_n \to \infty$, then
$F_\infty(u, v) \le \liminf_{n \to \infty} F_{p_n}(u_n, v_n)$. -/
theorem thm2_liminf
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {x₀ : Rn N}
    {u_n v_n : ℕ → Rn N → ℝ} {u v : Rn N → ℝ}
    (hun : ∀ n, MemC0 Ω (u_n n)) (hvn : ∀ n, MemC0 Ω (v_n n))
    (hu : MemC0 Ω u) (hv : MemC0 Ω v)
    (hunif_u : Tendsto (fun n ↦ supNorm (fun x ↦ u_n n x - u x)) atTop (𝓝 0))
    (hunif_v : Tendsto (fun n ↦ supNorm (fun x ↦ v_n n x - v x)) atTop (𝓝 0)) :
    FInf Ω s t θ x₀ u v ≤
      liminf (fun n ↦ Fp Ω s t (p n) α β x₀ (u_n n) (v_n n)) atTop := by
  refine gamma_liminf_core hΩb hs0 hs1 ht0 ht1 hp hun hvn hu hv hunif_u hunif_v
    (Sp := fun p' u' v' ↦ MemSp Ω s t p' α β x₀ u' v')
    (SInf := MemSInf Ω s t θ x₀ u v)
    (Fp_fn := fun p' u' v' ↦ Fp Ω s t p' α β x₀ u' v')
    (FInf_val := FInf Ω s t θ x₀ u v)
    (fun p' u' v' hsp ↦ by
      rw [Fp_of_memSp hsp, Qstp_apply, ((memSp_iff _ _ _ _ _ _ _ _ _).mp hsp).2, div_one])
    (fun _ _ _ hnot ↦ Fp_of_not_memSp hnot)
    (fun _ _ _ hsp ↦ ((memSp_iff _ _ _ _ _ _ _ _ _).mp hsp).1)
    (fun g hg_top hev_sp hXstInf ↦ ?_)
    (fun hS ↦ by rw [FInf_of_memSInf hS, GInf_apply, ((memSInf_iff _ _ _ _ _ _ _).mp hS).2,
      div_one])
  have hΩne : Ω.Nonempty := by
    obtain ⟨k, hk⟩ := hev_sp.exists
    have hden1 : denomP1 Ω (p (g k)) α β x₀ (u_n (g k)) (v_n (g k)) = 1 :=
      ((memSp_iff _ _ _ _ _ _ _ _ _).mp hk).2
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [denomP1_apply, hne, Measure.restrict_empty, integral_zero_measure, zero_mul] at hden1
    exact zero_ne_one hden1
  have hq : Tendsto (fun k ↦ p (g k)) atTop atTop := hp.comp hg_top
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  have h1_lim : Tendsto
      (fun k ↦ (∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) ^ ((1 : ℝ) / p (g k)) *
        |v_n (g k) x₀| ^ (β (p (g k)) / p (g k)))
      atTop (𝓝 (supNorm u ^ θ * |v x₀| ^ (1 - θ))) :=
    (tendsto_lp_norm_rpow_one_div hΩo hΩb hΩne hq hE.1 (hE.2.2.2.comp hq)
      (fun k ↦ hun (g k)) hu (hunif_u.comp hg_top)).mul
      (tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (tendsto_pointwise_of_tendsto_supNorm hΩb (fun k ↦ hvn (g k)) hv
          (hunif_v.comp hg_top) x₀).abs
        (tendsto_beta_div hExp hq) (sub_pos.mpr hE.2.1))
  have h1_ev : ∀ᶠ k in atTop,
      (∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) ^ ((1 : ℝ) / p (g k)) *
        |v_n (g k) x₀| ^ (β (p (g k)) / p (g k)) = 1 := by
    filter_upwards [hev_sp, hq.eventually (eventually_gt_atTop 0)] with k hsp _
    have hden1 : (∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) * |v_n (g k) x₀| ^ (β (p (g k))) =
      1 := by
      simpa [denomP1_apply] using ((memSp_iff _ _ _ _ _ _ _ _ _).mp hsp).2
    have hint_nn : 0 ≤ ∫ x in Ω, |u_n (g k) x| ^ (α (p (g k))) :=
      setIntegral_nonneg hΩo.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) ^ ((1 : ℝ) / p (g k)) *
          |v_n (g k) x₀| ^ (β (p (g k)) / p (g k))
        = (∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) ^ ((1 : ℝ) / p (g k)) *
            (|v_n (g k) x₀| ^ (β (p (g k)))) ^ ((1 : ℝ) / p (g k)) := by
          rw [← Real.rpow_mul (abs_nonneg _), mul_one_div]
      _ = ((∫ x in Ω, |u_n (g k) x| ^ (α (p (g k)))) *
            |v_n (g k) x₀| ^ (β (p (g k)))) ^ ((1 : ℝ) / p (g k)) :=
          (Real.mul_rpow hint_nn (Real.rpow_nonneg (abs_nonneg _) _)).symm
      _ = 1 := by rw [hden1, Real.one_rpow]
  exact (memSInf_iff _ _ _ _ _ _ _).mpr ⟨hXstInf,
    tendsto_nhds_unique h1_lim (tendsto_const_nhds.congr' (h1_ev.mono fun _ h ↦ h.symm))⟩

/-- $\Gamma$-$\limsup$ recovery sequence for system $(P_p^1)$ (Theorem 2(ii)): for every
$(u, v) \in X_0(\Omega)$, there exists $(U_n, V_n) \to (u, v)$ uniformly in $X_0(\Omega)$ with
$\limsup_{n \to \infty} F_{p_n}(U_n, V_n) \le F_\infty(u, v)$. -/
theorem thm2_limsup [NeZero N]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {x₀ : Rn N}
    {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    ∃ (U V : ℕ → Rn N → ℝ),
      (∀ n, MemC0 Ω (U n) ∧ MemC0 Ω (V n)) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ U n x - u x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ V n x - v x)) atTop (𝓝 0) ∧
      limsup (fun n ↦ Fp Ω s t (p n) α β x₀ (U n) (V n)) atTop ≤ FInf Ω s t θ x₀ u v := by
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  refine gamma_limsup_core hΩo hΩb hs0 hs1 ht0 ht1 hExp hp hu hv
    (SInf := MemSInf Ω s t θ x₀ u v) (FInf_val := FInf Ω s t θ x₀ u v)
    (Fp_fn := fun p' u' v' ↦ Fp Ω s t p' α β x₀ u' v')
    (D_p := fun p' u' v' ↦ denomP1 Ω p' α β x₀ u' v')
    (fun hnot ↦ FInf_of_not_memSInf hnot)
    (fun hS ↦ ⟨((memSInf_iff _ _ _ _ _ _ _).mp hS).1, by
      rw [FInf_of_memSInf hS, GInf_apply, ((memSInf_iff _ _ _ _ _ _ _).mp hS).2, div_one]⟩)
    (fun p' u' v' hx hden ↦ by
      rw [Fp_of_memSp ((memSp_iff _ _ _ _ _ _ _ _ _).mpr ⟨hx, hden⟩), Qstp_apply, hden, div_one])
    (fun p' r w' z' hp_ns hr _ _ ↦ by
      rw [denomP1_apply, denomP1_apply]
      have hαβ := hE.2.2.1 p' hp_ns
      have hint : ∫ x in Ω, |r * w' x| ^ (α p') = r ^ (α p') * ∫ x in Ω, |w' x| ^ (α p') := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hΩo.measurableSet fun x _ ↦ ?_
        rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
      rw [hint, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
      calc r ^ (α p') * (∫ x in Ω, |w' x| ^ (α p')) * (r ^ (β p') * |z' x₀| ^ (β p'))
          = (r ^ (α p') * r ^ (β p')) * ((∫ x in Ω, |w' x| ^ (α p')) * |z' x₀| ^ (β p')) := by ring
        _ = r ^ p' * ((∫ x in Ω, |w' x| ^ (α p')) * |z' x₀| ^ (β p')) := by
            rw [← Real.rpow_add hr, hαβ.2.2])
    (fun _ _ _ _ _ _ ↦ by
      rw [denomP1_apply]
      exact mul_nonneg
        (setIntegral_nonneg hΩo.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    (fun hS ↦ ?_)
  have hθ0 : 0 < θ := hE.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hE.2.1
  have hS' := (memSInf_iff Ω s t θ x₀ u v).mp hS
  have huH : MemC0Holder Ω s u := ((memXstInf_iff Ω s t u v).mp hS'.1).1
  have hvH : MemC0Holder Ω t v := ((memXstInf_iff Ω s t u v).mp hS'.1).2
  have hnorm1 : supNorm u ^ θ * |v x₀| ^ (1 - θ) = 1 := hS'.2
  have hsup_pos : 0 < supNorm u := by
    rcases (supNorm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ0.ne', zero_mul] at hnorm1; exact absurd hnorm1 zero_ne_one
    · exact hpos
  have hvx_pos : 0 < |v x₀| := by
    rcases (abs_nonneg (v x₀)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow h1θ.ne', mul_zero] at hnorm1; exact absurd hnorm1 zero_ne_one
    · exact hpos
  have hΩne : Ω.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have hv0 : v x₀ = 0 := ((memC0_iff Ω v).mp hv).2 x₀ (by simp [hne])
    rw [hv0, abs_zero] at hvx_pos; exact lt_irrefl 0 hvx_pos
  let ε : ℕ → ℝ := fun k ↦ min (1 / ((k : ℝ) + 1)) (min (supNorm u / 2) (|v x₀| / 2))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦
    lt_min (by positivity) (lt_min (half_pos hsup_pos) (half_pos hvx_pos))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ min_le_left _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose w hw_c01 hw_supp hw_close hw_hold using fun k ↦
    exists_smooth_approx_holder hΩo hΩb hs0 hs1 huH (hε_pos k)
  choose z hz_c01 hz_supp hz_close hz_hold using fun k ↦
    exists_smooth_approx_holder hΩo hΩb ht0 ht1 hvH (hε_pos k)
  have hw_c0 : ∀ k, MemC0 Ω (w k) := fun k ↦
    (memC0_iff Ω (w k)).mpr ⟨((isC01_iff _).mp (hw_c01 k)).1.continuous, hw_supp k⟩
  have hz_c0 : ∀ k, MemC0 Ω (z k) := fun k ↦
    (memC0_iff Ω (z k)).mpr ⟨((isC01_iff _).mp (hz_c01 k)).1.continuous, hz_supp k⟩
  have hw_unif : Tendsto (fun k ↦ supNorm (fun x ↦ w k x - u x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ supNorm_nonneg _)
      (fun k ↦ supNorm_le_of_forall_le (hε_pos k).le fun x ↦ (hw_close k x).le) hε_lim
  have hz_unif : Tendsto (fun k ↦ supNorm (fun x ↦ z k x - v x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ supNorm_nonneg _)
      (fun k ↦ supNorm_le_of_forall_le (hε_pos k).le fun x ↦ (hz_close k x).le) hε_lim
  let c : ℕ → ℝ := fun k ↦ supNorm (w k) ^ θ * |z k x₀| ^ (1 - θ)
  refine ⟨ε, w, z, c, hε_pos, hε_lim,
    fun k ↦ ⟨hw_c01 k, hw_supp k, hw_close k, hw_hold k⟩,
    fun k ↦ ⟨hz_c01 k, hz_supp k, hz_close k, hz_hold k⟩,
    fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hsw : 0 < supNorm (w k) := by
      have htri := abs_supNorm_sub_supNorm_le hΩb (hw_c0 k) hu
      have h1 : supNorm (fun x ↦ w k x - u x) ≤ supNorm u / 2 :=
        (supNorm_le_of_forall_le (hε_pos k).le fun x ↦ (hw_close k x).le).trans
          ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_le.mp htri).1]
    have hzv : 0 < |z k x₀| := by
      have htri := abs_sub_abs_le_abs_sub (v x₀) (z k x₀)
      rw [abs_sub_comm] at htri
      have h1 : |z k x₀ - v x₀| < |v x₀| / 2 :=
        (hz_close k x₀).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    exact mul_pos (Real.rpow_pos_of_pos hsw θ) (Real.rpow_pos_of_pos hzv (1 - θ))
  · rw [← hnorm1]
    exact ((Real.continuous_rpow_const hθ0.le).tendsto _ |>.comp
      (tendsto_supNorm_of_tendsto_supNorm hΩb hw_c0 hu hw_unif)).mul
      ((Real.continuous_rpow_const h1θ.le).tendsto _ |>.comp
        (tendsto_pointwise_of_tendsto_supNorm hΩb hz_c0 hv hz_unif x₀).abs)
  · have h1 : Tendsto (fun n ↦ (∫ x in Ω, |w k x| ^ (α (p n))) ^ ((1 : ℝ) / p n))
        atTop (𝓝 (supNorm (w k) ^ θ)) :=
      tendsto_lp_norm_rpow_one_div hΩo hΩb hΩne hp hθ0 (hE.2.2.2.comp hp)
        (fun _ ↦ hw_c0 k) (hw_c0 k) (by simp [sub_self])
    have h2 : Tendsto (fun n ↦ |z k x₀| ^ (β (p n) / p n)) atTop (𝓝 (|z k x₀| ^ (1 - θ))) :=
      tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
        tendsto_const_nhds (tendsto_beta_div hExp hp) h1θ
    refine (h1.mul h2).congr' (Eventually.mono (hp.eventually (eventually_gt_atTop 0)) fun n _ ↦ ?_)
    dsimp only
    rw [denomP1_apply, Real.mul_rpow
      (setIntegral_nonneg hΩo.measurableSet fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), mul_one_div]

/-! ### $\Gamma$-Convergence for System $(P_p^2)$ -/

/-- $\Gamma$-$\liminf$ inequality for system $(P_p^2)$: if $(u_n, v_n) \to (u, v)$ uniformly in
$X_0(\Omega)$ and $p_n \to \infty$, then
$F_\infty^{(2)}(u, v) \le \liminf_{n \to \infty} F_{p_n}^{(2)}(u_n, v_n)$. -/
theorem thm2_P2_liminf
    (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {x₁ x₂ : Rn N}
    {u_n v_n : ℕ → Rn N → ℝ} {u v : Rn N → ℝ}
    (hun : ∀ n, MemC0 Ω (u_n n)) (hvn : ∀ n, MemC0 Ω (v_n n))
    (hu : MemC0 Ω u) (hv : MemC0 Ω v)
    (hunif_u : Tendsto (fun n ↦ supNorm (fun x ↦ u_n n x - u x)) atTop (𝓝 0))
    (hunif_v : Tendsto (fun n ↦ supNorm (fun x ↦ v_n n x - v x)) atTop (𝓝 0)) :
    FInf2 Ω s t θ x₁ x₂ u v ≤
      liminf (fun n ↦ Fp2 Ω s t (p n) α β x₁ x₂ (u_n n) (v_n n)) atTop := by
  refine gamma_liminf_core hΩb hs0 hs1 ht0 ht1 hp hun hvn hu hv hunif_u hunif_v
    (Sp := fun p' u' v' ↦ MemSp2 Ω s t p' α β x₁ x₂ u' v')
    (SInf := MemSInf2 Ω s t θ x₁ x₂ u v)
    (Fp_fn := fun p' u' v' ↦ Fp2 Ω s t p' α β x₁ x₂ u' v')
    (FInf_val := FInf2 Ω s t θ x₁ x₂ u v)
    (fun p' u' v' hsp ↦ by
      rw [Fp2_of_memSp2 hsp, Qstp2_apply, ((memSp2_iff _ _ _ _ _ _ _ _ _ _).mp hsp).2, div_one])
    (fun _ _ _ hnot ↦ Fp2_of_not_memSp2 hnot)
    (fun _ _ _ hsp ↦ ((memSp2_iff _ _ _ _ _ _ _ _ _ _).mp hsp).1)
    (fun g hg_top hev_sp hXstInf ↦ ?_)
    (fun hS ↦ by
      rw [FInf2_of_memSInf2 hS, GInf2_apply, ((memSInf2_iff _ _ _ _ _ _ _ _).mp hS).2, div_one])
  have hq : Tendsto (fun k ↦ p (g k)) atTop atTop := hp.comp hg_top
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  have h1_lim : Tendsto
      (fun k ↦ |u_n (g k) x₁| ^ (α (p (g k)) / p (g k)) *
        |v_n (g k) x₂| ^ (β (p (g k)) / p (g k)))
      atTop (𝓝 (|u x₁| ^ θ * |v x₂| ^ (1 - θ))) :=
    (tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (tendsto_pointwise_of_tendsto_supNorm hΩb (fun k ↦ hun (g k)) hu
        (hunif_u.comp hg_top) x₁).abs (hE.2.2.2.comp hq) hE.1).mul
      (tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (tendsto_pointwise_of_tendsto_supNorm hΩb (fun k ↦ hvn (g k)) hv
          (hunif_v.comp hg_top) x₂).abs (tendsto_beta_div hExp hq) (sub_pos.mpr hE.2.1))
  have h1_ev : ∀ᶠ k in atTop,
      |u_n (g k) x₁| ^ (α (p (g k)) / p (g k)) *
        |v_n (g k) x₂| ^ (β (p (g k)) / p (g k)) = 1 := by
    filter_upwards [hev_sp, hq.eventually (eventually_gt_atTop 0)] with k hsp _
    have hden1 : |u_n (g k) x₁| ^ (α (p (g k))) * |v_n (g k) x₂| ^ (β (p (g k))) = 1 := by
      simpa [denomP2_apply] using ((memSp2_iff _ _ _ _ _ _ _ _ _ _).mp hsp).2
    calc |u_n (g k) x₁| ^ (α (p (g k)) / p (g k)) * |v_n (g k) x₂| ^ (β (p (g k)) / p (g k))
        = (|u_n (g k) x₁| ^ (α (p (g k)))) ^ ((1 : ℝ) / p (g k)) *
            (|v_n (g k) x₂| ^ (β (p (g k)))) ^ ((1 : ℝ) / p (g k)) := by
          rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
            mul_one_div, mul_one_div]
      _ = (|u_n (g k) x₁| ^ (α (p (g k))) * |v_n (g k) x₂| ^ (β (p (g k)))) ^ ((1 : ℝ) / p (g k)) :=
          (Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)).symm
      _ = 1 := by rw [hden1, Real.one_rpow]
  exact (memSInf2_iff _ _ _ _ _ _ _ _).mpr ⟨hXstInf,
    tendsto_nhds_unique h1_lim (tendsto_const_nhds.congr' (h1_ev.mono fun _ h ↦ h.symm))⟩

/-- $\Gamma$-$\limsup$ recovery sequence for system $(P_p^2)$: for every $(u, v) \in X_0(\Omega)$,
there exists $(U_n, V_n) \to (u, v)$ uniformly in $X_0(\Omega)$ with
$\limsup_{n \to \infty} F_{p_n}^{(2)}(U_n, V_n) \le F_\infty^{(2)}(u, v)$. -/
theorem thm2_P2_limsup [NeZero N]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t θ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ)
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {x₁ x₂ : Rn N}
    {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    ∃ (U V : ℕ → Rn N → ℝ),
      (∀ n, MemC0 Ω (U n) ∧ MemC0 Ω (V n)) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ U n x - u x)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ supNorm (fun x ↦ V n x - v x)) atTop (𝓝 0) ∧
      limsup (fun n ↦ Fp2 Ω s t (p n) α β x₁ x₂ (U n) (V n)) atTop ≤
        FInf2 Ω s t θ x₁ x₂ u v := by
  have hE := (isExponentPair_iff N s α β θ).mp hExp
  refine gamma_limsup_core hΩo hΩb hs0 hs1 ht0 ht1 hExp hp hu hv
    (SInf := MemSInf2 Ω s t θ x₁ x₂ u v) (FInf_val := FInf2 Ω s t θ x₁ x₂ u v)
    (Fp_fn := fun p' u' v' ↦ Fp2 Ω s t p' α β x₁ x₂ u' v')
    (D_p := fun p' u' v' ↦ denomP2 p' α β x₁ x₂ u' v')
    (fun hnot ↦ FInf2_of_not_memSInf2 hnot)
    (fun hS ↦ ⟨((memSInf2_iff _ _ _ _ _ _ _ _).mp hS).1, by
      rw [FInf2_of_memSInf2 hS, GInf2_apply, ((memSInf2_iff _ _ _ _ _ _ _ _).mp hS).2, div_one]⟩)
    (fun p' u' v' hx hden ↦ by
      rw [Fp2_of_memSp2 ((memSp2_iff _ _ _ _ _ _ _ _ _ _).mpr ⟨hx, hden⟩),
        Qstp2_apply, hden, div_one])
    (fun p' r w' z' hp_ns hr _ _ ↦ by
      rw [denomP2_apply, denomP2_apply]
      have hαβ := hE.2.2.1 p' hp_ns
      rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _),
        abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
      calc r ^ (α p') * |w' x₁| ^ (α p') * (r ^ (β p') * |z' x₂| ^ (β p'))
          = (r ^ (α p') * r ^ (β p')) * (|w' x₁| ^ (α p') * |z' x₂| ^ (β p')) := by ring
        _ = r ^ p' * (|w' x₁| ^ (α p') * |z' x₂| ^ (β p')) := by
            rw [← Real.rpow_add hr, hαβ.2.2])
    (fun _ _ _ _ _ _ ↦ by
      rw [denomP2_apply]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun hS ↦ ?_)
  have hθ0 : 0 < θ := hE.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hE.2.1
  have hS' := (memSInf2_iff Ω s t θ x₁ x₂ u v).mp hS
  have huH : MemC0Holder Ω s u := ((memXstInf_iff Ω s t u v).mp hS'.1).1
  have hvH : MemC0Holder Ω t v := ((memXstInf_iff Ω s t u v).mp hS'.1).2
  have hnorm1 : |u x₁| ^ θ * |v x₂| ^ (1 - θ) = 1 := hS'.2
  have hux_pos : 0 < |u x₁| := by
    rcases (abs_nonneg (u x₁)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ0.ne', zero_mul] at hnorm1; exact absurd hnorm1 zero_ne_one
    · exact hpos
  have hvx_pos : 0 < |v x₂| := by
    rcases (abs_nonneg (v x₂)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow h1θ.ne', mul_zero] at hnorm1; exact absurd hnorm1 zero_ne_one
    · exact hpos
  let ε : ℕ → ℝ := fun k ↦ min (1 / ((k : ℝ) + 1)) (min (|u x₁| / 2) (|v x₂| / 2))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦
    lt_min (by positivity) (lt_min (half_pos hux_pos) (half_pos hvx_pos))
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ min_le_left _ _)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose w hw_c01 hw_supp hw_close hw_hold using fun k ↦
    exists_smooth_approx_holder hΩo hΩb hs0 hs1 huH (hε_pos k)
  choose z hz_c01 hz_supp hz_close hz_hold using fun k ↦
    exists_smooth_approx_holder hΩo hΩb ht0 ht1 hvH (hε_pos k)
  have hw_c0 : ∀ k, MemC0 Ω (w k) := fun k ↦
    (memC0_iff Ω (w k)).mpr ⟨((isC01_iff _).mp (hw_c01 k)).1.continuous, hw_supp k⟩
  have hz_c0 : ∀ k, MemC0 Ω (z k) := fun k ↦
    (memC0_iff Ω (z k)).mpr ⟨((isC01_iff _).mp (hz_c01 k)).1.continuous, hz_supp k⟩
  have hw_unif : Tendsto (fun k ↦ supNorm (fun x ↦ w k x - u x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ supNorm_nonneg _)
      (fun k ↦ supNorm_le_of_forall_le (hε_pos k).le fun x ↦ (hw_close k x).le) hε_lim
  have hz_unif : Tendsto (fun k ↦ supNorm (fun x ↦ z k x - v x)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ supNorm_nonneg _)
      (fun k ↦ supNorm_le_of_forall_le (hε_pos k).le fun x ↦ (hz_close k x).le) hε_lim
  let c : ℕ → ℝ := fun k ↦ |w k x₁| ^ θ * |z k x₂| ^ (1 - θ)
  refine ⟨ε, w, z, c, hε_pos, hε_lim,
    fun k ↦ ⟨hw_c01 k, hw_supp k, hw_close k, hw_hold k⟩,
    fun k ↦ ⟨hz_c01 k, hz_supp k, hz_close k, hz_hold k⟩,
    fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · have hwx : 0 < |w k x₁| := by
      have htri := abs_sub_abs_le_abs_sub (u x₁) (w k x₁)
      rw [abs_sub_comm] at htri
      have h1 : |w k x₁ - u x₁| < |u x₁| / 2 :=
        (hw_close k x₁).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hzx : 0 < |z k x₂| := by
      have htri := abs_sub_abs_le_abs_sub (v x₂) (z k x₂)
      rw [abs_sub_comm] at htri
      have h1 : |z k x₂ - v x₂| < |v x₂| / 2 :=
        (hz_close k x₂).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    exact mul_pos (Real.rpow_pos_of_pos hwx θ) (Real.rpow_pos_of_pos hzx (1 - θ))
  · rw [← hnorm1]
    exact ((Real.continuous_rpow_const hθ0.le).tendsto _ |>.comp
      (tendsto_pointwise_of_tendsto_supNorm hΩb hw_c0 hu hw_unif x₁).abs).mul
      ((Real.continuous_rpow_const h1θ.le).tendsto _ |>.comp
        (tendsto_pointwise_of_tendsto_supNorm hΩb hz_c0 hv hz_unif x₂).abs)
  · have h1 : Tendsto (fun n ↦ |w k x₁| ^ (α (p n) / p n)) atTop (𝓝 (|w k x₁| ^ θ)) :=
      tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
        tendsto_const_nhds (hE.2.2.2.comp hp) hθ0
    have h2 : Tendsto (fun n ↦ |z k x₂| ^ (β (p n) / p n)) atTop (𝓝 (|z k x₂| ^ (1 - θ))) :=
      tendsto_rpow_of_pos_exp (Eventually.of_forall fun _ ↦ abs_nonneg _)
        tendsto_const_nhds (tendsto_beta_div hExp hp) h1θ
    refine (h1.mul h2).congr' (Eventually.mono (hp.eventually (eventually_gt_atTop 0)) fun n _ ↦ ?_)
    dsimp only
    rw [denomP2_apply, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div, mul_one_div]

/-! ### Limiting Infimum Evaluation (Lemma `prop1`) -/

/-- Exact limiting infimum and inradius lower bound for system $(P_p^1)$ (Lemma `prop1`): for
every $x_0 \in \Omega$, $\Lambda_{1,\infty} = R^{-s\theta}
\mathrm{dist}(x_0, \mathbb{R}^N \setminus \Omega)^{-(1-\theta)t} \ge R^{-(s\theta+(1-\theta)t)}$,
with equality to $R^{-(s\theta+(1-\theta)t)}$ whenever $x_0$ is an incenter of $\Omega$. -/
theorem lemma_prop1 [NeZero N]
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    Lambda1Inf Ω s t θ x₀ =
        1 / (inradius Ω ^ (s * θ) * distBoundary Ω x₀ ^ ((1 - θ) * t)) ∧
      1 / inradius Ω ^ (s * θ + (1 - θ) * t) ≤ Lambda1Inf Ω s t θ x₀ ∧
      (distBoundary Ω x₀ = inradius Ω →
        Lambda1Inf Ω s t θ x₀ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t)) := by
  have heq := lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀
  have hR : 0 < inradius Ω := inradius_pos hΩo hΩb hΩne
  have hd : 0 < distBoundary Ω x₀ := distBoundary_pos_of_mem hΩo hΩb hx₀
  have ht0 : 0 < t := hs0.trans_le hst
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨heq, ?_, lemma_prop1_of_incenter hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀⟩
  rw [heq, Real.rpow_add hR]
  refine one_div_le_one_div_of_le
    (mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hd _)) ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd.le (distBoundary_le_inradius hΩb x₀) (mul_nonneg h1θ.le ht0.le))
    (Real.rpow_nonneg hR.le _)

end

end Papers.arxiv_2304_00315
