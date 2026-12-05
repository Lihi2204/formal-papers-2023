module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.VolterraEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Low-Momentum Dispersion & Fourier-Space Response Limits (`arXiv:2305.18155v1`, Sec. 3.1)

Formalization of the Fourier-space response scaling limits from Section 3 (`sec:reponse-corr`)
of Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the directed
spherical model* (`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Non-asymptotic low-momentum remainder bounds (`abs_two_mul_one_sub_cos_sub_sq_le`,
   `abs_sin_sub_self_le`) and $q \to 0$ expansion for `dispOmega` (`eq:Omega-bas`).
2. Meta-conformal and meta-Schrödinger Fourier-space two-time response scaling limits
   (`eqs. (19), (21)`).

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section LowMomentumExpansion

/-- Transverse squared momentum $\vec{q}_\perp^2 = \sum_{a \ne 0} q_a^2$. -/
def perpNormSq {d : ℕ} (q : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, if a.1 = 0 then 0 else q a ^ 2

theorem perpNormSq_def {d : ℕ} (q : Fin d → ℝ) :
    perpNormSq q = ∑ a : Fin d, if a.1 = 0 then 0 else q a ^ 2 := by
  unfold perpNormSq; rfl

@[simp]
theorem perpNormSq_apply {d : ℕ} (q : Fin d → ℝ) :
    perpNormSq q = ∑ a : Fin d, if a.1 = 0 then 0 else q a ^ 2 := by
  unfold perpNormSq; rfl

theorem perpNormSq_neg {d : ℕ} (q : Fin d → ℝ) : perpNormSq (-q) = perpNormSq q := by
  simp only [perpNormSq_def, Pi.neg_apply, neg_sq]

theorem perpNormSq_nonneg {d : ℕ} (q : Fin d → ℝ) : 0 ≤ perpNormSq q := by
  rw [perpNormSq_def]
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

/-- Meta-Schrödinger momentum rescaling $q_0 = \tau^{-1} k_0$, $q_a = \tau^{-1/2} k_a$
for $a \ne 0$. -/
def msScaleQ {d : ℕ} (τ : ℝ) (k : Fin d → ℝ) : Fin d → ℝ :=
  fun a => if a.1 = 0 then τ⁻¹ * k a else τ ^ (-1 / 2 : ℝ) * k a

theorem msScaleQ_def {d : ℕ} (τ : ℝ) (k : Fin d → ℝ) :
    msScaleQ τ k = fun a => if a.1 = 0 then τ⁻¹ * k a else τ ^ (-1 / 2 : ℝ) * k a := by
  unfold msScaleQ; rfl

@[simp]
theorem msScaleQ_apply {d : ℕ} (τ : ℝ) (k : Fin d → ℝ) (a : Fin d) :
    msScaleQ τ k a = if a.1 = 0 then τ⁻¹ * k a else τ ^ (-1 / 2 : ℝ) * k a := by
  unfold msScaleQ; rfl

/-- Elementary upper bound $2(1 - \cos x) \le x^2$ for all $x \in \mathbb{R}$. -/
private lemma two_mul_one_sub_cos_le_sq (x : ℝ) : 2 * (1 - Real.cos x) ≤ x ^ 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Explicit fourth-order Taylor remainder $|2(1 - \cos x) - x^2| \le x^4 / 12$. -/
theorem abs_two_mul_one_sub_cos_sub_sq_le (x : ℝ) :
    |2 * (1 - Real.cos x) - x ^ 2| ≤ x ^ 4 / 12 := by
  have hup := two_mul_one_sub_cos_le_sq x
  have hnonneg : 0 ≤ 2 * (1 - Real.cos x) := by linarith [Real.cos_le_one x]
  rw [abs_le]; refine ⟨?_, by linarith [show 0 ≤ x ^ 4 / 12 by positivity]⟩
  by_cases hx : 12 < x ^ 2
  · have hlt : x ^ 2 - x ^ 4 / 12 < 0 := by nlinarith
    linarith
  · push Not at hx
    let y : ℝ := |x| / 2
    have hy0 : 0 ≤ y := by positivity
    have hsin : y - y ^ 3 / 6 ≤ Real.sin y := Real.sin_ge_sub_cube hy0
    have hy2 : y ^ 2 = x ^ 2 / 4 := by dsimp only [y]; rw [div_pow, sq_abs]; ring
    have hy_sq : y ^ 2 ≤ 3 := by linarith
    have hy_nn : 0 ≤ y - y ^ 3 / 6 := by nlinarith
    have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hy_nn hsin 2
    have hcos : 2 * (1 - Real.cos x) = 4 * Real.sin y ^ 2 := by
      have h1 : Real.cos x = Real.cos (2 * y) := by
        dsimp only [y]; rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs]
      rw [h1, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq y]
    nlinarith [sq_nonneg (y ^ 3)]

/-- Cubic remainder bound $|\sin x - x| \le |x|^3 / 6$. -/
theorem abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rw [abs_sub_comm]; exact Real.abs_sub_sin_le x

private lemma q0_sq_add_perpNormSq {d : ℕ} [NeZero d] (q : Fin d → ℝ) :
    q 0 ^ 2 + perpNormSq q = ∑ a : Fin d, q a ^ 2 := by
  rw [perpNormSq_def, ← Finset.add_sum_erase Finset.univ (fun a : Fin d => q a ^ 2)
    (Finset.mem_univ (0 : Fin d))]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun a : Fin d => if a.1 = 0 then 0 else q a ^ 2)
    (Finset.mem_univ (0 : Fin d))]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
  simp [ha0]

/-- Non-asymptotic remainder bound comparing `dispOmega` with `lowMomentumOmega`
(`eq:Omega-bas`). -/
theorem norm_dispOmega_sub_lowMomentumOmega_le {d : ℕ} [NeZero d] (v : ℝ) (q : Fin d → ℝ) :
    ‖dispOmega (preferredBias d v) q - lowMomentumOmega v (q 0) (perpNormSq q)‖ ≤
      (∑ a : Fin d, q a ^ 4) / 12 + |v| * |q 0| ^ 3 / 3 := by
  rw [dispOmega_preferredBias, lowMomentumOmega_def]
  have hsplit : ((dispOmegaSymm q : ℂ) + 2 * Complex.I * ((v * Real.sin (q 0) : ℝ) : ℂ)) -
      (((q 0 ^ 2 + perpNormSq q : ℝ) : ℂ) + 2 * Complex.I * ((v * q 0 : ℝ) : ℂ)) =
      ((dispOmegaSymm q - (q 0 ^ 2 + perpNormSq q) : ℝ) : ℂ) +
        Complex.I * ((2 * (v * (Real.sin (q 0) - q 0)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  have h1 : ‖((dispOmegaSymm q - (q 0 ^ 2 + perpNormSq q) : ℝ) : ℂ)‖ ≤
      (∑ a : Fin d, q a ^ 4) / 12 := by
    rw [Complex.norm_real, Real.norm_eq_abs, q0_sq_add_perpNormSq, dispOmegaSymm_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => abs_two_mul_one_sub_cos_sub_sq_le (q a)).trans_eq
        (Finset.sum_div _ _ _).symm)
  have h2 : ‖Complex.I * ((2 * (v * (Real.sin (q 0) - q 0)) : ℝ) : ℂ)‖ ≤
      |v| * |q 0| ^ 3 / 3 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos two_pos]
    linarith [mul_le_mul_of_nonneg_left (abs_sin_sub_self_le (q 0)) (abs_nonneg v)]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma coord_pow_four_le_norm {d : ℕ} (q : Fin d → ℝ) (a : Fin d) : q a ^ 4 ≤ ‖q‖ ^ 4 := by
  have h1 : q a ^ 4 = |q a| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h1]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q a) 4

/-- Low-momentum convergence
$\Omega(\vec{q}) - ((q_1^2 + \vec{q}_\perp^2) + 2\mathrm{i} v q_1) \to 0$
as $\vec{q} \to 0$ (`eq:Omega-bas`). -/
theorem tendsto_dispOmega_sub_lowMomentumOmega {d : ℕ} [NeZero d] (v : ℝ) :
    Tendsto (fun q : Fin d → ℝ =>
      dispOmega (preferredBias d v) q - lowMomentumOmega v (q 0) (perpNormSq q)) (𝓝 0) (𝓝 0) := by
  have hbd : ∀ q : Fin d → ℝ,
      ‖dispOmega (preferredBias d v) q - lowMomentumOmega v (q 0) (perpNormSq q)‖ ≤
        ((d : ℝ) / 12) * ‖q‖ ^ 4 + (|v| / 3) * ‖q‖ ^ 3 := fun q => by
    refine (norm_dispOmega_sub_lowMomentumOmega_le v q).trans (add_le_add ?_ ?_)
    · have hsum : ∑ a : Fin d, q a ^ 4 ≤ (d : ℝ) * ‖q‖ ^ 4 :=
        (Finset.sum_le_sum fun a _ => coord_pow_four_le_norm q a).trans_eq (by simp)
      linarith
    · have h0 : |q 0| ^ 3 ≤ ‖q‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q 0) 3
      nlinarith [abs_nonneg v]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun q : Fin d → ℝ =>
      ((d : ℝ) / 12) * ‖q‖ ^ 4 + (|v| / 3) * ‖q‖ ^ 3) := by fun_prop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hc.continuousAt.tendsto (x := (0 : Fin d → ℝ))) (fun q => norm_nonneg _) hbd

/-- Higher-order remainder estimate:
$(\Omega(\vec{q}) - ((q_1^2 + \vec{q}_\perp^2) + 2\mathrm{i} v q_1)) / \|\vec{q}\|^2 \to 0$
as $\vec{q} \to 0$ (`eq:Omega-bas`). -/
theorem tendsto_dispOmega_sub_lowMomentumOmega_div_norm_sq {d : ℕ} [NeZero d] (v : ℝ) :
    Tendsto (fun q : Fin d → ℝ =>
      (dispOmega (preferredBias d v) q - lowMomentumOmega v (q 0) (perpNormSq q)) /
        ((‖q‖ ^ 2 : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Continuous (fun q : Fin d → ℝ =>
      ((d : ℝ) / 12) * ‖q‖ ^ 2 + (|v| / 3) * ‖q‖) := by fun_prop
  have hz : Tendsto (fun q : Fin d → ℝ => ((d : ℝ) / 12) * ‖q‖ ^ 2 + (|v| / 3) * ‖q‖)
      (𝓝 0) (𝓝 0) := by simpa using hc.continuousAt.tendsto (x := (0 : Fin d → ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hz.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖q‖),
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hq))]
  have hsum : ∑ a : Fin d, q a ^ 4 ≤ (d : ℝ) * ‖q‖ ^ 4 :=
    (Finset.sum_le_sum fun a _ => coord_pow_four_le_norm q a).trans_eq (by simp)
  have h0 : |q 0| ^ 3 ≤ ‖q‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm q 0) 3
  refine (norm_dispOmega_sub_lowMomentumOmega_le v q).trans ?_
  nlinarith [abs_nonneg v]

end LowMomentumExpansion

section ResponseScalingLimits

private lemma tendsto_sub_atTop_of_ratio {ι : Type*} {l : Filter ι} {t s : ι → ℝ} {y : ℝ}
    (hs : Tendsto s l atTop) (hy : 1 < y) (hts : Tendsto (fun i => t i / s i) l (𝓝 y)) :
    Tendsto (fun i => t i - s i) l atTop := by
  have heq : ∀ᶠ i in l, t i - s i = (t i / s i - 1) * s i :=
    (hs.eventually_gt_atTop 0).mono fun i hi => by field_simp [hi.ne']
  exact Tendsto.congr' (heq.mono fun _ h => h.symm)
    ((hts.sub_const 1).pos_mul_atTop (by linarith) hs)

private lemma tendsto_sqrt_g_ratio {g : ℝ → ℝ} {digamma gInf y : ℝ}
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    {ι : Type*} {l : Filter ι} {t s : ι → ℝ} (hs : Tendsto s l atTop)
    (hy : 1 < y) (hts : Tendsto (fun i => t i / s i) l (𝓝 y)) :
    Tendsto (fun i => Real.sqrt (g (s i) / g (t i))) l (𝓝 (y⁻¹ ^ (digamma / 2))) := by
  have hy0 : 0 < y := by linarith
  have ht : Tendsto t l atTop :=
    Tendsto.congr' ((hs.eventually_gt_atTop 0).mono fun i hi => by field_simp [hi.ne'])
      (hts.pos_mul_atTop hy0 hs)
  have hpow : Tendsto (fun i => (s i / t i) ^ digamma) l (𝓝 (y⁻¹ ^ digamma)) :=
    (Real.continuousAt_rpow_const y⁻¹ digamma (Or.inl (inv_pos.mpr hy0).ne')).tendsto.comp
      (by simpa [inv_div] using hts.inv₀ hy0.ne')
  have hratio : Tendsto (fun i => g (s i) / g (t i)) l (𝓝 (y⁻¹ ^ digamma)) := by
    have hprod := ((hg_lim.comp hs).div (hg_lim.comp ht) hgInf.ne').mul hpow
    rw [div_self hgInf.ne', one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with i hsi hti
    have h1 : (s i) ^ (-digamma) * (s i / t i) ^ digamma = (t i) ^ (-digamma) := by
      rw [Real.div_rpow hsi.le hti.le, Real.rpow_neg hsi.le, Real.rpow_neg hti.le]
      field_simp [(Real.rpow_pos_of_pos hsi digamma).ne', (Real.rpow_pos_of_pos hti digamma).ne']
    have hgt0 : 0 < g (t i) := hg_pos (t i) hti.le
    calc ((s i ^ (-digamma) * g (s i)) / (t i ^ (-digamma) * g (t i))) * (s i / t i) ^ digamma
      _ = (g (s i) / g (t i)) * ((s i ^ (-digamma) * (s i / t i) ^ digamma) / t i ^ (-digamma)) :=
          by ring
      _ = g (s i) / g (t i) := by rw [h1, div_self (Real.rpow_pos_of_pos hti _).ne', mul_one]
  refine ((Real.continuous_sqrt.continuousAt).tendsto.comp hratio).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (inv_nonneg.mpr hy0.le),
    show digamma * (1 / 2) = digamma / 2 by ring]

/-- Meta-conformal dispersion convergence $\omega(\vec{q}) \cdot \tau \to 0$ when
$\tau \cdot \vec{q} \to \vec{k}$ as $\tau \to \infty$. -/
theorem tendsto_dispOmegaSymm_mul_metaConformal {d : ℕ} {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ} {q : ι → Fin d → ℝ} {k : Fin d → ℝ} (hτ : Tendsto τ l atTop)
    (hq : Tendsto (fun i => τ i • q i) l (𝓝 k)) :
    Tendsto (fun i => dispOmegaSymm (q i) * τ i) l (𝓝 0) := by
  have hbd : ∀ᶠ i in l, 0 ≤ dispOmegaSymm (q i) * τ i ∧
      dispOmegaSymm (q i) * τ i ≤ (∑ a : Fin d, (τ i * q i a) ^ 2) * (τ i)⁻¹ := by
    filter_upwards [hτ.eventually_gt_atTop 0] with i hi
    refine ⟨mul_nonneg (dispOmegaSymm_nonneg _) hi.le, ?_⟩
    rw [dispOmegaSymm_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    calc ∑ a : Fin d, 2 * (1 - Real.cos (q i a)) * τ i
      _ ≤ ∑ a : Fin d, (q i a) ^ 2 * τ i :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (two_mul_one_sub_cos_le_sq _) hi.le
      _ = ∑ a : Fin d, (τ i * q i a) ^ 2 * (τ i)⁻¹ :=
          Finset.sum_congr rfl fun a _ => by field_simp [hi.ne']
  have hsum : Tendsto (fun i => ∑ a : Fin d, (τ i * q i a) ^ 2) l (𝓝 (∑ a : Fin d, k a ^ 2)) :=
    (by fun_prop : Continuous fun x : Fin d → ℝ => ∑ a : Fin d, x a ^ 2).tendsto k |>.comp hq
  have hlim : Tendsto (fun i => (∑ a : Fin d, (τ i * q i a) ^ 2) * (τ i)⁻¹) l (𝓝 0) := by
    simpa using hsum.mul (tendsto_inv_atTop_zero.comp hτ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)

private lemma tendsto_sin_q0_mul_tau {d : ℕ} [NeZero d] {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ} {q : ι → Fin d → ℝ} {k0 : ℝ} (hτ : Tendsto τ l atTop)
    (hq0 : Tendsto (fun i => τ i * q i 0) l (𝓝 k0)) :
    Tendsto (fun i => Real.sin (q i 0) * τ i) l (𝓝 k0) := by
  have hdiff : Tendsto (fun i => (Real.sin (q i 0) - q i 0) * τ i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ i in l,
        ‖(Real.sin (q i 0) - q i 0) * τ i‖ ≤ |τ i * q i 0| ^ 3 / 6 * (τ i)⁻¹ ^ 2 := by
      filter_upwards [hτ.eventually_gt_atTop 0] with i hi
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hi]
      refine (mul_le_mul_of_nonneg_right (abs_sin_sub_self_le _) hi.le).trans_eq ?_
      rw [show |q i 0| = |τ i * q i 0| * (τ i)⁻¹ by
        rw [abs_mul, abs_of_pos hi]; field_simp [hi.ne'], mul_pow]
      field_simp [hi.ne']
    have hlim : Tendsto (fun i => |τ i * q i 0| ^ 3 / 6 * (τ i)⁻¹ ^ 2) l (𝓝 0) := by
      simpa using ((hq0.abs.pow 3).div_const 6).mul ((tendsto_inv_atTop_zero.comp hτ).pow 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _) hbd
  have htot := hdiff.add hq0
  rw [zero_add] at htot
  exact htot.congr fun i => by ring

/-- Meta-Schrödinger symmetric dispersion convergence
$\omega(\vec{q}) \cdot \tau \to \vec{k}_\perp^2$ for `msScaleQ τ k` as $\tau \to \infty$. -/
theorem tendsto_dispOmegaSymm_mul_metaSchrodinger {d : ℕ} {ι : Type*} {l : Filter ι}
    {τ : ι → ℝ} (hτ : Tendsto τ l atTop) (k : Fin d → ℝ) :
    Tendsto (fun i => dispOmegaSymm (msScaleQ (τ i) k) * τ i) l (𝓝 (perpNormSq k)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using tendsto_const_nhds
  · have : NeZero d := ⟨hd.ne'⟩
    have hdiff : Tendsto (fun i => (dispOmegaSymm (msScaleQ (τ i) k) -
        (msScaleQ (τ i) k 0 ^ 2 + perpNormSq (msScaleQ (τ i) k))) * τ i) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ i in l, ‖(dispOmegaSymm (msScaleQ (τ i) k) -
          (msScaleQ (τ i) k 0 ^ 2 + perpNormSq (msScaleQ (τ i) k))) * τ i‖ ≤
          (∑ a : Fin d, k a ^ 4) / 12 * (τ i)⁻¹ := by
        filter_upwards [hτ.eventually_ge_atTop 1] with i hi
        have hi0 : 0 < τ i := by linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hi0]
        have hterm : |dispOmegaSymm (msScaleQ (τ i) k) -
            (msScaleQ (τ i) k 0 ^ 2 + perpNormSq (msScaleQ (τ i) k))| ≤
            (∑ a : Fin d, msScaleQ (τ i) k a ^ 4) / 12 := by
          rw [q0_sq_add_perpNormSq, dispOmegaSymm_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun a _ => abs_two_mul_one_sub_cos_sub_sq_le _).trans_eq
              (Finset.sum_div _ _ _).symm)
        have hsum4 : (∑ a : Fin d, msScaleQ (τ i) k a ^ 4) * τ i ≤
            (∑ a : Fin d, k a ^ 4) * (τ i)⁻¹ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [msScaleQ_apply]
          split_ifs
          · have hp : (τ i)⁻¹ ^ 3 ≤ (τ i)⁻¹ := by
              rw [inv_pow, inv_le_inv₀ (pow_pos hi0 3) hi0]
              simpa using pow_le_pow_right₀ hi (by norm_num : 1 ≤ 3)
            calc ((τ i)⁻¹ * k a) ^ 4 * τ i
              _ = k a ^ 4 * ((τ i)⁻¹ ^ 3) := by field_simp [hi0.ne']
              _ ≤ k a ^ 4 * (τ i)⁻¹ := mul_le_mul_of_nonneg_left hp (by positivity)
          · rw [mul_pow, ← Real.rpow_natCast (τ i ^ (-1 / 2 : ℝ)) 4, ← Real.rpow_mul hi0.le,
              show (-1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = -2 by norm_num]
            have hpow : (τ i) ^ (-2 : ℝ) * τ i = (τ i)⁻¹ := by
              rw [← Real.rpow_add_one hi0.ne' (-2), show (-2 : ℝ) + 1 = -1 by norm_num,
                Real.rpow_neg_one]
            exact le_of_eq (calc (τ i ^ (-2 : ℝ) * k a ^ 4) * τ i
              _ = k a ^ 4 * (τ i ^ (-2 : ℝ) * τ i) := by ring
              _ = k a ^ 4 * (τ i)⁻¹ := by rw [hpow])
        calc |dispOmegaSymm (msScaleQ (τ i) k) -
              (msScaleQ (τ i) k 0 ^ 2 + perpNormSq (msScaleQ (τ i) k))| * τ i
          _ ≤ ((∑ a : Fin d, msScaleQ (τ i) k a ^ 4) / 12) * τ i :=
              mul_le_mul_of_nonneg_right hterm hi0.le
          _ = ((∑ a : Fin d, msScaleQ (τ i) k a ^ 4) * τ i) / 12 := by ring
          _ ≤ ((∑ a : Fin d, k a ^ 4) * (τ i)⁻¹) / 12 := by linarith
          _ = (∑ a : Fin d, k a ^ 4) / 12 * (τ i)⁻¹ := by ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero.comp hτ).const_mul ((∑ a : Fin d, k a ^ 4) / 12))
        (Eventually.of_forall fun _ => norm_nonneg _) hbd
    have hmain : Tendsto (fun i => (msScaleQ (τ i) k 0 ^ 2 + perpNormSq (msScaleQ (τ i) k)) * τ i)
        l (𝓝 (perpNormSq k)) := by
      have hz : ((0 : Fin d) : ℕ) = 0 := rfl
      have h0_lim : Tendsto (fun i => k 0 ^ 2 * (τ i)⁻¹) l (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hτ).const_mul (k 0 ^ 2)
      have h0 : Tendsto (fun i => msScaleQ (τ i) k 0 ^ 2 * τ i) l (𝓝 0) :=
        h0_lim.congr' ((hτ.eventually_gt_atTop 0).mono fun i hi => by
          simp only [msScaleQ_apply, hz, ↓reduceIte]; field_simp [hi.ne'])
      have hp : ∀ᶠ i in l, perpNormSq (msScaleQ (τ i) k) * τ i = perpNormSq k :=
        (hτ.eventually_gt_atTop 0).mono fun i hi => by
          rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [msScaleQ_apply]; split_ifs
          · simp
          · rw [mul_pow, ← Real.rpow_natCast (τ i ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hi.le,
              show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
            field_simp [hi.ne']
      simpa [add_mul] using h0.add (tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm))
    have htot := hdiff.add hmain
    rw [zero_add] at htot
    exact htot.congr fun i => by ring

private lemma tendsto_twoTimeResp_metaConformal_general {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    {ι : Type*} {l : Filter ι} {t s : ι → ℝ} {q : ι → Fin d → ℝ} {k : Fin d → ℝ}
    (hs : Tendsto s l atTop) (hy : 1 < y) (hts : Tendsto (fun i => t i / s i) l (𝓝 y))
    (hq : Tendsto (fun i => (t i - s i) • q i) l (𝓝 k)) :
    Tendsto (fun i => twoTimeResp (preferredBias d v) g (t i) (s i) (q i)) l
      (𝓝 (Complex.exp (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ)) *
        (((y⁻¹ ^ (digamma / 2) : ℝ) : ℂ)))) := by
  have hτ := tendsto_sub_atTop_of_ratio hs hy hts
  have hre := tendsto_dispOmegaSymm_mul_metaConformal hτ hq
  have him := tendsto_sin_q0_mul_tau hτ ((continuous_apply 0).tendsto k |>.comp hq)
  have hexp_arg : Tendsto (fun i => -dispOmega (preferredBias d v) (q i) * ((t i - s i : ℝ) : ℂ))
      l (𝓝 (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ))) := by
    have heq : (fun i => -dispOmega (preferredBias d v) (q i) * ((t i - s i : ℝ) : ℂ)) =
        fun i => -((dispOmegaSymm (q i) * (t i - s i) : ℝ) : ℂ) -
          2 * Complex.I * ((v * (Real.sin (q i 0) * (t i - s i)) : ℝ) : ℂ) := by
      ext i; rw [dispOmega_preferredBias]; push_cast; ring
    rw [heq]
    have h1 : Tendsto (fun i => -((dispOmegaSymm (q i) * (t i - s i) : ℝ) : ℂ)) l (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hre).neg
    have h2 : Tendsto (fun i => 2 * Complex.I * ((v * (Real.sin (q i 0) * (t i - s i)) : ℝ) : ℂ))
        l (𝓝 (2 * Complex.I * ((v * k 0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul him))
    simpa using h1.sub h2
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hsqrt := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sqrt_g_ratio hg_pos hgInf hg_lim hs hy hts)
  simpa [twoTimeResp_def] using hexp.mul hsqrt

/-- Meta-conformal response limit (eq. (19)) with $\tau = y s - s$ and $q = \tau^{-1} k$. -/
theorem tendsto_twoTimeResp_metaConformal_tau {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hy : 1 < y)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (k : Fin d → ℝ) :
    Tendsto (fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s ((y * s - s)⁻¹ • k))
      atTop (𝓝 (mcRespFourier v digamma y 1 ((y - 1)⁻¹ * k 0))) := by
  have hts : Tendsto (fun s : ℝ => (y * s) / s) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by field_simp [hs.ne'])
  have hq : Tendsto (fun s : ℝ => (y * s - s) • ((y * s - s)⁻¹ • k)) atTop (𝓝 k) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (by nlinarith)), one_smul])
  refine (tendsto_twoTimeResp_metaConformal_general v hg_pos hgInf hg_lim tendsto_id hy hts
    hq).trans_eq ?_
  rw [mcRespFourier_def, one_div, show v * ((y - 1)⁻¹ * k 0) * (y - 1) = v * k 0 by
    field_simp [(by linarith : y - 1 ≠ 0)]]

/-- Meta-conformal response limit (eq. (19)) with $q = s^{-1} k$. -/
theorem tendsto_twoTimeResp_metaConformal_s {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hy : 1 < y)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (k : Fin d → ℝ) :
    Tendsto (fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s (s⁻¹ • k))
      atTop (𝓝 (mcRespFourier v digamma y 1 (k 0))) := by
  have hts : Tendsto (fun s : ℝ => (y * s) / s) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by field_simp [hs.ne'])
  have hq : Tendsto (fun s : ℝ => (y * s - s) • (s⁻¹ • k)) atTop (𝓝 ((y - 1) • k)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by
      dsimp only; rw [smul_smul]; congr 1; field_simp [hs.ne'])
  refine (tendsto_twoTimeResp_metaConformal_general v hg_pos hgInf hg_lim tendsto_id hy hts
    hq).trans_eq ?_
  rw [mcRespFourier_def, one_div, Pi.smul_apply, smul_eq_mul,
    show v * ((y - 1) * k 0) = v * k 0 * (y - 1) by ring]

/-- General ratio form of the meta-conformal response limit (`eq:19`) for sequences. -/
theorem tendsto_twoTimeResp_metaConformal_seq {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    {t s : ℕ → ℝ} {q : ℕ → Fin d → ℝ} {k : Fin d → ℝ} (hs : Tendsto s atTop atTop)
    (hy : 1 < y) (hts : Tendsto (fun n => t n / s n) atTop (𝓝 y))
    (hq : Tendsto (fun n => (t n - s n) • q n) atTop (𝓝 k)) :
    Tendsto (fun n => twoTimeResp (preferredBias d v) g (t n) (s n) (q n) -
      mcRespFourier v digamma (t n) (s n) (q n 0)) atTop (𝓝 0) := by
  have h1 := tendsto_twoTimeResp_metaConformal_general v hg_pos hgInf hg_lim hs hy hts hq
  have hq0 : Tendsto (fun n => (t n - s n) * q n 0) atTop (𝓝 (k 0)) :=
    (continuous_apply 0).tendsto k |>.comp hq
  have hst : Tendsto (fun n => (s n / t n) ^ (digamma / 2)) atTop (𝓝 (y⁻¹ ^ (digamma / 2))) :=
    (Real.continuousAt_rpow_const y⁻¹ (digamma / 2) (Or.inl (by positivity))).tendsto.comp
      (by simpa [inv_div] using hts.inv₀ (by linarith))
  have hexp : Tendsto (fun n => Complex.exp (-2 * Complex.I *
      ((v * q n 0 * (t n - s n) : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp <| tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp <|
        (tendsto_const_nhds.mul hq0).congr fun n => by ring)
  have h2 : Tendsto (fun n => mcRespFourier v digamma (t n) (s n) (q n 0)) atTop
      (𝓝 (Complex.exp (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ)) *
        (((y⁻¹ ^ (digamma / 2) : ℝ) : ℂ)))) := by
    simpa [mcRespFourier_def] using
      hexp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hst)
  simpa using h1.sub h2

private lemma tendsto_twoTimeResp_metaSchrodinger_general {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    {ι : Type*} {l : Filter ι} {t s : ι → ℝ} (hs : Tendsto s l atTop)
    (hy : 1 < y) (hts : Tendsto (fun i => t i / s i) l (𝓝 y)) {r : ℝ} (hr : 0 < r)
    (k : Fin d → ℝ) :
    Tendsto (fun i => twoTimeResp (preferredBias d v) g (t i) (s i)
        (msScaleQ (r * (t i - s i)) k)) l
      (𝓝 (Complex.exp (-2 * Complex.I * ((v * (r⁻¹ * k 0) : ℝ) : ℂ) -
          ((r⁻¹ * perpNormSq k : ℝ) : ℂ)) * (((y⁻¹ ^ (digamma / 2) : ℝ) : ℂ)))) := by
  have hτ := tendsto_sub_atTop_of_ratio hs hy hts
  have hrτ := hτ.const_mul_atTop hr
  have hre : Tendsto (fun i => dispOmegaSymm (msScaleQ (r * (t i - s i)) k) * (t i - s i)) l
      (𝓝 (r⁻¹ * perpNormSq k)) :=
    ((tendsto_dispOmegaSymm_mul_metaSchrodinger hrτ k).const_mul r⁻¹).congr'
      ((hrτ.eventually_gt_atTop 0).mono fun i _ => by field_simp [hr.ne'])
  have hq0 : Tendsto (fun i => (t i - s i) * msScaleQ (r * (t i - s i)) k 0) l
      (𝓝 (r⁻¹ * k 0)) := by
    have hz : ((0 : Fin d) : ℕ) = 0 := rfl
    exact tendsto_const_nhds.congr' ((hτ.eventually_gt_atTop 0).mono fun i hi => by
      simp only [msScaleQ_apply, hz, ↓reduceIte]; field_simp [hr.ne', hi.ne'])
  have him := tendsto_sin_q0_mul_tau hτ hq0
  have hexp_arg : Tendsto (fun i => -dispOmega (preferredBias d v)
      (msScaleQ (r * (t i - s i)) k) * ((t i - s i : ℝ) : ℂ)) l
      (𝓝 (-2 * Complex.I * ((v * (r⁻¹ * k 0) : ℝ) : ℂ) - ((r⁻¹ * perpNormSq k : ℝ) : ℂ))) := by
    have heq : (fun i => -dispOmega (preferredBias d v) (msScaleQ (r * (t i - s i)) k) *
          ((t i - s i : ℝ) : ℂ)) =
        fun i => -2 * Complex.I *
            ((v * (Real.sin (msScaleQ (r * (t i - s i)) k 0) * (t i - s i)) : ℝ) : ℂ) -
          ((dispOmegaSymm (msScaleQ (r * (t i - s i)) k) * (t i - s i) : ℝ) : ℂ) := by
      ext i; rw [dispOmega_preferredBias]; push_cast; ring
    rw [heq]
    have h1 : Tendsto (fun i => 2 * Complex.I *
        ((v * (Real.sin (msScaleQ (r * (t i - s i)) k 0) * (t i - s i)) : ℝ) : ℂ)) l
        (𝓝 (2 * Complex.I * ((v * (r⁻¹ * k 0) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul him))
    simpa [neg_mul] using h1.neg.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hre)
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hsqrt := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sqrt_g_ratio hg_pos hgInf hg_lim hs hy hts)
  simpa [twoTimeResp_def] using hexp.mul hsqrt

/-- Meta-Schrödinger response limit (eq. (21), `gl:R-msch`) with $\tau = y s - s$. -/
theorem tendsto_twoTimeResp_metaSchrodinger_tau {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hy : 1 < y)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (k : Fin d → ℝ) :
    Tendsto (fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s (msScaleQ (y * s - s) k))
      atTop (𝓝 (msRespFourier v digamma y 1 ((y - 1)⁻¹ * k 0) ((y - 1)⁻¹ * perpNormSq k))) := by
  have hts : Tendsto (fun s : ℝ => (y * s) / s) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by field_simp [hs.ne'])
  have hlim := tendsto_twoTimeResp_metaSchrodinger_general v hg_pos hgInf hg_lim tendsto_id hy hts
    zero_lt_one k
  simp only [one_mul, inv_one] at hlim
  refine hlim.trans_eq ?_
  rw [msRespFourier_def, one_div,
    show v * ((y - 1)⁻¹ * k 0) * (y - 1) = v * k 0 by field_simp [(by linarith : y - 1 ≠ 0)],
    show (y - 1)⁻¹ * perpNormSq k * (y - 1) = perpNormSq k by
      field_simp [(by linarith : y - 1 ≠ 0)]]

/-- Meta-Schrödinger response limit (eq. (21), `gl:R-msch`) with $q_0 = s^{-1} k_0$,
$q_a = s^{-1/2} k_a$. -/
theorem tendsto_twoTimeResp_metaSchrodinger_s {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hy : 1 < y)
    (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf)) (k : Fin d → ℝ) :
    Tendsto (fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s (msScaleQ s k))
      atTop (𝓝 (msRespFourier v digamma y 1 (k 0) (perpNormSq k))) := by
  have hts : Tendsto (fun s : ℝ => (y * s) / s) atTop (𝓝 y) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => by field_simp [hs.ne'])
  have hlim := tendsto_twoTimeResp_metaSchrodinger_general v hg_pos hgInf hg_lim tendsto_id hy hts
    (show 0 < (y - 1)⁻¹ by positivity) k
  have heq : (fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s (msScaleQ s k)) =
      fun s : ℝ => twoTimeResp (preferredBias d v) g (y * s) s
        (msScaleQ ((y - 1)⁻¹ * (y * s - s)) k) := by
    ext s; congr 2
    rw [show (y - 1)⁻¹ * (y * s - s) = s by field_simp [(by linarith : y - 1 ≠ 0)]]
  rw [heq]; refine hlim.trans_eq ?_
  rw [inv_inv, msRespFourier_def, one_div]; congr 2; ring_nf

/-- General ratio form of the meta-Schrödinger response limit (`eq:21`) for sequences. -/
theorem tendsto_twoTimeResp_metaSchrodinger_seq {d : ℕ} [NeZero d] {g : ℝ → ℝ}
    {digamma gInf : ℝ} (v : ℝ) {y : ℝ} (hg_pos : ∀ t : ℝ, 0 ≤ t → 0 < g t) (hgInf : 0 < gInf)
    (hg_lim : Tendsto (fun t : ℝ => t ^ (-digamma) * g t) atTop (𝓝 gInf))
    {t s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hy : 1 < y)
    (hts : Tendsto (fun n => t n / s n) atTop (𝓝 y)) (k : Fin d → ℝ) :
    Tendsto (fun n => twoTimeResp (preferredBias d v) g (t n) (s n) (msScaleQ (t n - s n) k) -
      msRespFourier v digamma (t n) (s n) (msScaleQ (t n - s n) k 0)
        (perpNormSq (msScaleQ (t n - s n) k))) atTop (𝓝 0) := by
  have h1 := tendsto_twoTimeResp_metaSchrodinger_general v hg_pos hgInf hg_lim hs hy hts
    zero_lt_one k
  simp only [one_mul, inv_one] at h1
  have hτ := tendsto_sub_atTop_of_ratio hs hy hts
  have h2 : Tendsto (fun n => msRespFourier v digamma (t n) (s n)
      (msScaleQ (t n - s n) k 0) (perpNormSq (msScaleQ (t n - s n) k))) atTop
      (𝓝 (Complex.exp (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ) - ((perpNormSq k : ℝ) : ℂ)) *
        (((y⁻¹ ^ (digamma / 2) : ℝ) : ℂ)))) := by
    have hst : Tendsto (fun n => (s n / t n) ^ (digamma / 2)) atTop (𝓝 (y⁻¹ ^ (digamma / 2))) :=
      (Real.continuousAt_rpow_const y⁻¹ (digamma / 2) (Or.inl (by positivity))).tendsto.comp
        (by simpa [inv_div] using hts.inv₀ (by linarith))
    have hconst : ∀ᶠ n in atTop,
        msRespFourier v digamma (t n) (s n) (msScaleQ (t n - s n) k 0)
          (perpNormSq (msScaleQ (t n - s n) k)) =
        Complex.exp (-2 * Complex.I * ((v * k 0 : ℝ) : ℂ) - ((perpNormSq k : ℝ) : ℂ)) *
          (((s n / t n) ^ (digamma / 2) : ℝ) : ℂ) :=
      (hτ.eventually_gt_atTop 0).mono fun n hn => by
        have hz : ((0 : Fin d) : ℕ) = 0 := rfl
        rw [msRespFourier_def, msScaleQ_apply]; simp only [hz, ↓reduceIte]
        have hp : perpNormSq (msScaleQ (t n - s n) k) * (t n - s n) = perpNormSq k := by
          rw [perpNormSq_def, perpNormSq_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [msScaleQ_apply]; split_ifs
          · simp
          · rw [mul_pow, ← Real.rpow_natCast ((t n - s n) ^ (-1 / 2 : ℝ)) 2,
              ← Real.rpow_mul hn.le, show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
              Real.rpow_neg_one]
            field_simp [hn.ne']
        rw [show v * ((t n - s n)⁻¹ * k 0) * (t n - s n) = v * k 0 by field_simp [hn.ne'], hp]
    exact (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hst)).congr'
        (hconst.mono fun _ h => h.symm)
  simpa using h1.sub h2

end ResponseScalingLimits

end Papers.arxiv_2305_18155

end
