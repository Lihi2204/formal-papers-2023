module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.EulerProfile
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.LeftRightLim
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak Self-Similar Euler Solutions, Proposition 1, and Rankine–Hugoniot Jump Conditions

Formalizes Section 3.2.1 ("Jump Conditions", `\eqref{weak2}`, Proposition 1, and `\eqref{jump}`) of
Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`):
* Weak self-similar Euler solutions $(\theta, V, P)$ on $(\xi_0, \infty)$ (specialized to
  $\xi_0 = 0$ in Section 3 and general $\xi_0 \in \mathbb{R}$ in Section 4) of regularity class
  $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ (strictly generalizing global
  $W^{1,1}((\xi_0, \infty))$ so that nontrivial continuous solutions `\eqref{sol-eul}` and
  `\eqref{sol-con}` are included),
  $V \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$, and
  $P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$.
* Reusable weak-derivative constructors on open half-lines
  (`hasWeakLineDerivOn_openHalfLine_of_hasDerivAt`,
  `hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt`).
* **Proposition 1** (`proposition_1_weak_euler_balance` and `weak_euler_balance_on_interval`):
  satisfaction of the integral balance equations `\eqref{weak2}` on every interval
  $(a, b) \subset (\xi_0, \infty)$.
* Derivation of the four one-sided jump equations at $\xi = \sigma \in (\xi_0, \infty)$
  (lines 207–212), continuity of $\theta$ ($\theta_+ - \theta_- = 0$), and the reduced
  Rankine–Hugoniot jump conditions `\eqref{jump}` ($[P] = 0$, $[\theta V] = 0$,
  $[\theta^2 - \xi \theta \theta'] = 0$).
* Proof that when $\theta(\sigma) \neq 0$, $P$, $V$, and $\left(\frac{\theta^2}{2}\right)'$ are
  all continuous at $\sigma$, so a genuine slip discontinuity at $\sigma \neq 0$ requires
  $\theta(\sigma) = 0$ (line 224).

## Main declarations

* `openHalfLine`, `tendsto_nhdsLT_leftLim_of_Ioi`, `tendsto_nhdsGT_rightLim_of_Ioi`,
  `hasWeakLineDerivOn_openHalfLine_of_hasDerivAt`,
  `hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt`,
  `weak_balance_of_hasWeakLineDerivOn`: one-sided limit existence for $BV((\xi_0, \infty))$
  functions, weak-derivative constructors, and distributional one-sided Fundamental Theorem of
  Calculus.
* `IsWeakSelfSimilarEulerOn`, `weak_euler_balance_on_interval`,
  `proposition_1_weak_euler_balance`: weak solution structure and **Proposition 1**
  (`\eqref{weak2}`).
* `HasEulerJumpConditionsAt`, `hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn`,
  `continuous_at_jump_of_stream_ne_zero`,
  `HasEulerJumpConditionsAt.rightLim_deriv_half_sq_eq_leftLim`: Rankine–Hugoniot jump conditions
  `\eqref{jump}` and continuity consequences.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 3.2.1
  (`\eqref{weak2}`, Proposition 1, `\eqref{jump}`, lines 186–225).

## Formalization Notes

See `README.md#formalization-notes` for the $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$
generalization of the regularity class in Proposition 1, Theorem 1, and Theorem 2.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Distributional one-sided integral balance and $BV$ one-sided limits -/

/-- Open half-line $(\xi_0, \infty)$ as an open set in $\mathbb{R}$ for Sobolev and distributional
derivatives. -/
def openHalfLine (ξ₀ : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioi ξ₀, isOpen_Ioi⟩

@[simp, grind =]
theorem coe_openHalfLine (ξ₀ : ℝ) :
    (openHalfLine ξ₀ : Set ℝ) = Ioi ξ₀ := by rfl

/-- If $f : \mathbb{R} \to \mathbb{R}$ has bounded variation on $(\xi_0, \infty)$, then at every
interior point $x > \xi_0$ its left limit along $\mathcal{N}[<] x$ exists and equals
`Function.leftLim f x`. -/
theorem tendsto_nhdsLT_leftLim_of_Ioi {ξ₀ : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ioi ξ₀)) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto f (𝓝[<] x) (𝓝 (Function.leftLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_left x
  have hnhds : 𝓝[Ioi ξ₀ ∩ Iio x] x = 𝓝[<] x :=
    nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx))
  rw [hnhds] at hl
  exact tendsto_leftLim_of_tendsto ⟨l, hl⟩

/-- If $f : \mathbb{R} \to \mathbb{R}$ has bounded variation on $(\xi_0, \infty)$, then at every
point $x \ge \xi_0$ (including the left endpoint $x = \xi_0$) its right limit along
$\mathcal{N}[>] x$ exists and equals `Function.rightLim f x`. -/
theorem tendsto_nhdsGT_rightLim_of_Ioi {ξ₀ : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Ioi ξ₀)) {x : ℝ} (hx : ξ₀ ≤ x) :
    Tendsto f (𝓝[>] x) (𝓝 (Function.rightLim f x)) := by
  obtain ⟨l, hl⟩ := hf.exists_tendsto_right x
  have hinter : Ioi ξ₀ ∩ Ioi x = Ioi x :=
    inter_eq_right.2 (Ioi_subset_Ioi hx)
  rw [hinter] at hl
  exact tendsto_rightLim_of_tendsto ⟨l, hl⟩

/-- If $F$ and $v$ agree almost everywhere on $(a', b')$, $a' < a < b'$, $F(x) \to L_1$ and
$v(x) \to L_2$ as $x \to a^-$, then $L_1 = L_2$. -/
private lemma eq_of_ae_eq_of_tendsto_nhdsLT {F v : ℝ → ℝ} {a' a b' L₁ L₂ : ℝ}
    (ha' : a' < a) (hb' : a < b')
    (hae : F =ᵐ[volume.restrict (Ioo a' b')] v)
    (hF : Tendsto F (𝓝[<] a) (𝓝 L₁))
    (hv : Tendsto v (𝓝[<] a) (𝓝 L₂)) :
    L₁ = L₂ := by
  have hbound : ∀ ε > (0 : ℝ), dist L₁ L₂ ≤ ε := by
    intro ε hε
    have hdist : Tendsto (fun x ↦ dist (F x) (v x)) (𝓝[<] a) (𝓝 (dist L₁ L₂)) :=
      hF.dist hv
    have hmem : {x : ℝ | dist (dist (F x) (v x)) (dist L₁ L₂) < ε} ∈ 𝓝[<] a :=
      hdist.eventually (Metric.ball_mem_nhds _ hε)
    rcases mem_nhdsLT_iff_exists_Ioo_subset.1 hmem with ⟨c, hca, hcsub⟩
    let c' := max a' c
    have hc'a : c' < a := max_lt ha' hca
    have hsub1 : Ioo c' a ⊆ Ioo a' b' := fun x hx ↦
      ⟨lt_of_le_of_lt (le_max_left a' c) hx.1, hx.2.trans hb'⟩
    have hsub2 : Ioo c' a ⊆ Ioo c a := fun x hx ↦
      ⟨lt_of_le_of_lt (le_max_right a' c) hx.1, hx.2⟩
    have hae' : F =ᵐ[volume.restrict (Ioo c' a)] v :=
      ae_restrict_of_ae_restrict_of_subset hsub1 hae
    have hne : (ae (volume.restrict (Ioo c' a))).NeBot :=
      ae_restrict_neBot.2 (by simp [hc'a])
    obtain ⟨x, hFx, hxI⟩ := (hae'.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hxS : dist (dist (F x) (v x)) (dist L₁ L₂) < ε := hcsub (hsub2 hxI)
    rw [hFx, dist_self, dist_comm, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hxS
    exact hxS.le
  by_contra hne
  have hpos : 0 < dist L₁ L₂ := dist_pos.2 hne
  linarith [hbound (dist L₁ L₂ / 2) (half_pos hpos)]

/-- If $F$ and $v$ agree almost everywhere on $(a', b')$, $a' < b < b'$, $F(x) \to L_1$ and
$v(x) \to L_2$ as $x \to b^+$, then $L_1 = L_2$. -/
private lemma eq_of_ae_eq_of_tendsto_nhdsGT {F v : ℝ → ℝ} {a' b b' L₁ L₂ : ℝ}
    (ha' : a' < b) (hb' : b < b')
    (hae : F =ᵐ[volume.restrict (Ioo a' b')] v)
    (hF : Tendsto F (𝓝[>] b) (𝓝 L₁))
    (hv : Tendsto v (𝓝[>] b) (𝓝 L₂)) :
    L₁ = L₂ := by
  have hbound : ∀ ε > (0 : ℝ), dist L₁ L₂ ≤ ε := by
    intro ε hε
    have hdist : Tendsto (fun x ↦ dist (F x) (v x)) (𝓝[>] b) (𝓝 (dist L₁ L₂)) :=
      hF.dist hv
    have hmem : {x : ℝ | dist (dist (F x) (v x)) (dist L₁ L₂) < ε} ∈ 𝓝[>] b :=
      hdist.eventually (Metric.ball_mem_nhds _ hε)
    rcases mem_nhdsGT_iff_exists_Ioo_subset.1 hmem with ⟨d, hbd, hdsub⟩
    let d' := min b' d
    have hbd' : b < d' := lt_min hb' hbd
    have hsub1 : Ioo b d' ⊆ Ioo a' b' := fun x hx ↦
      ⟨ha'.trans hx.1, lt_of_lt_of_le hx.2 (min_le_left b' d)⟩
    have hsub2 : Ioo b d' ⊆ Ioo b d := fun x hx ↦
      ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right b' d)⟩
    have hae' : F =ᵐ[volume.restrict (Ioo b d')] v :=
      ae_restrict_of_ae_restrict_of_subset hsub1 hae
    have hne : (ae (volume.restrict (Ioo b d'))).NeBot :=
      ae_restrict_neBot.2 (by simp [hbd'])
    obtain ⟨x, hFx, hxI⟩ := (hae'.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hxS : dist (dist (F x) (v x)) (dist L₁ L₂) < ε := hdsub (hsub2 hxI)
    rw [hFx, dist_self, dist_comm, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hxS
    exact hxS.le
  by_contra hne
  have hpos : 0 < dist L₁ L₂ := dist_pos.2 hne
  linarith [hbound (dist L₁ L₂ / 2) (half_pos hpos)]

/-- **Distributional one-sided integral balance theorem.** If $F : \mathbb{R} \to \mathbb{R}$ has
weak derivative $g$ on $(\xi_0, \infty)$ (`TauCeti.HasWeakLineDerivOn`) and possesses a left limit
at $a \in (\xi_0, \infty)$ and a right limit at $b \in [a, \infty)$, then
$$F(b+) - F(a-) = \int_a^b g(\zeta)\,d\zeta.$$ -/
theorem weak_balance_of_hasWeakLineDerivOn {ξ₀ : ℝ} {F g : ℝ → ℝ}
    (hF : TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀) F g 1)
    {a b : ℝ} (ha : ξ₀ < a) (hab : a ≤ b)
    (hleft : ∃ lL, Tendsto F (𝓝[<] a) (𝓝 lL))
    (hright : ∃ lR, Tendsto F (𝓝[>] b) (𝓝 lR)) :
    Function.rightLim F b - Function.leftLim F a = ∫ ζ in a..b, g ζ := by
  let a' := (ξ₀ + a) / 2
  let b' := b + 1
  have hξa' : ξ₀ < a' := by dsimp [a']; linarith
  have ha'a : a' < a := by dsimp [a']; linarith
  have hbb' : b < b' := by dsimp [b']; linarith
  have hsub : (⟨Ioo a' b', isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ openHalfLine ξ₀ :=
    fun x hx ↦ hξa'.trans hx.1
  have hF_sub : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a' b', isOpen_Ioo⟩ F g 1 :=
    hF.mono hsub
  have hu'_loc : LocallyIntegrableOn g (Ioi ξ₀) volume := hF.locallyIntegrableOn_deriv
  have hK_sub : Icc a' b' ⊆ Ioi ξ₀ := fun x hx ↦ hξa'.trans_le hx.1
  have hu' : IntegrableOn g (Ioo a' b') volume :=
    (hu'_loc.integrableOn_compact_subset hK_sub isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨v, hv, hae⟩ := hF_sub.exists_continuousOn_ae_eq hu'
  have ha_mem : a ∈ Icc a' b' := ⟨ha'a.le, hab.trans hbb'.le⟩
  have hb_mem : b ∈ Icc a' b' := ⟨(ha'a.trans_le hab).le, hbb'.le⟩
  have hint_eq := hF_sub.integral_eq_sub hu' hv hae ha_mem hb_mem
  have hv_cont_a : ContinuousAt v a :=
    hv.continuousAt (Icc_mem_nhds ha'a (hab.trans_lt hbb'))
  have hv_cont_b : ContinuousAt v b :=
    hv.continuousAt (Icc_mem_nhds (ha'a.trans_le hab) hbb')
  have hL_eq : Function.leftLim F a = v a :=
    eq_of_ae_eq_of_tendsto_nhdsLT ha'a (hab.trans_lt hbb') hae
      (tendsto_leftLim_of_tendsto hleft) (hv_cont_a.tendsto.mono_left nhdsWithin_le_nhds)
  have hR_eq : Function.rightLim F b = v b :=
    eq_of_ae_eq_of_tendsto_nhdsGT (ha'a.trans_le hab) hbb' hae
      (tendsto_rightLim_of_tendsto hright) (hv_cont_b.tendsto.mono_left nhdsWithin_le_nhds)
  linarith

/-- A differentiable function $f$ on $(\xi_0, \infty)$ with pointwise derivative $g$ and locally
integrable $f, g$ has weak derivative $g$ on $(\xi_0, \infty)$. -/
theorem hasWeakLineDerivOn_openHalfLine_of_hasDerivAt {ξ₀ : ℝ} {f g : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f (Ioi ξ₀) volume)
    (hg_loc : LocallyIntegrableOn g (Ioi ξ₀) volume)
    (hderiv : ∀ x ∈ Ioi ξ₀, HasDerivAt f (g x) x) :
    TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀) f g 1 := by
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hf_loc hg_loc fun x hx ↦ ?_
  simpa using (hderiv x hx).hasFDerivAt.hasLineDerivAt 1

/-- A continuous function $f$ on $(\xi_0, \infty)$ that has pointwise derivative $g$ on
$(\xi_0, \sigma)$ and on $(\sigma, \infty)$ for some $\sigma > \xi_0$, with $g$ locally integrable
on $(\xi_0, \infty)$, has weak derivative $g$ on $(\xi_0, \infty)$ (boundary terms at $\sigma$
cancel by continuity of $f$). -/
theorem hasWeakLineDerivOn_openHalfLine_of_piecewise_hasDerivAt {ξ₀ σ : ℝ} {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi ξ₀))
    (hg_loc : LocallyIntegrableOn g (Ioi ξ₀) volume)
    (hσ : ξ₀ < σ)
    (hL : ∀ x ∈ Ioo ξ₀ σ, HasDerivAt f (g x) x)
    (hR : ∀ x ∈ Ioi σ, HasDerivAt f (g x) x) :
    TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀) f g 1 := by
  have hftc : ∀ t ∈ Ioi ξ₀, f t = f σ + ∫ s in σ..t, g s := by
    intro t ht
    rcases lt_trichotomy t σ with hlt | rfl | hgt
    · have hsub : Icc t σ ⊆ Ioi ξ₀ := fun x hx ↦ lt_of_lt_of_le ht hx.1
      have hint : IntervalIntegrable g volume t σ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2
          (hg_loc.integrableOn_compact_subset hsub isCompact_Icc)
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (hf_cont.mono hsub) (fun x hx ↦ hL x ⟨ht.trans hx.1, hx.2⟩) hint
      rw [intervalIntegral.integral_symm t σ, hval]
      ring
    · simp
    · have hsub : Icc σ t ⊆ Ioi ξ₀ := fun x hx ↦ lt_of_lt_of_le hσ hx.1
      have hint : IntervalIntegrable g volume σ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).2
          (hg_loc.integrableOn_compact_subset hsub isCompact_Icc)
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
        (hf_cont.mono hsub) (fun x hx ↦ hR x hx.1) hint
      linarith
  have hf_loc : LocallyIntegrableOn f (Ioi ξ₀) volume :=
    hf_cont.locallyIntegrableOn isOpen_Ioi.measurableSet
  rw [TauCeti.hasWeakLineDerivOn_iff hf_loc hg_loc]
  intro φ hφ_smooth hφ_supp hφ_sub
  have hex : ∃ a b : ℝ, ξ₀ < a ∧ a < σ ∧ σ < b ∧ tsupport φ ⊆ Ioo a b := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨m, hm_mem, hm_le⟩ := hφ_supp.exists_isMinOn hne continuousOn_id
      obtain ⟨M, _, hM_ge⟩ := hφ_supp.exists_isMaxOn hne continuousOn_id
      have hm_gt : ξ₀ < m := hφ_sub hm_mem
      refine ⟨(ξ₀ + min m σ) / 2, max M σ + 1, by linarith [lt_min hm_gt hσ],
        by linarith [min_le_right m σ, lt_min hm_gt hσ], by linarith [le_max_right M σ], ?_⟩
      intro x hx
      refine ⟨?_, ?_⟩
      · have hxm : m ≤ x := hm_le hx
        linarith [min_le_left m σ, lt_min hm_gt hσ]
      · have hxM : x ≤ M := hM_ge hx
        linarith [le_max_left M σ]
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨(ξ₀ + σ) / 2, σ + 1, by linarith, by linarith, by linarith, ?_⟩
      simp [hne]
  rcases hex with ⟨a, b, hξa, haσ, hσb, htsupp_sub⟩
  have hsub_oi : Ioo a b ⊆ Ioi ξ₀ := fun x hx ↦ hξa.trans hx.1
  have h1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ s in σ..t, g s) g 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral (hg_loc.mono_set hsub_oi) ⟨haσ, hσb⟩
  have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ f σ + ∫ s in σ..t, g s) g 1 := by
    have hadd := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := (1 : ℝ)) (f σ)).add h1
    simpa [Pi.add_def] using hadd
  have hae : (fun t ↦ f σ + ∫ s in σ..t, g s) =ᵐ[volume.restrict (Ioo a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hftc t (hsub_oi ht)).symm
  have hf_sub : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 :=
    h2.congr_ae hae
  exact (TauCeti.hasWeakLineDerivOn_iff hf_sub.locallyIntegrableOn
    hf_sub.locallyIntegrableOn_deriv).1 hf_sub φ hφ_smooth hφ_supp htsupp_sub

/-! ### 2. Weak self-similar Euler solutions and Proposition 1 (`\eqref{weak2}`) -/

/-- A weak self-similar solution $(\theta, V, P, U)$ of the stationary Euler system
`\eqref{theta-eq}`–`\eqref{p-eq}` on $(\xi_0, \infty)$ of regularity class
$\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ (with weak derivative $\theta' = -U$,
strictly generalizing global $W^{1,1}((\xi_0, \infty))$),
$V \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$, and
$P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$ (Section 3.2.1, lines 187–200, and
Section 4.2, lines 333–335). -/
structure IsWeakSelfSimilarEulerOn (ξ₀ : ℝ) (θ V P U : ℝ → ℝ) : Prop where
  /-- Continuity of the 1D $W^{1,1}_{\mathrm{loc}}$ stream function $\theta$ on
  $(\xi_0, \infty)$. -/
  continuousOn_theta : ContinuousOn θ (Ioi ξ₀)
  /-- Local $L^1$ integrability of $\theta$ on $(\xi_0, \infty)$. -/
  locallyIntegrableOn_theta : LocallyIntegrableOn θ (Ioi ξ₀) volume
  /-- Local $L^1$ integrability of $U = -\theta'$ on $(\xi_0, \infty)$. -/
  locallyIntegrableOn_u : LocallyIntegrableOn U (Ioi ξ₀) volume
  /-- Distributional derivative $\theta' = -U$ on $(\xi_0, \infty)$ (`\eqref{ssform}`d). -/
  weakDeriv_theta : TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀) θ (-U) 1
  /-- Bounded variation of swirl $V \in BV((\xi_0, \infty))$. -/
  bv_swirl : BoundedVariationOn V (Ioi ξ₀)
  /-- Essential boundedness of swirl $V \in L^\infty((\xi_0, \infty))$. -/
  memLp_top_swirl : MemLp V ⊤ (volume.restrict (Ioi ξ₀))
  /-- Bounded variation of pressure $P \in BV((\xi_0, \infty))$. -/
  bv_pressure : BoundedVariationOn P (Ioi ξ₀)
  /-- Essential boundedness of pressure $P \in L^\infty((\xi_0, \infty))$. -/
  memLp_top_pressure : MemLp P ⊤ (volume.restrict (Ioi ξ₀))
  /-- Distributional energy/pressure equation
  $\left[\frac{\theta^2}{2} + (1+\xi^2)P\right]' = -\xi V^2$ (`\eqref{theta-eq}`). -/
  weakDeriv_energy :
    TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀)
      (selfSimilarEnergyBracket θ P) (fun ζ ↦ -ζ * (V ζ) ^ 2) 1
  /-- Distributional swirl conservation equation $(\theta V)' = -U V$ (`\eqref{v-eq}` combined with
  $\theta' = -U$). -/
  weakDeriv_swirl :
    TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀)
      (fun ξ ↦ θ ξ * V ξ) (fun ξ ↦ -U ξ * V ξ) 1
  /-- Distributional axial momentum equation
  $\left[\theta^2 - \xi \left(\frac{\theta^2}{2}\right)' + P\right]' = 0$ (`\eqref{p-eq}`). -/
  weakDeriv_momentum :
    TauCeti.HasWeakLineDerivOn volume (openHalfLine ξ₀)
      (selfSimilarMomentumFlux θ P) 0 1
  /-- Existence of one-sided limits of $\left(\frac{\theta^2}{2}\right)'$ along $(\xi_0, \infty)$
  (ensuring well-defined traces in `\eqref{weak2}`c and `\eqref{jump}`c). -/
  exists_limits_half_sq_deriv :
    ∀ x ∈ Ioi ξ₀,
      (∃ lL, Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[<] x) (𝓝 lL)) ∧
      (∃ lR, Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] x) (𝓝 lR))

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, the left limit of $\theta$ at any
$x > \xi_0$ equals $\theta(x)$. -/
theorem IsWeakSelfSimilarEulerOn.leftLim_theta {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Function.leftLim θ x = θ x := by
  have hcont : ContinuousAt θ x := h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)
  exact leftLim_eq_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, the right limit of $\theta$ at any
$x > \xi_0$ equals $\theta(x)$. -/
theorem IsWeakSelfSimilarEulerOn.rightLim_theta {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Function.rightLim θ x = θ x := by
  have hcont : ContinuousAt θ x := h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)
  exact rightLim_eq_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, `selfSimilarEnergyBracket θ P`
converges from the left at every $x > \xi_0$ to
$\frac{\theta(x)^2}{2} + (1+x^2) P(x-)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsLT_energyBracket {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (selfSimilarEnergyBracket θ P) (𝓝[<] x)
      (𝓝 ((θ x) ^ 2 / 2 + (1 + x ^ 2) * Function.leftLim P x)) := by
  have hfun : selfSimilarEnergyBracket θ P =
      fun ξ ↦ (θ ξ) ^ 2 / 2 + (1 + ξ ^ 2) * P ξ := by
    ext ξ; exact selfSimilarEnergyBracket_apply θ P ξ
  rw [hfun]
  have hθ : Tendsto θ (𝓝[<] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hP : Tendsto P (𝓝[<] x) (𝓝 (Function.leftLim P x)) :=
    tendsto_nhdsLT_leftLim_of_Ioi h.bv_pressure hx
  have hid : Tendsto (fun ξ : ℝ ↦ 1 + ξ ^ 2) (𝓝[<] x) (𝓝 (1 + x ^ 2)) :=
    (continuous_const.add (continuous_pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((hθ.pow 2).div_const 2).add (hid.mul hP)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, `selfSimilarEnergyBracket θ P`
converges from the right at every $x > \xi_0$ to
$\frac{\theta(x)^2}{2} + (1+x^2) P(x+)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsGT_energyBracket {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (selfSimilarEnergyBracket θ P) (𝓝[>] x)
      (𝓝 ((θ x) ^ 2 / 2 + (1 + x ^ 2) * Function.rightLim P x)) := by
  have hfun : selfSimilarEnergyBracket θ P =
      fun ξ ↦ (θ ξ) ^ 2 / 2 + (1 + ξ ^ 2) * P ξ := by
    ext ξ; exact selfSimilarEnergyBracket_apply θ P ξ
  rw [hfun]
  have hθ : Tendsto θ (𝓝[>] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hP : Tendsto P (𝓝[>] x) (𝓝 (Function.rightLim P x)) :=
    tendsto_nhdsGT_rightLim_of_Ioi h.bv_pressure hx.le
  have hid : Tendsto (fun ξ : ℝ ↦ 1 + ξ ^ 2) (𝓝[>] x) (𝓝 (1 + x ^ 2)) :=
    (continuous_const.add (continuous_pow 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((hθ.pow 2).div_const 2).add (hid.mul hP)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, $\theta(\xi) V(\xi)$ converges from
the left at every $x > \xi_0$ to $\theta(x) V(x-)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsLT_theta_mul_swirl {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (fun ξ ↦ θ ξ * V ξ) (𝓝[<] x)
      (𝓝 (θ x * Function.leftLim V x)) := by
  have hθ : Tendsto θ (𝓝[<] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact hθ.mul (tendsto_nhdsLT_leftLim_of_Ioi h.bv_swirl hx)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, $\theta(\xi) V(\xi)$ converges from
the right at every $x > \xi_0$ to $\theta(x) V(x+)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsGT_theta_mul_swirl {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (fun ξ ↦ θ ξ * V ξ) (𝓝[>] x)
      (𝓝 (θ x * Function.rightLim V x)) := by
  have hθ : Tendsto θ (𝓝[>] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact hθ.mul (tendsto_nhdsGT_rightLim_of_Ioi h.bv_swirl hx.le)

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, `selfSimilarMomentumFlux θ P`
converges from the left at every $x > \xi_0$ to
$\theta(x)^2 - x \left(\frac{\theta^2}{2}\right)'(x-) + P(x-)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsLT_momentumFlux {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (selfSimilarMomentumFlux θ P) (𝓝[<] x)
      (𝓝 ((θ x) ^ 2 - x * Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) x +
        Function.leftLim P x)) := by
  have hfun : selfSimilarMomentumFlux θ P =
      fun ξ ↦ (θ ξ) ^ 2 - ξ * deriv (fun s ↦ (θ s) ^ 2 / 2) ξ + P ξ := by
    ext ξ; exact selfSimilarMomentumFlux_apply θ P ξ
  rw [hfun]
  have hθ : Tendsto θ (𝓝[<] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hd : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[<] x)
      (𝓝 (Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) x)) :=
    tendsto_leftLim_of_tendsto (h.exists_limits_half_sq_deriv x hx).1
  have hP : Tendsto P (𝓝[<] x) (𝓝 (Function.leftLim P x)) :=
    tendsto_nhdsLT_leftLim_of_Ioi h.bv_pressure hx
  have hid : Tendsto (fun ξ : ℝ ↦ ξ) (𝓝[<] x) (𝓝 x) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((hθ.pow 2).sub (hid.mul hd)).add hP

/-- For a weak self-similar Euler solution on $(\xi_0, \infty)$, `selfSimilarMomentumFlux θ P`
converges from the right at every $x > \xi_0$ to
$\theta(x)^2 - x \left(\frac{\theta^2}{2}\right)'(x+) + P(x+)$. -/
theorem IsWeakSelfSimilarEulerOn.tendsto_nhdsGT_momentumFlux {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {x : ℝ} (hx : ξ₀ < x) :
    Tendsto (selfSimilarMomentumFlux θ P) (𝓝[>] x)
      (𝓝 ((θ x) ^ 2 - x * Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) x +
        Function.rightLim P x)) := by
  have hfun : selfSimilarMomentumFlux θ P =
      fun ξ ↦ (θ ξ) ^ 2 - ξ * deriv (fun s ↦ (θ s) ^ 2 / 2) ξ + P ξ := by
    ext ξ; exact selfSimilarMomentumFlux_apply θ P ξ
  rw [hfun]
  have hθ : Tendsto θ (𝓝[>] x) (𝓝 (θ x)) :=
    (h.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hd : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] x)
      (𝓝 (Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) x)) :=
    tendsto_rightLim_of_tendsto (h.exists_limits_half_sq_deriv x hx).2
  have hP : Tendsto P (𝓝[>] x) (𝓝 (Function.rightLim P x)) :=
    tendsto_nhdsGT_rightLim_of_Ioi h.bv_pressure hx.le
  have hid : Tendsto (fun ξ : ℝ ↦ ξ) (𝓝[>] x) (𝓝 x) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ((hθ.pow 2).sub (hid.mul hd)).add hP

/-- **Proposition 1** (`\eqref{weak2}`, Section 3.2.1, lines 198–200, proved for any domain
$(\xi_0, \infty)$ including $\xi_0 = 0$):
If $(\theta, V, P)$ is a weak solution of `\eqref{theta-eq}`–`\eqref{p-eq}` of class
$\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ (strictly generalizing global
$W^{1,1}((\xi_0, \infty))$), $V \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$,
and $P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$, then on every subinterval
$(a, b) \subset (\xi_0, \infty)$ ($\xi_0 < a \le b$):
$$\begin{aligned}
\left.\left(\frac{\theta^2(\xi)}{2} + (1+\xi^2)P(\xi)\right)\right|_{a-}^{b+}
  &= -\int_a^b \zeta V^2(\zeta)\,d\zeta, \\
\left.\left(\theta(\xi) V(\xi)\right)\right|_{a-}^{b+}
  &= -\int_a^b U(\xi) V(\xi)\,d\xi, \\
\left.\left(\theta^2 - \xi \left(\frac{\theta^2}{2}\right)' + P(\xi)\right)\right|_{a-}^{b+}
  &= 0, \\
\left.\theta(\xi)\right|_{a-}^{b+} &= -\int_a^b U(\xi)\,d\xi.
\end{aligned}$$ -/
theorem weak_euler_balance_on_interval {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {a b : ℝ} (ha : ξ₀ < a) (hab : a ≤ b) :
    (Function.rightLim (selfSimilarEnergyBracket θ P) b -
      Function.leftLim (selfSimilarEnergyBracket θ P) a =
      -∫ ζ in a..b, ζ * (V ζ) ^ 2) ∧
    (Function.rightLim (fun ξ ↦ θ ξ * V ξ) b -
      Function.leftLim (fun ξ ↦ θ ξ * V ξ) a =
      -∫ ξ in a..b, U ξ * V ξ) ∧
    (Function.rightLim (selfSimilarMomentumFlux θ P) b -
      Function.leftLim (selfSimilarMomentumFlux θ P) a = 0) ∧
    (Function.rightLim θ b - Function.leftLim θ a =
      -∫ ξ in a..b, U ξ) := by
  have hb : ξ₀ < b := ha.trans_le hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weak_balance_of_hasWeakLineDerivOn h.weakDeriv_energy ha hab
      ⟨_, h.tendsto_nhdsLT_energyBracket ha⟩ ⟨_, h.tendsto_nhdsGT_energyBracket hb⟩]
    simp only [neg_mul, intervalIntegral.integral_neg]
  · rw [weak_balance_of_hasWeakLineDerivOn h.weakDeriv_swirl ha hab
      ⟨_, h.tendsto_nhdsLT_theta_mul_swirl ha⟩ ⟨_, h.tendsto_nhdsGT_theta_mul_swirl hb⟩]
    simp only [neg_mul, intervalIntegral.integral_neg]
  · rw [weak_balance_of_hasWeakLineDerivOn h.weakDeriv_momentum ha hab
      ⟨_, h.tendsto_nhdsLT_momentumFlux ha⟩ ⟨_, h.tendsto_nhdsGT_momentumFlux hb⟩]
    simp
  · rw [weak_balance_of_hasWeakLineDerivOn h.weakDeriv_theta ha hab
      ⟨_, (h.continuousOn_theta.continuousAt
        (isOpen_Ioi.mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds⟩
      ⟨_, (h.continuousOn_theta.continuousAt
        (isOpen_Ioi.mem_nhds hb)).tendsto.mono_left nhdsWithin_le_nhds⟩]
    simp only [Pi.neg_apply, intervalIntegral.integral_neg]

/-- **Proposition 1** specialized to $\xi_0 = 0$ on $(0, \infty)$ (Section 3.2.1,
lines 198–200). -/
theorem proposition_1_weak_euler_balance {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn 0 θ V P U) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Function.rightLim (selfSimilarEnergyBracket θ P) b -
      Function.leftLim (selfSimilarEnergyBracket θ P) a =
      -∫ ζ in a..b, ζ * (V ζ) ^ 2) ∧
    (Function.rightLim (fun ξ ↦ θ ξ * V ξ) b -
      Function.leftLim (fun ξ ↦ θ ξ * V ξ) a =
      -∫ ξ in a..b, U ξ * V ξ) ∧
    (Function.rightLim (selfSimilarMomentumFlux θ P) b -
      Function.leftLim (selfSimilarMomentumFlux θ P) a = 0) ∧
    (Function.rightLim θ b - Function.leftLim θ a =
      -∫ ξ in a..b, U ξ) :=
  weak_euler_balance_on_interval h ha hab

/-! ### 3. Rankine–Hugoniot jump conditions (`\eqref{jump}`) -/

/-- The reduced Rankine–Hugoniot jump conditions `\eqref{jump}` at $\xi = \sigma$ (Section 3.2.1,
lines 216–223):
$$\begin{aligned}
[P]_\sigma &= P(\sigma+) - P(\sigma-) = 0, \\
[\theta V]_\sigma &= \theta(\sigma+) V(\sigma+) - \theta(\sigma-) V(\sigma-) = 0, \\
\left[\theta^2 - \xi \left(\frac{\theta^2}{2}\right)'\right]_\sigma &= 0,
\end{aligned}$$
together with continuity of $\theta$ at $\sigma$ ($\theta(\sigma+) - \theta(\sigma-) = 0$). -/
structure HasEulerJumpConditionsAt (θ V P : ℝ → ℝ) (σ : ℝ) : Prop where
  /-- Continuity of stream function $\theta_+ - \theta_- = 0$ across $\xi = \sigma$ (line 211). -/
  jump_theta : Function.rightLim θ σ - Function.leftLim θ σ = 0
  /-- Continuity of pressure $[P]_\sigma = P_+ - P_- = 0$ (`\eqref{jump}`a, line 219). -/
  jump_pressure : Function.rightLim P σ - Function.leftLim P σ = 0
  /-- Jump condition $[\theta V]_\sigma = \theta_+ V_+ - \theta_- V_- = 0$ (`\eqref{jump}`b,
  line 220). -/
  jump_theta_swirl :
    Function.rightLim θ σ * Function.rightLim V σ -
      Function.leftLim θ σ * Function.leftLim V σ = 0
  /-- Jump condition $\left[\theta^2 - \xi \left(\frac{\theta^2}{2}\right)'\right]_\sigma = 0$
  (`\eqref{jump}`c, line 221). -/
  jump_momentum :
    ((Function.rightLim θ σ) ^ 2 -
        σ * Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) -
      ((Function.leftLim θ σ) ^ 2 -
        σ * Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) = 0

/-- **Derivation of the Rankine–Hugoniot jump conditions `\eqref{jump}` from Proposition 1.**
Every weak self-similar Euler solution $(\theta, V, P, U)$ on $(\xi_0, \infty)$ satisfies the
unreduced jump equations (lines 207–212) and the reduced Rankine–Hugoniot jump conditions
`\eqref{jump}` at every $\sigma \in (\xi_0, \infty)$. -/
theorem hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsWeakSelfSimilarEulerOn ξ₀ θ V P U) {σ : ℝ} (hσ : ξ₀ < σ) :
    HasEulerJumpConditionsAt θ V P σ := by
  obtain ⟨h1, h2, h3, h4⟩ := weak_euler_balance_on_interval h hσ le_rfl
  simp only [intervalIntegral.integral_same, neg_zero] at h1 h2 h4
  have hθL : Function.leftLim θ σ = θ σ := h.leftLim_theta hσ
  have hθR : Function.rightLim θ σ = θ σ := h.rightLim_theta hσ
  have hEL : Function.leftLim (selfSimilarEnergyBracket θ P) σ =
      (θ σ) ^ 2 / 2 + (1 + σ ^ 2) * Function.leftLim P σ :=
    leftLim_eq_of_tendsto (h.tendsto_nhdsLT_energyBracket hσ)
  have hER : Function.rightLim (selfSimilarEnergyBracket θ P) σ =
      (θ σ) ^ 2 / 2 + (1 + σ ^ 2) * Function.rightLim P σ :=
    rightLim_eq_of_tendsto (h.tendsto_nhdsGT_energyBracket hσ)
  have hVL : Function.leftLim (fun ξ ↦ θ ξ * V ξ) σ =
      θ σ * Function.leftLim V σ :=
    leftLim_eq_of_tendsto (h.tendsto_nhdsLT_theta_mul_swirl hσ)
  have hVR : Function.rightLim (fun ξ ↦ θ ξ * V ξ) σ =
      θ σ * Function.rightLim V σ :=
    rightLim_eq_of_tendsto (h.tendsto_nhdsGT_theta_mul_swirl hσ)
  have hML : Function.leftLim (selfSimilarMomentumFlux θ P) σ =
      (θ σ) ^ 2 - σ * Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ +
        Function.leftLim P σ :=
    leftLim_eq_of_tendsto (h.tendsto_nhdsLT_momentumFlux hσ)
  have hMR : Function.rightLim (selfSimilarMomentumFlux θ P) σ =
      (θ σ) ^ 2 - σ * Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ +
        Function.rightLim P σ :=
    rightLim_eq_of_tendsto (h.tendsto_nhdsGT_momentumFlux hσ)
  rw [hEL, hER] at h1
  rw [hVL, hVR] at h2
  rw [hML, hMR] at h3
  have hpos : (1 + σ ^ 2 : ℝ) ≠ 0 := by positivity
  have hP_jump : Function.rightLim P σ - Function.leftLim P σ = 0 := by
    have hmul : (1 + σ ^ 2) * (Function.rightLim P σ - Function.leftLim P σ) = 0 := by
      linarith
    exact (mul_eq_zero.1 hmul).resolve_left hpos
  refine ⟨h4, hP_jump, ?_, ?_⟩
  · rw [hθR, hθL]; exact h2
  · rw [hθR, hθL]; linarith

/-- When $\theta(\sigma+) = \theta(\sigma-) \neq 0$ and $\sigma \neq 0$, the Rankine–Hugoniot jump
conditions `\eqref{jump}` force $P$, $V$, and $\left(\frac{\theta^2}{2}\right)'$ to have zero jump
at $\sigma$; thus a genuine slip discontinuity at $\sigma \neq 0$ requires $\theta(\sigma) = 0$
(Section 3.2.1, line 224). -/
theorem continuous_at_jump_of_stream_ne_zero {θ V P : ℝ → ℝ} {σ : ℝ}
    (hj : HasEulerJumpConditionsAt θ V P σ) (hσ : σ ≠ 0)
    (hθ : Function.rightLim θ σ ≠ 0) :
    Function.rightLim P σ = Function.leftLim P σ ∧
    Function.rightLim V σ = Function.leftLim V σ ∧
    Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ := by
  have hθ_eq : Function.rightLim θ σ = Function.leftLim θ σ :=
    sub_eq_zero.1 hj.jump_theta
  refine ⟨sub_eq_zero.1 hj.jump_pressure, ?_, ?_⟩
  · have hV := hj.jump_theta_swirl
    rw [← hθ_eq] at hV
    have hmul : Function.rightLim θ σ *
        (Function.rightLim V σ - Function.leftLim V σ) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hθ)
  · have hM := hj.jump_momentum
    rw [← hθ_eq] at hM
    have hmul : σ * (Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ -
        Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hσ)

/-- For $\sigma \neq 0$, the momentum jump condition `\eqref{jump}`c combined with continuity of
$\theta$ at $\sigma$ implies continuity of $\left(\frac{\theta^2}{2}\right)'$ across
$\xi = \sigma$. -/
theorem HasEulerJumpConditionsAt.rightLim_deriv_half_sq_eq_leftLim {θ V P : ℝ → ℝ} {σ : ℝ}
    (hj : HasEulerJumpConditionsAt θ V P σ) (hσ : σ ≠ 0) :
    Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ := by
  have hθ_eq : Function.rightLim θ σ = Function.leftLim θ σ :=
    sub_eq_zero.1 hj.jump_theta
  have hM := hj.jump_momentum
  rw [← hθ_eq] at hM
  have hmul : σ * (Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ -
      Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hσ)

end Papers.arxiv_2301_11090
end
