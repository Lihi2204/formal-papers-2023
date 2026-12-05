module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Finite-Time, Fast Finite-Time, and Practical Finite-Time Lyapunov Comparison Theorems

Under standard Lean axioms, this module formalizes the Lyapunov comparison theorems and explicit
settling-time / residual-set bounds for finite-time stability (FTS, Lemma 1), fast finite-time
stability (FFTS, Lemma 2), and practical finite-time stability (PFTS, Lemma 3) from Section II
of Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`), together with countable-singular-set
mean-value and right-isolation criteria needed for Hölder-continuous nonsmooth Lyapunov functions
and a genuine nonlinear ODE non-vacuity witness.

## Main declarations

* `Papers.arxiv_2306_08090.ftsSettlingTimeBound`,
  `Papers.arxiv_2306_08090.fftsSettlingTimeBound`,
  `Papers.arxiv_2306_08090.pftsResidualBound`,
  `Papers.arxiv_2306_08090.pftsSettlingTimeBound`:
  explicit settling-time and residual-set bounds for FTS, FFTS, and PFTS Lyapunov inequalities.
* `Papers.arxiv_2306_08090.countable_of_forall_right_isolated`,
  `Papers.arxiv_2306_08090.exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero`,
  `Papers.arxiv_2306_08090.exists_Ioo_ne_zero_of_second_deriv_ne_zero`:
  countability of right-isolated singular time sets along trajectories with nonzero first or
  second right derivatives.
* `Papers.arxiv_2306_08090.scalar_fts_of_hasDerivWithinAt_off_countable`,
  `Papers.arxiv_2306_08090.scalar_ffts_sublevel_of_hasDerivWithinAt_off_countable`,
  `Papers.arxiv_2306_08090.scalar_ffts_of_hasDerivWithinAt_off_countable`,
  `Papers.arxiv_2306_08090.scalar_pfts_of_hasDerivWithinAt_off_countable`,
  `Papers.arxiv_2306_08090.scalar_fts_sublevel_of_hasDerivWithinAt_off_countable`:
  scalar Lyapunov comparison theorems allowing a countable singular time set.
* `Papers.arxiv_2306_08090.IsPosDefOn`,
  `Papers.arxiv_2306_08090.lyapunov_fts`,
  `Papers.arxiv_2306_08090.lyapunov_ffts`,
  `Papers.arxiv_2306_08090.lyapunov_pfts`,
  `Papers.arxiv_2306_08090.benchmark_lyapunov_nonvacuous`:
  system-level FTS, FFTS, and PFTS theorems and closed-form nonlinear ODE witness.

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section II (`\label{lem:FTS}`, lines 108–150).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08090

open Set Filter Topology Real

/-! ### Right-isolated singular time sets -/

section RightIsolated

/-- Any subset `S ⊆ ℝ` each of whose points is isolated from the right is countable. -/
theorem countable_of_forall_right_isolated {S : Set ℝ}
    (hiso : ∀ t ∈ S, ∃ δ > 0, Disjoint (Ioo t (t + δ)) S) : S.Countable := by
  choose δ hδ_pos hdisj using hiso
  have hrat : ∀ q : S, ∃ r : ℚ, (q : ℝ) < r ∧ (r : ℝ) < (q : ℝ) + δ q.1 q.2 :=
    fun q => exists_rat_btwn (lt_add_of_pos_right (q : ℝ) (hδ_pos q.1 q.2))
  choose r hr_gt hr_lt using hrat
  refine Function.Injective.countable (f := r) fun q₁ q₂ heq => Subtype.ext ?_
  rcases lt_trichotomy (q₁ : ℝ) (q₂ : ℝ) with hlt | heq_val | hgt
  · exfalso
    have hmem : (q₂ : ℝ) ∈ Ioo (q₁ : ℝ) ((q₁ : ℝ) + δ q₁.1 q₁.2) :=
      ⟨hlt, by have h2 := hr_gt q₂; rw [← heq] at h2; exact h2.trans (hr_lt q₁)⟩
    exact Set.disjoint_left.1 (hdisj q₁.1 q₁.2) hmem q₂.2
  · exact heq_val
  · exfalso
    have hmem : (q₁ : ℝ) ∈ Ioo (q₂ : ℝ) ((q₂ : ℝ) + δ q₂.1 q₂.2) :=
      ⟨hgt, by have h1 := hr_gt q₁; rw [heq] at h1; exact h1.trans (hr_lt q₂)⟩
    exact Set.disjoint_left.1 (hdisj q₂.1 q₂.2) hmem q₁.2

/-- If `g : ℝ → E` vanishes at `t` and has nonzero right derivative `g' ≠ 0` at `t`, then
`g u ≠ 0` on `(t, t + δ)` for some `δ > 0`. -/
theorem exists_Ioo_ne_zero_of_hasDerivWithinAt_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {g' : E} {t : ℝ} (hg0 : g t = 0)
    (hd : HasDerivWithinAt g g' (Ici t) t) (hg' : g' ≠ 0) :
    ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), g u ≠ 0 := by
  have hpos : 0 < ‖g'‖ / 2 := half_pos (norm_pos_iff.2 hg')
  have hev : ∀ᶠ u in 𝓝[>] t, slope g t u ∈ Metric.ball g' (‖g'‖ / 2) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd.Ioi_of_Ici
      (Metric.ball_mem_nhds g' hpos)
  rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun u hu hgu => ?_⟩
  have hmem : u ∈ Metric.ball t δ ∩ Ioi t :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hu.1)]; linarith [hu.2], hu.1⟩
  have hsl : slope g t u = 0 := by simp [slope_def_module, hg0, hgu]
  have hlt : slope g t u ∈ Metric.ball g' (‖g'‖ / 2) := hball hmem
  rw [Metric.mem_ball, dist_eq_norm, hsl, zero_sub, norm_neg] at hlt
  linarith

end RightIsolated

/-! ### Settling-time bounds and countable-singular-set comparison theorems -/

section LyapunovStability

/-- Settling-time upper bound `V₀ ^ (1 - α) / (λ * (1 - α))` for finite-time stability. -/
noncomputable def ftsSettlingTimeBound (V₀ lam α : ℝ) : ℝ :=
  V₀ ^ (1 - α) / (lam * (1 - α))

/-- Settling-time upper bound `(1 / (λ₁ * (1 - α))) * ln ((λ₁ * V₀ ^ (1 - α) + λ₂) / λ₂)`
for fast finite-time stability. -/
noncomputable def fftsSettlingTimeBound (V₀ lam₁ lam₂ α : ℝ) : ℝ :=
  (1 / (lam₁ * (1 - α))) * Real.log ((lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂)

/-- Residual-set upper bound
`min (η / ((1 - θ₀) * λ₁)) ((η / ((1 - θ₀) * λ₂)) ^ (1 / α))`
for practical finite-time stability. -/
noncomputable def pftsResidualBound (lam₁ lam₂ α η θ₀ : ℝ) : ℝ :=
  min (η / ((1 - θ₀) * lam₁)) ((η / ((1 - θ₀) * lam₂)) ^ (1 / α))

/-- Settling-time upper bound for practical finite-time stability starting at `t₀`. -/
noncomputable def pftsSettlingTimeBound (t₀ V₀ lam₁ lam₂ α θ₀ : ℝ) : ℝ :=
  max
    (t₀ + (1 / (θ₀ * lam₁ * (1 - α))) *
      Real.log ((θ₀ * lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂))
    (t₀ + (1 / (lam₁ * (1 - α))) *
      Real.log ((lam₁ * V₀ ^ (1 - α) + θ₀ * lam₂) / (θ₀ * lam₂)))

/-- Definitional unfolding of `ftsSettlingTimeBound`. -/
theorem ftsSettlingTimeBound_def (V₀ lam α : ℝ) :
    ftsSettlingTimeBound V₀ lam α = V₀ ^ (1 - α) / (lam * (1 - α)) := by rfl

/-- Definitional unfolding of `fftsSettlingTimeBound`. -/
theorem fftsSettlingTimeBound_def (V₀ lam₁ lam₂ α : ℝ) :
    fftsSettlingTimeBound V₀ lam₁ lam₂ α =
      (1 / (lam₁ * (1 - α))) * Real.log ((lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂) := by rfl

/-- Definitional unfolding of `pftsResidualBound`. -/
theorem pftsResidualBound_def (lam₁ lam₂ α η θ₀ : ℝ) :
    pftsResidualBound lam₁ lam₂ α η θ₀ =
      min (η / ((1 - θ₀) * lam₁)) ((η / ((1 - θ₀) * lam₂)) ^ (1 / α)) := by rfl

/-- Definitional unfolding of `pftsSettlingTimeBound`. -/
theorem pftsSettlingTimeBound_def (t₀ V₀ lam₁ lam₂ α θ₀ : ℝ) :
    pftsSettlingTimeBound t₀ V₀ lam₁ lam₂ α θ₀ =
      max (t₀ + (1 / (θ₀ * lam₁ * (1 - α))) * Real.log ((θ₀ * lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂))
        (t₀ + (1 / (lam₁ * (1 - α))) *
          Real.log ((lam₁ * V₀ ^ (1 - α) + θ₀ * lam₂) / (θ₀ * lam₂))) := by rfl

/-- Nonnegativity of `ftsSettlingTimeBound`. -/
theorem ftsSettlingTimeBound_nonneg {V₀ lam α : ℝ} (hV₀ : 0 ≤ V₀) (hlam : 0 < lam)
    (hα₁ : α < 1) : 0 ≤ ftsSettlingTimeBound V₀ lam α :=
  div_nonneg (Real.rpow_nonneg hV₀ _) (mul_pos hlam (sub_pos.2 hα₁)).le

/-- Nonnegativity of `fftsSettlingTimeBound`. -/
theorem fftsSettlingTimeBound_nonneg {V₀ lam₁ lam₂ α : ℝ} (hV₀ : 0 ≤ V₀) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hα₁ : α < 1) : 0 ≤ fftsSettlingTimeBound V₀ lam₁ lam₂ α := by
  rw [fftsSettlingTimeBound]
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  have hge1 : 1 ≤ (lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂ := by
    rw [le_div_iff₀ hlam₂]; linarith [mul_nonneg hlam₁.le (Real.rpow_nonneg hV₀ (1 - α))]
  exact mul_nonneg (by positivity) (Real.log_nonneg hge1)

/-- Fast finite-time settling bound is at most the finite-time settling bound
`V₀ ^ (1 - α) / (λ₂ * (1 - α))`. -/
theorem fftsSettlingTimeBound_le_fts {V₀ lam₁ lam₂ α : ℝ} (hV₀ : 0 ≤ V₀) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hα₁ : α < 1) :
    fftsSettlingTimeBound V₀ lam₁ lam₂ α ≤ ftsSettlingTimeBound V₀ lam₂ α := by
  rw [fftsSettlingTimeBound, ftsSettlingTimeBound]
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  have hnn : 0 ≤ lam₁ * V₀ ^ (1 - α) := mul_nonneg hlam₁.le (Real.rpow_nonneg hV₀ _)
  have hpos_num : 0 < lam₁ * V₀ ^ (1 - α) + lam₂ := by linarith
  have hlog : Real.log ((lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂) ≤
      lam₁ * V₀ ^ (1 - α) / lam₂ := by
    have hsub := Real.log_le_sub_one_of_pos (div_pos hpos_num hlam₂)
    rwa [show (lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂ - 1 = lam₁ * V₀ ^ (1 - α) / lam₂ by
      field_simp [hlam₂.ne']; ring] at hsub
  calc
    (1 / (lam₁ * (1 - α))) * Real.log ((lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂) ≤
        (1 / (lam₁ * (1 - α))) * (lam₁ * V₀ ^ (1 - α) / lam₂) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = V₀ ^ (1 - α) / (lam₂ * (1 - α)) := by field_simp [hlam₁.ne', hlam₂.ne', h1.ne']

/-- Strict improvement of the FFTS settling-time bound over the FTS bound whenever `0 < V₀`. -/
theorem fftsSettlingTimeBound_lt_fts {V₀ lam₁ lam₂ α : ℝ} (hV₀ : 0 < V₀) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hα₁ : α < 1) :
    fftsSettlingTimeBound V₀ lam₁ lam₂ α < ftsSettlingTimeBound V₀ lam₂ α := by
  rw [fftsSettlingTimeBound, ftsSettlingTimeBound]
  have h1 : 0 < 1 - α := sub_pos.2 hα₁
  let u : ℝ := lam₁ * V₀ ^ (1 - α) / lam₂
  have hu_pos : 0 < u := div_pos (mul_pos hlam₁ (Real.rpow_pos_of_pos hV₀ _)) hlam₂
  have hlog_lt : Real.log (1 + u) < u := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    linarith [Real.add_one_lt_exp hu_pos.ne']
  rw [show (lam₁ * V₀ ^ (1 - α) + lam₂) / lam₂ = 1 + u by dsimp [u]; field_simp [hlam₂.ne']; ring]
  calc
    (1 / (lam₁ * (1 - α))) * Real.log (1 + u) < (1 / (lam₁ * (1 - α))) * u :=
      mul_lt_mul_of_pos_left hlog_lt (by positivity)
    _ = V₀ ^ (1 - α) / (lam₂ * (1 - α)) := by dsimp [u]; field_simp [hlam₁.ne', hlam₂.ne', h1.ne']

/-- Mean-value upper bound allowing a countable singular set: if `f` is continuous on `[a, b]`
and has right derivative `≤ c` at every point of `[a, b) \ S` for countable `S`, then
`f b - f a ≤ c * (b - a)`. -/
theorem image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable {f : ℝ → ℝ} {f' : ℝ → ℝ}
    {a b c : ℝ} {S : Set ℝ} (hab : a ≤ b) (hS : S.Countable) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b \ S, HasDerivWithinAt f (f' t) (Ici t) t)
    (hbound : ∀ t ∈ Ico a b \ S, f' t ≤ c) :
    f b - f a ≤ c * (b - a) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let eS : Encodable S := hS.toEncodable
  let w : S → ℝ := fun q => (ε / 4) * ((1 / 2 : ℝ) ^ (@Encodable.encode S eS q))
  have hw_pos : ∀ q : S, 0 < w q := fun _ => mul_pos (by positivity) (by positivity)
  have hw_base_sum : Summable (fun q : S => (1 / 2 : ℝ) ^ (@Encodable.encode S eS q)) :=
    @summable_geometric_two_encode S eS
  have hw_sum : Summable w := hw_base_sum.mul_left (ε / 4)
  have hw_tsum_le : ∑' q : S, w q ≤ ε / 2 := by
    have hs_le : (∑' q : S, (1 / 2 : ℝ) ^ (@Encodable.encode S eS q)) ≤
        ∑' n : ℕ, ((1 : ℝ) / 2) ^ n :=
      hw_base_sum.tsum_le_tsum_of_inj
        (@Encodable.encode S eS) (@Encodable.encode_injective S eS)
        (fun _ _ => by positivity) (fun _ => le_rfl) summable_geometric_two
    rw [tsum_geometric_two] at hs_le
    calc
      ∑' q : S, w q = (ε / 4) * ∑' q : S, (1 / 2 : ℝ) ^ (@Encodable.encode S eS q) :=
        hw_base_sum.tsum_mul_left (ε / 4)
      _ ≤ (ε / 4) * 2 := mul_le_mul_of_nonneg_left hs_le (by positivity)
      _ = ε / 2 := by ring
  let term : ℝ → S → ℝ := fun t q => if (q : ℝ) < t then w q else 0
  have hterm_nonneg : ∀ t q, 0 ≤ term t q := fun t q => by
    dsimp [term]; split_ifs <;> linarith [hw_pos q]
  have hterm_le : ∀ t q, term t q ≤ w q := fun t q => by
    dsimp [term]; split_ifs; exacts [le_rfl, (hw_pos q).le]
  have hterm_sum : ∀ t, Summable (term t) := fun t =>
    Summable.of_nonneg_of_le (hterm_nonneg t) (hterm_le t) hw_sum
  have hterm_mono : ∀ {t u : ℝ}, t ≤ u → ∀ q : S, term t q ≤ term u q := by
    intro t u htu q; dsimp [term]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; linarith
    · exact (hw_pos q).le
    · exact le_rfl
  let J : ℝ → ℝ := fun t => ∑' q : S, term t q
  have hJ_mono : Monotone J := fun t u htu =>
    (hterm_sum t).tsum_le_tsum (hterm_mono htu) (hterm_sum u)
  have hJ_nonneg : ∀ t, 0 ≤ J t := fun t => tsum_nonneg (hterm_nonneg t)
  have hJ_le : ∀ t, J t ≤ ε / 2 := fun t =>
    ((hterm_sum t).tsum_le_tsum (hterm_le t) hw_sum).trans hw_tsum_le
  have hJ_left : ∀ t : ℝ, Tendsto J (𝓝[<] t) (𝓝 (J t)) := fun t => by
    refine tendsto_tsum_of_dominated_convergence hw_sum (fun q => ?_) ?_
    · by_cases hqt : (q : ℝ) < t
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT hqt] with u hu
        have huq : (q : ℝ) < u := hu.1
        dsimp [term]; split_ifs; rfl
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
        have hqu : ¬((q : ℝ) < u) := fun hlt => hqt (hlt.trans hu)
        dsimp [term]; split_ifs; rfl
    · exact Eventually.of_forall fun u q => by
        rw [Real.norm_of_nonneg (hterm_nonneg u q)]; exact hterm_le u q
  let η : ℝ := ε / (2 * (b - a + 1))
  have hη : 0 < η := div_pos hε (by linarith [hab])
  let B : ℝ → ℝ := fun t => f a + c * (t - a) + η * (t - a) + J t
  let P : Set ℝ := {t | f t ≤ B t}
  have haP : a ∈ P := by dsimp [P, B]; linarith [hJ_nonneg a]
  have hsup_mem : sSup (P ∩ Icc a b) ∈ P := by
    set t_star := sSup (P ∩ Icc a b)
    have hne : (P ∩ Icc a b).Nonempty := ⟨a, haP, left_mem_Icc.2 hab⟩
    have hbdd : BddAbove (P ∩ Icc a b) := bddAbove_Icc.mono inter_subset_right
    have ht_mem : t_star ∈ Icc a b :=
      ⟨le_csSup hbdd ⟨haP, left_mem_Icc.2 hab⟩, csSup_le hne fun _ hx => hx.2.2⟩
    by_contra hmem
    have hat : a < t_star := lt_of_le_of_ne ht_mem.1 fun heq => hmem (heq ▸ haP)
    have hfreq : ∃ᶠ u in 𝓝[<] t_star, u ∈ P ∩ Icc a b := by
      rw [frequently_nhdsWithin_iff, Filter.Frequently]
      intro h_ev
      rcases mem_nhds_iff_exists_Ioo_subset.1 h_ev with ⟨l, r, hlr, hsub⟩
      rcases (lt_csSup_iff hbdd hne).1 (max_lt hat hlr.1) with ⟨u, huP, hmu⟩
      have hu_lt : u < t_star :=
        lt_of_le_of_ne (le_csSup hbdd huP) fun heq => hmem (heq ▸ huP.1)
      exact hsub ⟨(le_max_right a l).trans_lt hmu, hu_lt.trans hlr.2⟩ ⟨huP, hu_lt⟩
    have hf_tend : Tendsto f (𝓝[<] t_star) (𝓝 (f t_star)) := by
      refine (hf t_star ht_mem).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT hat] with u hu using ⟨hu.1.le, hu.2.le.trans ht_mem.2⟩
    have hB_tend : Tendsto B (𝓝[<] t_star) (𝓝 (B t_star)) := by
      have hlin : Continuous (fun t => f a + c * (t - a) + η * (t - a)) := by fun_prop
      exact (hlin.tendsto t_star |>.mono_left nhdsWithin_le_nhds).add (hJ_left t_star)
    exact hmem (le_of_tendsto_of_tendsto_of_frequently hf_tend hB_tend
      (hfreq.mono fun _ hu => hu.1))
  have hstep : ∀ t ∈ P ∩ Ico a b, (P ∩ Ioc t b).Nonempty := by
    rintro t ⟨htP, ht_ab⟩
    by_cases htS : t ∈ S
    · let q₀ : S := ⟨t, htS⟩
      have hJ_jump : ∀ u > t, J t + w q₀ ≤ J u := fun u htu => by
        have hle_pt : ∀ q : S, (term t q + if q = q₀ then w q₀ else 0) ≤ term u q := fun q => by
          by_cases hqq : q = q₀
          · subst hqq
            have h1 : ¬((q₀ : ℝ) < t) := lt_irrefl t
            have h2 : (q₀ : ℝ) < u := htu
            dsimp [term]
            split_ifs <;> linarith [hw_pos q₀]
          · rw [ite_eq_right_iff.2 fun h => (hqq h).elim, add_zero]
            exact hterm_mono htu.le q
        have hsum_ind : Summable (fun q : S => if q = q₀ then w q₀ else 0) :=
          (hasSum_ite_eq q₀ (w q₀)).summable
        have hle_sum := ((hterm_sum t).add hsum_ind).tsum_le_tsum hle_pt (hterm_sum u)
        rwa [(hterm_sum t).tsum_add hsum_ind, tsum_ite_eq] at hle_sum
      have hev_f : ∀ᶠ u in 𝓝[>] t, f u < f t + w q₀ / 2 :=
        nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht_ab)
          ((hf t (Ico_subset_Icc_self ht_ab)).tendsto
            (Iio_mem_nhds (lt_add_of_pos_right (f t) (half_pos (hw_pos q₀)))))
      have hev_lin : ∀ᶠ u in 𝓝[>] t, c * (t - a) - w q₀ / 2 < c * (u - a) := by
        have hc_cont : Continuous (fun u => c * (u - a)) := by fun_prop
        have hev_n : ∀ᶠ u in 𝓝 t, c * (t - a) - w q₀ / 2 < c * (u - a) :=
          hc_cont.tendsto t (Ioi_mem_nhds (by linarith [hw_pos q₀]))
        exact hev_n.filter_mono nhdsWithin_le_nhds
      have hev_Ioc : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t b := Ioc_mem_nhdsGT ht_ab.2
      rcases (hev_Ioc.and (hev_f.and hev_lin)).exists with ⟨u, hu_Ioc, hu_f, hu_c⟩
      refine ⟨u, ?_, hu_Ioc⟩
      dsimp [P, B] at htP ⊢
      have hpos_η : 0 < η * (u - t) := mul_pos hη (sub_pos.2 hu_Ioc.1)
      linarith [hJ_jump u hu_Ioc.1, show η * (u - a) - η * (t - a) = η * (u - t) by ring]
    · have hft : f' t < c + η := by linarith [hbound t ⟨ht_ab, htS⟩]
      have hslope : ∀ᶠ u in 𝓝[>] t, slope f t u < c + η :=
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
          (hd t ⟨ht_ab, htS⟩).Ioi_of_Ici (Iio_mem_nhds hft)
      have hev_Ioc : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t b := Ioc_mem_nhdsGT ht_ab.2
      rcases (hslope.and hev_Ioc).exists with ⟨u, hu_sl, hu_Ioc⟩
      refine ⟨u, ?_, hu_Ioc⟩
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hu_Ioc.1)] at hu_sl
      dsimp [P, B] at htP ⊢
      linarith [hJ_mono hu_Ioc.1.le,
        show c * (t - a) + η * (t - a) + (c + η) * (u - t) = c * (u - a) + η * (u - a) by ring]
  have hbP : b ∈ P := mem_of_csSup_mem_of_forall_exists_gt hsup_mem haP hab hstep
  dsimp [P, B] at hbP
  have hterm_eps : η * (b - a) ≤ ε / 2 := by
    have hba_div : (b - a) / (b - a + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    rw [show η * (b - a) = (ε / 2) * ((b - a) / (b - a + 1)) by
      dsimp [η]; field_simp [show b - a + 1 ≠ 0 by linarith]]
    exact mul_le_of_le_one_right (by positivity) hba_div
  linarith [hJ_le b]

/-- If `g : ℝ → Fin n → ℝ` and its right derivative `g₁` vanish at `t`, while `g₁` has nonzero
right derivative `g'' ≠ 0` at `t`, then `g u ≠ 0` on `(t, t + δ)` for some `δ > 0`. -/
theorem exists_Ioo_ne_zero_of_second_deriv_ne_zero {n : ℕ}
    {g g₁ : ℝ → Fin n → ℝ} {g'' : Fin n → ℝ} {t : ℝ}
    (hg0 : g t = 0) (hg₁0 : g₁ t = 0)
    (hd_near : ∃ r > 0, ContinuousOn g (Icc t (t + r)) ∧
      ∀ s ∈ Ico t (t + r), HasDerivWithinAt g (g₁ s) (Ici s) s)
    (hd₂ : HasDerivWithinAt g₁ g'' (Ici t) t) (hg'' : g'' ≠ 0) :
    ∃ δ > 0, ∀ u ∈ Ioo t (t + δ), g u ≠ 0 := by
  rcases hd_near with ⟨r, hr, hg_cont, hg_d⟩
  have hdot_pos : 0 < dotProduct g'' g'' := by
    rcases Function.ne_iff.1 hg'' with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (g'' i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hi₀⟩
  have hd_proj : HasDerivWithinAt (fun s => dotProduct g'' (g₁ s)) (dotProduct g'' g'')
      (Ici t) t := by
    have hpi := hasDerivWithinAt_pi.1 hd₂
    have hsum : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivWithinAt (fun s => g'' i * g₁ s i) (g'' i * g'' i) (Ici t) t :=
      fun i _ => (hpi i).const_mul (g'' i)
    convert HasDerivWithinAt.sum hsum using 1
    · ext s; simp [dotProduct]
    · simp [dotProduct]
  have hslope : ∀ᶠ u in 𝓝[>] t, 0 < slope (fun s => dotProduct g'' (g₁ s)) t u :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hd_proj.Ioi_of_Ici (Ioi_mem_nhds hdot_pos)
  rcases Metric.mem_nhdsWithin_iff.1 hslope with ⟨δ₂, hδ₂, hball⟩
  let δ := min r δ₂
  have hδ : 0 < δ := lt_min hr hδ₂
  refine ⟨δ, hδ, fun u hu hgu => ?_⟩
  have hur : u < t + r := lt_of_lt_of_le hu.2 (add_le_add_right (min_le_left _ _) t)
  have hproj_pos : ∀ s ∈ Ioo t u, 0 < dotProduct g'' (g₁ s) := by
    intro s hs
    have hsδ₂ : s < t + δ₂ :=
      lt_of_lt_of_le (hs.2.trans hu.2) (add_le_add_right (min_le_right _ _) t)
    have hmem : s ∈ Metric.ball t δ₂ ∩ Ioi t :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith, hs.1⟩
    have hsl : 0 < slope (fun τ => dotProduct g'' (g₁ τ)) t s := hball hmem
    rw [slope_def_field, hg₁0, dotProduct_zero, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hs.1)]
      at hsl
    exact hsl
  let h : ℝ → ℝ := fun s => -(dotProduct g'' (g s))
  have hh_cont : ContinuousOn h (Icc t u) := by
    have hsub : Icc t u ⊆ Icc t (t + r) := Icc_subset_Icc_right hur.le
    have hlin : Continuous (fun v : Fin n → ℝ => -(dotProduct g'' v)) := by
      simp only [dotProduct]; fun_prop
    exact hlin.comp_continuousOn (hg_cont.mono hsub)
  have hh_deriv : ∀ s ∈ Ico t u, HasDerivWithinAt h (-(dotProduct g'' (g₁ s))) (Ici s) s := by
    intro s hs
    have hpi := hasDerivWithinAt_pi.1 (hg_d s ⟨hs.1, hs.2.trans hur⟩)
    have hsum : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivWithinAt (fun τ => g'' i * g τ i) (g'' i * g₁ s i) (Ici s) s :=
      fun i _ => (hpi i).const_mul (g'' i)
    convert (HasDerivWithinAt.sum hsum).neg using 1
    · ext τ; simp [h, dotProduct]
    · simp [dotProduct]
  let m : ℝ := (t + u) / 2
  have htm : t < m := by dsimp [m]; linarith [hu.1]
  have hmu : m < u := by dsimp [m]; linarith [hu.1]
  have hm_pos : 0 < dotProduct g'' (g₁ m) := hproj_pos m ⟨htm, hmu⟩
  have hmvt1 : h m - h t ≤ 0 * (m - t) :=
    image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable htm.le countable_empty
      (hh_cont.mono (Icc_subset_Icc_right hmu.le))
      (fun s hs => hh_deriv s ⟨hs.1.1, hs.1.2.trans hmu⟩)
      fun s hs => by
        rcases hs.1.1.eq_or_lt with rfl | hts
        · rw [hg₁0, dotProduct_zero, neg_zero]
        · linarith [hproj_pos s ⟨hts, hs.1.2.trans hmu⟩]
  have hd_m : HasDerivWithinAt h (-(dotProduct g'' (g₁ m))) (Ici m) m :=
    hh_deriv m ⟨htm.le, hmu⟩
  have hlt_sl : ∀ᶠ s in 𝓝[>] m, slope h m s < 0 :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl m)).1 hd_m.Ioi_of_Ici
      (Iio_mem_nhds (neg_lt_zero.2 hm_pos))
  rcases (hlt_sl.and (Ioo_mem_nhdsGT hmu)).exists with ⟨m', hm'_sl, hm'_Ioo⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hm'_Ioo.1), zero_mul] at hm'_sl
  have hmvt2 : h u - h m' ≤ 0 * (u - m') :=
    image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable hm'_Ioo.2.le countable_empty
      (hh_cont.mono (Icc_subset_Icc_left (htm.trans hm'_Ioo.1).le))
      (fun s hs => hh_deriv s ⟨(htm.trans hm'_Ioo.1).le.trans hs.1.1, hs.1.2⟩)
      fun s hs => by linarith [hproj_pos s ⟨(htm.trans hm'_Ioo.1).trans_le hs.1.1, hs.1.2⟩]
  have hht : h t = 0 := by simp [h, hg0]
  have hhu : h u = 0 := by simp [h, hgu]
  linarith

/-- Antitonicity on `[a, b]` of a continuous function with nonpositive right derivative outside
a countable singular set. -/
theorem antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos_off_countable {f f' : ℝ → ℝ} {a b : ℝ}
    {S : Set ℝ} (hS : S.Countable) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b \ S, HasDerivWithinAt f (f' t) (Ici t) t)
    (hnonpos : ∀ t ∈ Ico a b \ S, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  have hsub_Ico : Ico x y ⊆ Ico a b := fun t ht => ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩
  have h := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable hxy hS
    (hf.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => hd t ⟨hsub_Ico ht.1, ht.2⟩) (fun t ht => hnonpos t ⟨hsub_Ico ht.1, ht.2⟩)
  linarith

/-- Antitonicity on `[t₀, ∞)` of a continuous function with nonpositive right derivative outside
a countable singular set. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_Ici_nonpos_off_countable {f f' : ℝ → ℝ} {t₀ : ℝ}
    {S : Set ℝ} (hS : S.Countable) (hf : ContinuousOn f (Ici t₀))
    (hd : ∀ t ≥ t₀, t ∉ S → HasDerivWithinAt f (f' t) (Ici t) t)
    (hnonpos : ∀ t ≥ t₀, t ∉ S → f' t ≤ 0) :
    AntitoneOn f (Ici t₀) := by
  intro x hx y _ hxy
  exact antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos_off_countable hS
    (hf.mono fun u hu => hx.trans hu.1)
    (fun t ht => hd t (hx.trans ht.1.1) ht.2)
    (fun t ht => hnonpos t (hx.trans ht.1.1) ht.2)
    (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) hxy

/-- Forward invariance of sublevel sets `{v ≤ R}`: if `v` is continuous on `[t₁, ∞)`,
`v t₁ ≤ R`, and `v` has nonpositive right derivative off a countable set `S` whenever `v t > R`,
then `v t ≤ R` for all `t ≥ t₁`. -/
theorem sublevel_invariant_of_hasDerivWithinAt_Ici_nonpos_off_countable {v v' : ℝ → ℝ}
    {t₁ R : ℝ} {S : Set ℝ} (hS : S.Countable) (hv : ContinuousOn v (Ici t₁)) (hR : v t₁ ≤ R)
    (hd : ∀ t ≥ t₁, R < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hneg : ∀ t ≥ t₁, R < v t → t ∉ S → v' t ≤ 0) :
    ∀ t ≥ t₁, v t ≤ R := by
  intro t ht
  by_contra! hgt
  let A : Set ℝ := {s ∈ Icc t₁ t | v s ≤ R}
  have hA_ne : A.Nonempty := ⟨t₁, ⟨le_rfl, ht⟩, hR⟩
  have hA_bdd : BddAbove A := ⟨t, fun s hs => hs.1.2⟩
  have hA_closed : IsClosed A := by
    rw [show A = Icc t₁ t ∩ v ⁻¹' Iic R by ext s; simp [A]]
    exact (hv.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s_star := sSup A
  have hs_mem : s_star ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs_lt_t : s_star < t := lt_of_le_of_ne hs_mem.1.2 fun heq => by
    rw [heq] at hs_mem; linarith [hs_mem.2]
  have hv_gt : ∀ u ∈ Ioc s_star t, R < v u := fun u hu => by
    by_contra! hle
    exact hu.1.not_ge (le_csSup hA_bdd ⟨⟨hs_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hev : ∀ᶠ s₁ in 𝓝[>] s_star, v t ≤ v s₁ := by
    filter_upwards [Ioo_mem_nhdsGT hs_lt_t] with s₁ hs₁
    exact antitoneOn_Icc_of_hasDerivWithinAt_Ici_nonpos_off_countable hS
      (hv.mono fun u hu => hs_mem.1.1.trans (hs₁.1.le.trans hu.1))
      (fun u hu => hd u (hs_mem.1.1.trans (hs₁.1.le.trans hu.1.1))
        (hv_gt u ⟨hs₁.1.trans_le hu.1.1, hu.1.2.le⟩) hu.2)
      (fun u hu => hneg u (hs_mem.1.1.trans (hs₁.1.le.trans hu.1.1))
        (hv_gt u ⟨hs₁.1.trans_le hu.1.1, hu.1.2.le⟩) hu.2)
      (left_mem_Icc.2 hs₁.2.le) (right_mem_Icc.2 hs₁.2.le) hs₁.2.le
  have hcont_star : Tendsto v (𝓝[>] s_star) (𝓝 (v s_star)) := by
    refine (hv s_star hs_mem.1.1).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin] with u (hu : s_star < u) using hs_mem.1.1.trans hu.le
  linarith [ge_of_tendsto hcont_star hev, hs_mem.2]

/-- Scalar finite-time decay to any nonnegative threshold `R ≥ 0` (off a countable set `S`):
if `v ≥ 0` is continuous on `[t₀, ∞)` and satisfies `v' ≤ -λ * v ^ α` outside `S` whenever
`v t > R`, then there exists `t₁ ∈ [t₀, t₀ + ftsSettlingTimeBound (v t₀) λ α]` such that
`v t ≤ R` for all `t ≥ t₁`. -/
theorem scalar_fts_sublevel_of_hasDerivWithinAt_off_countable {v v' : ℝ → ℝ}
    {t₀ R lam α : ℝ} {S : Set ℝ} (hS : S.Countable) (hR : 0 ≤ R) (hlam : 0 < lam)
    (hα₁ : α < 1) (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hd : ∀ t ≥ t₀, R < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hineq : ∀ t ≥ t₀, R < v t → t ∉ S → v' t ≤ -lam * v t ^ α) :
    ∃ t₁ ∈ Icc t₀ (t₀ + ftsSettlingTimeBound (v t₀) lam α), ∀ t ≥ t₁, v t ≤ R := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let T_max := ftsSettlingTimeBound (v t₀) lam α
  have hT_nonneg : 0 ≤ T_max := ftsSettlingTimeBound_nonneg (hv_nonneg t₀ le_rfl) hlam hα₁
  have hex_hit : ∃ s ∈ Icc t₀ (t₀ + T_max), v s ≤ R := by
    by_contra! hno_hit
    have hv_pos : ∀ s ∈ Icc t₀ (t₀ + T_max), 0 < v s := fun s hs => hR.trans_lt (hno_hit s hs)
    let w : ℝ → ℝ := fun s => v s ^ (1 - α)
    let w' : ℝ → ℝ := fun s => v' s * (1 - α) * v s ^ (-α)
    have hw_cont : ContinuousOn w (Icc t₀ (t₀ + T_max)) :=
      (hv_cont.mono Icc_subset_Ici_self).rpow_const fun _ _ => Or.inr h1α.le
    have hw_deriv : ∀ s ∈ Ico t₀ (t₀ + T_max) \ S, HasDerivWithinAt w (w' s) (Ici s) s := by
      rintro s ⟨hs_Ico, hsS⟩
      have hs_Icc := Ico_subset_Icc_self hs_Ico
      have hvp : 0 < v s := hv_pos s hs_Icc
      exact ((hd s hs_Ico.1 (hno_hit s hs_Icc) hsS).rpow_const
        (p := 1 - α) (Or.inl hvp.ne')).congr_deriv (by dsimp [w']; ring_nf)
    have hw_bound : ∀ s ∈ Ico t₀ (t₀ + T_max) \ S, w' s ≤ -lam * (1 - α) := by
      rintro s ⟨hs_Ico, hsS⟩
      have hs_Icc := Ico_subset_Icc_self hs_Ico
      have hvp : 0 < v s := hv_pos s hs_Icc
      have hprod : v s ^ α * v s ^ (-α) = 1 := by
        rw [← Real.rpow_add hvp, add_neg_cancel, Real.rpow_zero]
      calc
        w' s = v' s * ((1 - α) * v s ^ (-α)) := by dsimp [w']; ring
        _ ≤ (-lam * v s ^ α) * ((1 - α) * v s ^ (-α)) :=
          mul_le_mul_of_nonneg_right (hineq s hs_Ico.1 (hno_hit s hs_Icc) hsS)
            (mul_pos h1α (Real.rpow_pos_of_pos hvp _)).le
        _ = -lam * (1 - α) * (v s ^ α * v s ^ (-α)) := by ring
        _ = -lam * (1 - α) := by rw [hprod, mul_one]
    have hmvt := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable
      (by linarith : t₀ ≤ t₀ + T_max) hS hw_cont hw_deriv hw_bound
    rw [show (-lam * (1 - α)) * (t₀ + T_max - t₀) = -(v t₀ ^ (1 - α)) by
      dsimp [T_max]; rw [ftsSettlingTimeBound_def]; field_simp [hlam.ne', h1α.ne']; ring] at hmvt
    have hw_end_pos : 0 < w (t₀ + T_max) :=
      Real.rpow_pos_of_pos (hv_pos (t₀ + T_max) ⟨by linarith, le_rfl⟩) _
    dsimp [w] at hmvt hw_end_pos
    linarith
  rcases hex_hit with ⟨t₁, ht₁_mem, ht₁_le⟩
  refine ⟨t₁, ht₁_mem, sublevel_invariant_of_hasDerivWithinAt_Ici_nonpos_off_countable hS
    (hv_cont.mono (Ici_subset_Ici.2 ht₁_mem.1)) ht₁_le
    (fun u hu hvu huS => hd u (ht₁_mem.1.trans hu) hvu huS) fun u hu hvu huS => ?_⟩
  have hvp : 0 < v u := hR.trans_lt hvu
  exact (hineq u (ht₁_mem.1.trans hu) hvu huS).trans
    (by nlinarith [Real.rpow_pos_of_pos hvp α])

/-- Scalar finite-time Lyapunov comparison theorem (off a countable singular set `S`):
if `v ≥ 0` is continuous on `[t₀, ∞)` and satisfies `v' ≤ -λ * v ^ α` outside `S` whenever
`v t > 0`, then `v t = 0` for all `t ≥ t₀ + T` with `T ≤ ftsSettlingTimeBound (v t₀) λ α`. -/
theorem scalar_fts_of_hasDerivWithinAt_off_countable {v v' : ℝ → ℝ} {t₀ lam α : ℝ} {S : Set ℝ}
    (hS : S.Countable) (hlam : 0 < lam) (hα₁ : α < 1)
    (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hd : ∀ t ≥ t₀, 0 < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hineq : ∀ t ≥ t₀, 0 < v t → t ∉ S → v' t ≤ -lam * v t ^ α) :
    ∃ T, 0 ≤ T ∧ T ≤ ftsSettlingTimeBound (v t₀) lam α ∧ ∀ t ≥ t₀ + T, v t = 0 := by
  obtain ⟨t₁, ht₁_mem, ht₁_le⟩ :=
    scalar_fts_sublevel_of_hasDerivWithinAt_off_countable hS le_rfl hlam hα₁
      hv_cont hv_nonneg hd hineq
  refine ⟨t₁ - t₀, sub_nonneg.2 ht₁_mem.1, by linarith [ht₁_mem.2], fun t ht => ?_⟩
  exact le_antisymm (ht₁_le t (by linarith)) (hv_nonneg t (by linarith [ht₁_mem.1]))

/-- Scalar fast finite-time decay to any nonnegative threshold `R ≥ 0` (off a countable set `S`):
if `v ≥ 0` is continuous on `[t₀, ∞)` and satisfies `v' ≤ -λ₁ * v - λ₂ * v ^ α` outside `S`
whenever `v t > R`, then there exists `t₁ ∈ [t₀, t₀ + fftsSettlingTimeBound (v t₀) λ₁ λ₂ α]`
such that `v t ≤ R` for all `t ≥ t₁`. -/
theorem scalar_ffts_sublevel_of_hasDerivWithinAt_off_countable {v v' : ℝ → ℝ}
    {t₀ R lam₁ lam₂ α : ℝ} {S : Set ℝ} (hS : S.Countable) (hR : 0 ≤ R) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hα₁ : α < 1) (hv_cont : ContinuousOn v (Ici t₀))
    (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hd : ∀ t ≥ t₀, R < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hineq : ∀ t ≥ t₀, R < v t → t ∉ S → v' t ≤ -lam₁ * v t - lam₂ * v t ^ α) :
    ∃ t₁ ∈ Icc t₀ (t₀ + fftsSettlingTimeBound (v t₀) lam₁ lam₂ α), ∀ t ≥ t₁, v t ≤ R := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  let T_max := fftsSettlingTimeBound (v t₀) lam₁ lam₂ α
  have hT_nonneg : 0 ≤ T_max :=
    fftsSettlingTimeBound_nonneg (hv_nonneg t₀ le_rfl) hlam₁ hlam₂ hα₁
  have hex_hit : ∃ s ∈ Icc t₀ (t₀ + T_max), v s ≤ R := by
    by_contra! hno_hit
    have hv_pos : ∀ s ∈ Icc t₀ (t₀ + T_max), 0 < v s := fun s hs => hR.trans_lt (hno_hit s hs)
    let u_fn : ℝ → ℝ := fun s => lam₁ * v s ^ (1 - α) + lam₂
    let g : ℝ → ℝ := fun s => Real.log (u_fn s)
    let g' : ℝ → ℝ := fun s => (lam₁ * (1 - α) * v s ^ (-α) * v' s) / u_fn s
    have hu_pos : ∀ s ∈ Icc t₀ (t₀ + T_max), 0 < u_fn s := fun s hs => by
      dsimp [u_fn]; have := hv_pos s hs; positivity
    have hg_cont : ContinuousOn g (Icc t₀ (t₀ + T_max)) :=
      ((continuousOn_const.mul
        ((hv_cont.mono Icc_subset_Ici_self).rpow_const fun _ _ => Or.inr h1α.le)).add
        continuousOn_const).log fun s hs => (hu_pos s hs).ne'
    have hg_deriv : ∀ s ∈ Ico t₀ (t₀ + T_max) \ S, HasDerivWithinAt g (g' s) (Ici s) s := by
      rintro s ⟨hs_Ico, hsS⟩
      have hs_Icc := Ico_subset_Icc_self hs_Ico
      have hvp := hv_pos s hs_Icc
      have hr := (hd s hs_Ico.1 (hno_hit s hs_Icc) hsS).rpow_const (p := 1 - α) (Or.inl hvp.ne')
      have hu_d : HasDerivWithinAt u_fn (lam₁ * (v' s * (1 - α) * v s ^ (1 - α - 1))) (Ici s) s :=
        (hr.const_mul lam₁).add_const lam₂
      exact (hu_d.log (hu_pos s hs_Icc).ne').congr_deriv (by dsimp [g']; ring_nf)
    have hg_bound : ∀ s ∈ Ico t₀ (t₀ + T_max) \ S, g' s ≤ -lam₁ * (1 - α) := by
      rintro s ⟨hs_Ico, hsS⟩
      have hs_Icc := Ico_subset_Icc_self hs_Ico
      have hvp := hv_pos s hs_Icc
      have hprod1 : v s * v s ^ (-α) = v s ^ (1 - α) := by
        rw [show (1 - α : ℝ) = 1 + (-α) by ring, Real.rpow_add hvp, Real.rpow_one]
      have hprod2 : v s ^ α * v s ^ (-α) = 1 := by
        rw [← Real.rpow_add hvp, add_neg_cancel, Real.rpow_zero]
      dsimp [g']
      rw [div_le_iff₀ (hu_pos s hs_Icc)]
      calc
        lam₁ * (1 - α) * v s ^ (-α) * v' s = (lam₁ * (1 - α) * v s ^ (-α)) * v' s := by ring
        _ ≤ (lam₁ * (1 - α) * v s ^ (-α)) * (-lam₁ * v s - lam₂ * v s ^ α) :=
          mul_le_mul_of_nonneg_left (hineq s hs_Ico.1 (hno_hit s hs_Icc) hsS) (by positivity)
        _ = -lam₁ * (1 - α) * (lam₁ * (v s * v s ^ (-α)) + lam₂ * (v s ^ α * v s ^ (-α))) := by
          ring
        _ = -lam₁ * (1 - α) * u_fn s := by rw [hprod1, hprod2, mul_one]
    have hmvt := image_sub_le_mul_sub_of_hasDerivWithinAt_Ici_off_countable
      (by linarith : t₀ ≤ t₀ + T_max) hS hg_cont hg_deriv hg_bound
    rw [show (-lam₁ * (1 - α)) * (t₀ + T_max - t₀) = -(Real.log (u_fn t₀) - Real.log lam₂) by
      dsimp [T_max, u_fn]
      rw [fftsSettlingTimeBound_def, Real.log_div (hu_pos t₀ ⟨le_rfl, by linarith⟩).ne' hlam₂.ne']
      field_simp [hlam₁.ne', h1α.ne']; ring] at hmvt
    have hlog_gt : Real.log lam₂ < g (t₀ + T_max) :=
      Real.log_lt_log hlam₂ (by
        dsimp [u_fn]
        linarith [mul_pos hlam₁ (Real.rpow_pos_of_pos
          (hv_pos (t₀ + T_max) ⟨by linarith, le_rfl⟩) (1 - α))])
    dsimp [g] at hmvt
    linarith
  rcases hex_hit with ⟨t₁, ht₁_mem, ht₁_le⟩
  refine ⟨t₁, ht₁_mem, sublevel_invariant_of_hasDerivWithinAt_Ici_nonpos_off_countable hS
    (hv_cont.mono (Ici_subset_Ici.2 ht₁_mem.1)) ht₁_le
    (fun u hu hvu huS => hd u (ht₁_mem.1.trans hu) hvu huS) fun u hu hvu huS => ?_⟩
  have hvp : 0 < v u := hR.trans_lt hvu
  linarith [hineq u (ht₁_mem.1.trans hu) hvu huS, mul_pos hlam₁ hvp,
    mul_pos hlam₂ (Real.rpow_pos_of_pos hvp α)]

/-- Scalar fast finite-time Lyapunov comparison theorem (off a countable singular set `S`):
if `v ≥ 0` is continuous on `[t₀, ∞)` and satisfies `v' ≤ -λ₁ * v - λ₂ * v ^ α` outside `S`
whenever `v t > 0`, then `v t = 0` for all `t ≥ t₀ + T` with
`T ≤ fftsSettlingTimeBound (v t₀) λ₁ λ₂ α`. -/
theorem scalar_ffts_of_hasDerivWithinAt_off_countable {v v' : ℝ → ℝ} {t₀ lam₁ lam₂ α : ℝ}
    {S : Set ℝ} (hS : S.Countable) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hα₁ : α < 1) (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hd : ∀ t ≥ t₀, 0 < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hineq : ∀ t ≥ t₀, 0 < v t → t ∉ S → v' t ≤ -lam₁ * v t - lam₂ * v t ^ α) :
    ∃ T, 0 ≤ T ∧ T ≤ fftsSettlingTimeBound (v t₀) lam₁ lam₂ α ∧ ∀ t ≥ t₀ + T, v t = 0 := by
  obtain ⟨t₁, ht₁_mem, ht₁_le⟩ :=
    scalar_ffts_sublevel_of_hasDerivWithinAt_off_countable hS le_rfl hlam₁ hlam₂ hα₁
      hv_cont hv_nonneg hd hineq
  refine ⟨t₁ - t₀, sub_nonneg.2 ht₁_mem.1, by linarith [ht₁_mem.2], fun t ht => ?_⟩
  exact le_antisymm (ht₁_le t (by linarith)) (hv_nonneg t (by linarith [ht₁_mem.1]))

/-- Scalar practical finite-time Lyapunov comparison theorem (off a countable singular set `S`):
if `v ≥ 0` is continuous on `[t₀, ∞)` and satisfies `v' ≤ -λ₁ * v - λ₂ * v ^ α + η` outside `S`
whenever `v t > 0`, then there exists `T ∈ [t₀, pftsSettlingTimeBound t₀ (v t₀) λ₁ λ₂ α θ₀]`
such that `v t ≤ pftsResidualBound λ₁ λ₂ α η θ₀` for all `t ≥ T`. -/
theorem scalar_pfts_of_hasDerivWithinAt_off_countable {v v' : ℝ → ℝ}
    {t₀ lam₁ lam₂ α η θ₀ : ℝ} {S : Set ℝ} (hS : S.Countable) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hα₀ : 0 < α) (hα₁ : α < 1) (hη : 0 ≤ η) (hθ₀ : 0 < θ₀)
    (hθ₁ : θ₀ < 1) (hv_cont : ContinuousOn v (Ici t₀)) (hv_nonneg : ∀ t ≥ t₀, 0 ≤ v t)
    (hd : ∀ t ≥ t₀, 0 < v t → t ∉ S → HasDerivWithinAt v (v' t) (Ici t) t)
    (hineq : ∀ t ≥ t₀, 0 < v t → t ∉ S → v' t ≤ -lam₁ * v t - lam₂ * v t ^ α + η) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀ (v t₀) lam₁ lam₂ α θ₀),
      ∀ t ≥ T, v t ≤ pftsResidualBound lam₁ lam₂ α η θ₀ := by
  have h1θ : 0 < 1 - θ₀ := sub_pos.2 hθ₁
  let R₁ := η / ((1 - θ₀) * lam₁)
  let R₂ := (η / ((1 - θ₀) * lam₂)) ^ (1 / α)
  have hR₁_nn : 0 ≤ R₁ := div_nonneg hη (mul_pos h1θ hlam₁).le
  have hR₂_nn : 0 ≤ R₂ := Real.rpow_nonneg (div_nonneg hη (mul_pos h1θ hlam₂).le) _
  obtain ⟨t₁, ht₁_mem, ht₁_le⟩ :=
    scalar_ffts_sublevel_of_hasDerivWithinAt_off_countable hS hR₁_nn (mul_pos hθ₀ hlam₁)
      hlam₂ hα₁ hv_cont hv_nonneg
      (fun t ht hvt htS => hd t ht (hR₁_nn.trans_lt hvt) htS) fun t ht hvt htS => by
        have hgt_η : η < (1 - θ₀) * lam₁ * v t := by
          dsimp [R₁] at hvt; rwa [div_lt_iff₀ (mul_pos h1θ hlam₁), mul_comm] at hvt
        linarith [hineq t ht (hR₁_nn.trans_lt hvt) htS]
  obtain ⟨t₂, ht₂_mem, ht₂_le⟩ :=
    scalar_ffts_sublevel_of_hasDerivWithinAt_off_countable hS hR₂_nn hlam₁
      (mul_pos hθ₀ hlam₂) hα₁ hv_cont hv_nonneg
      (fun t ht hvt htS => hd t ht (hR₂_nn.trans_lt hvt) htS) fun t ht hvt htS => by
        have hgt_η : η < (1 - θ₀) * lam₂ * v t ^ α := by
          have hrpow_lt : R₂ ^ α < v t ^ α := Real.rpow_lt_rpow hR₂_nn hvt hα₀
          rw [show R₂ ^ α = η / ((1 - θ₀) * lam₂) by
            dsimp [R₂]
            rw [← Real.rpow_mul (div_nonneg hη (mul_pos h1θ hlam₂).le),
              one_div_mul_cancel hα₀.ne', Real.rpow_one],
            div_lt_iff₀ (mul_pos h1θ hlam₂), mul_comm] at hrpow_lt
          exact hrpow_lt
        linarith [hineq t ht (hR₂_nn.trans_lt hvt) htS]
  refine ⟨max t₁ t₂, ⟨le_max_of_le_left ht₁_mem.1, ?_⟩, fun t ht => ?_⟩
  · rw [pftsSettlingTimeBound_def]; exact max_le_max ht₁_mem.2 ht₂_mem.2
  · rw [pftsResidualBound_def]
    exact le_min (ht₁_le t ((le_max_left t₁ t₂).trans ht))
      (ht₂_le t ((le_max_right t₁ t₂).trans ht))

section AutonomousSystem

/-- Predicate expressing that `V : E → ℝ` is continuous and positive definite on a domain
`D : Set E`. -/
structure IsPosDefOn {E : Type*} [NormedAddCommGroup E] (V : E → ℝ) (D : Set E) : Prop where
  /-- Continuity of `V` on `D`. -/
  continuousOn : ContinuousOn V D
  /-- Vanishing of `V` at the origin. -/
  map_zero : V 0 = 0
  /-- Strict positivity of `V` away from the origin in `D`. -/
  pos_of_ne_zero : ∀ ⦃z : E⦄, z ∈ D → z ≠ 0 → 0 < V z

/-- Nonnegativity of a positive-definite function `V` on `D`. -/
theorem IsPosDefOn.nonneg {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} {D : Set E}
    (hV : IsPosDefOn V D) {z : E} (hz : z ∈ D) : 0 ≤ V z := by
  by_cases hz0 : z = 0
  · rw [hz0, hV.map_zero]
  · exact (hV.pos_of_ne_zero hz hz0).le

/-- Characterization `V z = 0 ↔ z = 0` for `z ∈ D` when `V` is positive definite on `D`. -/
theorem IsPosDefOn.eq_zero_iff {E : Type*} [NormedAddCommGroup E] {V : E → ℝ} {D : Set E}
    (hV : IsPosDefOn V D) {z : E} (hz : z ∈ D) : V z = 0 ↔ z = 0 :=
  ⟨fun h0 => by by_contra hne; exact (hV.pos_of_ne_zero hz hne).ne' h0,
   fun h0 => h0 ▸ hV.map_zero⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- System-level finite-time stability theorem on a domain `D` (off a countable singular time
set `S`). -/
theorem lyapunov_fts_off_countable {D : Set E} {V : E → ℝ} {x : ℝ → E}
    {v' : ℝ → ℝ} {t₀ lam α : ℝ} {S : Set ℝ} (hV : IsPosDefOn V D)
    (hx_cont : ContinuousOn x (Ici t₀)) (hx_mem : ∀ t ≥ t₀, x t ∈ D)
    (hS : S.Countable) (hlam : 0 < lam) (hα₁ : α < 1)
    (hV_deriv : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → HasDerivWithinAt (fun s => V (x s)) (v' t) (Ici t) t)
    (hV_ineq : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → v' t ≤ -lam * V (x t) ^ α) :
    ∃ T, 0 ≤ T ∧ T ≤ ftsSettlingTimeBound (V (x t₀)) lam α ∧ ∀ t ≥ t₀ + T, x t = 0 := by
  have hv_cont : ContinuousOn (fun s => V (x s)) (Ici t₀) :=
    hV.continuousOn.comp hx_cont fun t ht => hx_mem t ht
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    scalar_fts_of_hasDerivWithinAt_off_countable hS hlam hα₁ hv_cont
      (fun t ht => hV.nonneg (hx_mem t ht))
      (fun t ht hvp htS => hV_deriv t ht
        (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
      (fun t ht hvp htS => hV_ineq t ht
        (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
  exact ⟨T, hT0, hT_le, fun t ht => (hV.eq_zero_iff (hx_mem t (by linarith))).1 (hT_zero t ht)⟩

/-- System-level finite-time stability theorem for `ẋ(t) = f(x(t))` starting at `t = 0`
with Fréchet-differentiable `V` on `D \ {0}` (generalizing Lemma 1 by not requiring `IsOpen D`,
`ContinuousOn f D`, `f 0 = 0`, or `0 < α` as hypotheses). -/
theorem lyapunov_fts [NormedSpace ℝ E] {D : Set E} {f : E → E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {x : ℝ → E} {x₀ : E} {lam α : ℝ} (hV : IsPosDefOn V D)
    (hV_fderiv : ∀ z ∈ D, z ≠ 0 → HasFDerivAt V (V' z) z)
    (hV_lie : ∀ z ∈ D, z ≠ 0 → V' z (f z) ≤ -lam * V z ^ α)
    (hx0 : x 0 = x₀) (hx_cont : ContinuousOn x (Ici 0)) (hx_mem : ∀ t ≥ 0, x t ∈ D)
    (hx_ode : ∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hlam : 0 < lam) (hα₁ : α < 1) :
    ∃ T, 0 ≤ T ∧ T ≤ ftsSettlingTimeBound (V x₀) lam α ∧ ∀ t ≥ T, x t = 0 := by
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    lyapunov_fts_off_countable (S := ∅) (v' := fun t => V' (x t) (f (x t)))
      hV hx_cont hx_mem countable_empty hlam hα₁
      (fun t ht hxt _ => (hV_fderiv (x t) (hx_mem t ht) hxt).comp_hasDerivWithinAt t (hx_ode t ht))
      (fun t ht hxt _ => hV_lie (x t) (hx_mem t ht) hxt)
  rw [hx0] at hT_le
  exact ⟨T, hT0, hT_le, fun t ht => hT_zero t (by linarith)⟩

/-- System-level fast finite-time stability theorem on `D` (off a countable singular time
set `S`). -/
theorem lyapunov_ffts_off_countable {D : Set E} {V : E → ℝ} {x : ℝ → E}
    {v' : ℝ → ℝ} {t₀ lam₁ lam₂ α : ℝ} {S : Set ℝ} (hV : IsPosDefOn V D)
    (hx_cont : ContinuousOn x (Ici t₀)) (hx_mem : ∀ t ≥ t₀, x t ∈ D)
    (hS : S.Countable) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₁ : α < 1)
    (hV_deriv : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → HasDerivWithinAt (fun s => V (x s)) (v' t) (Ici t) t)
    (hV_ineq : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → v' t ≤ -lam₁ * V (x t) - lam₂ * V (x t) ^ α) :
    ∃ T, 0 ≤ T ∧ T ≤ fftsSettlingTimeBound (V (x t₀)) lam₁ lam₂ α ∧ ∀ t ≥ t₀ + T, x t = 0 := by
  have hv_cont : ContinuousOn (fun s => V (x s)) (Ici t₀) :=
    hV.continuousOn.comp hx_cont fun t ht => hx_mem t ht
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    scalar_ffts_of_hasDerivWithinAt_off_countable hS hlam₁ hlam₂ hα₁ hv_cont
      (fun t ht => hV.nonneg (hx_mem t ht))
      (fun t ht hvp htS => hV_deriv t ht
        (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
      (fun t ht hvp htS => hV_ineq t ht
        (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
  exact ⟨T, hT0, hT_le, fun t ht => (hV.eq_zero_iff (hx_mem t (by linarith))).1 (hT_zero t ht)⟩

/-- System-level fast finite-time stability theorem for `ẋ(t) = f(x(t))` starting at `t = 0`
with Fréchet-differentiable `V` on `D \ {0}` (generalizing Lemma 2). -/
theorem lyapunov_ffts [NormedSpace ℝ E] {D : Set E} {f : E → E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {x : ℝ → E} {x₀ : E} {lam₁ lam₂ α : ℝ} (hV : IsPosDefOn V D)
    (hV_fderiv : ∀ z ∈ D, z ≠ 0 → HasFDerivAt V (V' z) z)
    (hV_lie : ∀ z ∈ D, z ≠ 0 → V' z (f z) ≤ -lam₁ * V z - lam₂ * V z ^ α)
    (hx0 : x 0 = x₀) (hx_cont : ContinuousOn x (Ici 0)) (hx_mem : ∀ t ≥ 0, x t ∈ D)
    (hx_ode : ∀ t ≥ 0, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₁ : α < 1) :
    ∃ T, 0 ≤ T ∧ T ≤ fftsSettlingTimeBound (V x₀) lam₁ lam₂ α ∧ ∀ t ≥ T, x t = 0 := by
  obtain ⟨T, hT0, hT_le, hT_zero⟩ :=
    lyapunov_ffts_off_countable (S := ∅) (v' := fun t => V' (x t) (f (x t)))
      hV hx_cont hx_mem countable_empty hlam₁ hlam₂ hα₁
      (fun t ht hxt _ => (hV_fderiv (x t) (hx_mem t ht) hxt).comp_hasDerivWithinAt t (hx_ode t ht))
      (fun t ht hxt _ => hV_lie (x t) (hx_mem t ht) hxt)
  rw [hx0] at hT_le
  exact ⟨T, hT0, hT_le, fun t ht => hT_zero t (by linarith)⟩

/-- System-level practical finite-time stability theorem on `D` (off a countable singular time
set `S`). -/
theorem lyapunov_pfts_off_countable {D : Set E} {V : E → ℝ} {x : ℝ → E}
    {v' : ℝ → ℝ} {t₀ lam₁ lam₂ α η θ₀ : ℝ} {S : Set ℝ} (hV : IsPosDefOn V D)
    (hx_cont : ContinuousOn x (Ici t₀)) (hx_mem : ∀ t ≥ t₀, x t ∈ D)
    (hS : S.Countable) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 ≤ η) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hV_deriv : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → HasDerivWithinAt (fun s => V (x s)) (v' t) (Ici t) t)
    (hV_ineq : ∀ t ≥ t₀, x t ≠ 0 → t ∉ S → v' t ≤ -lam₁ * V (x t) - lam₂ * V (x t) ^ α + η) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀ (V (x t₀)) lam₁ lam₂ α θ₀),
      ∀ t ≥ T, V (x t) ≤ pftsResidualBound lam₁ lam₂ α η θ₀ := by
  have hv_cont : ContinuousOn (fun s => V (x s)) (Ici t₀) :=
    hV.continuousOn.comp hx_cont fun t ht => hx_mem t ht
  obtain ⟨T, hT_mem, hT_res⟩ :=
    scalar_pfts_of_hasDerivWithinAt_off_countable hS hlam₁ hlam₂ hα₀ hα₁ hη hθ₀ hθ₁
      hv_cont (fun t ht => hV.nonneg (hx_mem t ht))
      (fun t ht hvp htS => hV_deriv t ht (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
      (fun t ht hvp htS => hV_ineq t ht (fun hx0 => hvp.ne' (by rw [hx0, hV.map_zero])) htS)
  exact ⟨T, hT_mem, hT_res⟩

/-- System-level practical finite-time stability theorem for `ẋ(t) = f(x(t))` starting at `t₀`
with Fréchet-differentiable `V` on `D \ {0}` (generalizing Lemma 3). -/
theorem lyapunov_pfts [NormedSpace ℝ E] {D : Set E} {f : E → E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {x : ℝ → E} {x₀ : E} {t₀ lam₁ lam₂ α η θ₀ : ℝ} (hV : IsPosDefOn V D)
    (hV_fderiv : ∀ z ∈ D, z ≠ 0 → HasFDerivAt V (V' z) z)
    (hV_lie : ∀ z ∈ D, z ≠ 0 → V' z (f z) ≤ -lam₁ * V z - lam₂ * V z ^ α + η)
    (hx0 : x t₀ = x₀) (hx_cont : ContinuousOn x (Ici t₀)) (hx_mem : ∀ t ≥ t₀, x t ∈ D)
    (hx_ode : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hη : 0 ≤ η) (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) :
    ∃ T ∈ Icc t₀ (pftsSettlingTimeBound t₀ (V x₀) lam₁ lam₂ α θ₀),
      ∀ t ≥ T, V (x t) ≤ pftsResidualBound lam₁ lam₂ α η θ₀ := by
  obtain ⟨T, hT_mem, hT_res⟩ :=
    lyapunov_pfts_off_countable (S := ∅) (v' := fun t => V' (x t) (f (x t)))
      hV hx_cont hx_mem countable_empty hlam₁ hlam₂ hα₀ hα₁ hη hθ₀ hθ₁
      (fun t ht hxt _ => (hV_fderiv (x t) (hx_mem t ht) hxt).comp_hasDerivWithinAt t (hx_ode t ht))
      (fun t ht hxt _ => hV_lie (x t) (hx_mem t ht) hxt)
  rw [hx0] at hT_mem
  exact ⟨T, hT_mem, hT_res⟩

end AutonomousSystem

end LyapunovStability

/-! ### Non-vacuity benchmark example for FTS, FFTS, and PFTS -/

section SanityWitness

/-- Explicit nonlinear vector field `f(z) = -z - |z| ^ (1/2) * \mathrm{sign}(z)` on `ℝ`. -/
noncomputable def benchmarkVecField (z : ℝ) : ℝ :=
  -z - (if z = 0 then 0 else (if 0 < z then Real.sqrt z else -Real.sqrt (-z)))

/-- Exact closed-form solution `x(t) = (2 * e^{-t/2} - 1)^2` for `0 ≤ t ≤ 2 * ln 2` and `0`
for `t ≥ 2 * ln 2` of `ẋ = -x - √x` starting at `x(0) = 1 ≠ 0`. -/
noncomputable def benchmarkTraj (t : ℝ) : ℝ :=
  if t ≤ 2 * Real.log 2 then (2 * Real.exp (-t / 2) - 1) ^ 2 else 0

private theorem benchmarkVecField_zero : benchmarkVecField 0 = 0 := by simp [benchmarkVecField]

private theorem benchmarkVecField_continuous : Continuous benchmarkVecField := by
  rw [show benchmarkVecField = fun z : ℝ =>
      -z - (Real.sqrt (max z 0) - Real.sqrt (max (-z) 0)) by
    ext z; dsimp [benchmarkVecField]; split_ifs with h0 hp
    · subst h0; simp
    · rw [max_eq_left hp.le, max_eq_right (by linarith), Real.sqrt_zero, sub_zero]
    · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
      rw [max_eq_right hneg.le, max_eq_left (by linarith), Real.sqrt_zero, zero_sub]]
  fun_prop

private theorem benchmarkTraj_continuous : Continuous benchmarkTraj := by
  change Continuous (fun t =>
    if t ≤ 2 * Real.log 2 then (2 * Real.exp (-t / 2) - 1) ^ 2 else 0)
  refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
    fun t ht => ?_
  rw [ht, show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- Joint hypothesis satisfiability witness instantiating `IsPosDefOn`, `lyapunov_fts`,
`lyapunov_ffts`, and `lyapunov_pfts` on the genuine nonlinear ODE
`ẋ = -x - |x|^{1/2} \mathrm{sign}(x)` with quadratic Lyapunov function `V(z) = z^2` and
nonzero initial state `x(0) = 1`. -/
theorem benchmark_lyapunov_nonvacuous :
    let V : ℝ → ℝ := fun z => z ^ 2
    IsPosDefOn V Set.univ ∧ Continuous benchmarkVecField ∧ benchmarkVecField 0 = 0 ∧
      benchmarkTraj 0 = 1 ∧
      (∃ T, 0 ≤ T ∧ T ≤ fftsSettlingTimeBound (V 1) 2 2 (3 / 4) ∧
        ∀ t ≥ T, benchmarkTraj t = 0) ∧
      (∃ T, 0 ≤ T ∧ T ≤ ftsSettlingTimeBound (V 1) 2 (3 / 4) ∧
        ∀ t ≥ T, benchmarkTraj t = 0) ∧
      (∃ T ∈ Icc 0 (pftsSettlingTimeBound 0 (V 1) 2 2 (3 / 4) (1 / 2)),
        ∀ t ≥ T, V (benchmarkTraj t) ≤ pftsResidualBound 2 2 (3 / 4) 1 (1 / 2)) := by
  intro V
  have hV_posDef : IsPosDefOn V Set.univ :=
    ⟨(continuous_pow 2).continuousOn, by simp [V], fun _ _ hz => sq_pos_of_ne_zero hz⟩
  let V' : ℝ → ℝ →L[ℝ] ℝ := fun z => ContinuousLinearMap.toSpanSingleton ℝ (2 * z)
  have hV_fderiv : ∀ z ∈ (Set.univ : Set ℝ), z ≠ 0 → HasFDerivAt V (V' z) z := fun z _ _ => by
    have hd : HasDerivAt V (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact hd.hasFDerivAt
  have hV_lie_ffts : ∀ z ∈ (Set.univ : Set ℝ), z ≠ 0 →
      V' z (benchmarkVecField z) ≤ -2 * V z - 2 * V z ^ (3 / 4 : ℝ) := by
    intro z _ hz
    have ha : 0 < |z| := abs_pos.2 hz
    have hsq_rpow : |z| * Real.sqrt |z| = (z ^ 2) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show |z| * |z| ^ (1 / 2 : ℝ) = |z| ^ (3 / 2 : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add ha, Real.rpow_one],
        ← sq_abs z, ← Real.rpow_natCast |z| 2, ← Real.rpow_mul ha.le]
      ring_nf
    change (ContinuousLinearMap.toSpanSingleton ℝ (2 * z)) (benchmarkVecField z) ≤
      -2 * z ^ 2 - 2 * (z ^ 2) ^ (3 / 4 : ℝ)
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, benchmarkVecField]
    split_ifs with h0 hpos
    · exact (hz h0).elim
    · rw [← hsq_rpow, abs_of_pos hpos]; ring_nf; exact le_rfl
    · rw [← hsq_rpow, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) h0)]; ring_nf; exact le_rfl
  have hx0 : benchmarkTraj 0 = 1 := by
    dsimp [benchmarkTraj]
    have hle : (0 : ℝ) ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
    rw [ite_eq_left_iff.2 fun h => (h hle).elim]; norm_num
  have hx_ode : ∀ t ≥ 0,
      HasDerivWithinAt benchmarkTraj (benchmarkVecField (benchmarkTraj t)) (Ici t) t := by
    intro t _
    let t_hit : ℝ := 2 * Real.log 2
    let u : ℝ → ℝ := fun s => 2 * Real.exp (-s / 2) - 1
    have hu_deriv : ∀ s, HasDerivAt u (-Real.exp (-s / 2)) s := fun s => by
      have h1 : HasDerivAt (fun τ : ℝ => -τ / 2) (-1 / 2) s := by
        convert ((hasDerivAt_id s).const_mul (-1 / 2 : ℝ)) using 1
        · ext τ; dsimp; ring
        · ring
      exact ((h1.exp.const_mul 2).sub_const 1).congr_deriv (by ring)
    have hu_hit : u t_hit = 0 := by
      dsimp [u, t_hit]
      rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
      norm_num
    have htraj_le : ∀ {s : ℝ}, s ≤ t_hit → benchmarkTraj s = (u s) ^ 2 := fun hs =>
      ite_eq_left_iff.2 fun h => (h hs).elim
    have htraj_gt : ∀ {s : ℝ}, t_hit < s → benchmarkTraj s = 0 := fun hs =>
      ite_eq_right_iff.2 fun h => (not_le.2 hs h).elim
    rcases lt_trichotomy t t_hit with hlt | rfl | hgt
    · have hu_pos : 0 < u t := by
        dsimp [u, t_hit] at hlt ⊢
        have h2 := Real.exp_lt_exp.2 (show -Real.log 2 < -t / 2 by linarith)
        rw [Real.exp_neg, Real.exp_log two_pos] at h2; linarith
      have hd_sq : HasDerivAt (fun s => (u s) ^ 2) (2 * u t * (-Real.exp (-t / 2))) t := by
        have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * u t) (u t) := by
          simpa using hasDerivAt_pow 2 (u t)
        exact hpow.comp t (hu_deriv t)
      have hd_within : HasDerivWithinAt benchmarkTraj (2 * u t * (-Real.exp (-t / 2)))
          (Ici t) t := by
        refine hd_sq.hasDerivWithinAt.congr_of_eventuallyEq ?_ (htraj_le hlt.le)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs using htraj_le hs.le
      refine hd_within.congr_deriv ?_
      have hpos_sq : 0 < (u t) ^ 2 := sq_pos_of_pos hu_pos
      rw [htraj_le hlt.le, benchmarkVecField,
        ite_eq_right_iff.2 fun h => (hpos_sq.ne' h).elim,
        ite_eq_left_iff.2 fun h => (h hpos_sq).elim, Real.sqrt_sq hu_pos.le]
      dsimp [u]; ring
    · have htraj_hit : benchmarkTraj t_hit = 0 := by rw [htraj_le le_rfl, hu_hit, sq, mul_zero]
      rw [htraj_hit, benchmarkVecField_zero]
      refine (hasDerivWithinAt_const t_hit (Ici t_hit) (0 : ℝ)).congr_of_eventuallyEq ?_ htraj_hit
      filter_upwards [self_mem_nhdsWithin] with s (hs : t_hit ≤ s)
      exact hs.eq_or_lt.elim (fun heq => heq ▸ htraj_hit) htraj_gt
    · rw [htraj_gt hgt, benchmarkVecField_zero]
      refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_ (htraj_gt hgt)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs using htraj_gt hs
  have hx_cont : ContinuousOn benchmarkTraj (Ici 0) := benchmarkTraj_continuous.continuousOn
  refine ⟨hV_posDef, benchmarkVecField_continuous, benchmarkVecField_zero, hx0, ?_, ?_, ?_⟩
  · exact lyapunov_ffts hV_posDef hV_fderiv hV_lie_ffts hx0 hx_cont
      (fun _ _ => mem_univ _) hx_ode two_pos two_pos (by norm_num)
  · refine lyapunov_fts hV_posDef hV_fderiv (fun z hz hzne => ?_) hx0 hx_cont
      (fun _ _ => mem_univ _) hx_ode two_pos (by norm_num)
    linarith [hV_lie_ffts z hz hzne, sq_nonneg z]
  · refine lyapunov_pfts hV_posDef hV_fderiv (fun z hz hzne => ?_) hx0 hx_cont
      (fun _ _ => mem_univ _) hx_ode two_pos two_pos (by norm_num) (by norm_num)
      zero_le_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [hV_lie_ffts z hz hzne]

end SanityWitness

end Papers.arxiv_2306_08090
