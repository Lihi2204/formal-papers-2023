module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Dashti, Duc-Lam Duong, "Stability
   of particle trajectories of scalar conservation laws and applications in Bayesian inverse
   problems", arXiv:2307.14536 (v1), https://arxiv.org/abs/2307.14536. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_14536.Defs
public import PaperLib.Analysis.NonlinearKineticDecoupling.LipschitzKruzkovExistence
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ConservationPillars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Section 2 (Part I): Conservation Law Well-Posedness and Filippov Trajectory Uniqueness

Formalizes the foundational PDE and Filippov trajectory results of Section 2 of Masoumeh Dashti and
Duc-Lam Duong, *Stability of particle trajectories of scalar conservation laws and applications in
Bayesian inverse problems* (`arXiv:2307.14536v1`, lines 235–508):
1. Kružkov global well-posedness, $L^\infty$ bound, $C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$
   time continuity, and $L^1$ contraction (`kruzkov_wellPosedness_1D`, `\label{thm:Kruzkov}`),
   plus Lucier flux-perturbation $L^1$ stability (`lucier_flux_stability_1D`, `\label{thm:Lucier}`).
2. Lax–Oleinik essential-trace representation, joint upper semicontinuity, and one-sided Filippov
   dissipativity of `filippovVelSet w v` for uniformly convex and uniformly concave $C^2$ fluxes,
   yielding finite-horizon initial-position stability (`trajectory_init_stability_convex`,
   `trajectory_init_stability_concave`, `\label{eq:stab_ini_posit}`), global existence and
   uniqueness (`exists_unique_filippovTrajectoryFrom_convex`,
   `exists_unique_filippovTrajectoryFrom_concave`, `exists_unique_filippovTrajectoryFrom_gen`,
   `\label{thm:uniq_trajectory}`), and a concrete Greenshields shock witness
   (`exists_unique_filippovTrajectoryFrom_greenshields_witness`).
3. Convergence of $\delta_k$-approximate Filippov trajectories
   (`filippovTrajectory_of_tendsto_deltaTrajectories`, `\label{lem:Fil-approx}`).

## Axioms and scope

* Every result in this module is proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Formalization notes

* None in this module (in `\label{d:FilS}`, `filippovVelSet` uses `ODE.filippovInterval` so both
  convex and concave Lax shocks yield nonempty intervals; see `Defs.lean` and `Errata.lean`).
-/

public section
namespace Papers.arxiv_2307_14536

open Bornology ConservationLaw Filter Function MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ENNReal NNReal

/-! ### Section 1: Kružkov Well-Posedness (`thm:Kruzkov`) and Lucier Stability (`thm:Lucier`) -/

section WellPosedness

/-- Compact-set $L^1_{\mathrm{loc}}(\mathbb{R})$ time continuity of 1D Kružkov entropy solutions
on $[0, \infty)$. -/
theorem kruzkov1D_tendsto_l1_compact {f : ℝ → ℝ} {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsKruzkovEntropySolution1D f v₀ v) {K : Set ℝ} (hK : IsCompact K) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun s ↦ ∫ x in K, |v s x - v t x|) (𝓝[Ici 0] t) (𝓝 0) := by
  have htr : Tendsto (fun s ↦ (eLpNorm (fun x ↦ v s x - v t x) 1 (volume.restrict K)).toReal)
      (𝓝[Ici 0] t) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv.tendsto_l1 hK ht)
  refine htr.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
  have hi : IntegrableOn (fun x ↦ v s x - v t x) K volume :=
    ((hv.locallyIntegrable hs).sub (hv.locallyIntegrable ht)).integrableOn_isCompact hK
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

/-- $L^1(\mathrm{Icc}\ a\ b)$ time continuity of 1D Kružkov entropy solutions on $[0, \infty)$:
right-continuous at every $t \ge 0$ (`𝓝[≥] t`) and continuous at every $t > 0$ (`𝓝 t`). -/
theorem kruzkov1D_tendsto_l1_Icc {f : ℝ → ℝ} {v₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsKruzkovEntropySolution1D f v₀ v) {a b t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝[≥] t) (𝓝 0) ∧
      (0 < t → Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝 t) (𝓝 0)) := by
  have hc := kruzkov1D_tendsto_l1_compact hv (isCompact_Icc (a := a) (b := b)) ht
  refine ⟨hc.mono_left (nhdsWithin_mono t (Ici_subset_Ici.mpr ht)), fun ht_pos ↦ ?_⟩
  rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset (isOpen_Ioi.mem_nhds ht_pos) Ioi_subset_Ici_self)]
    at hc

/-- **Kružkov global well-posedness (`\label{thm:Kruzkov}`)** for 1D scalar conservation laws with
locally Lipschitz flux `f` and `v₀ ∈ L^∞(ℝ)`. -/
theorem kruzkov_wellPosedness_1D {f : ℝ → ℝ} (hf : LocallyLipschitz f) {v₀ : ℝ → ℝ}
    (hv₀ : MemLp v₀ ∞ volume) :
    ∃ v : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f v₀ v ∧
      (∀ w : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f v₀ w →
        ∀ t ≥ 0, w t =ᵐ[volume] v t) ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume, |v t x| ≤ (eLpNorm v₀ ∞ volume).toReal) ∧
      (∀ a b : ℝ, ∀ t ≥ 0,
        Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝[≥] t) (𝓝 0) ∧
          (0 < t → Tendsto (fun s ↦ ∫ x in Icc a b, |v s x - v t x|) (𝓝 t) (𝓝 0))) ∧
      (∀ (v₀' : ℝ → ℝ) (v' : ℝ → ℝ → ℝ), MemLp v₀' ∞ volume →
        IsKruzkovEntropySolution1D f v₀' v' → Integrable (fun x ↦ v₀ x - v₀' x) volume →
        ∀ t ≥ 0, Integrable (fun x ↦ v t x - v' t x) volume ∧
          ∫ x, |v t x - v' t x| ≤ ∫ x, |v₀ x - v₀' x|) := by
  obtain ⟨v, hv⟩ := kruzkov1D_exists_locLip hf hv₀
  exact ⟨v, hv, fun w hw t ht ↦ kruzkov1D_uniqueness_ae_locLip hf hv₀ hv hw ht,
    fun t ht ↦ kruzkov1D_ae_abs_le_locLip hf hv₀ hv ht,
    fun a b t ht ↦ kruzkov1D_tendsto_l1_Icc hv ht,
    fun v₀' v' hv₀' hv' hint t ht ↦
      kruzkov1D_l1_contraction_locLip hf hv₀ hv₀' hv hv' hint ht⟩

/-- **Lucier flux-perturbation $L^1$ stability (`\label{thm:Lucier}`)** for locally Lipschitz
fluxes `f, g` and initial datum `v₀ ∈ L^∞(ℝ) ∩ BV(ℝ)` with total variation at most `V`. -/
theorem lucier_flux_stability_1D {f g : ℝ → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) {V : ℝ} (hV : 0 ≤ V)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ v₀ ≤ ENNReal.ofReal V)
    {v v' : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    (hv' : IsKruzkovEntropySolution1D g v₀ v') {L : ℝ≥0}
    (hdiff_lip : LipschitzWith L (fun s ↦ f s - g s)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ v t x - v' t x) volume ∧ ∫ x, |v t x - v' t x| ≤ (L : ℝ) * V * t :=
  kruzkov1D_lucier_l1_stability_sameInit hf hg hv₀ hv hv' hV htv₀ hdiff_lip ht

end WellPosedness

/-! ### Section 2: Filippov Traces, Joint USC, One-Sided Stability, and Uniqueness -/

section TraceAndUniqueness

private lemma locallyLipschitz_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    LocallyLipschitz f :=
  (hf.of_le (by norm_num)).locallyLipschitz

private lemma deriv_deriv_neg_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun r ↦ -f (-r))) s = -deriv (deriv f) (-s) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1_cd : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hf'1 : Differentiable ℝ (deriv f) := hf'1_cd.differentiable one_ne_zero
  have hd1 : deriv (fun r ↦ -f (-r)) = fun r ↦ deriv f (-r) := funext fun r ↦ by
    simpa [Function.comp_def] using ((hf1 (-r)).hasDerivAt.comp r (hasDerivAt_id' r).neg).neg.deriv
  rw [hd1]
  simpa [Function.comp_def] using ((hf'1 (-s)).hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

private lemma deriv_deriv_neg_comp_neg_ge {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c) {s : ℝ} (hs : s ∈ Icc (-M) M) :
    c ≤ deriv (deriv (fun r ↦ -f (-r))) s := by
  rw [deriv_deriv_neg_comp_neg hf s]
  linarith [hconc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]

private lemma ae_abs_neg_le {v₀ : ℝ → ℝ} {M : ℝ} (h : ∀ᵐ x ∂volume, |v₀ x| ≤ M) :
    ∀ᵐ x ∂volume, |(-v₀) x| ≤ M :=
  h.mono fun _ hy ↦ by simpa only [Pi.neg_apply, abs_neg] using hy

private lemma satisfiesVelocityConvexAssump_comp_neg {w : ℝ → ℝ}
    (hw : SatisfiesVelocityConcaveAssump w) :
    SatisfiesVelocityConvexAssump (fun s ↦ w (-s)) := by
  obtain ⟨hc, hb, ha⟩ := satisfiesVelocityConcaveAssump_iff.mp hw
  refine satisfiesVelocityConvexAssump_iff.mpr ⟨hc.comp continuous_neg, hb.subset ?_,
    fun a b hab ↦ ha (neg_le_neg hab)⟩
  rintro y ⟨s, rfl⟩; exact ⟨-s, rfl⟩

private lemma lipschitzOnWith_comp_neg {w : ℝ → ℝ} {M : ℝ} {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) :
    LipschitzOnWith Lw (fun s ↦ w (-s)) (Icc (-M) M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 := hw_lip.dist_le_mul (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa only [dist_neg_neg] using h1

private lemma exists_abs_le_of_isBounded_range {w : ℝ → ℝ} (hw : IsBounded (range w)) :
    ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ s : ℝ, |w s| ≤ Mw := by
  obtain ⟨C, hC⟩ := hw.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using (hC (w s) ⟨s, rfl⟩).trans (le_max_left C 0)

private lemma abs_mem_filippovVelSet_le {w : ℝ → ℝ} {Mw : ℝ} (hw_bd : ∀ s : ℝ, |w s| ≤ Mw)
    {v : ℝ → ℝ → ℝ} {t x ξ : ℝ} (hξ : ξ ∈ filippovVelSet w v t x) : |ξ| ≤ Mw := by
  rw [filippovVelSet_apply, ODE.mem_filippovInterval_iff] at hξ
  have h1 := abs_le.mp (hw_bd (essRightTrace (v t) x))
  have h2 := abs_le.mp (hw_bd (essLeftTrace (v t) x))
  exact abs_le.mpr ⟨(le_min h1.1 h2.1).trans hξ.1, hξ.2.trans (max_le h1.2 h2.2)⟩

private lemma laxOleinikExt_abs_limits_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀_loc : LocallyIntegrable v₀ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
    |leftLimit (vtilde t) x| ≤ M ∧ |rightLimit (vtilde t) x| ≤ M := by
  intro vtilde
  have hjc := (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd
    ht).isJumpContinuous
  have hbd : ∀ y : ℝ, |vtilde t y| ≤ M := abs_laxOleinikCanonicalSol_le
    (contDiff_convexFluxExtension hf) (strictConvexOn_convexFluxExtension hf hM hc hf'')
    hM hv₀_loc hv₀_bd ht
  exact hjc.abs_limits_le_of_ae_abs_le (Eventually.of_forall hbd) x

private lemma infDist_Icc_lt_of_open_enclosure {a b ξ ε : ℝ} (hε : 0 < ε) (hab : a ≤ b)
    (hlo : a - ε < ξ) (hhi : ξ < b + ε) : Metric.infDist ξ (Icc a b) < ε := by
  rcases lt_or_ge ξ a with hlt | hge
  · have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    refine (Metric.infDist_le_dist_of_mem ha_mem).trans_lt ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    linarith
  · rcases lt_or_ge b ξ with hgt | hle
    · have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
      refine (Metric.infDist_le_dist_of_mem hb_mem).trans_lt ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith
    · have hmem : ξ ∈ Icc a b := ⟨hge, hle⟩
      rw [Metric.infDist_zero_of_mem hmem]
      exact hε

/-- Characterization of `filippovVelSet w v t x` for `t > 0` in the uniformly convex regime via
one-sided jump limits of the canonical Lax–Oleinik entropy solution. -/
theorem filippovVelSet_eq_Icc_laxOleinik_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
    filippovVelSet w v t x =
      Icc (w (rightLimit (vtilde t) x)) (w (leftLimit (vtilde t) x)) := by
  intro vtilde
  have hv₀_loc := hv₀.locallyIntegrable le_top
  have hvtilde_sol : IsKruzkovEntropySolution1D f v₀ vtilde :=
    isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf hM hc hf'' hv₀_loc hv₀_bd
  have hae : v t =ᵐ[volume] vtilde t :=
    kruzkov1D_uniqueness_ae_locLip (locallyLipschitz_of_contDiff2 hf) hv₀ hvtilde_sol hv ht.le
  have hol := hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd ht
  have hjc := hol.isJumpContinuous
  have hr : essRightTrace (v t) x = rightLimit (vtilde t) x :=
    (essRightTrace_congr_ae hae x).trans (essRightTrace_eq_rightLimit hjc x)
  have hl : essLeftTrace (v t) x = leftLimit (vtilde t) x :=
    (essLeftTrace_congr_ae hae x).trans (essLeftTrace_eq_leftLimit hjc x)
  have hle : rightLimit (vtilde t) x ≤ leftLimit (vtilde t) x :=
    hol.hasLowerOleinikBoundAe.rightLimit_le_leftLimit hjc x
  have hw_mono := (satisfiesVelocityConvexAssump_iff.mp hw).2.2
  rw [filippovVelSet_apply, hr, hl, ODE.filippovInterval_of_le (hw_mono hle)]

/-- Essential spatial-trace ordering `essRightTrace (v t) x ≤ essLeftTrace (v t) x` (`v(x+, t) ≤
v(x-, t)`) for uniformly convex fluxes and `t > 0`. -/
theorem essRightTrace_le_essLeftTrace_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    essRightTrace (v t) x ≤ essLeftTrace (v t) x := by
  let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
  have hv₀_loc := hv₀.locallyIntegrable le_top
  have hvtilde_sol :=
    isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf hM hc hf'' hv₀_loc hv₀_bd
  have hae := kruzkov1D_uniqueness_ae_locLip (locallyLipschitz_of_contDiff2 hf) hv₀ hvtilde_sol hv
    ht.le
  have hol := hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd ht
  have hjc := hol.isJumpContinuous
  rw [essRightTrace_congr_ae hae x, essLeftTrace_congr_ae hae x,
    essRightTrace_eq_rightLimit hjc x, essLeftTrace_eq_leftLimit hjc x]
  exact hol.hasLowerOleinikBoundAe.rightLimit_le_leftLimit hjc x

/-- **Joint upper semicontinuity** of `filippovVelSet w v` on `(0, ∞) × ℝ` in the uniformly
convex regime. -/
theorem filippovVelSet_usc_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {t : ℝ} (ht : 0 < t) (x : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s > 0, |s - t| < η → ∀ y : ℝ, dist y x < η →
      ∀ ξ ∈ filippovVelSet w v s y, Metric.infDist ξ (filippovVelSet w v t x) < ε := by
  let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
  have hv₀_loc := hv₀.locallyIntegrable le_top
  have hvtilde_sol :=
    isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf hM hc hf'' hv₀_loc hv₀_bd
  have hol_t := hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd
    ht
  have hjc_t := hol_t.isJumpContinuous
  let lR := rightLimit (vtilde t) x
  let lL := leftLimit (vtilde t) x
  obtain ⟨hw_cont, -, hw_mono⟩ := satisfiesVelocityConvexAssump_iff.mp hw
  have hle_t : w lR ≤ w lL := hw_mono (hol_t.hasLowerOleinikBoundAe.rightLimit_le_leftLimit hjc_t x)
  obtain ⟨δR, hδR_pos, hδR⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt (x := lR)) ε hε
  obtain ⟨δL, hδL_pos, hδL⟩ := Metric.continuousAt_iff.mp (hw_cont.continuousAt (x := lL)) ε hε
  let δ₁ := min δR δL
  have hδ₁ : 0 < δ₁ := lt_min hδR_pos hδL_pos
  let C₀ := 2 / (c * t)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have havgR := tendsto_inv_mul_intervalIntegral_add_nhdsGT hjc_t.locallyIntegrable
    (hjc_t.tendsto_rightLimit x)
  have havgL := tendsto_inv_mul_intervalIntegral_sub_nhdsGT hjc_t.locallyIntegrable
    (hjc_t.tendsto_leftLimit x)
  have hIoo : ∀ᶠ h in 𝓝[>] 0, h ∈ Ioo 0 (δ₁ / (4 * (C₀ + 1))) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨h, ⟨hh_pos, hh_lt⟩, hR_gt, hL_lt⟩ := (hIoo.and
    ((havgR.eventually (Ioi_mem_nhds (by linarith : lR - δ₁ / 4 < lR))).and
      (havgL.eventually (Iio_mem_nhds (by linarith : lL < lL + δ₁ / 4))))).exists
  have hCh_lt : C₀ * h < δ₁ / 4 := by
    have hpos : 0 < C₀ + 1 := by positivity
    calc C₀ * h < (C₀ + 1) * h := mul_lt_mul_of_pos_right (by linarith) hh_pos
      _ < (C₀ + 1) * (δ₁ / (4 * (C₀ + 1))) := mul_lt_mul_of_pos_left hh_lt hpos
      _ = δ₁ / 4 := by field_simp [hpos.ne']
  let K : Set ℝ := Icc (x - 1 - h) (x + h + 1)
  have hl1_t := (kruzkov1D_tendsto_l1_Icc hvtilde_sol ht.le (a := x - 1 - h) (b := x + h + 1)).2 ht
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhds_nhds.mp hl1_t (h * (δ₁ / 4)) (by positivity)
  let P : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, vtilde t u
  have hP_cont : Continuous P := intervalIntegral.continuous_primitive
    (fun a b ↦ (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
  let gR : ℝ → ℝ := fun z ↦ ∫ u in z..(z + h), vtilde t u
  let gL : ℝ → ℝ := fun z ↦ ∫ u in (z - h)..z, vtilde t u
  have hgR_eq : gR = fun z ↦ P (z + h) - P z := funext fun z ↦ by
    dsimp only [gR, P]
    rw [intervalIntegral.integral_interval_sub_left
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable]
  have hgL_eq : gL = fun z ↦ P z - P (z - h) := funext fun z ↦ by
    dsimp only [gL, P]
    rw [intervalIntegral.integral_interval_sub_left
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable]
  have hgR_cont : Continuous gR := by rw [hgR_eq]; exact (hP_cont.comp (by fun_prop)).sub hP_cont
  have hgL_cont : Continuous gL := by rw [hgL_eq]; exact hP_cont.sub (hP_cont.comp (by fun_prop))
  obtain ⟨ηR, hηR_pos, hηR⟩ :=
    Metric.continuousAt_iff.mp (hgR_cont.continuousAt (x := x)) (h * (δ₁ / 4)) (by positivity)
  obtain ⟨ηL, hηL_pos, hηL⟩ :=
    Metric.continuousAt_iff.mp (hgL_cont.continuousAt (x := x)) (h * (δ₁ / 4)) (by positivity)
  let η : ℝ := min (min (t / 2) 1) (min η₁ (min ηR ηL))
  refine ⟨η, lt_min (lt_min (half_pos ht) zero_lt_one) (lt_min hη₁_pos (lt_min hηR_pos hηL_pos)),
    fun s hs hst y hyx ξ hξ ↦ ?_⟩
  have hst_t2 : |s - t| < t / 2 := hst.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_ge : t / 2 ≤ s := by linarith [(abs_lt.mp hst_t2).1]
  have hst_η1 : dist s t < η₁ := by
    rw [Real.dist_eq]; exact hst.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyx_1 : |y - x| < 1 := by
    simpa [Real.dist_eq] using hyx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hyx_R : dist y x < ηR :=
    hyx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hyx_L : dist y x < ηL :=
    hyx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcs_le : 1 / (c * s) ≤ C₀ := by
    have hct2 : 0 < c * (t / 2) := by positivity
    have h1 : 1 / (c * s) ≤ 1 / (c * (t / 2)) :=
      one_div_le_one_div_of_le hct2 (mul_le_mul_of_nonneg_left hs_ge hc.le)
    exact h1.trans_eq (by dsimp only [C₀]; field_simp)
  have hol_s :=
    (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd hs).mono
      hcs_le le_rfl
  have hjc_s := hol_s.isJumpContinuous
  have hl1_s : ∫ z in K, |vtilde s z - vtilde t z| < h * (δ₁ / 4) := by
    have hmem := hη₁ hst_η1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hmem
  have hint_diff_K : IntegrableOn (fun z ↦ |vtilde s z - vtilde t z|) K volume :=
    ((hjc_s.locallyIntegrable.sub hjc_t.locallyIntegrable).integrableOn_isCompact
      isCompact_Icc).abs
  have hl1_R : |∫ z in y..(y + h), (vtilde s z - vtilde t z)| < h * (δ₁ / 4) := by
    have hsub : Ioc y (y + h) ⊆ K := fun z hz ↦
      ⟨by linarith [(abs_lt.mp hyx_1).1, hz.1], by linarith [(abs_lt.mp hyx_1).2, hz.2]⟩
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : y ≤ y + h)).trans_lt ?_
    rw [intervalIntegral.integral_of_le (by linarith : y ≤ y + h)]
    exact (setIntegral_mono_set hint_diff_K (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub)).trans_lt hl1_s
  have hl1_L : |∫ z in (y - h)..y, (vtilde s z - vtilde t z)| < h * (δ₁ / 4) := by
    have hsub : Ioc (y - h) y ⊆ K := fun z hz ↦
      ⟨by linarith [(abs_lt.mp hyx_1).1, hz.1], by linarith [(abs_lt.mp hyx_1).2, hz.2]⟩
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : y - h ≤ y)).trans_lt ?_
    rw [intervalIntegral.integral_of_le (by linarith : y - h ≤ y)]
    exact (setIntegral_mono_set hint_diff_K (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub)).trans_lt hl1_s
  have havg_R_bd : lR - δ₁ < h⁻¹ * (∫ z in y..(y + h), vtilde s z) - C₀ * h := by
    have hint_s : IntervalIntegrable (vtilde s) volume y (y + h) :=
      (hjc_s.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hint_t : IntervalIntegrable (vtilde t) volume y (y + h) :=
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hdiff : (∫ z in y..(y + h), vtilde s z) - gR y =
        ∫ z in y..(y + h), (vtilde s z - vtilde t z) := by
      dsimp only [gR]; rw [intervalIntegral.integral_sub hint_s hint_t]
    have hxyR : |gR y - gR x| < h * (δ₁ / 4) := by simpa [Real.dist_eq] using hηR hyx_R
    have htri : |(∫ z in y..(y + h), vtilde s z) - gR x| < 2 * (h * (δ₁ / 4)) := by
      have heq : (∫ z in y..(y + h), vtilde s z) - gR x =
          ((∫ z in y..(y + h), vtilde s z) - gR y) + (gR y - gR x) := by ring
      rw [heq]; refine (abs_add_le _ _).trans_lt ?_; rw [hdiff]; linarith
    have hmul : |h⁻¹ * (∫ z in y..(y + h), vtilde s z) - h⁻¹ * gR x| < 2 * (δ₁ / 4) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
      calc h⁻¹ * |(∫ z in y..(y + h), vtilde s z) - gR x|
          < h⁻¹ * (2 * (h * (δ₁ / 4))) := mul_lt_mul_of_pos_left htri (inv_pos.mpr hh_pos)
        _ = 2 * (δ₁ / 4) := by field_simp [hh_pos.ne']
    linarith [(abs_lt.mp hmul).1, hR_gt, hCh_lt]
  have havg_L_bd : h⁻¹ * (∫ z in (y - h)..y, vtilde s z) + C₀ * h < lL + δ₁ := by
    have hint_s : IntervalIntegrable (vtilde s) volume (y - h) y :=
      (hjc_s.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hint_t : IntervalIntegrable (vtilde t) volume (y - h) y :=
      (hjc_t.locallyIntegrable.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hdiff : (∫ z in (y - h)..y, vtilde s z) - gL y =
        ∫ z in (y - h)..y, (vtilde s z - vtilde t z) := by
      dsimp only [gL]; rw [intervalIntegral.integral_sub hint_s hint_t]
    have hxyL : |gL y - gL x| < h * (δ₁ / 4) := by simpa [Real.dist_eq] using hηL hyx_L
    have htri : |(∫ z in (y - h)..y, vtilde s z) - gL x| < 2 * (h * (δ₁ / 4)) := by
      have heq : (∫ z in (y - h)..y, vtilde s z) - gL x =
          ((∫ z in (y - h)..y, vtilde s z) - gL y) + (gL y - gL x) := by ring
      rw [heq]; refine (abs_add_le _ _).trans_lt ?_; rw [hdiff]; linarith
    have hmul : |h⁻¹ * (∫ z in (y - h)..y, vtilde s z) - h⁻¹ * gL x| < 2 * (δ₁ / 4) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
      calc h⁻¹ * |(∫ z in (y - h)..y, vtilde s z) - gL x|
          < h⁻¹ * (2 * (h * (δ₁ / 4))) := mul_lt_mul_of_pos_left htri (inv_pos.mpr hh_pos)
        _ = 2 * (δ₁ / 4) := by field_simp [hh_pos.ne']
    linarith [(abs_lt.mp hmul).2, hL_lt, hCh_lt]
  have hr_lim_gt : lR - δ₁ < rightLimit (vtilde s) y := by
    have havg := hol_s.hasLowerOleinikBoundAe.avg_sub_le_rightLimit hC₀_nn hh_pos
      hjc_s.locallyIntegrable (hjc_s.tendsto_rightLimit y)
    simp only [sub_zero] at havg
    exact havg_R_bd.trans_le havg
  have hl_lim_lt : leftLimit (vtilde s) y < lL + δ₁ := by
    have havg := hol_s.hasLowerOleinikBoundAe.leftLimit_le_avg_add hC₀_nn hh_pos
      hjc_s.locallyIntegrable (hjc_s.tendsto_leftLimit y)
    simp only [add_zero] at havg
    exact havg.trans_lt havg_L_bd
  have hwR_gt : w lR - ε < w (rightLimit (vtilde s) y) := by
    rcases le_or_gt lR (rightLimit (vtilde s) y) with hle | hlt
    · linarith [hw_mono hle]
    · have hd : dist (rightLimit (vtilde s) y) lR < δR := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        linarith [min_le_left δR δL]
      have hwd : |w (rightLimit (vtilde s) y) - w lR| < ε := by
        simpa [Real.dist_eq] using hδR hd
      linarith [(abs_lt.mp hwd).1]
  have hwL_lt : w (leftLimit (vtilde s) y) < w lL + ε := by
    rcases le_or_gt (leftLimit (vtilde s) y) lL with hle | hlt
    · linarith [hw_mono hle]
    · have hd : dist (leftLimit (vtilde s) y) lL < δL := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
        linarith [min_le_right δR δL]
      have hwd : |w (leftLimit (vtilde s) y) - w lL| < ε := by
        simpa [Real.dist_eq] using hδL hd
      linarith [(abs_lt.mp hwd).2]
  rw [filippovVelSet_eq_Icc_laxOleinik_convex hf hM hc hf'' hv₀ hv₀_bd hv hw hs y] at hξ
  rw [filippovVelSet_eq_Icc_laxOleinik_convex hf hM hc hf'' hv₀ hv₀_bd hv hw ht x]
  exact infDist_Icc_lt_of_open_enclosure hε hle_t (hwR_gt.trans_le hξ.1) (hξ.2.trans_lt hwL_lt)

/-- **One-sided Filippov dissipativity** of `filippovVelSet w v` for uniformly convex $C^2$
fluxes: `(x₁ - x₂) * (ξ₁ - ξ₂) ≤ ((Lw : ℝ) / (c * t)) * (x₁ - x₂) ^ 2` for all `t > 0`. -/
theorem filippovVelSet_oneSided_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t : ℝ} (ht : 0 < t)
    (x₁ x₂ : ℝ) {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ filippovVelSet w v t x₁)
    (hξ₂ : ξ₂ ∈ filippovVelSet w v t x₂) :
    (x₁ - x₂) * (ξ₁ - ξ₂) ≤ ((Lw : ℝ) / (c * t)) * (x₁ - x₂) ^ 2 := by
  wlog hlt : x₂ < x₁ generalizing x₁ x₂ ξ₁ ξ₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · simp
    · have hswap := this x₂ x₁ hξ₂ hξ₁ hgt
      linarith [show (x₁ - x₂) * (ξ₁ - ξ₂) = (x₂ - x₁) * (ξ₂ - ξ₁) by ring,
        show (x₁ - x₂) ^ 2 = (x₂ - x₁) ^ 2 by ring]
  rw [filippovVelSet_eq_Icc_laxOleinik_convex hf hM hc hf'' hv₀ hv₀_bd hv hw ht x₁] at hξ₁
  rw [filippovVelSet_eq_Icc_laxOleinik_convex hf hM hc hf'' hv₀ hv₀_bd hv hw ht x₂] at hξ₂
  let vtilde := laxOleinikCanonicalSol (convexFluxExtension f M) M v₀
  have hv₀_loc := hv₀.locallyIntegrable le_top
  have hdiff_nn : 0 ≤ x₁ - x₂ := sub_pos.mpr hlt |>.le
  have h1_mem : leftLimit (vtilde t) x₁ ∈ Icc (-M) M :=
    abs_le.mp (laxOleinikExt_abs_limits_le hf hM hc hf'' hv₀_loc hv₀_bd ht x₁).1
  have h2_mem : rightLimit (vtilde t) x₂ ∈ Icc (-M) M :=
    abs_le.mp (laxOleinikExt_abs_limits_le hf hM hc hf'' hv₀_loc hv₀_bd ht x₂).2
  have hvel_le : ξ₁ - ξ₂ ≤ ((Lw : ℝ) / (c * t)) * (x₁ - x₂) := by
    rcases le_or_gt (leftLimit (vtilde t) x₁) (rightLimit (vtilde t) x₂) with hle | hgt
    · have hw_mono := (satisfiesVelocityConvexAssump_iff.mp hw).2.2
      have hw_le : w (leftLimit (vtilde t) x₁) ≤ w (rightLimit (vtilde t) x₂) := hw_mono hle
      have hpos : 0 ≤ ((Lw : ℝ) / (c * t)) * (x₁ - x₂) := by positivity
      linarith [hξ₁.2, hξ₂.1]
    · have hw_diff : w (leftLimit (vtilde t) x₁) - w (rightLimit (vtilde t) x₂) ≤
          (Lw : ℝ) * (leftLimit (vtilde t) x₁ - rightLimit (vtilde t) x₂) := by
        have hd := hw_lip.dist_le_mul _ h1_mem _ h2_mem
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hd
        exact (le_abs_self _).trans hd
      have hol := hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf hM hc hf'' hv₀_loc hv₀_bd
        ht
      have hol_diff : leftLimit (vtilde t) x₁ - rightLimit (vtilde t) x₂ ≤
          (1 / (c * t)) * (x₁ - x₂) := by
        simpa using hol.hasLowerOleinikBoundAe.leftLimit_sub_rightLimit_le hol.isJumpContinuous hlt
      have hmul := mul_le_mul_of_nonneg_left hol_diff (NNReal.coe_nonneg Lw)
      calc ξ₁ - ξ₂
          ≤ w (leftLimit (vtilde t) x₁) - w (rightLimit (vtilde t) x₂) := by
            linarith [hξ₁.2, hξ₂.1]
        _ ≤ (Lw : ℝ) * (leftLimit (vtilde t) x₁ - rightLimit (vtilde t) x₂) := hw_diff
        _ ≤ (Lw : ℝ) * ((1 / (c * t)) * (x₁ - x₂)) := hmul
        _ = ((Lw : ℝ) / (c * t)) * (x₁ - x₂) := by ring
  calc (x₁ - x₂) * (ξ₁ - ξ₂)
      ≤ (x₁ - x₂) * (((Lw : ℝ) / (c * t)) * (x₁ - x₂)) :=
        mul_le_mul_of_nonneg_left hvel_le hdiff_nn
    _ = ((Lw : ℝ) / (c * t)) * (x₁ - x₂) ^ 2 := by ring

/-- **Initial-position stability (`\label{eq:stab_ini_posit}`), convex case**: for `0 < t₀ ≤ T`
and two Filippov trajectories `x, y` on `[t₀, T]` starting at `x₀, y₀`,
`(x t - y t) ^ 2 ≤ (x₀ - y₀) ^ 2 * (t / t₀) ^ (2 * Lw / c)` for all `t ∈ [t₀, T]`. -/
theorem trajectory_init_stability_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ y₀ : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    {x y : ℝ → ℝ} (hx : IsFilippovTrajectoryOn w v t₀ T x₀ x)
    (hy : IsFilippovTrajectoryOn w v t₀ T y₀ y) :
    ∀ t ∈ Icc t₀ T, (x t - y t) ^ 2 ≤ (x₀ - y₀) ^ 2 * (t / t₀) ^ (2 * (Lw : ℝ) / c) := by
  rw [isFilippovTrajectoryOn_iff] at hx hy
  have hoss : ∀ᵐ t ∂(volume.restrict (Icc t₀ T)),
      (x t - y t) * (deriv x t - deriv y t) ≤ ((Lw : ℝ) / c / t) * (x t - y t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hx.2.ae_hasDerivAt_mem hT,
      hy.2.ae_hasDerivAt_mem hT] with t ht ⟨_, hx_mem⟩ ⟨_, hy_mem⟩
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    simpa [div_div] using filippovVelSet_oneSided_convex hf hM hc hf'' hv₀ hv₀_bd hv hw hw_lip
      ht_pos (x t) (y t) hx_mem hy_mem
  have hbd := ODE.sq_sub_le_of_oneSided_invTime_filippov ht₀ hT
    hx.2.isAbsolutelyContinuousOn hy.2.isAbsolutelyContinuousOn hoss
  intro t ht
  have ht_bd := hbd t ht
  rwa [hx.1, hy.1, show 2 * ((Lw : ℝ) / c) = 2 * (Lw : ℝ) / c by ring] at ht_bd

/-- Finite-horizon uniqueness of Filippov trajectories starting from `x₀` at `t₀ > 0`
(convex case). -/
theorem eqOn_filippovTrajectoryOn_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    {x y : ℝ → ℝ} (hx : IsFilippovTrajectoryOn w v t₀ T x₀ x)
    (hy : IsFilippovTrajectoryOn w v t₀ T x₀ y) :
    EqOn x y (Icc t₀ T) := fun t ht ↦ by
  have hsq := trajectory_init_stability_convex hf hM hc hf'' hv₀ hv₀_bd hv hw hw_lip ht₀ hT hx hy t
    ht
  rw [sub_self, zero_pow two_ne_zero, zero_mul] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Existence and uniqueness of Filippov trajectories (`\label{thm:uniq_trajectory}`), convex
case**: for `t₀ > 0` and `x₀ : ℝ`, there exists a unique global forward Filippov trajectory on
`[t₀, ∞)` starting at `(t₀, x₀)`. -/
theorem exists_unique_filippovTrajectoryFrom_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    ∃ z : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z ∧
      ∀ z' : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z' → EqOn z' z (Ici t₀) := by
  obtain ⟨Mw, hMw, hw_bd⟩ :=
    exists_abs_le_of_isBounded_range (satisfiesVelocityConvexAssump_iff.mp hw).2.1
  have hF_val : ∀ t ≥ t₀, ∀ x : ℝ,
      (filippovVelSet w v t x).Nonempty ∧ IsClosed (filippovVelSet w v t x) ∧
        Convex ℝ (filippovVelSet w v t x) := fun t _ x ↦ by
    rw [filippovVelSet_apply]
    exact ⟨ODE.nonempty_filippovInterval _ _, (ODE.isCompact_filippovInterval _ _).isClosed,
      ODE.convex_filippovInterval _ _⟩
  have hF_bdd : ∀ T > t₀, ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc t₀ T, ∀ x ξ,
      ξ ∈ filippovVelSet w v t x → ‖ξ‖ ≤ B := fun _ _ ↦ ⟨Mw, hMw, fun t _ x ξ hξ ↦ by
    rw [Real.norm_eq_abs]; exact abs_mem_filippovVelSet_le hw_bd hξ⟩
  have hF_usc : ∀ t ≥ t₀, ∀ x : ℝ, ∀ ε > 0, ∃ η > 0,
      ∀ s ≥ t₀, |s - t| < η → ∀ y : ℝ, dist y x < η →
        ∀ ξ ∈ filippovVelSet w v s y, Metric.infDist ξ (filippovVelSet w v t x) < ε :=
    fun t ht x ε hε ↦ by
      obtain ⟨η, hη, husc⟩ := filippovVelSet_usc_convex hf hM hc hf'' hv₀ hv₀_bd hv hw
        (ht₀.trans_le ht) x hε
      exact ⟨η, hη, fun s hs hst y hyx ξ hξ ↦ husc s (ht₀.trans_le hs) hst y hyx ξ hξ⟩
  obtain ⟨z, hz_init, hz_sol⟩ := ODE.exists_isNonautDiffInclusionSolFrom_filippov
    hF_val hF_bdd hF_usc x₀
  refine ⟨z, isFilippovTrajectoryFrom_iff.mpr ⟨hz_init, hz_sol⟩, fun z' hz' ↦ ?_⟩
  rw [isFilippovTrajectoryFrom_iff] at hz'
  refine ODE.eqOn_of_isNonautDiffInclusionSolFrom_oneSided (l := fun t ↦ (Lw : ℝ) / (c * t))
    (fun T hT ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hT.le]
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht ↦
        (mul_pos hc (ht₀.trans_le ht.1)).ne'))
    (fun T hT ↦ ?_) hz'.2 hz_sol (by rw [hz'.1, hz_init])
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x₁ x₂ ξ₁ hξ₁ ξ₂ hξ₂
  exact filippovVelSet_oneSided_convex hf hM hc hf'' hv₀ hv₀_bd hv hw hw_lip
    (ht₀.trans_le ht.1) x₁ x₂ hξ₁ hξ₂

/-- State-flux negation duality `filippovVelSet w v t x = filippovVelSet (w ∘ (-·)) (-v) t x`
reducing uniformly concave $C^2$ conservation laws to the uniformly convex regime. -/
theorem filippovVelSet_concave_eq_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    (w : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    filippovVelSet w v t x = filippovVelSet (fun s ↦ w (-s)) (fun s y ↦ -v s y) t x := by
  let fneg : ℝ → ℝ := fun s ↦ -f (-s)
  let vneg : ℝ → ℝ → ℝ := fun s y ↦ -v s y
  have hf_neg : ContDiff ℝ 2 fneg := (hf.comp contDiff_neg).neg
  have hf''_neg : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv fneg) s :=
    fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs
  have hv₀_neg_bd := ae_abs_neg_le hv₀_bd
  let vtilde_neg := laxOleinikCanonicalSol (convexFluxExtension fneg M) M (-v₀)
  have hv₀_neg_loc := hv₀.neg.locallyIntegrable le_top
  have hvtilde_sol :=
    isKruzkovEntropySolution1D_laxOleinik_convexFluxExtension hf_neg hM hc hf''_neg
      hv₀_neg_loc hv₀_neg_bd
  have hae_neg : vneg t =ᵐ[volume] vtilde_neg t := kruzkov1D_uniqueness_ae_locLip
    (locallyLipschitz_of_contDiff2 hf_neg) hv₀.neg hvtilde_sol
    (isKruzkovEntropySolution1D_neg_flux hv) ht.le
  have hae : v t =ᵐ[volume] fun u ↦ -vtilde_neg t u := hae_neg.mono fun y hy ↦ by
    have h1 : -v t y = vtilde_neg t y := hy; linarith
  have hjc_neg := (hasLowerOleinikBound_laxOleinikCanonicalSol_extension hf_neg hM hc hf''_neg
    hv₀_neg_loc hv₀_neg_bd ht).isJumpContinuous
  have hjc := hjc_neg.neg
  have hr : essRightTrace (v t) x = -rightLimit (vtilde_neg t) x := by
    rw [essRightTrace_congr_ae hae x, essRightTrace_eq_rightLimit hjc x, hjc_neg.rightLimit_neg x]
  have hl : essLeftTrace (v t) x = -leftLimit (vtilde_neg t) x := by
    rw [essLeftTrace_congr_ae hae x, essLeftTrace_eq_leftLimit hjc x, hjc_neg.leftLimit_neg x]
  have hr_neg : essRightTrace (vneg t) x = rightLimit (vtilde_neg t) x :=
    (essRightTrace_congr_ae hae_neg x).trans (essRightTrace_eq_rightLimit hjc_neg x)
  have hl_neg : essLeftTrace (vneg t) x = leftLimit (vtilde_neg t) x :=
    (essLeftTrace_congr_ae hae_neg x).trans (essLeftTrace_eq_leftLimit hjc_neg x)
  rw [filippovVelSet_apply, filippovVelSet_apply, hr, hl, hr_neg, hl_neg]

/-- **Initial-position stability (`\label{eq:stab_ini_posit}`), concave case**: for `0 < t₀ ≤ T`
and two Filippov trajectories `x, y` on `[t₀, T]` starting at `x₀, y₀`,
`(x t - y t) ^ 2 ≤ (x₀ - y₀) ^ 2 * (t / t₀) ^ (2 * Lw / c)` for all `t ∈ [t₀, T]`. -/
theorem trajectory_init_stability_concave {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ T x₀ y₀ : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    {x y : ℝ → ℝ} (hx : IsFilippovTrajectoryOn w v t₀ T x₀ x)
    (hy : IsFilippovTrajectoryOn w v t₀ T y₀ y) :
    ∀ t ∈ Icc t₀ T, (x t - y t) ^ 2 ≤ (x₀ - y₀) ^ 2 * (t / t₀) ^ (2 * (Lw : ℝ) / c) := by
  rw [isFilippovTrajectoryOn_iff] at hx hy
  have hsub : ∀ t ∈ Icc t₀ T, ∀ z,
      filippovVelSet w v t z ⊆ filippovVelSet (fun s ↦ w (-s)) (fun s y ↦ -v s y) t z :=
    fun t ht z ↦ (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
      (ht₀.trans_le ht.1) z).subset
  exact trajectory_init_stability_convex (hf.comp contDiff_neg).neg hM hc
    (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
    (isKruzkovEntropySolution1D_neg_flux hv) (satisfiesVelocityConvexAssump_comp_neg hw)
    (lipschitzOnWith_comp_neg hw_lip) ht₀ hT
    (isFilippovTrajectoryOn_iff.mpr ⟨hx.1, hx.2.mono_field hsub⟩)
    (isFilippovTrajectoryOn_iff.mpr ⟨hy.1, hy.2.mono_field hsub⟩)

/-- **Existence and uniqueness of Filippov trajectories (`\label{thm:uniq_trajectory}`), concave
case**: for `t₀ > 0` and `x₀ : ℝ`, there exists a unique global forward Filippov trajectory on
`[t₀, ∞)` starting at `(t₀, x₀)`. -/
theorem exists_unique_filippovTrajectoryFrom_concave {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    ∃ z : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z ∧
      ∀ z' : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z' → EqOn z' z (Ici t₀) := by
  obtain ⟨z, hz, huniq⟩ := exists_unique_filippovTrajectoryFrom_convex (hf.comp contDiff_neg).neg
    hM hc (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
    (isKruzkovEntropySolution1D_neg_flux hv) (satisfiesVelocityConvexAssump_comp_neg hw)
    (lipschitzOnWith_comp_neg hw_lip) ht₀ x₀
  rw [isFilippovTrajectoryFrom_iff] at hz
  have hsub_rl : ∀ t ≥ t₀, ∀ y,
      filippovVelSet (fun s ↦ w (-s)) (fun s y ↦ -v s y) t y ⊆ filippovVelSet w v t y :=
    fun t ht y ↦ (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
      (ht₀.trans_le ht) y).symm.subset
  have hsub_lr : ∀ t ≥ t₀, ∀ y,
      filippovVelSet w v t y ⊆ filippovVelSet (fun s ↦ w (-s)) (fun s y ↦ -v s y) t y :=
    fun t ht y ↦ (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
      (ht₀.trans_le ht) y).subset
  refine ⟨z, isFilippovTrajectoryFrom_iff.mpr ⟨hz.1, hz.2.mono_field hsub_rl⟩, fun z' hz' ↦ ?_⟩
  rw [isFilippovTrajectoryFrom_iff] at hz'
  exact huniq z' (isFilippovTrajectoryFrom_iff.mpr ⟨hz'.1, hz'.2.mono_field hsub_lr⟩)

/-- **Unified convex/concave existence and uniqueness (`\label{thm:uniq_trajectory}`)** under
`SatisfiesGenVelocityAssump isConvex w`. -/
theorem exists_unique_filippovTrajectoryFrom_gen (isConvex : Bool) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hcurv : if isConvex then ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s
      else ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesGenVelocityAssump isConvex w) {Lw : ℝ≥0}
    (hw_lip : LipschitzOnWith Lw w (Icc (-M) M)) {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    ∃ z : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z ∧
      ∀ z' : ℝ → ℝ, IsFilippovTrajectoryFrom w v t₀ x₀ z' → EqOn z' z (Ici t₀) := by
  cases isConvex
  · exact exists_unique_filippovTrajectoryFrom_concave hf hM hc hcurv hv₀ hv₀_bd hv
      (satisfiesVelocityConcaveAssump_iff.mpr (satisfiesGenVelocityAssump_false_iff.mp hw))
      hw_lip ht₀ x₀
  · exact exists_unique_filippovTrajectoryFrom_convex hf hM hc hcurv hv₀ hv₀_bd hv
      (satisfiesVelocityConvexAssump_iff.mpr (satisfiesGenVelocityAssump_true_iff.mp hw))
      hw_lip ht₀ x₀

/-- Concrete non-degenerate Greenshields shock witness for
`exists_unique_filippovTrajectoryFrom_concave`: for `f(ρ) = ρ(1 - ρ)` (`f'' ≡ -2`), speed
`w = greenshieldsAnchoredLip.extFn`, and Riemann jump `ρ₀ = 1/4` (`x < 0`), `3/4` (`x ≥ 0`),
there exists a unique Kružkov entropy solution `v` and unique global Filippov trajectory `z`
starting at `(1, 0)`. -/
theorem exists_unique_filippovTrajectoryFrom_greenshields_witness :
    let f : ℝ → ℝ := fun ρ ↦ ρ * (1 - ρ)
    let w : ℝ → ℝ := greenshieldsAnchoredLip.extFn
    let ρ₀ : ℝ → ℝ := fun x ↦ if x < 0 then (1 / 4 : ℝ) else 3 / 4
    ContDiff ℝ 2 f ∧ (∀ s ∈ Icc (-1 : ℝ) 1, deriv (deriv f) s ≤ -2) ∧
      SatisfiesVelocityConcaveAssump w ∧ ρ₀ (-1) ≠ ρ₀ 1 ∧
      ∃ v : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f ρ₀ v ∧
        ∃ z : ℝ → ℝ, IsFilippovTrajectoryFrom w v 1 0 z ∧
          ∀ z' : ℝ → ℝ, IsFilippovTrajectoryFrom w v 1 0 z' → EqOn z' z (Ici 1) := by
  dsimp only
  have hf : ContDiff ℝ 2 (fun ρ : ℝ ↦ ρ * (1 - ρ)) :=
    contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hd1 : deriv (fun ρ : ℝ ↦ ρ * (1 - ρ)) = fun ρ ↦ 1 - 2 * ρ := funext fun ρ ↦ by
    have h := ((hasDerivAt_id ρ).mul ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ))).deriv
    exact h.trans (by simp; ring)
  have hd2 : ∀ s : ℝ, deriv (deriv (fun ρ : ℝ ↦ ρ * (1 - ρ))) s = -2 := fun s ↦ by
    rw [hd1]
    have h := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).deriv
    exact h.trans (by simp)
  have hconc : ∀ s ∈ Icc (-1 : ℝ) 1, deriv (deriv (fun ρ : ℝ ↦ ρ * (1 - ρ))) s ≤ -2 :=
    fun s _ ↦ (hd2 s).le
  have hw := satisfiesVelocityConcaveAssump_greenshields.1
  have hρ₀_meas : Measurable (fun x : ℝ ↦ if x < 0 then (1 / 4 : ℝ) else 3 / 4) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hρ₀_bd : ∀ x : ℝ, |(if x < 0 then (1 / 4 : ℝ) else 3 / 4)| ≤ 1 := fun x ↦ by
    split_ifs <;> norm_num
  have hρ₀_memLp : MemLp (fun x : ℝ ↦ if x < 0 then (1 / 4 : ℝ) else 3 / 4) ∞ volume :=
    memLp_top_of_bound hρ₀_meas.aestronglyMeasurable 1 (ae_of_all _ hρ₀_bd)
  obtain ⟨v, hv⟩ := kruzkov1D_exists_locLip (locallyLipschitz_of_contDiff2 hf) hρ₀_memLp
  have hw_lip : LipschitzOnWith ‖greenshieldsAnchoredLip‖₊ greenshieldsAnchoredLip.extFn
      (Icc (-1) 1) := greenshieldsAnchoredLip.lipschitzWith_extFn.lipschitzOnWith
  refine ⟨hf, hconc, hw, by norm_num, v, hv,
    exists_unique_filippovTrajectoryFrom_concave hf zero_le_one zero_lt_two hconc hρ₀_memLp
      (ae_of_all _ hρ₀_bd) hv hw hw_lip zero_lt_one 0⟩

end TraceAndUniqueness

/-! ### Section 3: Convergence of $\delta_k$-Approximate Filippov Trajectories (`lem:Fil-approx`) -/

section DeltaApprox

/-- **Convergence of $\delta_k$-approximate Filippov trajectories (`\label{lem:Fil-approx}`)**
under joint upper semicontinuity along the uniform limit `z`. -/
theorem filippovTrajectory_of_tendsto_deltaTrajectories {w : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {t₀ T x₀ Mw : ℝ} (ht₀T : t₀ < T) (hMw : 0 ≤ Mw) (hw_bd : ∀ s : ℝ, |w s| ≤ Mw) {z : ℝ → ℝ}
    (husc : ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Icc t₀ T, |s - t| < η → ∀ y : ℝ, dist y (z t) < η →
        ∀ ξ ∈ filippovVelSet w v s y, Metric.infDist ξ (filippovVelSet w v t (z t)) < ε)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {z_n : ℕ → ℝ → ℝ}
    (hinit : ∀ k, z_n k t₀ = x₀) (hsol : ∀ k, IsDeltaFilippovTrajectoryOn (δ k) w v t₀ T (z_n k))
    (hunif : TendstoUniformlyOn z_n z atTop (Icc t₀ T)) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := by
  have hz_init : z t₀ = x₀ := tendsto_nhds_unique
    (hunif.tendsto_at (left_mem_Icc.mpr ht₀T.le)) (by simp [hinit])
  have hF_val : ∀ t ∈ Icc t₀ T, ∀ x : ℝ,
      (filippovVelSet w v t x).Nonempty ∧ IsClosed (filippovVelSet w v t x) ∧
        Convex ℝ (filippovVelSet w v t x) := fun t _ x ↦ by
    rw [filippovVelSet_apply]
    exact ⟨ODE.nonempty_filippovInterval _ _, (ODE.isCompact_filippovInterval _ _).isClosed,
      ODE.convex_filippovInterval _ _⟩
  have hF_bdd : ∀ t ∈ Icc t₀ T, ∀ x ξ : ℝ, ξ ∈ filippovVelSet w v t x → ‖ξ‖ ≤ Mw :=
    fun _ _ _ _ hξ ↦ by rw [Real.norm_eq_abs]; exact abs_mem_filippovVelSet_le hw_bd hξ
  have hsol' : ∀ k, ODE.IsDeltaNonautDiffInclusionSolOn (filippovVelSet w v) (δ k) t₀ T (z_n k) :=
    fun k ↦ (isDeltaFilippovTrajectoryOn_iff_isDeltaNonautDiffInclusionSolOn ht₀T.le).mp (hsol k)
  exact isFilippovTrajectoryOn_iff.mpr
    ⟨hz_init, ODE.isNonautDiffInclusionSolOn_of_tendsto_deltaSol ht₀T hMw hF_val hF_bdd husc
      hδ hsol' hunif⟩

/-- **Convergence of $\delta_k$-approximate Filippov trajectories (`\label{lem:Fil-approx}`)**
specialized to a uniformly convex $C^2$ scalar conservation law. -/
theorem filippovTrajectory_of_tendsto_deltaTrajectories_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hf'' : ∀ s ∈ Icc (-M) M, c ≤ deriv (deriv f) s)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConvexAssump w) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ < T) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hinit : ∀ k, z_n k t₀ = x₀) (hsol : ∀ k, IsDeltaFilippovTrajectoryOn (δ k) w v t₀ T (z_n k))
    (hunif : TendstoUniformlyOn z_n z atTop (Icc t₀ T)) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := by
  obtain ⟨Mw, hMw, hw_bd⟩ :=
    exists_abs_le_of_isBounded_range (satisfiesVelocityConvexAssump_iff.mp hw).2.1
  have husc : ∀ᵐ t ∂(volume.restrict (Icc t₀ T)), ∀ ε > 0, ∃ η > 0,
      ∀ s ∈ Icc t₀ T, |s - t| < η → ∀ y : ℝ, dist y (z t) < η →
        ∀ ξ ∈ filippovVelSet w v s y, Metric.infDist ξ (filippovVelSet w v t (z t)) < ε := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ε hε
    obtain ⟨η, hη, h⟩ := filippovVelSet_usc_convex hf hM hc hf'' hv₀ hv₀_bd hv hw
      (ht₀.trans_le ht.1) (z t) hε
    exact ⟨η, hη, fun s hs hst y hy ξ hξ ↦ h s (ht₀.trans_le hs.1) hst y hy ξ hξ⟩
  exact filippovTrajectory_of_tendsto_deltaTrajectories ht₀T hMw hw_bd husc hδ hinit hsol hunif

/-- **Convergence of $\delta_k$-approximate Filippov trajectories (`\label{lem:Fil-approx}`)**
specialized to a uniformly concave $C^2$ scalar conservation law. -/
theorem filippovTrajectory_of_tendsto_deltaTrajectories_concave {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hconc : ∀ s ∈ Icc (-M) M, deriv (deriv f) s ≤ -c)
    {v₀ : ℝ → ℝ} (hv₀ : MemLp v₀ ∞ volume) (hv₀_bd : ∀ᵐ x ∂volume, |v₀ x| ≤ M)
    {v : ℝ → ℝ → ℝ} (hv : IsKruzkovEntropySolution1D f v₀ v)
    {w : ℝ → ℝ} (hw : SatisfiesVelocityConcaveAssump w) {t₀ T x₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀T : t₀ < T) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {z_n : ℕ → ℝ → ℝ} {z : ℝ → ℝ}
    (hinit : ∀ k, z_n k t₀ = x₀) (hsol : ∀ k, IsDeltaFilippovTrajectoryOn (δ k) w v t₀ T (z_n k))
    (hunif : TendstoUniformlyOn z_n z atTop (Icc t₀ T)) :
    IsFilippovTrajectoryOn w v t₀ T x₀ z := by
  let wneg : ℝ → ℝ := fun s ↦ w (-s)
  let vneg : ℝ → ℝ → ℝ := fun s y ↦ -v s y
  have hsub_lr : ∀ t ∈ Icc t₀ T, ∀ y, filippovVelSet w v t y ⊆ filippovVelSet wneg vneg t y :=
    fun t ht y ↦ (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
      (ht₀.trans_le ht.1) y).subset
  have hsub_rl : ∀ t ∈ Icc t₀ T, ∀ y, filippovVelSet wneg vneg t y ⊆ filippovVelSet w v t y :=
    fun t ht y ↦ (filippovVelSet_concave_eq_convex hf hM hc hconc hv₀ hv₀_bd hv w
      (ht₀.trans_le ht.1) y).symm.subset
  have hsol_neg : ∀ k, IsDeltaFilippovTrajectoryOn (δ k) wneg vneg t₀ T (z_n k) := fun k ↦ by
    rw [isDeltaFilippovTrajectoryOn_iff_isDeltaNonautDiffInclusionSolOn ht₀T.le]
    exact ((isDeltaFilippovTrajectoryOn_iff_isDeltaNonautDiffInclusionSolOn ht₀T.le).mp
      (hsol k)).mono_field hsub_lr
  have hres := filippovTrajectory_of_tendsto_deltaTrajectories_convex (hf.comp contDiff_neg).neg
    hM hc (fun _ hs ↦ deriv_deriv_neg_comp_neg_ge hf hconc hs) hv₀.neg (ae_abs_neg_le hv₀_bd)
    (isKruzkovEntropySolution1D_neg_flux hv) (satisfiesVelocityConvexAssump_comp_neg hw) ht₀ ht₀T
    hδ hinit hsol_neg hunif
  rw [isFilippovTrajectoryOn_iff] at hres
  exact isFilippovTrajectoryOn_iff.mpr ⟨hres.1, hres.2.mono_field hsub_rl⟩

end DeltaApprox

end Papers.arxiv_2307_14536
