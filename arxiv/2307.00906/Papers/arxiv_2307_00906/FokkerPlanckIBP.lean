module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2307_00906.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Coupled Two-Dimensional Fokker–Planck Integration by Parts

Weak-to-strong formulation equivalence for the coupled opinion-contact Fokker–Planck equation in
Section 3.2 of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven kinetic model for
opinion dynamics with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36
(2025), 264–290), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2307_00906.jointFokkerPlanckWeakMainRHS_eq_strong`: weak-to-strong integration by
  parts over $[-1, 1] \times (0, \infty)$ for compactly supported $C^2$ test observables.
* `Papers.arxiv_2307_00906.jointFokkerPlanckWeakMainRHS_eq_strong_of_zeroFlux`: general
  weak-to-strong integration by parts over $[-1, 1] \times (0, \infty)$ for arbitrary
  $C^2((-1, 1) \times (0, \infty))$ observables under zero-flux boundary conditions at
  $v \to \pm 1$ and $c \to 0^+, +\infty$, witnessed on the non-compactly-supported observable
  $\varphi(v, c) = v^2 + c^2$ in `jointFokkerPlanckWeakMainRHS_eq_strong_noncompact_witness`.

## Source correspondence

* Section 3.2 (`arxiv_v2.tex:418-564`): Eqs. (3.36)–(3.39) (`arxiv_v2.tex:512-562`).
-/

public section

namespace Papers.arxiv_2307_00906

open Filter MeasureTheory Set Topology

private lemma exists_compact_box_subset {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) :
    ∃ av bv ac bc : ℝ, -1 < av ∧ av < bv ∧ bv < 1 ∧ 0 < ac ∧ ac < bc ∧
      ∀ p, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc → φ =ᶠ[𝓝 p] 0 := by
  have him1 : IsCompact (Prod.fst '' tsupport φ) := hsupp.image continuous_fst
  have him2 : IsCompact (Prod.snd '' tsupport φ) := hsupp.image continuous_snd
  rcases (tsupport φ).eq_empty_or_nonempty with hemp | ⟨q0, hq0⟩
  · refine ⟨-(1 / 2), 1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, one_pos, one_lt_two,
      fun p _ ↦ notMem_tsupport_iff_eventuallyEq.mp (by simp [hemp])⟩
  · have hne1 : (Prod.fst '' tsupport φ).Nonempty := ⟨q0.1, q0, hq0, rfl⟩
    have hne2 : (Prod.snd '' tsupport φ).Nonempty := ⟨q0.2, q0, hq0, rfl⟩
    obtain ⟨vm, hvm_mem, hvm_le⟩ := him1.exists_isLeast hne1
    obtain ⟨vM, hvM_mem, hvM_ge⟩ := him1.exists_isGreatest hne1
    obtain ⟨⟨v0, c0⟩, hmem_v0, rfl⟩ := hvm_mem
    obtain ⟨⟨v1, c1⟩, hmem_v1, rfl⟩ := hvM_mem
    obtain ⟨cm, hcm_mem, hcm_le⟩ := him2.exists_isLeast hne2
    obtain ⟨cM, hcM_mem, hcM_ge⟩ := him2.exists_isGreatest hne2
    obtain ⟨⟨w0, d0⟩, hmem_c0, rfl⟩ := hcm_mem
    obtain ⟨⟨w1, d1⟩, hmem_c1, rfl⟩ := hcM_mem
    have hv0_in : v0 ∈ Ioo (-1 : ℝ) 1 := (ht hmem_v0).1
    have hv1_in : v1 ∈ Ioo (-1 : ℝ) 1 := (ht hmem_v1).1
    have hv01 : v0 ≤ v1 := hvm_le ⟨(v1, c1), hmem_v1, rfl⟩
    have hd0_pos : 0 < d0 := (ht hmem_c0).2
    have hd01 : d0 ≤ d1 := hcm_le ⟨(w1, d1), hmem_c1, rfl⟩
    refine ⟨(-1 + v0) / 2, (v1 + 1) / 2, d0 / 2, d1 + 1,
      by linarith [hv0_in.1], by linarith, by linarith [hv1_in.2],
      half_pos hd0_pos, by linarith, fun p hp ↦ ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.mp fun hpmem ↦ ?_
    rcases hp with h1 | h2
    · exact h1 ⟨by linarith [hv0_in.1, hvm_le ⟨p, hpmem, rfl⟩],
        by linarith [hv1_in.2, hvM_ge ⟨p, hpmem, rfl⟩]⟩
    · exact h2 ⟨by linarith [hd0_pos, hcm_le ⟨p, hpmem, rfl⟩],
        by linarith [hcM_ge ⟨p, hpmem, rfl⟩]⟩

private lemma ibp_box_slice {s U : Set ℝ} (hs : MeasurableSet s) (hU : IsOpen U)
    {a b : ℝ} (hab : a < b) (hsub_s : Icc a b ⊆ s) (hsub_U : Icc a b ⊆ U)
    {u g : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hu_zero : ∀ x ∈ s, x ∉ Ioo a b → u =ᶠ[𝓝 x] 0)
    (hg : ContDiffOn ℝ 1 g U) :
    ∫ x in s, deriv u x * g x = -∫ x in s, u x * deriv g x := by
  have hu0 : ∀ x ∈ s, x ∉ Ioo a b → u x = 0 := fun x hx h ↦ (hu_zero x hx h).eq_of_nhds
  have hdu0 : ∀ x ∈ s, x ∉ Ioo a b → deriv u x = 0 := fun x hx h ↦ by
    simpa using (hu_zero x hx h).deriv_eq
  have heq_int : ∀ f : ℝ → ℝ, (∀ x ∈ s, x ∉ Ioo a b → f x = 0) →
      ∫ x in s, f x = ∫ x in a..b, f x := fun f hf0 ↦ by
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs (Ioc_subset_Icc_self.trans hsub_s)
      fun x ⟨hxs, hxnot⟩ ↦ hf0 x hxs fun h ↦ hxnot ⟨h.1, h.2.le⟩
  rw [heq_int _ (fun x hx h ↦ by simp [hdu0 x hx h]),
    heq_int _ (fun x hx h ↦ by simp [hu0 x hx h])]
  have hdu_mem : ∀ x ∈ Set.uIcc a b, HasDerivAt u (deriv u x) x := fun x _ ↦
    (hu.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  have hdg_mem : ∀ x ∈ Set.uIcc a b, HasDerivAt g (deriv g x) x := fun x hx ↦ by
    have hxIcc : x ∈ Icc a b := by rwa [Set.uIcc_of_le hab.le] at hx
    exact ((hg.contDiffAt (hU.mem_nhds (hsub_U hxIcc))).differentiableAt one_ne_zero).hasDerivAt
  have hcomm1 : (fun x ↦ deriv u x * g x) = fun x ↦ g x * deriv u x := by ext x; ring
  have hcomm2 : (fun x ↦ u x * deriv g x) = fun x ↦ deriv g x * u x := by ext x; ring
  rw [hcomm1, hcomm2, intervalIntegral.integral_mul_deriv_eq_deriv_mul hdg_mem hdu_mem
    (((hg.continuousOn_deriv_of_isOpen hU le_rfl).mono hsub_U).intervalIntegrable_of_Icc hab.le)
    ((hu.continuous_deriv le_rfl).intervalIntegrable a b),
    hu0 a (hsub_s (left_mem_Icc.mpr hab.le)) (fun h ↦ lt_irrefl a h.1),
    hu0 b (hsub_s (right_mem_Icc.mpr hab.le)) (fun h ↦ lt_irrefl b h.2),
    mul_zero, mul_zero, sub_self, zero_sub]

private lemma integrable_box_prod {av bv ac bc : ℝ} {G : ℝ × ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc av bv ×ˢ Icc ac bc))
    (hG_zero : ∀ p, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc → G p = 0) :
    Integrable G ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hcomp : IsCompact (Icc av bv ×ˢ Icc ac bc) := isCompact_Icc.prod isCompact_Icc
  have hint_vol : IntegrableOn G (Icc av bv ×ˢ Icc ac bc) (volume.prod volume) :=
    hG_cont.integrableOn_compact hcomp
  have hint_state : IntegrableOn G (Icc av bv ×ˢ Icc ac bc)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hint_vol.mono_measure Measure.restrict_le_self
  exact hint_state.integrable_of_forall_notMem_eq_zero fun p hp ↦
    hG_zero p (by by_contra hnot; push Not at hnot
                  exact hp ⟨Ioo_subset_Icc_self hnot.1, Ioo_subset_Icc_self hnot.2⟩)

private lemma contDiffOn_slice_fst {U : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} {n : ℕ}
    (hW : ContDiffOn ℝ n W U) {c : ℝ} {s : Set ℝ} (hs : ∀ v ∈ s, (v, c) ∈ U) :
    ContDiffOn ℝ n (fun v ↦ W (v, c)) s :=
  hW.comp (contDiffOn_id.prodMk contDiffOn_const) hs

private lemma contDiffOn_slice_snd {U : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} {n : ℕ}
    (hW : ContDiffOn ℝ n W U) {v : ℝ} {s : Set ℝ} (hs : ∀ c ∈ s, (v, c) ∈ U) :
    ContDiffOn ℝ n (fun c ↦ W (v, c)) s :=
  hW.comp (contDiffOn_const.prodMk contDiffOn_id) hs

private lemma continuousOn_partial_fst {U : Set (ℝ × ℝ)} (hU : IsOpen U) {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun w ↦ W (w, z.2)) z.1) U := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ fderiv ℝ W z (1, 0)) U :=
    (hW.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun z hz ↦ ?_
  have hd : DifferentiableAt ℝ W z := (hW.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  exact (TauCeti.fderiv_apply_mk_one_zero hd).symm

private lemma continuousOn_partial_snd {U : Set (ℝ × ℝ)} (hU : IsOpen U) {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun y ↦ W (z.1, y)) z.2) U := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ fderiv ℝ W z (0, 1)) U :=
    (hW.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine hcont.congr ?_
  rintro ⟨v, c⟩ hz
  have hd : DifferentiableAt ℝ W (v, c) :=
    (hW.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  dsimp only
  exact (TauCeti.hasDerivAt_slice_right (a := v) (t := c) hd).deriv

private lemma continuousOn_partial2_fst {U : Set (ℝ × ℝ)} (hU : IsOpen U) {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W U) :
    ContinuousOn (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun w ↦ W (w, z.2)) z.1) U := by
  have hW1 : ContDiffOn ℝ 1 (fderiv ℝ W) U := hW.fderiv_of_isOpen hU (by norm_num)
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ W) z (1, 0) (1, 0)) U :=
    ((hW1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  refine hcont.congr ?_
  rintro ⟨v, c⟩ hz
  have hev : deriv (fun w ↦ W (w, c)) =ᶠ[𝓝 v] fun w ↦ fderiv ℝ W (w, c) (1, 0) := by
    have hmem : (fun w : ℝ ↦ (w, c)) ⁻¹' U ∈ 𝓝 v :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hmem] with w hw
    have hd : DifferentiableAt ℝ W (w, c) :=
      (hW.contDiffAt (hU.mem_nhds hw)).differentiableAt (by norm_num)
    exact (TauCeti.fderiv_apply_mk_one_zero hd).symm
  have hd2 : DifferentiableAt ℝ (fderiv ℝ W) (v, c) :=
    (hW1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  dsimp only
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  exact (TauCeti.hasDerivAt_fderiv_apply_fst hd2 (1, 0)).deriv

private lemma continuousOn_partial2_snd {U : Set (ℝ × ℝ)} (hU : IsOpen U) {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W U) :
    ContinuousOn (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ W (z.1, y)) z.2) U := by
  have hW1 : ContDiffOn ℝ 1 (fderiv ℝ W) U := hW.fderiv_of_isOpen hU (by norm_num)
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ W) z (0, 1) (0, 1)) U :=
    ((hW1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  refine hcont.congr ?_
  rintro ⟨v, c⟩ hz
  have hev : deriv (fun y ↦ W (v, y)) =ᶠ[𝓝 c] fun y ↦ fderiv ℝ W (v, y) (0, 1) := by
    have hmem : (fun y : ℝ ↦ (v, y)) ⁻¹' U ∈ 𝓝 c :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hmem] with y hy
    have hd : DifferentiableAt ℝ W (v, y) :=
      (hW.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
    exact (TauCeti.hasDerivAt_slice_right (a := v) (t := y) hd).deriv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ W) (v, c) :=
    (hW1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  dsimp only
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  exact (TauCeti.hasDerivAt_fderiv_apply_snd hd2 (0, 1)).deriv

/-- Weak-to-strong coupled 2D Fokker–Planck integration by parts on $[-1, 1] \times (0, \infty)$ for
smooth compactly supported test observables $\varphi \in C_c^2((-1, 1) \times (0, \infty))$. -/
theorem jointFokkerPlanckWeakMainRHS_eq_strong (α μ δ cBar σ ν : ℝ)
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ))
    (hW1v : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ nonlocalOpinionDrift α P f z.1 z.2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW1c : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ asymptoticContactDrift μ δ cBar z.2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW2v : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ D z.1 z.2 ^ 2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW2c : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ z.2 ^ 2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ))) :
    jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)) =
      ∫ z, φ z * jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f z.1 z.2 ∂stateMeasure := by
  set U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioi
  obtain ⟨av, bv, ac, bc, hav1, havbv, hbv1, hac0, hacbc, hφ_zero⟩ :=
    exists_compact_box_subset hsupp ht
  set K : Set (ℝ × ℝ) := Icc av bv ×ˢ Icc ac bc
  have hKU : K ⊆ U := fun p hp ↦
    ⟨⟨hav1.trans_le hp.1.1, hp.1.2.trans_lt hbv1⟩, hac0.trans_le hp.2.1⟩
  have hsub_v : Icc av bv ⊆ Icc (-1 : ℝ) 1 := fun v hv ↦ ⟨hav1.le.trans hv.1, hv.2.trans hbv1.le⟩
  have hsub_vU : Icc av bv ⊆ Ioo (-1 : ℝ) 1 := fun v hv ↦ ⟨hav1.trans_le hv.1, hv.2.trans_lt hbv1⟩
  have hsub_c : Icc ac bc ⊆ Ioi (0 : ℝ) := fun c hc ↦ hac0.trans_le hc.1
  have hφ_off : ∀ p : ℝ × ℝ, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc → φ p = 0 :=
    fun p hp ↦ (hφ_zero p hp).eq_of_nhds
  have hdφv_off : ∀ p : ℝ × ℝ, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc →
      deriv (fun w ↦ φ (w, p.2)) p.1 = 0 := fun p hp ↦ by
    have hev : (fun w ↦ φ (w, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hφ_zero p hp)
    simpa using hev.deriv_eq
  have hdφc_off : ∀ p : ℝ × ℝ, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc →
      deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    have hev : (fun y ↦ φ (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hφ_zero p hp)
    simpa using hev.deriv_eq
  have hd2φv_off : ∀ p : ℝ × ℝ, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc →
      iteratedDeriv 2 (fun w ↦ φ (w, p.2)) p.1 = 0 := fun p hp ↦ by
    have hev : (fun w ↦ φ (w, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hφ_zero p hp)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using hev.deriv.deriv_eq
  have hd2φc_off : ∀ p : ℝ × ℝ, p.1 ∉ Ioo av bv ∨ p.2 ∉ Ioo ac bc →
      iteratedDeriv 2 (fun y ↦ φ (p.1, y)) p.2 = 0 := fun p hp ↦ by
    have hev : (fun y ↦ φ (p.1, y)) =ᶠ[𝓝 p.2] 0 :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hφ_zero p hp)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa using hev.deriv.deriv_eq
  have hφ_cd1_v : ∀ c, ContDiff ℝ 1 (fun w ↦ φ (w, c)) := fun c ↦
    (hφ.of_le (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hφ_cd1_c : ∀ v, ContDiff ℝ 1 (fun y ↦ φ (v, y)) := fun v ↦
    (hφ.of_le (m := 1) (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hφ_d1v_cd1 : ∀ c, ContDiff ℝ 1 (fun w ↦ deriv (fun u ↦ φ (u, c)) w) := fun c ↦ by
    have heq : (fun w ↦ deriv (fun u ↦ φ (u, c)) w) = fun w ↦ fderiv ℝ φ (w, c) (1, 0) :=
      funext fun w ↦ (TauCeti.fderiv_apply_mk_one_zero
        ((hφ.contDiffAt (x := (w, c))).differentiableAt (by norm_num))).symm
    rw [heq]
    exact ((hφ.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hφ_d1c_cd1 : ∀ v, ContDiff ℝ 1 (fun y ↦ deriv (fun z ↦ φ (v, z)) y) := fun v ↦ by
    have heq : (fun y ↦ deriv (fun z ↦ φ (v, z)) y) = fun y ↦ fderiv ℝ φ (v, y) (0, 1) :=
      funext fun y ↦ (TauCeti.hasDerivAt_slice_right (a := v) (t := y)
        ((hφ.contDiffAt (x := (v, y))).differentiableAt (by norm_num))).deriv
    rw [heq]
    exact ((hφ.fderiv_right (m := 1) (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hφ_cont : Continuous φ := hφ.continuous
  have hdφv_cont : Continuous (fun z : ℝ × ℝ ↦ deriv (fun w ↦ φ (w, z.2)) z.1) := by
    have heq : (fun z : ℝ × ℝ ↦ deriv (fun w ↦ φ (w, z.2)) z.1) = fun z ↦ fderiv ℝ φ z (1, 0) :=
      funext fun z ↦ (TauCeti.fderiv_apply_mk_one_zero
        ((hφ.contDiffAt (x := z)).differentiableAt (by norm_num))).symm
    rw [heq]; exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφc_cont : Continuous (fun z : ℝ × ℝ ↦ deriv (fun y ↦ φ (z.1, y)) z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ deriv (fun y ↦ φ (z.1, y)) z.2) = fun z ↦ fderiv ℝ φ z (0, 1) :=
      funext fun ⟨v, c⟩ ↦ (TauCeti.hasDerivAt_slice_right (a := v) (t := c)
        ((hφ.contDiffAt (x := (v, c))).differentiableAt (by norm_num))).deriv
    rw [heq]; exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd2φv_cont : Continuous (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1) := by
    have heq : (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1) =
        fun z ↦ fderiv ℝ (fderiv ℝ φ) z (1, 0) (1, 0) := funext fun z ↦ by
      have h1 : deriv (fun u ↦ φ (u, z.2)) = fun w ↦ fderiv ℝ φ (w, z.2) (1, 0) := funext fun w ↦
        (TauCeti.hasDerivAt_slice_left
          ((hφ.contDiffAt (x := (w, z.2))).differentiableAt (by norm_num))).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
      exact (TauCeti.hasDerivAt_fderiv_apply_fst
        (((hφ.fderiv_right (m := 1) (by norm_num)).contDiffAt
          (x := (z.1, z.2))).differentiableAt one_ne_zero) (1, 0)).deriv
    rw [heq]
    exact (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hd2φc_cont : Continuous (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) =
        fun z ↦ fderiv ℝ (fderiv ℝ φ) z (0, 1) (0, 1) := funext fun z ↦ by
      have h1 : deriv (fun u ↦ φ (z.1, u)) = fun y ↦ fderiv ℝ φ (z.1, y) (0, 1) := funext fun y ↦
        (TauCeti.hasDerivAt_slice_right
          ((hφ.contDiffAt (x := (z.1, y))).differentiableAt (by norm_num))).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
      exact (TauCeti.hasDerivAt_fderiv_apply_snd
        (((hφ.fderiv_right (m := 1) (by norm_num)).contDiffAt
          (x := (z.1, z.2))).differentiableAt one_ne_zero) (0, 1)).deriv
    rw [heq]
    exact (((hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  set W1v : ℝ × ℝ → ℝ := fun z ↦ nonlocalOpinionDrift α P f z.1 z.2 * f z.1 z.2
  set W1c : ℝ × ℝ → ℝ := fun z ↦ asymptoticContactDrift μ δ cBar z.2 * f z.1 z.2
  set W2v : ℝ × ℝ → ℝ := fun z ↦ D z.1 z.2 ^ 2 * f z.1 z.2
  set W2c : ℝ × ℝ → ℝ := fun z ↦ z.2 ^ 2 * f z.1 z.2
  have hw1_prod : Integrable (fun z : ℝ × ℝ ↦ deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod (hdφv_cont.continuousOn.mul (hW1v.continuousOn.mono hKU))
      fun p hp ↦ by simp [hdφv_off p hp]
  have hw2_prod : Integrable (fun z : ℝ × ℝ ↦ -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod (hdφc_cont.continuousOn.neg.mul (hW1c.continuousOn.mono hKU))
      fun p hp ↦ by simp [hdφc_off p hp]
  have hw3_prod : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * σ ^ 2 * (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (continuousOn_const.mul (hd2φv_cont.continuousOn.mul (hW2v.continuousOn.mono hKU)))
      fun p hp ↦ by simp [hd2φv_off p hp]
  have hw4_prod : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * ν ^ 2 * (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (continuousOn_const.mul (hd2φc_cont.continuousOn.mul (hW2c.continuousOn.mono hKU)))
      fun p hp ↦ by simp [hd2φc_off p hp]
  have hs1_prod : Integrable (fun z : ℝ × ℝ ↦
      φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (hφ_cont.continuousOn.mul ((continuousOn_partial_fst hU hW1v).mono hKU).neg)
      fun p hp ↦ by simp [hφ_off p hp]
  have hs2_prod : Integrable (fun z : ℝ × ℝ ↦
      φ z * deriv (fun y ↦ W1c (z.1, y)) z.2)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (hφ_cont.continuousOn.mul ((continuousOn_partial_snd hU hW1c).mono hKU))
      fun p hp ↦ by simp [hφ_off p hp]
  have hs3_prod : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (continuousOn_const.mul (hφ_cont.continuousOn.mul
        ((continuousOn_partial2_fst hU hW2v).mono hKU)))
      fun p hp ↦ by simp [hφ_off p hp]
  have hs4_prod : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * ν ^ 2 * (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrable_box_prod
      (continuousOn_const.mul (hφ_cont.continuousOn.mul
        ((continuousOn_partial2_snd hU hW2c).mono hKU)))
      fun p hp ↦ by simp [hφ_off p hp]
  have hw1_int : Integrable (fun z : ℝ × ℝ ↦ deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z)
      stateMeasure := by rwa [stateMeasure_def]
  have hw2_int : Integrable (fun z : ℝ × ℝ ↦ -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z)
      stateMeasure := by rwa [stateMeasure_def]
  have hw3_int : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * σ ^ 2 * (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z))
      stateMeasure := by rwa [stateMeasure_def]
  have hw4_int : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * ν ^ 2 * (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z))
      stateMeasure := by rwa [stateMeasure_def]
  have hs1_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1)) stateMeasure := by rwa [stateMeasure_def]
  have hs2_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * deriv (fun y ↦ W1c (z.1, y)) z.2) stateMeasure := by rwa [stateMeasure_def]
  have hs3_int : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1))
      stateMeasure := by rwa [stateMeasure_def]
  have hs4_int : Integrable (fun z : ℝ × ℝ ↦
      (1 / 2) * ν ^ 2 * (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2))
      stateMeasure := by rwa [stateMeasure_def]
  have ht1 : ∫ z : ℝ × ℝ, deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z ∂stateMeasure =
      ∫ z : ℝ × ℝ, φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1) ∂stateMeasure := by
    rw [stateMeasure_def, integral_prod_symm _ hw1_prod, integral_prod_symm _ hs1_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    have hslice := ibp_box_slice measurableSet_Icc isOpen_Ioo havbv hsub_v hsub_vU
      (hφ_cd1_v c) (fun v _ hv ↦ (continuousAt_id.prodMk continuousAt_const).eventually
        (hφ_zero (v, c) (Or.inl hv)))
      (contDiffOn_slice_fst hW1v fun v hv ↦ ⟨hv, hc⟩)
    simp_rw [mul_neg, integral_neg]; exact hslice
  have ht2 : ∫ z : ℝ × ℝ, -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z ∂stateMeasure =
      ∫ z : ℝ × ℝ, φ z * deriv (fun y ↦ W1c (z.1, y)) z.2 ∂stateMeasure := by
    rw [stateMeasure_def, integral_prod _ hw2_prod, integral_prod _ hs2_prod]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    by_cases hvU : v ∈ Ioo (-1 : ℝ) 1
    · have hslice := ibp_box_slice measurableSet_Ioi isOpen_Ioi hacbc hsub_c hsub_c
        (hφ_cd1_c v) (fun c _ hc ↦ (continuousAt_const.prodMk continuousAt_id).eventually
          (hφ_zero (v, c) (Or.inr hc)))
        (contDiffOn_slice_snd hW1c fun c hc ↦ ⟨hvU, hc⟩)
      simp_rw [neg_mul, integral_neg, hslice, neg_neg]
    · have hzero1 : ∀ c, -deriv (fun y ↦ φ (v, y)) c * W1c (v, c) = 0 := fun c ↦ by
        have hv' : v ∉ Ioo av bv := fun h ↦ hvU (hsub_vU (Ioo_subset_Icc_self h))
        rw [hdφc_off (v, c) (Or.inl hv'), neg_zero, zero_mul]
      have hzero2 : ∀ c, φ (v, c) * deriv (fun y ↦ W1c (v, y)) c = 0 := fun c ↦ by
        have hv' : v ∉ Ioo av bv := fun h ↦ hvU (hsub_vU (Ioo_subset_Icc_self h))
        rw [hφ_off (v, c) (Or.inl hv'), zero_mul]
      simp [hzero1, hzero2]
  have ht3 : ∫ z : ℝ × ℝ, (1 / 2) * σ ^ 2 *
        (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z) ∂stateMeasure =
      ∫ z : ℝ × ℝ, (1 / 2) * σ ^ 2 *
        (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1) ∂stateMeasure := by
    rw [integral_const_mul, integral_const_mul]; congr 1
    rw [stateMeasure_def]
    have hi1 : Integrable (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_box_prod (hd2φv_cont.continuousOn.mul (hW2v.continuousOn.mono hKU))
        fun p hp ↦ by simp [hd2φv_off p hp]
    have hi2 : Integrable (fun z : ℝ × ℝ ↦ φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_box_prod
        (hφ_cont.continuousOn.mul ((continuousOn_partial2_fst hU hW2v).mono hKU))
        fun p hp ↦ by simp [hφ_off p hp]
    rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    have hW2v_s : ContDiffOn ℝ 2 (fun w ↦ W2v (w, c)) (Ioo (-1) 1) :=
      contDiffOn_slice_fst hW2v fun v hv ↦ ⟨hv, hc⟩
    have hd_W2v_s : ContDiffOn ℝ 1 (deriv (fun w ↦ W2v (w, c))) (Ioo (-1) 1) :=
      hW2v_s.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hstep1 := ibp_box_slice measurableSet_Icc isOpen_Ioo havbv hsub_v hsub_vU
      (hφ_d1v_cd1 c) (fun v _ hv ↦ by
        have hev0 : (fun w ↦ φ (w, c)) =ᶠ[𝓝 v] 0 :=
          (continuousAt_id.prodMk continuousAt_const).eventually (hφ_zero (v, c) (Or.inl hv))
        simpa using hev0.deriv)
      (hW2v_s.of_le (m := 1) (by norm_num))
    have hstep2 := ibp_box_slice measurableSet_Icc isOpen_Ioo havbv hsub_v hsub_vU
      (hφ_cd1_v c) (fun v _ hv ↦ (continuousAt_id.prodMk continuousAt_const).eventually
        (hφ_zero (v, c) (Or.inl hv)))
      hd_W2v_s
    have heqL : (fun v ↦ iteratedDeriv 2 (fun w ↦ φ (w, c)) v * W2v (v, c)) =
        fun v ↦ deriv (deriv (fun w ↦ φ (w, c))) v * W2v (v, c) := by
      ext v; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heqR : (fun v ↦ φ (v, c) * iteratedDeriv 2 (fun w ↦ W2v (w, c)) v) =
        fun v ↦ φ (v, c) * deriv (deriv (fun w ↦ W2v (w, c))) v := by
      ext v; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heqL, heqR, hstep1, hstep2, neg_neg]
  have ht4 : ∫ z : ℝ × ℝ, (1 / 2) * ν ^ 2 *
        (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z) ∂stateMeasure =
      ∫ z : ℝ × ℝ, (1 / 2) * ν ^ 2 *
        (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2) ∂stateMeasure := by
    rw [integral_const_mul, integral_const_mul]; congr 1
    rw [stateMeasure_def]
    have hi1 : Integrable (fun z : ℝ × ℝ ↦ iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_box_prod (hd2φc_cont.continuousOn.mul (hW2c.continuousOn.mono hKU))
        fun p hp ↦ by simp [hd2φc_off p hp]
    have hi2 : Integrable (fun z : ℝ × ℝ ↦ φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      integrable_box_prod
        (hφ_cont.continuousOn.mul ((continuousOn_partial2_snd hU hW2c).mono hKU))
        fun p hp ↦ by simp [hφ_off p hp]
    rw [integral_prod _ hi1, integral_prod _ hi2]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    by_cases hvU : v ∈ Ioo (-1 : ℝ) 1
    · have hW2c_s : ContDiffOn ℝ 2 (fun y ↦ W2c (v, y)) (Ioi 0) :=
        contDiffOn_slice_snd hW2c fun c hc ↦ ⟨hvU, hc⟩
      have hd_W2c_s : ContDiffOn ℝ 1 (deriv (fun y ↦ W2c (v, y))) (Ioi 0) :=
        hW2c_s.deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hstep1 := ibp_box_slice measurableSet_Ioi isOpen_Ioi hacbc hsub_c hsub_c
        (hφ_d1c_cd1 v) (fun c _ hc ↦ by
          have hev0 : (fun y ↦ φ (v, y)) =ᶠ[𝓝 c] 0 :=
            (continuousAt_const.prodMk continuousAt_id).eventually (hφ_zero (v, c) (Or.inr hc))
          simpa using hev0.deriv)
        (hW2c_s.of_le (m := 1) (by norm_num))
      have hstep2 := ibp_box_slice measurableSet_Ioi isOpen_Ioi hacbc hsub_c hsub_c
        (hφ_cd1_c v) (fun c _ hc ↦ (continuousAt_const.prodMk continuousAt_id).eventually
          (hφ_zero (v, c) (Or.inr hc)))
        hd_W2c_s
      have heqL : (fun c ↦ iteratedDeriv 2 (fun y ↦ φ (v, y)) c * W2c (v, c)) =
          fun c ↦ deriv (deriv (fun y ↦ φ (v, y))) c * W2c (v, c) := by
        ext c; rw [iteratedDeriv_succ, iteratedDeriv_one]
      have heqR : (fun c ↦ φ (v, c) * iteratedDeriv 2 (fun y ↦ W2c (v, y)) c) =
          fun c ↦ φ (v, c) * deriv (deriv (fun y ↦ W2c (v, y))) c := by
        ext c; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heqL, heqR, hstep1, hstep2, neg_neg]
    · have hv' : v ∉ Ioo av bv := fun h ↦ hvU (hsub_vU (Ioo_subset_Icc_self h))
      have hzero1 : ∀ c, iteratedDeriv 2 (fun y ↦ φ (v, y)) c * W2c (v, c) = 0 := fun c ↦ by
        rw [hd2φc_off (v, c) (Or.inl hv'), zero_mul]
      have hzero2 : ∀ c, φ (v, c) * iteratedDeriv 2 (fun y ↦ W2c (v, y)) c = 0 := fun c ↦ by
        rw [hφ_off (v, c) (Or.inl hv'), zero_mul]
      simp [hzero1, hzero2]
  have hweak_split :
      jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)) =
        (((∫ z, deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z ∂stateMeasure) +
          (∫ z, -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z ∂stateMeasure)) +
          (∫ z, (1 / 2) * σ ^ 2 *
            (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z) ∂stateMeasure)) +
          (∫ z, (1 / 2) * ν ^ 2 *
            (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z) ∂stateMeasure) := by
    rw [jointFokkerPlanckWeakMainRHS_def]
    have hfun : (fun z : ℝ × ℝ ↦
        (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun v ↦ φ (v, z.2)) z.1 -
          asymptoticContactDrift μ δ cBar z.2 * deriv (fun c ↦ φ (z.1, c)) z.2 +
          1 / 2 * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun v ↦ φ (v, z.2)) z.1 +
          1 / 2 * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun c ↦ φ (z.1, c)) z.2) * f z.1 z.2) =
        fun z ↦ (((deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z) +
          (-deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z)) +
          (1 / 2) * σ ^ 2 * (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z)) +
          (1 / 2) * ν ^ 2 * (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z) := by
      ext z; dsimp only [W1v, W1c, W2v, W2c]; ring
    rw [hfun,
      integral_add (f := fun z ↦ (deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z +
        -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z) +
        (1 / 2) * σ ^ 2 * (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z))
        (g := fun z ↦ (1 / 2) * ν ^ 2 * (iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2 * W2c z))
        ((hw1_int.add hw2_int).add hw3_int) hw4_int,
      integral_add (f := fun z ↦ deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z +
        -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z)
        (g := fun z ↦ (1 / 2) * σ ^ 2 * (iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * W2v z))
        (hw1_int.add hw2_int) hw3_int,
      integral_add (f := fun z ↦ deriv (fun w ↦ φ (w, z.2)) z.1 * W1v z)
        (g := fun z ↦ -deriv (fun y ↦ φ (z.1, y)) z.2 * W1c z) hw1_int hw2_int]
  have hstrong_split :
      ∫ z, φ z * jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f z.1 z.2 ∂stateMeasure =
        (((∫ z, φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1) ∂stateMeasure) +
          (∫ z, φ z * deriv (fun y ↦ W1c (z.1, y)) z.2 ∂stateMeasure)) +
          (∫ z, (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1)
            ∂stateMeasure)) +
          (∫ z, (1 / 2) * ν ^ 2 * (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2)
            ∂stateMeasure) := by
    have hfun : (fun z : ℝ × ℝ ↦
        φ z * jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f z.1 z.2) =
        fun z ↦ (((φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1)) +
          (φ z * deriv (fun y ↦ W1c (z.1, y)) z.2)) +
          (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1)) +
          (1 / 2) * ν ^ 2 * (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2) := by
      ext z; rw [jointFokkerPlanckStrongRHS_def]; dsimp only [W1v, W1c, W2v, W2c]; ring
    rw [hfun,
      integral_add (f := fun z ↦ (φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1) +
        φ z * deriv (fun y ↦ W1c (z.1, y)) z.2) +
        (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1))
        (g := fun z ↦ (1 / 2) * ν ^ 2 * (φ z * iteratedDeriv 2 (fun y ↦ W2c (z.1, y)) z.2))
        ((hs1_int.add hs2_int).add hs3_int) hs4_int,
      integral_add (f := fun z ↦ φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1) +
        φ z * deriv (fun y ↦ W1c (z.1, y)) z.2)
        (g := fun z ↦ (1 / 2) * σ ^ 2 * (φ z * iteratedDeriv 2 (fun w ↦ W2v (w, z.2)) z.1))
        (hs1_int.add hs2_int) hs3_int,
      integral_add (f := fun z ↦ φ z * (-deriv (fun w ↦ W1v (w, z.2)) z.1))
        (g := fun z ↦ φ z * deriv (fun y ↦ W1c (z.1, y)) z.2) hs1_int hs2_int]
  rw [hweak_split, hstrong_split, ht1, ht2, ht3, ht4]

private lemma tendsto_intervalIntegral_atTop_Ioi' {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun b ↦ ∫ c in a..b, f c) atTop (𝓝 (∫ c in Ioi a, f c)) := by
  have hfa : IntegrableOn f (Ioi a) := hf.mono_set (Ioi_subset_Ioi ha.le)
  have h_eq : ∀ᶠ b in atTop, ∫ c in a..b, f c = ∫ c in Ioi a, (Ioc a b).indicator f c := by
    filter_upwards [eventually_ge_atTop a] with b hab
    rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right fun _ (h : _ ∈ Ioc a b) ↦ h.1]
  refine (tendsto_integral_filter_of_dominated_convergence (fun c ↦ ‖f c‖) ?_ ?_ hfa.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [eventually_ge_atTop a] with b _
    exact hfa.aestronglyMeasurable.indicator measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop a] with b _
    exact ae_of_all _ fun c ↦ norm_indicator_le_norm_self f c
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
    have hev : ∀ᶠ b in atTop, (Ioc a b).indicator f c = f c := by
      filter_upwards [eventually_ge_atTop c] with b hcb
      exact indicator_of_mem (mem_Ioc.mpr ⟨hc, hcb⟩) f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_setIntegral_Ioi_nhdsGT_zero' {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun a ↦ ∫ c in Ioi a, f c) (𝓝[>] 0) (𝓝 (∫ c in Ioi 0, f c)) := by
  have h_eq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∫ c in Ioi a, f c = ∫ c in Ioi (0 : ℝ), (Ioi a).indicator f c := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi ha.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun c ↦ ‖f c‖) ?_ ?_ hf.norm ?_).congr'
    (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact ae_of_all _ fun c ↦ norm_indicator_le_norm_self f c
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with c (hc : 0 < c)
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Ioi a).indicator f c = f c := by
      filter_upwards [Ioo_mem_nhdsGT hc] with a ha
      exact indicator_of_mem ha.2 f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_intervalIntegral_nhdsLT_one_Ioo {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1)) :
    Tendsto (fun b ↦ ∫ v in (0 : ℝ)..b, f v) (𝓝[<] 1) (𝓝 (∫ v in Ioo (0 : ℝ) 1, f v)) := by
  have hf01 : IntegrableOn f (Ioo (0 : ℝ) 1) :=
    hf.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))
  have h_eq : ∀ᶠ b in 𝓝[<] (1 : ℝ),
      ∫ v in (0 : ℝ)..b, f v = ∫ v in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) b).indicator f v := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with b hb
    rw [intervalIntegral.integral_of_le hb.1.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_right hb.2.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖f v‖) ?_ ?_
    hf01.norm ?_).congr' (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [self_mem_nhdsWithin] with b _
    exact hf01.aestronglyMeasurable.indicator measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with b _
    exact ae_of_all _ fun v ↦ norm_indicator_le_norm_self f v
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v (hv : v ∈ Ioo (0 : ℝ) 1)
    have hev : ∀ᶠ b in 𝓝[<] (1 : ℝ), (Ioo (0 : ℝ) b).indicator f v = f v := by
      filter_upwards [Ioo_mem_nhdsLT hv.2] with b hb
      exact indicator_of_mem (mem_Ioo.mpr ⟨hv.1, hb.1⟩) f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_intervalIntegral_nhdsGT_negOne_Ioo {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1)) :
    Tendsto (fun a ↦ ∫ v in a..(0 : ℝ), f v) (𝓝[>] (-1)) (𝓝 (∫ v in Ioo (-1 : ℝ) 0, f v)) := by
  have hf10 : IntegrableOn f (Ioo (-1 : ℝ) 0) :=
    hf.mono_set (Ioo_subset_Ioo_right (by norm_num : (0 : ℝ) ≤ 1))
  have h_eq : ∀ᶠ a in 𝓝[>] (-1 : ℝ),
      ∫ v in a..(0 : ℝ), f v = ∫ v in Ioo (-1 : ℝ) 0, (Ioo a (0 : ℝ)).indicator f v := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with a ha
    rw [intervalIntegral.integral_of_le ha.2.le, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo_left ha.1.le)]
  refine (tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖f v‖) ?_ ?_
    hf10.norm ?_).congr' (h_eq.mono fun _ h ↦ h.symm)
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact hf10.aestronglyMeasurable.indicator measurableSet_Ioo
  · filter_upwards [self_mem_nhdsWithin] with a _
    exact ae_of_all _ fun v ↦ norm_indicator_le_norm_self f v
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v (hv : v ∈ Ioo (-1 : ℝ) 0)
    have hev : ∀ᶠ a in 𝓝[>] (-1 : ℝ), (Ioo a (0 : ℝ)).indicator f v = f v := by
      filter_upwards [Ioo_mem_nhdsGT hv.1] with a ha
      exact indicator_of_mem (mem_Ioo.mpr ⟨ha.2, hv.2⟩) f
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma weakToStrong_ibp_Ioi_of_zeroFlux (k₁ k₂ : ℝ) {w₁ w₂ φ : ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 1 w₁ (Ioi 0)) (hw₂ : ContDiffOn ℝ 2 w₂ (Ioi 0))
    (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hIntW : IntegrableOn (fun c ↦ -k₁ * (deriv φ c * w₁ c) +
      k₂ * (iteratedDeriv 2 φ c * w₂ c)) (Ioi 0))
    (hIntS : IntegrableOn (fun c ↦ φ c * (k₁ * deriv w₁ c +
      k₂ * iteratedDeriv 2 w₂ c)) (Ioi 0))
    (hFlux0 : Tendsto (fun c ↦ φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)) (𝓝[>] 0) (𝓝 0))
    (hFluxTop : Tendsto (fun c ↦ φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)) atTop (𝓝 0))
    (hDiff0 : Tendsto (fun c ↦ deriv φ c * w₂ c) (𝓝[>] 0) (𝓝 0))
    (hDiffTop : Tendsto (fun c ↦ deriv φ c * w₂ c) atTop (𝓝 0)) :
    (∫ c in Ioi (0 : ℝ), (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
      ∫ c in Ioi (0 : ℝ), φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
  let B : ℝ → ℝ := fun c ↦ k₂ * (deriv φ c * w₂ c) - φ c * (k₁ * w₁ c + k₂ * deriv w₂ c)
  have hB0 : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using (tendsto_const_nhds.mul hDiff0).sub hFlux0
  have hBTop : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (tendsto_const_nhds.mul hDiffTop).sub hFluxTop
  have hφ1 : ContDiffOn ℝ 1 φ (Ioi 0) := hφ.of_le (by norm_num)
  have hdφ : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hφ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdw₂ : ContDiffOn ℝ 1 (deriv w₂) (Ioi 0) := hw₂.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h_ab : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      (∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
        B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    intro a b ha hab
    have hsub : Set.uIcc a b ⊆ Ioi 0 := by
      rw [Set.uIcc_of_le hab]; exact fun _ hx ↦ ha.trans_le hx.1
    have hibp : ∀ {u g : ℝ → ℝ}, ContDiffOn ℝ 1 u (Ioi 0) → ContDiffOn ℝ 1 g (Ioi 0) →
        ∫ c in a..b, deriv u c * g c = (u b * g b - u a * g a) - ∫ c in a..b, u c * deriv g c := by
      intro u g hu hg
      have hdu : ∀ c ∈ Set.uIcc a b, HasDerivAt u (deriv u c) c := fun c hc ↦
        ((hu.contDiffAt (isOpen_Ioi.mem_nhds (hsub hc))).differentiableAt one_ne_zero).hasDerivAt
      have hdg : ∀ c ∈ Set.uIcc a b, HasDerivAt g (deriv g c) c := fun c hc ↦
        ((hg.contDiffAt (isOpen_Ioi.mem_nhds (hsub hc))).differentiableAt one_ne_zero).hasDerivAt
      have hcomm1 : (fun x ↦ deriv u x * g x) = fun x ↦ g x * deriv u x := by ext x; ring
      have hcomm2 : (fun x ↦ u x * deriv g x) = fun x ↦ deriv g x * u x := by ext x; ring
      rw [hcomm1, hcomm2, intervalIntegral.integral_mul_deriv_eq_deriv_mul hdg hdu
        (((hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable)
        (((hu.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable)]
      ring
    have h1 := hibp hφ1 hw₁
    have h2 := hibp hdφ (hw₂.of_le (by norm_num))
    have h3 := hibp hφ1 hdw₂
    have hi1 : IntervalIntegrable (fun c ↦ deriv φ c * w₁ c) volume a b :=
      (((hφ1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hw₁.continuousOn).mono
        hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun c ↦ iteratedDeriv 2 φ c * w₂ c) volume a b := by
      have heq : EqOn (fun c ↦ iteratedDeriv 2 φ c * w₂ c) (fun c ↦ deriv (deriv φ) c * w₂ c)
          (Set.uIcc a b) := fun c _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((((hdφ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mul hw₂.continuousOn).mono
        hsub).intervalIntegrable).congr (fun c hc ↦ (heq (Set.uIoc_subset_uIcc hc)).symm)
    have hi3 : IntervalIntegrable (fun c ↦ φ c * deriv w₁ c) volume a b :=
      ((hφ1.continuousOn.mul (hw₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).mono
        hsub).intervalIntegrable
    have hi4 : IntervalIntegrable (fun c ↦ φ c * iteratedDeriv 2 w₂ c) volume a b := by
      have heq : EqOn (fun c ↦ φ c * iteratedDeriv 2 w₂ c) (fun c ↦ φ c * deriv (deriv w₂) c)
          (Set.uIcc a b) := fun c _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ1.continuousOn.mul (hdw₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)).mono
        hsub).intervalIntegrable.congr (fun c hc ↦ (heq (Set.uIoc_subset_uIcc hc)).symm)
    have hL_split :
        (∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
          -k₁ * (∫ c in a..b, deriv φ c * w₁ c) +
            k₂ * (∫ c in a..b, deriv (deriv φ) c * w₂ c) := by
      rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun c _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hR_split :
        (∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c)) =
          k₁ * (∫ c in a..b, φ c * deriv w₁ c) +
            k₂ * (∫ c in a..b, φ c * deriv (deriv w₂) c) := by
      have hfun : (fun c ↦ φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c)) =
          fun c ↦ k₁ * (φ c * deriv w₁ c) + k₂ * (φ c * iteratedDeriv 2 w₂ c) := by ext c; ring
      rw [hfun, intervalIntegral.integral_add (hi3.const_mul _) (hi4.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun c _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hL_split, hR_split, h1, h2, h3]; dsimp only [B]; ring
  have h_a : ∀ {a : ℝ}, 0 < a →
      (∫ c in Ioi a, (-k₁ * (deriv φ c * w₁ c) + k₂ * (iteratedDeriv 2 φ c * w₂ c))) =
        -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    intro a ha
    have hL := tendsto_intervalIntegral_atTop_Ioi' ha hIntW
    have hR := (hBTop.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ B a) atTop (𝓝 (B a)))).add
      (tendsto_intervalIntegral_atTop_Ioi' ha hIntS)
    have hR' : Tendsto (fun b ↦ B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c +
        k₂ * iteratedDeriv 2 w₂ c)) atTop
        (𝓝 (-B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c))) := by
      simpa using hR
    have hEq : (fun b ↦ ∫ c in a..b, (-k₁ * (deriv φ c * w₁ c) +
          k₂ * (iteratedDeriv 2 φ c * w₂ c))) =ᶠ[atTop]
        fun b ↦ B b - B a + ∫ c in a..b, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
      filter_upwards [eventually_ge_atTop a] with b hab
      exact h_ab ha hab
    exact tendsto_nhds_unique (hL.congr' hEq) hR'
  have hL0 := tendsto_setIntegral_Ioi_nhdsGT_zero' hIntW
  have hR0 : Tendsto (fun a ↦ -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c +
      k₂ * iteratedDeriv 2 w₂ c)) (𝓝[>] 0)
      (𝓝 (∫ c in Ioi (0 : ℝ), φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c))) := by
    simpa using hB0.neg.add (tendsto_setIntegral_Ioi_nhdsGT_zero' hIntS)
  have hEq0 : (fun a ↦ ∫ c in Ioi a, (-k₁ * (deriv φ c * w₁ c) +
        k₂ * (iteratedDeriv 2 φ c * w₂ c))) =ᶠ[𝓝[>] 0]
      fun a ↦ -B a + ∫ c in Ioi a, φ c * (k₁ * deriv w₁ c + k₂ * iteratedDeriv 2 w₂ c) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact h_a ha
  exact tendsto_nhds_unique (hL0.congr' hEq0) hR0

private lemma weakToStrong_ibp_Ioo_of_zeroFlux (k₂ : ℝ) {w₁ w₂ φ : ℝ → ℝ}
    (hw₁ : ContDiffOn ℝ 1 w₁ (Ioo (-1) 1)) (hw₂ : ContDiffOn ℝ 2 w₂ (Ioo (-1) 1))
    (hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 1))
    (hIntW : IntegrableOn (fun v ↦ deriv φ v * w₁ v +
      k₂ * (iteratedDeriv 2 φ v * w₂ v)) (Icc (-1) 1))
    (hIntS : IntegrableOn (fun v ↦ φ v * (-deriv w₁ v +
      k₂ * iteratedDeriv 2 w₂ v)) (Icc (-1) 1))
    (hFluxNeg1 : Tendsto (fun v ↦ φ v * (w₁ v - k₂ * deriv w₂ v)) (𝓝[>] (-1)) (𝓝 0))
    (hFluxPos1 : Tendsto (fun v ↦ φ v * (w₁ v - k₂ * deriv w₂ v)) (𝓝[<] 1) (𝓝 0))
    (hDiffNeg1 : Tendsto (fun v ↦ deriv φ v * w₂ v) (𝓝[>] (-1)) (𝓝 0))
    (hDiffPos1 : Tendsto (fun v ↦ deriv φ v * w₂ v) (𝓝[<] 1) (𝓝 0)) :
    (∫ v in Icc (-1 : ℝ) 1, (deriv φ v * w₁ v + k₂ * (iteratedDeriv 2 φ v * w₂ v))) =
      ∫ v in Icc (-1 : ℝ) 1, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
  let B : ℝ → ℝ := fun v ↦ φ v * (w₁ v - k₂ * deriv w₂ v) + k₂ * (deriv φ v * w₂ v)
  have hBNeg1 : Tendsto B (𝓝[>] (-1)) (𝓝 0) := by
    simpa [B] using hFluxNeg1.add (tendsto_const_nhds.mul hDiffNeg1)
  have hBPos1 : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    simpa [B] using hFluxPos1.add (tendsto_const_nhds.mul hDiffPos1)
  have hIntW_Ioo : IntegrableOn (fun v ↦ deriv φ v * w₁ v +
      k₂ * (iteratedDeriv 2 φ v * w₂ v)) (Ioo (-1) 1) := hIntW.mono_set Ioo_subset_Icc_self
  have hIntS_Ioo : IntegrableOn (fun v ↦ φ v * (-deriv w₁ v +
      k₂ * iteratedDeriv 2 w₂ v)) (Ioo (-1) 1) := hIntS.mono_set Ioo_subset_Icc_self
  have hφ1 : ContDiffOn ℝ 1 φ (Ioo (-1) 1) := hφ.of_le (by norm_num)
  have hdφ : ContDiffOn ℝ 1 (deriv φ) (Ioo (-1) 1) := hφ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdw₂ : ContDiffOn ℝ 1 (deriv w₂) (Ioo (-1) 1) := hw₂.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h_ab : ∀ {a b : ℝ}, -1 < a → a ≤ b → b < 1 →
      (∫ v in a..b, (deriv φ v * w₁ v + k₂ * (iteratedDeriv 2 φ v * w₂ v))) =
        B b - B a + ∫ v in a..b, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
    intro a b ha hab hb
    have hsub : Set.uIcc a b ⊆ Ioo (-1) 1 := by
      rw [Set.uIcc_of_le hab]; exact fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have hibp : ∀ {u g : ℝ → ℝ}, ContDiffOn ℝ 1 u (Ioo (-1) 1) →
        ContDiffOn ℝ 1 g (Ioo (-1) 1) →
        ∫ v in a..b, deriv u v * g v = (u b * g b - u a * g a) - ∫ v in a..b, u v * deriv g v := by
      intro u g hu hg
      have hdu : ∀ v ∈ Set.uIcc a b, HasDerivAt u (deriv u v) v := fun v hv ↦
        ((hu.contDiffAt (isOpen_Ioo.mem_nhds (hsub hv))).differentiableAt one_ne_zero).hasDerivAt
      have hdg : ∀ v ∈ Set.uIcc a b, HasDerivAt g (deriv g v) v := fun v hv ↦
        ((hg.contDiffAt (isOpen_Ioo.mem_nhds (hsub hv))).differentiableAt one_ne_zero).hasDerivAt
      have hcomm1 : (fun x ↦ deriv u x * g x) = fun x ↦ g x * deriv u x := by ext x; ring
      have hcomm2 : (fun x ↦ u x * deriv g x) = fun x ↦ deriv g x * u x := by ext x; ring
      rw [hcomm1, hcomm2, intervalIntegral.integral_mul_deriv_eq_deriv_mul hdg hdu
        (((hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub).intervalIntegrable)
        (((hu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub).intervalIntegrable)]
      ring
    have h1 := hibp hφ1 hw₁
    have h2 := hibp hdφ (hw₂.of_le (by norm_num))
    have h3 := hibp hφ1 hdw₂
    have hi1 : IntervalIntegrable (fun v ↦ deriv φ v * w₁ v) volume a b :=
      (((hφ1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mul hw₁.continuousOn).mono
        hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun v ↦ iteratedDeriv 2 φ v * w₂ v) volume a b := by
      have heq : EqOn (fun v ↦ iteratedDeriv 2 φ v * w₂ v) (fun v ↦ deriv (deriv φ) v * w₂ v)
          (Set.uIcc a b) := fun v _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((((hdφ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mul hw₂.continuousOn).mono
        hsub).intervalIntegrable).congr (fun v hv ↦ (heq (Set.uIoc_subset_uIcc hv)).symm)
    have hi3 : IntervalIntegrable (fun v ↦ φ v * deriv w₁ v) volume a b :=
      ((hφ1.continuousOn.mul (hw₁.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).mono
        hsub).intervalIntegrable
    have hi4 : IntervalIntegrable (fun v ↦ φ v * iteratedDeriv 2 w₂ v) volume a b := by
      have heq : EqOn (fun v ↦ φ v * iteratedDeriv 2 w₂ v) (fun v ↦ φ v * deriv (deriv w₂) v)
          (Set.uIcc a b) := fun v _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ1.continuousOn.mul (hdw₂.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).mono
        hsub).intervalIntegrable.congr (fun v hv ↦ (heq (Set.uIoc_subset_uIcc hv)).symm)
    have hL_split :
        (∫ v in a..b, (deriv φ v * w₁ v + k₂ * (iteratedDeriv 2 φ v * w₂ v))) =
          (∫ v in a..b, deriv φ v * w₁ v) + k₂ * (∫ v in a..b, deriv (deriv φ) v * w₂ v) := by
      rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hR_split :
        (∫ v in a..b, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v)) =
          -(∫ v in a..b, φ v * deriv w₁ v) + k₂ * (∫ v in a..b, φ v * deriv (deriv w₂) v) := by
      have hfun : (fun v ↦ φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v)) =
          fun v ↦ -(φ v * deriv w₁ v) + k₂ * (φ v * iteratedDeriv 2 w₂ v) := by ext v; ring
      have hi3_neg : IntervalIntegrable (fun v ↦ -(φ v * deriv w₁ v)) volume a b := hi3.neg
      rw [hfun, intervalIntegral.integral_add hi3_neg (hi4.const_mul _),
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
      congr 2; exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hL_split, hR_split, h1, h2, h3]; dsimp only [B]; ring
  have hRight :
      (∫ v in Ioo (0 : ℝ) 1, (deriv φ v * w₁ v + k₂ * (iteratedDeriv 2 φ v * w₂ v))) =
        -B 0 + ∫ v in Ioo (0 : ℝ) 1, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
    have hL := tendsto_intervalIntegral_nhdsLT_one_Ioo hIntW_Ioo
    have hR := (hBPos1.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ B 0) (𝓝[<] 1) (𝓝 (B 0)))).add
      (tendsto_intervalIntegral_nhdsLT_one_Ioo hIntS_Ioo)
    have hR' : Tendsto (fun b ↦ B b - B 0 + ∫ v in (0 : ℝ)..b, φ v * (-deriv w₁ v +
        k₂ * iteratedDeriv 2 w₂ v)) (𝓝[<] 1)
        (𝓝 (-B 0 + ∫ v in Ioo (0 : ℝ) 1, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v))) := by
      simpa using hR
    have hEq : (fun b ↦ ∫ v in (0 : ℝ)..b, (deriv φ v * w₁ v +
          k₂ * (iteratedDeriv 2 φ v * w₂ v))) =ᶠ[𝓝[<] (1 : ℝ)]
        fun b ↦ B b - B 0 + ∫ v in (0 : ℝ)..b, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with b hb
      exact h_ab (by norm_num) hb.1.le hb.2
    exact tendsto_nhds_unique (hL.congr' hEq) hR'
  have hLeft :
      (∫ v in Ioo (-1 : ℝ) 0, (deriv φ v * w₁ v + k₂ * (iteratedDeriv 2 φ v * w₂ v))) =
        B 0 + ∫ v in Ioo (-1 : ℝ) 0, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
    have hL := tendsto_intervalIntegral_nhdsGT_negOne_Ioo hIntW_Ioo
    have hR := ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ B 0) (𝓝[>] (-1)) (𝓝 (B 0))).sub
      hBNeg1).add (tendsto_intervalIntegral_nhdsGT_negOne_Ioo hIntS_Ioo)
    have hR' : Tendsto (fun a ↦ B 0 - B a + ∫ v in a..(0 : ℝ), φ v * (-deriv w₁ v +
        k₂ * iteratedDeriv 2 w₂ v)) (𝓝[>] (-1))
        (𝓝 (B 0 + ∫ v in Ioo (-1 : ℝ) 0, φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v))) := by
      simpa using hR
    have hEq : (fun a ↦ ∫ v in a..(0 : ℝ), (deriv φ v * w₁ v +
          k₂ * (iteratedDeriv 2 φ v * w₂ v))) =ᶠ[𝓝[>] (-1 : ℝ)]
        fun a ↦ B 0 - B a + ∫ v in a..(0 : ℝ), φ v * (-deriv w₁ v + k₂ * iteratedDeriv 2 w₂ v) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with a ha
      exact h_ab ha.1 ha.2.le (by norm_num)
    exact tendsto_nhds_unique (hL.congr' hEq) hR'
  have hsplit : ∀ g : ℝ → ℝ, IntegrableOn g (Ioo (-1 : ℝ) 1) →
      ∫ v in Icc (-1 : ℝ) 1, g v =
        (∫ v in Ioo (-1 : ℝ) 0, g v) + ∫ v in Ioo (0 : ℝ) 1, g v := fun g hg ↦ by
    have hunion : Ioc (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext x; simp only [mem_union, mem_Ioc, mem_Ioo]; constructor
      · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · intro h; rcases le_or_gt x 0 with hx | hx
        · exact Or.inl ⟨h.1, hx⟩
        · exact Or.inr ⟨hx, h.2⟩
    have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioo (0 : ℝ) 1) :=
      disjoint_left.mpr fun x h1 h2 ↦ not_le.mpr h2.1 h1.2
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, ← hunion,
      setIntegral_union hdisj measurableSet_Ioo
        (hg.mono_set (hunion ▸ subset_union_left))
        (hg.mono_set (hunion ▸ subset_union_right)),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  rw [hsplit _ hIntW_Ioo, hsplit _ hIntS_Ioo, hLeft, hRight]
  ring

/-- General weak-to-strong coupled 2D Fokker–Planck integration by parts on
$[-1, 1] \times (0, \infty)$ for arbitrary $C^2((-1, 1) \times (0, \infty))$ observables $\varphi$
(not necessarily compactly supported) under zero-flux and vanishing diffusive boundary conditions at
$v \to \pm 1$ and $c \to 0^+, +\infty$ (`arxiv_v2.tex`, Eqs. (3.36)–(3.39), lines 512–562). -/
theorem jointFokkerPlanckWeakMainRHS_eq_strong_of_zeroFlux (α μ δ cBar σ ν : ℝ)
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW1v : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ nonlocalOpinionDrift α P f z.1 z.2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW1c : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ asymptoticContactDrift μ δ cBar z.2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW2v : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ D z.1 z.2 ^ 2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hW2c : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ z.2 ^ 2 * f z.1 z.2)
      (Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)))
    (hwV_int : Integrable (fun z : ℝ × ℝ ↦
      nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2 +
        (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2) stateMeasure)
    (hwC_int : Integrable (fun z : ℝ × ℝ ↦
      (-asymptoticContactDrift μ δ cBar z.2 * deriv (fun y ↦ φ (z.1, y)) z.2 +
        (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) * f z.1 z.2)
      stateMeasure)
    (hsV_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * (-deriv (fun w ↦ nonlocalOpinionDrift α P f w z.2 * f w z.2) z.1 +
        (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ D w z.2 ^ 2 * f w z.2) z.1)) stateMeasure)
    (hsC_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * (deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f z.1 y) z.2 +
        (1 / 2) * ν ^ 2 * iteratedDeriv 2 (fun y ↦ y ^ 2 * f z.1 y) z.2)) stateMeasure)
    (hFluxV_neg1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      φ (v, c) * (nonlocalOpinionDrift α P f v c * f v c -
        (1 / 2) * σ ^ 2 * deriv (fun w ↦ D w c ^ 2 * f w c) v)) (𝓝[>] (-1)) (𝓝 0))
    (hFluxV_pos1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      φ (v, c) * (nonlocalOpinionDrift α P f v c * f v c -
        (1 / 2) * σ ^ 2 * deriv (fun w ↦ D w c ^ 2 * f w c) v)) (𝓝[<] 1) (𝓝 0))
    (hDiffV_neg1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      deriv (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c)) (𝓝[>] (-1)) (𝓝 0))
    (hDiffV_pos1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      deriv (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c)) (𝓝[<] 1) (𝓝 0))
    (hFluxC_0 : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      φ (v, c) * (asymptoticContactDrift μ δ cBar c * f v c +
        (1 / 2) * ν ^ 2 * deriv (fun y ↦ y ^ 2 * f v y) c)) (𝓝[>] 0) (𝓝 0))
    (hFluxC_top : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      φ (v, c) * (asymptoticContactDrift μ δ cBar c * f v c +
        (1 / 2) * ν ^ 2 * deriv (fun y ↦ y ^ 2 * f v y) c)) atTop (𝓝 0))
    (hDiffC_0 : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      deriv (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c)) (𝓝[>] 0) (𝓝 0))
    (hDiffC_top : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      deriv (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c)) atTop (𝓝 0)) :
    jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)) =
      ∫ z, φ z * jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f z.1 z.2 ∂stateMeasure := by
  let weakV : ℝ × ℝ → ℝ := fun z ↦
    nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2 +
      (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2
  let weakC : ℝ × ℝ → ℝ := fun z ↦
    (-asymptoticContactDrift μ δ cBar z.2 * deriv (fun y ↦ φ (z.1, y)) z.2 +
      (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) * f z.1 z.2
  let strongV : ℝ × ℝ → ℝ := fun z ↦
    φ z * (-deriv (fun w ↦ nonlocalOpinionDrift α P f w z.2 * f w z.2) z.1 +
      (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ D w z.2 ^ 2 * f w z.2) z.1)
  let strongC : ℝ × ℝ → ℝ := fun z ↦
    φ z * (deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f z.1 y) z.2 +
      (1 / 2) * ν ^ 2 * iteratedDeriv 2 (fun y ↦ y ^ 2 * f z.1 y) z.2)
  have hw_split : jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f (fun v c ↦ φ (v, c)) =
      (∫ z, weakV z ∂stateMeasure) + ∫ z, weakC z ∂stateMeasure := by
    rw [jointFokkerPlanckWeakMainRHS_def, ← integral_add hwV_int hwC_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [weakV, weakC]; ring
  have hs_split : ∫ z, φ z * jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f z.1 z.2 ∂stateMeasure =
      (∫ z, strongV z ∂stateMeasure) + ∫ z, strongC z ∂stateMeasure := by
    rw [← integral_add hsV_int hsC_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [strongV, strongC]; simp only [jointFokkerPlanckStrongRHS_def]; ring
  have hV_eq : ∫ z, weakV z ∂stateMeasure = ∫ z, strongV z ∂stateMeasure := by
    have hw_prod : Integrable weakV
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [← stateMeasure_def]
    have hs_prod : Integrable strongV
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [← stateMeasure_def]
    rw [stateMeasure_def, integral_prod_symm _ hw_prod, integral_prod_symm _ hs_prod]
    refine integral_congr_ae ?_
    filter_upwards [hw_prod.prod_left_ae, hs_prod.prod_left_ae,
      ae_restrict_mem measurableSet_Ioi] with c hwc hsc (hc : c ∈ Ioi (0 : ℝ))
    have hW1v_s := contDiffOn_slice_fst hW1v fun v hv ↦ ⟨hv, hc⟩
    have hW2v_s := contDiffOn_slice_fst hW2v fun v hv ↦ ⟨hv, hc⟩
    have hφ_s := contDiffOn_slice_fst hφ fun v hv ↦ ⟨hv, hc⟩
    have hIntW_s : IntegrableOn (fun v ↦
        deriv (fun w ↦ φ (w, c)) v * (nonlocalOpinionDrift α P f v c * f v c) +
        ((1 / 2) * σ ^ 2) * (iteratedDeriv 2 (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c)))
        (Icc (-1) 1) := by
      refine hwc.congr (ae_of_all _ fun v ↦ ?_)
      dsimp only [weakV]; ring
    have hIntS_s : IntegrableOn (fun v ↦ φ (v, c) *
        (-deriv (fun w ↦ nonlocalOpinionDrift α P f w c * f w c) v +
          ((1 / 2) * σ ^ 2) * iteratedDeriv 2 (fun w ↦ D w c ^ 2 * f w c) v)) (Icc (-1) 1) :=
      hsc
    have hslice := weakToStrong_ibp_Ioo_of_zeroFlux ((1 / 2) * σ ^ 2) hW1v_s hW2v_s hφ_s
      hIntW_s hIntS_s (hFluxV_neg1 c hc) (hFluxV_pos1 c hc) (hDiffV_neg1 c hc) (hDiffV_pos1 c hc)
    rw [show (∫ v in Icc (-1 : ℝ) 1, weakV (v, c)) = ∫ v in Icc (-1 : ℝ) 1,
        deriv (fun w ↦ φ (w, c)) v * (nonlocalOpinionDrift α P f v c * f v c) +
          ((1 / 2) * σ ^ 2) * (iteratedDeriv 2 (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c))
        from setIntegral_congr_fun measurableSet_Icc fun v _ ↦ by dsimp only [weakV]; ring]
    exact hslice
  have hC_eq : ∫ z, weakC z ∂stateMeasure = ∫ z, strongC z ∂stateMeasure := by
    have hw_prod : Integrable weakC
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [← stateMeasure_def]
    have hs_prod : Integrable strongC
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rwa [← stateMeasure_def]
    rw [stateMeasure_def, integral_prod _ hw_prod, integral_prod _ hs_prod]
    have h_ae_Ioo : ∀ᵐ v ∂(volume.restrict (Icc (-1 : ℝ) 1)), v ∈ Ioo (-1 : ℝ) 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    refine integral_congr_ae ?_
    filter_upwards [hw_prod.prod_right_ae, hs_prod.prod_right_ae, h_ae_Ioo]
      with v hwv hsv (hv : v ∈ Ioo (-1 : ℝ) 1)
    have hW1c_s := contDiffOn_slice_snd hW1c fun c hc ↦ ⟨hv, hc⟩
    have hW2c_s := contDiffOn_slice_snd hW2c fun c hc ↦ ⟨hv, hc⟩
    have hφ_s := contDiffOn_slice_snd hφ fun c hc ↦ ⟨hv, hc⟩
    have hIntW_s : IntegrableOn (fun c ↦
        -1 * (deriv (fun y ↦ φ (v, y)) c * (asymptoticContactDrift μ δ cBar c * f v c)) +
        ((1 / 2) * ν ^ 2) * (iteratedDeriv 2 (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c)))
        (Ioi 0) := by
      refine hwv.congr (ae_of_all _ fun c ↦ ?_)
      dsimp only [weakC]; ring
    have hIntS_s : IntegrableOn (fun c ↦ φ (v, c) *
        (1 * deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f v y) c +
          ((1 / 2) * ν ^ 2) * iteratedDeriv 2 (fun y ↦ y ^ 2 * f v y) c)) (Ioi 0) := by
      refine hsv.congr (ae_of_all _ fun c ↦ ?_)
      dsimp only [strongC]; ring
    have hFlux0' : Tendsto (fun c ↦ φ (v, c) *
        (1 * (asymptoticContactDrift μ δ cBar c * f v c) +
          ((1 / 2) * ν ^ 2) * deriv (fun y ↦ y ^ 2 * f v y) c)) (𝓝[>] 0) (𝓝 0) := by
      simpa [one_mul] using hFluxC_0 v hv
    have hFluxTop' : Tendsto (fun c ↦ φ (v, c) *
        (1 * (asymptoticContactDrift μ δ cBar c * f v c) +
          ((1 / 2) * ν ^ 2) * deriv (fun y ↦ y ^ 2 * f v y) c)) atTop (𝓝 0) := by
      simpa [one_mul] using hFluxC_top v hv
    have hslice := weakToStrong_ibp_Ioi_of_zeroFlux 1 ((1 / 2) * ν ^ 2) hW1c_s hW2c_s hφ_s
      hIntW_s hIntS_s hFlux0' hFluxTop' (hDiffC_0 v hv) (hDiffC_top v hv)
    rw [show (∫ c in Ioi (0 : ℝ), weakC (v, c)) = ∫ c in Ioi (0 : ℝ),
        -1 * (deriv (fun y ↦ φ (v, y)) c * (asymptoticContactDrift μ δ cBar c * f v c)) +
          ((1 / 2) * ν ^ 2) * (iteratedDeriv 2 (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c))
        from setIntegral_congr_fun measurableSet_Ioi fun c _ ↦ by dsimp only [weakC]; ring,
      show (∫ c in Ioi (0 : ℝ), strongC (v, c)) = ∫ c in Ioi (0 : ℝ), φ (v, c) *
        (1 * deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f v y) c +
          ((1 / 2) * ν ^ 2) * iteratedDeriv 2 (fun y ↦ y ^ 2 * f v y) c)
        from setIntegral_congr_fun measurableSet_Ioi fun c _ ↦ by dsimp only [strongC]; ring]
    exact hslice
  rw [hw_split, hs_split, hV_eq, hC_eq]

private lemma integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun c : ℝ ↦ c ^ k * Real.exp (-c)) (Ioi (0 : ℝ)) := by
  have hexp : IntegrableOn
      (fun c : ℝ ↦ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / 2 : ℝ) * c))
      (Ioi (0 : ℝ)) := (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _
  have hm : AEStronglyMeasurable (fun c : ℝ ↦ c ^ k * Real.exp (-c))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      |>.aestronglyMeasurable measurableSet_Ioi
  refine hexp.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with c (hc : 0 < c)
  have hpow := Real.pow_div_factorial_le_exp (c / 2) (by linarith) k
  have hle : c ^ k ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) := by
    have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpow
    calc c ^ k ≤ Real.exp (c / 2) * (2 ^ k * (Nat.factorial k : ℝ)) := hpow
      _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hc.le _) (Real.exp_pos _).le)]
  calc c ^ k * Real.exp (-c)
      ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2)) * Real.exp (-c) := by gcongr
    _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (Real.exp (c / 2) * Real.exp (-c)) := by ring
    _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / 2 : ℝ) * c) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma integrable_stateMeasure_mul_pow_exp {Q : ℝ → ℝ} (hQ : ContinuousOn Q (Icc (-1) 1))
    (k : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ Q z.1 * (z.2 ^ k * Real.exp (-z.2))) stateMeasure := by
  rw [stateMeasure_def]
  have hQ_int : Integrable Q (volume.restrict (Icc (-1 : ℝ) 1)) := hQ.integrableOn_Icc
  have hC_int : Integrable (fun c : ℝ ↦ c ^ k * Real.exp (-c))
      (volume.restrict (Ioi (0 : ℝ))) := integrableOn_pow_mul_exp_neg k
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ Q z.1 * (z.2 ^ k * Real.exp (-z.2)))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (hQ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (hC_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff hm]
  refine ⟨ae_of_all _ fun v ↦ hC_int.const_mul (Q v), ?_⟩
  have heq : (fun v ↦ ∫ c, ‖Q v * (c ^ k * Real.exp (-c))‖ ∂(volume.restrict (Ioi (0 : ℝ)))) =
      fun v ↦ ‖Q v‖ * ∫ c, ‖c ^ k * Real.exp (-c)‖ ∂(volume.restrict (Ioi (0 : ℝ))) := by
    ext v; simp_rw [norm_mul, integral_const_mul]
  rw [heq]
  exact hQ_int.norm.mul_const _

private lemma tendsto_pow_mul_exp_neg_atTop (k : ℕ) :
    Tendsto (fun c : ℝ ↦ c ^ k * Real.exp (-c)) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun c : ℝ ↦ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / 2 : ℝ) * c))
      atTop (𝓝 0) := by
    have hbot : Tendsto (fun c : ℝ ↦ -(1 / 2 : ℝ) * c) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    exact mul_nonneg (pow_nonneg hc k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    have hpow := Real.pow_div_factorial_le_exp (c / 2) (by linarith) k
    have hle : c ^ k ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) := by
      have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpow
      calc c ^ k ≤ Real.exp (c / 2) * (2 ^ k * (Nat.factorial k : ℝ)) := hpow
        _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) := by ring
    calc c ^ k * Real.exp (-c)
        ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2)) * Real.exp (-c) := by gcongr
      _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (Real.exp (c / 2) * Real.exp (-c)) := by ring
      _ = ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / 2 : ℝ) * c) := by
          rw [← Real.exp_add]; congr 2; ring

/-- Non-compactly-supported observable witness: applying
`jointFokkerPlanckWeakMainRHS_eq_strong_of_zeroFlux` to the unbounded observable
$\varphi(v, c) = v^2 + c^2$ (non-vanishing at $v = \pm 1$ and unbounded as $c \to \infty$) against
$f(v, c) = (1 - v^2)^3 c^3 e^{-c}$ on $[-1, 1] \times (0, \infty)$. -/
theorem jointFokkerPlanckWeakMainRHS_eq_strong_noncompact_witness :
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    let D : ℝ → ℝ → ℝ := fun v _ ↦ 1 - v ^ 2
    let f : ℝ → ℝ → ℝ := fun v c ↦ (1 - v ^ 2) ^ 3 * c ^ 3 * Real.exp (-c)
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
    jointFokkerPlanckWeakMainRHS 1 1 1 1 1 1 P D f (fun v c ↦ φ (v, c)) =
      ∫ z, φ z * jointFokkerPlanckStrongRHS 1 1 1 1 1 1 P D f z.1 z.2 ∂stateMeasure := by
  intro P D f φ
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  let M0 : ℝ := ∫ zStar, f zStar.1 zStar.2 ∂stateMeasure
  let M1 : ℝ := ∫ zStar, zStar.1 * f zStar.1 zStar.2 ∂stateMeasure
  have hf_int0 : Integrable (fun zStar : ℝ × ℝ ↦ f zStar.1 zStar.2) stateMeasure := by
    refine (integrable_stateMeasure_mul_pow_exp (Q := fun v ↦ (1 - v ^ 2) ^ 3)
      (by fun_prop) 3).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [f]; ring
  have hf_int1 : Integrable (fun zStar : ℝ × ℝ ↦ zStar.1 * f zStar.1 zStar.2) stateMeasure := by
    refine (integrable_stateMeasure_mul_pow_exp (Q := fun v ↦ v * (1 - v ^ 2) ^ 3)
      (by fun_prop) 3).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [f]; ring
  have h_drift : ∀ v c : ℝ, nonlocalOpinionDrift 1 P f v c = M1 - v * M0 := fun v c ↦ by
    rw [nonlocalOpinionDrift_def, one_mul]
    have hfun : (fun zStar : ℝ × ℝ ↦ opinionDriftKernel P v zStar.1 c zStar.2 * f zStar.1 zStar.2) =
        fun zStar ↦ zStar.1 * f zStar.1 zStar.2 - v * f zStar.1 zStar.2 := by
      ext zStar; simp [opinionDriftKernel_apply, P]; ring
    rw [hfun, integral_sub hf_int1 (hf_int0.const_mul v), integral_const_mul]
  have hφ_cd : ContDiffOn ℝ 2 φ U :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn
  have hW1v_cd : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ nonlocalOpinionDrift 1 P f z.1 z.2 * f z.1 z.2)
      U := by
    have heq : EqOn (fun z : ℝ × ℝ ↦ nonlocalOpinionDrift 1 P f z.1 z.2 * f z.1 z.2)
        (fun z : ℝ × ℝ ↦ ((M1 - z.1 * M0) * (1 - z.1 ^ 2) ^ 3) * (z.2 ^ 3 * Real.exp (-z.2)))
        U := fun z _ ↦ by dsimp only; rw [h_drift]; dsimp only [f]; ring
    refine ContDiffOn.congr ?_ heq
    have hc1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        ((M1 - z.1 * M0) * (1 - z.1 ^ 2) ^ 3) * (z.2 ^ 3 * Real.exp (-z.2))) := by
      refine (((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul
        ((contDiff_const.sub (contDiff_fst.pow 2)).pow 3))).mul
        ((contDiff_snd.pow 3).mul contDiff_snd.neg.exp)
    exact hc1.contDiffOn
  have hW1c_cd : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ asymptoticContactDrift 1 1 1 z.2 * f z.1 z.2)
      U := by
    have heq : EqOn (fun z : ℝ × ℝ ↦ asymptoticContactDrift 1 1 1 z.2 * f z.1 z.2)
        (fun z : ℝ × ℝ ↦ (1 - z.1 ^ 2) ^ 3 * ((1 / 2) * (z.2 - 1) * z.2 ^ 3 * Real.exp (-z.2)))
        U := fun z hz ↦ by
      have hc : 0 < z.2 := hz.2
      dsimp only
      rw [asymptoticContactDrift_of_ne_zero one_ne_zero, div_one, Real.rpow_neg hc.le,
        Real.rpow_one]
      dsimp only [f]; field_simp [hc.ne']
    refine ContDiffOn.congr ?_ heq
    have hc1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
        (1 - z.1 ^ 2) ^ 3 * ((1 / 2) * (z.2 - 1) * z.2 ^ 3 * Real.exp (-z.2))) :=
      ((contDiff_const.sub (contDiff_fst.pow 2)).pow 3).mul
        (((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul (contDiff_snd.pow 3)).mul
          contDiff_snd.neg.exp)
    exact hc1.contDiffOn
  have hW2v_cd : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ D z.1 z.2 ^ 2 * f z.1 z.2) U := by
    have hc2 : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ (1 - z.1 ^ 2) ^ 2 *
        ((1 - z.1 ^ 2) ^ 3 * (z.2 ^ 3 * Real.exp (-z.2)))) :=
      ((contDiff_const.sub (contDiff_fst.pow 2)).pow 2).mul
        (((contDiff_const.sub (contDiff_fst.pow 2)).pow 3).mul
          ((contDiff_snd.pow 3).mul contDiff_snd.neg.exp))
    exact hc2.contDiffOn.congr fun z _ ↦ by dsimp only [D, f]; ring
  have hW2c_cd : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ z.2 ^ 2 * f z.1 z.2) U := by
    have hc2 : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ z.2 ^ 2 *
        ((1 - z.1 ^ 2) ^ 3 * (z.2 ^ 3 * Real.exp (-z.2)))) :=
      (contDiff_snd.pow 2).mul
        (((contDiff_const.sub (contDiff_fst.pow 2)).pow 3).mul
          ((contDiff_snd.pow 3).mul contDiff_snd.neg.exp))
    exact hc2.contDiffOn.congr fun z _ ↦ by dsimp only [f]; ring
  have hdφv : ∀ v c : ℝ, deriv (fun w ↦ φ (w, c)) v = 2 * v := fun v c ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ w ^ 2 + c ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_pow 2 v).add_const (c ^ 2))
    exact hd.deriv
  have hd2φv : ∀ v c : ℝ, iteratedDeriv 2 (fun w ↦ φ (w, c)) v = 2 := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun w ↦ φ (w, c))) = fun w ↦ 2 * w from funext fun w ↦ hdφv w c]
    simp
  have hdφc : ∀ v c : ℝ, deriv (fun y ↦ φ (v, y)) c = 2 * c := fun v c ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ v ^ 2 + y ^ 2) (2 * c) c := by
      simpa using ((hasDerivAt_pow 2 c).const_add (v ^ 2))
    exact hd.deriv
  have hd2φc : ∀ v c : ℝ, iteratedDeriv 2 (fun y ↦ φ (v, y)) c = 2 := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun y ↦ φ (v, y))) = fun y ↦ 2 * y from funext fun y ↦ hdφc v y]
    simp
  let p₁ : ℝ → ℝ := fun w ↦ (M1 - w * M0) * (1 - w ^ 2) ^ 3
  let p₁' : ℝ → ℝ := fun w ↦
    -M0 * (1 - w ^ 2) ^ 3 + (M1 - w * M0) * (3 * (1 - w ^ 2) ^ 2 * (-2 * w))
  have hp₁ : ∀ w : ℝ, HasDerivAt p₁ (p₁' w) w := fun w ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ M1 - u * M0) (-M0) w := by
      simpa using ((hasDerivAt_id w).mul_const M0).const_sub M1
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ 3)
        (3 * (1 - w ^ 2) ^ 2 * (-2 * w)) w := by
      have hb : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).const_sub 1
      refine ((hasDerivAt_pow 3 (1 - w ^ 2)).comp w hb).congr_deriv ?_
      norm_num
    exact h1.mul h2
  have hdW1v : ∀ v c : ℝ, deriv (fun w ↦ nonlocalOpinionDrift 1 P f w c * f w c) v =
      p₁' v * (c ^ 3 * Real.exp (-c)) := fun v c ↦ by
    have hfun : (fun w ↦ nonlocalOpinionDrift 1 P f w c * f w c) =
        fun w ↦ p₁ w * (c ^ 3 * Real.exp (-c)) := funext fun w ↦ by
      rw [h_drift]; dsimp only [p₁, f]; ring
    rw [hfun]
    exact ((hp₁ v).mul_const _).deriv
  let p₂ : ℝ → ℝ := fun w ↦ (1 - w ^ 2) ^ 5
  let p₂' : ℝ → ℝ := fun w ↦ -10 * w * (1 - w ^ 2) ^ 4
  let p₂'' : ℝ → ℝ := fun w ↦ -10 * (1 - w ^ 2) ^ 4 + 80 * w ^ 2 * (1 - w ^ 2) ^ 3
  have hp₂ : ∀ w : ℝ, HasDerivAt p₂ (p₂' w) w := fun w ↦ by
    have hb : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).const_sub 1
    refine ((hasDerivAt_pow 5 (1 - w ^ 2)).comp w hb).congr_deriv ?_
    dsimp only [p₂']; ring
  have hp₂' : ∀ w : ℝ, HasDerivAt p₂' (p₂'' w) w := fun w ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -10 * u) (-10) w := by
      simpa using (hasDerivAt_id w).const_mul (-10 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ 4)
        (4 * (1 - w ^ 2) ^ 3 * (-2 * w)) w := by
      have hb : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).const_sub 1
      refine ((hasDerivAt_pow 4 (1 - w ^ 2)).comp w hb).congr_deriv ?_
      norm_num
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [p₂'']; ring
  have hdW2v : ∀ v c : ℝ, deriv (fun w ↦ D w c ^ 2 * f w c) v =
      p₂' v * (c ^ 3 * Real.exp (-c)) := fun v c ↦ by
    have hfun : (fun w ↦ D w c ^ 2 * f w c) = fun w ↦ p₂ w * (c ^ 3 * Real.exp (-c)) :=
      funext fun w ↦ by dsimp only [D, f, p₂]; ring
    rw [hfun]; exact ((hp₂ v).mul_const _).deriv
  have hd2W2v : ∀ v c : ℝ, iteratedDeriv 2 (fun w ↦ D w c ^ 2 * f w c) v =
      p₂'' v * (c ^ 3 * Real.exp (-c)) := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun w ↦ D w c ^ 2 * f w c)) = fun w ↦ p₂' w * (c ^ 3 * Real.exp (-c)) from
        funext fun w ↦ hdW2v w c]
    exact ((hp₂' v).mul_const _).deriv
  let q₁ : ℝ → ℝ := fun y ↦ (1 / 2) * (y - 1) * y ^ 3 * Real.exp (-y)
  let q₁' : ℝ → ℝ := fun y ↦ ((5 / 2) * y ^ 3 - (3 / 2) * y ^ 2 - (1 / 2) * y ^ 4) * Real.exp (-y)
  have hq₁ : ∀ y : ℝ, HasDerivAt q₁ (q₁' y) y := fun y ↦ by
    have hpoly : HasDerivAt (fun u : ℝ ↦ (1 / 2) * (u - 1) * u ^ 3)
        ((1 / 2 : ℝ) * 1 * y ^ 3 + (1 / 2) * (y - 1) * (((3 : ℕ) : ℝ) * y ^ (3 - 1))) y := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - 1)) ((1 / 2 : ℝ) * 1) y :=
        ((hasDerivAt_id y).sub_const 1).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (((3 : ℕ) : ℝ) * y ^ (3 - 1)) y :=
        hasDerivAt_pow 3 y
      exact h1.mul h2
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-y) * (-1)) y :=
      (hasDerivAt_neg y).exp
    refine (hpoly.mul hexp).congr_deriv ?_
    dsimp only [q₁']; norm_num; ring
  have hdW1c : ∀ v : ℝ, ∀ c ∈ Ioi (0 : ℝ),
      deriv (fun y ↦ asymptoticContactDrift 1 1 1 y * f v y) c = (1 - v ^ 2) ^ 3 * q₁' c := by
    intro v c hc
    have hev : (fun y ↦ asymptoticContactDrift 1 1 1 y * f v y) =ᶠ[𝓝 c]
        fun y ↦ (1 - v ^ 2) ^ 3 * q₁ y := by
      filter_upwards [Ioi_mem_nhds hc] with y (hy : 0 < y)
      rw [asymptoticContactDrift_of_ne_zero one_ne_zero, div_one, Real.rpow_neg hy.le,
        Real.rpow_one]
      dsimp only [f, q₁]; field_simp [hy.ne']
    rw [hev.deriv_eq]
    exact ((hq₁ c).const_mul _).deriv
  let q₂ : ℝ → ℝ := fun y ↦ y ^ 5 * Real.exp (-y)
  let q₂' : ℝ → ℝ := fun y ↦ (5 * y ^ 4 - y ^ 5) * Real.exp (-y)
  let q₂'' : ℝ → ℝ := fun y ↦ (20 * y ^ 3 - 10 * y ^ 4 + y ^ 5) * Real.exp (-y)
  have hq₂ : ∀ y : ℝ, HasDerivAt q₂ (q₂' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 5) (5 * y ^ 4) y := by
      simpa using hasDerivAt_pow 5 y
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-y) * (-1)) y :=
      (hasDerivAt_neg y).exp
    refine (h1.mul hexp).congr_deriv ?_
    dsimp only [q₂']; ring
  have hq₂' : ∀ y : ℝ, HasDerivAt q₂' (q₂'' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 5 * u ^ 4 - u ^ 5) (20 * y ^ 3 - 5 * y ^ 4) y := by
      have ha : HasDerivAt (fun u : ℝ ↦ 5 * u ^ 4) (20 * y ^ 3) y := by
        simpa [Nat.cast_ofNat] using ((hasDerivAt_pow 4 y).const_mul 5).congr_deriv (by ring)
      have hb : HasDerivAt (fun u : ℝ ↦ u ^ 5) (5 * y ^ 4) y := by
        simpa using hasDerivAt_pow 5 y
      exact ha.sub hb
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-y) * (-1)) y :=
      (hasDerivAt_neg y).exp
    refine (h1.mul hexp).congr_deriv ?_
    dsimp only [q₂'']; ring
  have hdW2c : ∀ v c : ℝ, deriv (fun y ↦ y ^ 2 * f v y) c = (1 - v ^ 2) ^ 3 * q₂' c :=
    fun v c ↦ by
      have hfun : (fun y ↦ y ^ 2 * f v y) = fun y ↦ (1 - v ^ 2) ^ 3 * q₂ y := funext fun y ↦ by
        dsimp only [f, q₂]; ring
      rw [hfun]; exact ((hq₂ c).const_mul _).deriv
  have hd2W2c : ∀ v c : ℝ, iteratedDeriv 2 (fun y ↦ y ^ 2 * f v y) c =
      (1 - v ^ 2) ^ 3 * q₂'' c := fun v c ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show (deriv (fun y ↦ y ^ 2 * f v y)) = fun y ↦ (1 - v ^ 2) ^ 3 * q₂' y from
        funext fun y ↦ hdW2c v y]
    exact ((hq₂' c).const_mul _).deriv
  have hwV_int : Integrable (fun z : ℝ × ℝ ↦
      nonlocalOpinionDrift 1 P f z.1 z.2 * deriv (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2 +
        (1 / 2) * (1 : ℝ) ^ 2 * D z.1 z.2 ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, z.2)) z.1 * f z.1 z.2) stateMeasure := by
    refine (integrable_stateMeasure_mul_pow_exp (Q := fun v ↦
      (M1 - v * M0) * (2 * v) * (1 - v ^ 2) ^ 3 + (1 - v ^ 2) ^ 5) (by fun_prop) 3).congr
      (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [h_drift, hdφv, hd2φv]; dsimp only [D, f]; ring
  have hwC_int : Integrable (fun z : ℝ × ℝ ↦
      (-asymptoticContactDrift 1 1 1 z.2 * deriv (fun y ↦ φ (z.1, y)) z.2 +
        (1 / 2) * (1 : ℝ) ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun y ↦ φ (z.1, y)) z.2) *
        f z.1 z.2) stateMeasure := by
    refine (integrable_stateMeasure_mul_pow_exp (Q := fun v ↦ (1 - v ^ 2) ^ 3)
      (by fun_prop) 4).congr ?_
    rw [stateMeasure_def, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with z hz
    have hc : 0 < z.2 := hz.2
    rw [asymptoticContactDrift_of_ne_zero one_ne_zero, div_one, Real.rpow_neg hc.le,
      Real.rpow_one, hdφc, hd2φc]
    dsimp only [f]; field_simp [hc.ne']; ring
  have hsV_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * (-deriv (fun w ↦ nonlocalOpinionDrift 1 P f w z.2 * f w z.2) z.1 +
        (1 / 2) * (1 : ℝ) ^ 2 * iteratedDeriv 2 (fun w ↦ D w z.2 ^ 2 * f w z.2) z.1))
      stateMeasure := by
    have h1 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ v ^ 2 * (-p₁' v + (1 / 2) * p₂'' v)) (by fun_prop) 3
    have h2 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ -p₁' v + (1 / 2) * p₂'' v) (by fun_prop) 5
    refine (h1.add h2).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Pi.add_apply]; rw [hdW1v, hd2W2v]; dsimp only [φ]; ring
  have hsC_int : Integrable (fun z : ℝ × ℝ ↦
      φ z * (deriv (fun y ↦ asymptoticContactDrift 1 1 1 y * f z.1 y) z.2 +
        (1 / 2) * (1 : ℝ) ^ 2 * iteratedDeriv 2 (fun y ↦ y ^ 2 * f z.1 y) z.2))
      stateMeasure := by
    have i2 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ -(3 / 2 : ℝ) * (v ^ 2 * (1 - v ^ 2) ^ 3)) (by fun_prop) 2
    have i3 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ (25 / 2 : ℝ) * (v ^ 2 * (1 - v ^ 2) ^ 3)) (by fun_prop) 3
    have i4 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ -(11 / 2 : ℝ) * (v ^ 2 * (1 - v ^ 2) ^ 3) -
        (3 / 2 : ℝ) * (1 - v ^ 2) ^ 3) (by fun_prop) 4
    have i5 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ (1 / 2 : ℝ) * (v ^ 2 * (1 - v ^ 2) ^ 3) +
        (25 / 2 : ℝ) * (1 - v ^ 2) ^ 3) (by fun_prop) 5
    have i6 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ -(11 / 2 : ℝ) * (1 - v ^ 2) ^ 3) (by fun_prop) 6
    have i7 := integrable_stateMeasure_mul_pow_exp
      (Q := fun v ↦ (1 / 2 : ℝ) * (1 - v ^ 2) ^ 3) (by fun_prop) 7
    refine (((((i2.add i3).add i4).add i5).add i6).add i7).congr ?_
    rw [stateMeasure_def, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with z hz
    dsimp only [Pi.add_apply]
    rw [hdW1c z.1 z.2 hz.2, hd2W2c z.1 z.2]
    dsimp only [φ, q₁', q₂'']; ring
  have hFluxV_neg1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      φ (v, c) * (nonlocalOpinionDrift 1 P f v c * f v c -
        (1 / 2) * (1 : ℝ) ^ 2 * deriv (fun w ↦ D w c ^ 2 * f w c) v)) (𝓝[>] (-1)) (𝓝 0) := by
    intro c _
    let G : ℝ → ℝ := fun v ↦ (v ^ 2 + c ^ 2) * (p₁ v - (1 / 2) * p₂' v) * (c ^ 3 * Real.exp (-c))
    have hcont : Continuous G := by dsimp only [G, p₁, p₂']; fun_prop
    have hG0 : G (-1) = 0 := by dsimp only [G, p₁, p₂']; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun v ↦ ?_
    rw [h_drift, hdW2v]; dsimp only [G, φ, p₁, f]; ring
  have hFluxV_pos1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      φ (v, c) * (nonlocalOpinionDrift 1 P f v c * f v c -
        (1 / 2) * (1 : ℝ) ^ 2 * deriv (fun w ↦ D w c ^ 2 * f w c) v)) (𝓝[<] 1) (𝓝 0) := by
    intro c _
    let G : ℝ → ℝ := fun v ↦ (v ^ 2 + c ^ 2) * (p₁ v - (1 / 2) * p₂' v) * (c ^ 3 * Real.exp (-c))
    have hcont : Continuous G := by dsimp only [G, p₁, p₂']; fun_prop
    have hG0 : G 1 = 0 := by dsimp only [G, p₁, p₂']; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun v ↦ ?_
    rw [h_drift, hdW2v]; dsimp only [G, φ, p₁, f]; ring
  have hDiffV_neg1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      deriv (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c)) (𝓝[>] (-1)) (𝓝 0) := by
    intro c _
    let G : ℝ → ℝ := fun v ↦ (2 * v) * ((1 - v ^ 2) ^ 5 * c ^ 3 * Real.exp (-c))
    have hcont : Continuous G := by dsimp only [G]; fun_prop
    have hG0 : G (-1) = 0 := by dsimp only [G]; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun v ↦ ?_
    rw [hdφv]; dsimp only [G, D, f]; ring
  have hDiffV_pos1 : ∀ c ∈ Ioi (0 : ℝ), Tendsto (fun v ↦
      deriv (fun w ↦ φ (w, c)) v * (D v c ^ 2 * f v c)) (𝓝[<] 1) (𝓝 0) := by
    intro c _
    let G : ℝ → ℝ := fun v ↦ (2 * v) * ((1 - v ^ 2) ^ 5 * c ^ 3 * Real.exp (-c))
    have hcont : Continuous G := by dsimp only [G]; fun_prop
    have hG0 : G 1 = 0 := by dsimp only [G]; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun v ↦ ?_
    rw [hdφv]; dsimp only [G, D, f]; ring
  have hFluxC_0 : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      φ (v, c) * (asymptoticContactDrift 1 1 1 c * f v c +
        (1 / 2) * (1 : ℝ) ^ 2 * deriv (fun y ↦ y ^ 2 * f v y) c)) (𝓝[>] 0) (𝓝 0) := by
    intro v _
    let G : ℝ → ℝ := fun c ↦ (v ^ 2 + c ^ 2) * (1 - v ^ 2) ^ 3 * (q₁ c + (1 / 2) * q₂' c)
    have hcont : Continuous G := by dsimp only [G, q₁, q₂']; fun_prop
    have hG0 : G 0 = 0 := by dsimp only [G, q₁, q₂']; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    rw [asymptoticContactDrift_of_ne_zero one_ne_zero, div_one, Real.rpow_neg hc.le,
      Real.rpow_one, hdW2c]
    dsimp only [G, φ, f, q₁]; field_simp [hc.ne']
  have hFluxC_top : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      φ (v, c) * (asymptoticContactDrift 1 1 1 c * f v c +
        (1 / 2) * (1 : ℝ) ^ 2 * deriv (fun y ↦ y ^ 2 * f v y) c)) atTop (𝓝 0) := by
    intro v _
    let H : ℝ → ℝ := fun c ↦ (1 - v ^ 2) ^ 3 * (
      (-1 / 2 : ℝ) * v ^ 2 * (c ^ 3 * Real.exp (-c)) +
      (3 * v ^ 2) * (c ^ 4 * Real.exp (-c)) +
      (-1 / 2 : ℝ) * (v ^ 2 + 1) * (c ^ 5 * Real.exp (-c)) +
      (3 : ℝ) * (c ^ 6 * Real.exp (-c)) +
      (-1 / 2 : ℝ) * (c ^ 7 * Real.exp (-c)))
    have hlim : Tendsto H atTop (𝓝 0) := by
      have h0 : Tendsto (fun c : ℝ ↦
          (-1 / 2 : ℝ) * v ^ 2 * (c ^ 3 * Real.exp (-c)) +
          (3 * v ^ 2) * (c ^ 4 * Real.exp (-c)) +
          (-1 / 2 : ℝ) * (v ^ 2 + 1) * (c ^ 5 * Real.exp (-c)) +
          (3 : ℝ) * (c ^ 6 * Real.exp (-c)) +
          (-1 / 2 : ℝ) * (c ^ 7 * Real.exp (-c))) atTop (𝓝 0) := by
        simpa using ((((tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 3)).add
          (tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 4))).add
          (tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 5))).add
          (tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 6))).add
          (tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 7))
      simpa [H] using tendsto_const_nhds.mul h0
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    rw [asymptoticContactDrift_of_ne_zero one_ne_zero, div_one, Real.rpow_neg hc.le,
      Real.rpow_one, hdW2c]
    dsimp only [H, φ, f, q₂']; field_simp [hc.ne']; ring
  have hDiffC_0 : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      deriv (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c)) (𝓝[>] 0) (𝓝 0) := by
    intro v _
    let G : ℝ → ℝ := fun c ↦ 2 * (1 - v ^ 2) ^ 3 * c ^ 6 * Real.exp (-c)
    have hcont : Continuous G := by dsimp only [G]; fun_prop
    have hG0 : G 0 = 0 := by dsimp only [G]; norm_num
    refine (hG0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun c ↦ ?_
    rw [hdφc]; dsimp only [G, f]; ring
  have hDiffC_top : ∀ v ∈ Ioo (-1 : ℝ) 1, Tendsto (fun c ↦
      deriv (fun y ↦ φ (v, y)) c * (c ^ 2 * f v c)) atTop (𝓝 0) := by
    intro v _
    have hlim : Tendsto (fun c : ℝ ↦ (2 * (1 - v ^ 2) ^ 3) * (c ^ 6 * Real.exp (-c)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_mul_exp_neg_atTop 6)
    refine hlim.congr fun c ↦ ?_
    rw [hdφc]; dsimp only [f]; ring
  exact jointFokkerPlanckWeakMainRHS_eq_strong_of_zeroFlux 1 1 1 1 1 1
    hφ_cd hW1v_cd hW1c_cd hW2v_cd hW2c_cd hwV_int hwC_int hsV_int hsC_int
    hFluxV_neg1 hFluxV_pos1 hDiffV_neg1 hDiffV_pos1
    hFluxC_0 hFluxC_top hDiffC_0 hDiffC_top

end Papers.arxiv_2307_00906
