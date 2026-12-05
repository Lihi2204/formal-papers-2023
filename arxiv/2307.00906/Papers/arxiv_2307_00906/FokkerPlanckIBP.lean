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

* `Papers.«arxiv-2307.00906».jointFokkerPlanckWeakMainRHS_eq_strong`: weak-to-strong integration by
  parts over $[-1, 1] \times (0, \infty)$ for compactly supported $C^2$ test observables.

## Source correspondence

* Section 3.2 (`\label{FPdes}`): `\label{eq:weakfp}`, `\label{fpeq}`.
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

end Papers.arxiv_2307_00906
