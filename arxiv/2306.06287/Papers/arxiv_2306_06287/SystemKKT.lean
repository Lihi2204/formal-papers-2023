module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.SystemKKTPrep

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Species MFC KKT Optimality Equivalence and Convex Sufficiency (§2.3)

Formalization of the equivalence between directional Gâteaux critical points of
`systemKKTLagrangian` and solutions of the forward-backward reaction-diffusion Hamilton–Jacobi
system `(SBPI)` (`vmfcKKT_iff`), multi-species kinetic subgradient inequality
(`kinetic_reaction_subgrad_le_sys`), convex global optimality sufficiency (`vmfcKKT_minimizer`),
single-species reduction (`isSystemMFCSBPI_fin_one_iff`), and a two-species unit-ball Gauss–Green
witness (`exists_ball_systemKKT_witness`), under standard Lean axioms.

## Source correspondence

* `arXiv:2306.06287v1`, Section 2.3 (`vmfcKKT`, `(SBPI)`) and Appendix
  (`Proof of Proposition vmfcKKT`).
* Main declarations: `vmfcKKT_iff`, `kinetic_reaction_subgrad_le_sys`, `vmfcKKT_minimizer`,
  `isSystemMFCSBPI_fin_one_iff`, and `exists_ball_systemKKT_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric PaperLib.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Multi-Species KKT Critical Point / `(SBPI)` Equivalence -/

section SystemKKTSystem

private lemma intervalIntegral_double_eq_zero_of_forall {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 < T)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, f t x = 0) :
    ∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x = 0 :=
  (intervalIntegral.integral_congr fun t ht ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      hf t (Set.uIcc_of_le hT.le ▸ ht) x hx).trans intervalIntegral.integral_zero

private lemma eqOn_cl_slice_of_eqOn {d M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V₁ : Fin M → ℝ → ℝ} {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hV₁ : ∀ i, ContinuousOn (V₁ i) (Ioi 0))
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, ∀ i, 0 < ρ i t x)
    (heq : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x) :
    ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x := by
  intro i t ht x hx
  have hρm : MapsTo (Function.uncurry (ρ i)) (Icc 0 T ×ˢ closure Ω) (Ioi 0) :=
    fun ⟨u, y⟩ ⟨hu, hy⟩ ↦ hpos u hu y hy i
  have hV₁c := (hV₁ i).comp (hρ i).continuous.continuousOn hρm
  have hm_cl : ContinuousOn (m i t) (closure Ω) :=
    (contDiff_slice_snd_kkt (hm i) t).continuous.continuousOn
  have hg_cl : ContinuousOn (fun y ↦ V₁ i (ρ i t y) • gradient (φ i t) y) (closure Ω) :=
    (hV₁c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩).smul
      ((continuous_space_gradient_kkt (hφ i)).comp
        (continuous_const.prodMk continuous_id)).continuousOn
  exact (Set.EqOn.of_subset_closure (fun y hy ↦ heq i t ht y hy) hm_cl hg_cl subset_closure
    Subset.rfl) (frontier_subset_closure hx)

private lemma fderivDiv_congr_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (heq : Set.EqOn F G Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    fderivDivergence F x = fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun y ↦ (F y).ofLp j) =ᶠ[𝓝 x] fun y ↦ (G y).ofLp j :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ congrArg (·.ofLp j) (heq hy)
  rw [hev.fderiv_eq]

/-- Equivalence between directional Gâteaux critical points of `systemKKTLagrangian` and
solutions of the multi-species forward-backward reaction-diffusion Hamilton–Jacobi system `(SBPI)`.
-/
theorem vmfcKKT_iff {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) (Γ : Matrix (Fin M) (Fin R) ℝ)
    {V₁ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁ : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Ioi 0))
    (hV₂ : ∀ p, ContDiffOn ℝ 1 (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (varG varFI : Fin M → (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) (ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)))
    (hm : ∀ i, ContDiff ℝ 1 (Function.uncurry (m i)))
    (hs : ∀ p, ContDiff ℝ 1 (Function.uncurry (s p)))
    (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ i, 0 < ρ i t x ∧ 0 < V₁ i (ρ i t x)) ∧ ∀ p, 0 < V₂ p (fun k ↦ ρ k t x))
    (hvarFI_cont : ∀ i, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ varFI i (fun k ↦ ρ k q.1) q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hvarGE_cont : ∀ i, ContinuousOn
      (fun x ↦ varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) Ω)
    (hvarFI : ∀ i : Fin M, ∀ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry η) →
      HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ
          (fun k ↦ Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)
          (fun k ↦ gradient (varE k
            (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)))
          (fun k ↦ varE k (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)) -
          F_pot (fun k ↦ Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)))
        (- ∫ t in (0 : ℝ)..T, ∫ x in Ω, varFI i (fun k ↦ ρ k t) x * η t x) 0)
    (hvarGE : ∀ i : Fin M, ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ G_term (Function.update (fun k ↦ ρ k T) i
          (fun x ↦ ρ i T x + ε * δρT x)) +
        β * ∑ k : Fin M, E_ener k (Function.update (fun k ↦ ρ k T) i
          (fun x ↦ ρ i T x + ε * δρT x) k))
        (∫ x in Ω, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) 0) :
    IsSystemKKTCriticalPoint Ω D Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s
        (fun k ↦ ρ k T) φ ↔
      IsSystemMFCSBPI Ω D Γ V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  let U : Set (Fin M → ℝ) := Set.pi univ fun _ : Fin M ↦ Ioi 0
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hρ_vec : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun l ↦ ρ l q.1 q.2) :=
    continuous_pi fun l ↦ (hρ l).continuous
  have hV₁c : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ i (ρ i q.1 q.2)) K :=
    fun i ↦ (hV₁ i).continuousOn.comp (hρ i).continuous.continuousOn
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).1
  have hV₂c : ∀ p, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      V₂ p (fun l ↦ ρ l q.1 q.2)) K := fun p ↦
    (hV₂ p).continuousOn.comp hρ_vec.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ l _ ↦ ((hpos t ht x hx).1 l).1
  have hdV₁c : ∀ i, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (V₁ i) (ρ i q.1 q.2)) K := fun i ↦
    ((hV₁ i).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
      (hρ i).continuous.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).1
  have hdV₂c : ∀ i p, ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (V₂ p) (fun l ↦ ρ l q.1 q.2) (Pi.single i 1)) K := fun i p ↦
    (((hV₂ p).continuousOn_fderiv_of_isOpen hU_open le_rfl).comp hρ_vec.continuousOn
      fun ⟨t, x⟩ ⟨ht, hx⟩ l _ ↦ ((hpos t ht x hx).1 l).1).clm_apply continuousOn_const
  have hm_res_c : ∀ i, ContinuousOn (Function.uncurry fun t x ↦
      (1 / V₁ i (ρ i t x)) • m i t x - gradient (φ i t) x) K := fun i ↦
    ((continuousOn_const.div (hV₁c i) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).1 i).2.ne').smul
      (hm i).continuous.continuousOn).sub (continuous_space_gradient_kkt (hφ i)).continuousOn
  have hs_res_c : ∀ p, ContinuousOn (Function.uncurry fun t x ↦
      s p t x / V₂ p (fun l ↦ ρ l t x) - ∑ j : Fin M, Γ j p * φ j t x) K := fun p ↦
    ((hs p).continuous.continuousOn.div (hV₂c p)
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpos t ht x hx).2 p).ne').sub
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul (hφ j).continuous.continuousOn)
  have hpde_res_c : ∀ i, ContinuousOn (Function.uncurry fun t x ↦
      deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x - ∑ p : Fin R, Γ i p * s p t x)
      (Icc 0 T ×ˢ Ω) := fun i ↦
    (((continuous_deriv_time_kkt (hρ i)).add (continuous_space_fderivDivergence_kkt (hm i))).sub
      (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul (hs p).continuous)).continuousOn
  let R_el : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun i t x ↦
    deriv (fun u ↦ φ i u x) t +
      (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x) ^ 2)) * deriv (V₁ i) (ρ i t x) +
      (1 / 2 : ℝ) * (∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) ^ 2) *
        fderiv ℝ (V₂ p) (fun l ↦ ρ l t x) (Pi.single i 1)) +
      varFI i (fun k ↦ ρ k t) x
  have hRel_c : ∀ i, ContinuousOn (Function.uncurry (R_el i)) K := fun i ↦ by
    have h1 := (((hm i).continuous.norm.pow 2).continuousOn.div
      (continuousOn_const.mul ((hV₁c i).pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
        (mul_pos two_pos (sq_pos_of_pos ((hpos t ht x hx).1 i).2)).ne').mul (hdV₁c i)
    have h2 := (continuousOn_const (c := (1 / 2 : ℝ))).mul
      (continuousOn_finsetSum Finset.univ fun p _ ↦
        (((hs p).continuous.abs.pow 2).continuousOn.div ((hV₂c p).pow 2)
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (sq_pos_of_pos ((hpos t ht x hx).2 p)).ne').mul (hdV₂c i p))
    exact (((continuous_deriv_time_kkt (hφ i)).continuousOn.add h1).add h2).add (hvarFI_cont i)
  have hder_rho : ∀ (i : Fin M) (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hη : ContDiff ℝ ∞ (Function.uncurry η)),
      HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x)) m s (fun k ↦ ρ k T) φ)
        ((∫ x in Ω, (φ i T x * η T x - φ i 0 x * η 0 x)) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el i t x * η t x) 0 := fun i η hη ↦ by
    have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by simp)
    have hd1 := hasDerivAt_sys_lagrangian_eta hΩm hΩb Γ hV₁ hV₂ hT hρ hm hs hφ hpos i hη1
    have hd2 := hvarFI i η hη
    have hd := (hd1.fun_add hd2).add_const
      (G_term (fun k ↦ ρ k T) + β * ∑ k : Fin M, (E_ener k (ρ k T) - E_ener k (ρ₀ k)))
    refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) (Eventually.of_forall fun ε ↦ ?_)
    · have hibp := ibp_time_phi_eta_kkt hΩm hΩb hT (hφ i) hη1
      let P1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
        (- (‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x) ^ 2)) * deriv (V₁ i) (ρ i t x) -
          (1 / 2 : ℝ) * ∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) ^ 2) *
            fderiv ℝ (V₂ p) (fun l ↦ ρ l t x) (Pi.single i 1)) * η t x
      let P2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ φ i t x * deriv (fun u ↦ η u x) t
      let P3 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ deriv (fun u ↦ φ i u x) t * η t x
      let P4 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ varFI i (fun k ↦ ρ k t) x * η t x
      have hP1c : ContinuousOn (Function.uncurry P1) K := by
        have ha := (((hm i).continuous.norm.pow 2).continuousOn.div
          (continuousOn_const.mul ((hV₁c i).pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
            (mul_pos two_pos (sq_pos_of_pos ((hpos t ht x hx).1 i).2)).ne').neg.mul (hdV₁c i)
        have hb := (continuousOn_const (c := (1 / 2 : ℝ))).mul
          (continuousOn_finsetSum Finset.univ fun p _ ↦
            (((hs p).continuous.abs.pow 2).continuousOn.div ((hV₂c p).pow 2)
              fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (sq_pos_of_pos ((hpos t ht x hx).2 p)).ne').mul (hdV₂c i p))
        exact (ha.sub hb).mul hη1.continuous.continuousOn
      have hP2c : ContinuousOn (Function.uncurry P2) K :=
        ((hφ i).continuous.mul (continuous_deriv_time_kkt hη1)).continuousOn
      have hP3c : ContinuousOn (Function.uncurry P3) K :=
        ((continuous_deriv_time_kkt (hφ i)).mul hη1.continuous).continuousOn
      have hP4c : ContinuousOn (Function.uncurry P4) K :=
        (hvarFI_cont i).mul hη1.continuous.continuousOn
      have hi1 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (P1 t x + P2 t x)) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, P1 t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, P2 t x := by
        rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP1c)
          (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP2c)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        exact integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP1c ht))
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP2c ht))
      have hi_sum : (∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el i t x * η t x) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, P3 t x) - (∫ t in (0 : ℝ)..T, ∫ x in Ω, P1 t x) +
            ∫ t in (0 : ℝ)..T, ∫ x in Ω, P4 t x := by
        have h13 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (P3 t x - P1 t x + P4 t x)) =
            (∫ t in (0 : ℝ)..T, ∫ x in Ω, P3 t x) - (∫ t in (0 : ℝ)..T, ∫ x in Ω, P1 t x) +
              ∫ t in (0 : ℝ)..T, ∫ x in Ω, P4 t x := by
          rw [← intervalIntegral.integral_sub
              (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP3c)
              (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP1c),
            ← intervalIntegral.integral_add
              ((intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP3c).sub
                (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP1c))
              (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP4c)]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hT.le] at ht
          have i3 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP3c ht)
          have i1 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP1c ht)
          have i4 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP4c ht)
          rw [integral_add (f := fun x ↦ P3 t x - P1 t x) (g := P4 t) (i3.sub i1) i4,
            integral_sub (f := P3 t) (g := P1 t) i3 i1]
        rw [← h13]; refine intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun hΩm
          fun x _ ↦ by dsimp only [R_el, P1, P3, P4]; ring
      change (∫ t in (0 : ℝ)..T, ∫ x in Ω, (P1 t x + P2 t x)) +
          -∫ t in (0 : ℝ)..T, ∫ x in Ω, P4 t x = _
      rw [hi1, hibp, hi_sum]; ring
    · simp only [systemKKTLagrangian_apply]; ring
  have hder_rhoT : ∀ (i : Fin M) (δρT : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x)) m s
          (Function.update (fun k ↦ ρ k T) i (fun x ↦ ρ i T x + ε * δρT x)) φ)
        ((∫ x in Ω, (φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el i t x * ((t / T) * δρT x)) 0 := by
    intro i δρT hδ hc hsub
    let η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ (t / T) * δρT x
    have hη : ContDiff ℝ ∞ (Function.uncurry η) :=
      (contDiff_fst.div_const T).mul (hδ.comp contDiff_snd)
    have hd_main := hder_rho i η hη
    have hd_ge := hvarGE i δρT hδ hc hsub
    have hsum : HasDerivAt
        (fun ε : ℝ ↦ systemKKTLagrangian Ω Γ V₁ V₂ E_ener F_pot G_term varE T β ρ₀
          (Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x)) m s
          (Function.update (fun k ↦ ρ k T) i (fun x ↦ ρ i T x + ε * δρT x)) φ)
        (((∫ x in Ω, (φ i T x * η T x - φ i 0 x * η 0 x)) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el i t x * ((t / T) * δρT x)) +
          ∫ x in Ω, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) 0 := by
      refine ((hd_main.sub_const (G_term (fun k ↦ ρ k T) +
          β * ∑ k : Fin M, (E_ener k (ρ k T) - E_ener k (ρ₀ k)))).fun_add
        (hd_ge.sub_const (β * ∑ k : Fin M, E_ener k (ρ₀ k)))).congr_of_eventuallyEq
          (Eventually.of_forall fun ε ↦ ?_)
      have hfn : Function.update ρ i (fun t x ↦ ρ i t x + (ε * (t / T)) * δρT x) =
          Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) := by
        congr 1; funext t x; dsimp only [η]; ring
      simp only [systemKKTLagrangian_apply, hfn, Finset.sum_sub_distrib, mul_sub]; ring
    refine hsum.congr_deriv ?_
    have hη0 : ∀ x, η 0 x = 0 := fun x ↦ by simp [η]
    have hηT : ∀ x, η T x = δρT x := fun x ↦ by simp [η, hT.ne']
    have h_ge_eq : (∫ x in Ω, (φ i T x * η T x - φ i 0 x * η 0 x)) +
        (∫ x in Ω, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) =
        ∫ x in Ω, (φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x := by
      have hi1 : IntegrableOn (fun x ↦ φ i T x * δρT x) Ω volume :=
        integrableOn_closure_kkt hΩm hΩb
          ((contDiff_slice_snd_kkt (hφ i) T).continuous.mul hδ.continuous).continuousOn
      have hc0 : (∫ x in Ω, (φ i T x * η T x - φ i 0 x * η 0 x)) =
          ∫ x in Ω, φ i T x * δρT x :=
        setIntegral_congr_fun hΩm fun x _ ↦ by simp [hη0 x, hηT x]
      have hi2 : IntegrableOn (fun x ↦
          (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) Ω volume := by
        have hc_on : ContinuousOn (fun x ↦
            (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) (tsupport δρT) :=
          ((hvarGE_cont i).mono hsub).mul hδ.continuous.continuousOn
        have hsupp : ∀ x, x ∉ tsupport δρT →
            (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x = 0 :=
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
        rw [← show (tsupport δρT).indicator (fun x ↦
            (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x) =
            fun x ↦ (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) * δρT x by
          ext x; by_cases hx : x ∈ tsupport δρT <;> simp [hx, hsupp x]]
        exact ((hc_on.integrableOn_compact hc).integrable_indicator
          (isClosed_tsupport δρT).measurableSet).integrableOn
      rw [hc0, ← integral_add hi1 hi2]
      exact setIntegral_congr_fun hΩm fun x _ ↦ by ring
    linarith
  have h_Ioo : ∀ {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
      ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Ω) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, f t x = 0) → ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, f t x = 0 := by
    intro f hfc hz t ht x hx
    have hf_t : ContinuousOn (fun u ↦ f u x) (Icc 0 T) :=
      hfc.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hx⟩
    exact (Set.EqOn.of_subset_closure (fun u hu ↦ hz u hu x hx) hf_t continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])) ht
  have hpos' : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      (∀ k, 0 < ρ k t x ∧ 0 < V₁ k (ρ k t x)) ∧ ∀ p, 0 < V₂ p (fun l ↦ ρ l t x) := hpos
  rw [isSystemKKTCriticalPoint_iff]
  constructor
  · rintro ⟨hinit, _, hbc, hm_crit, hs_crit, hρ_crit, hφ_crit, hρT_crit⟩
    have hm_eq : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m i t x = V₁ i (ρ i t x) • gradient (φ i t) x := by
      have hm_res0 : ∀ i : Fin M, ∀ j : Fin d, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          ((1 / V₁ i (ρ i t x)) • m i t x - gradient (φ i t) x).ofLp j = 0 := fun i j ↦ by
        refine eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
          ((ContinuousLinearMap.continuous (EuclideanSpace.proj j)).comp_continuousOn
            ((hm_res_c i).mono (Set.prod_mono Subset.rfl subset_closure)))
          fun ψ hψ ⟨Kt, hKtc, hKt_sub, hKt0⟩ ⟨Kx, hKxc, hKx_sub, hKx0⟩ ↦ ?_
        let δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t x ↦ ψ t x • EuclideanSpace.single j 1
        have hδm_cd : ContDiff ℝ ∞ (Function.uncurry δm) := hψ.smul contDiff_const
        have hδm_bc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0 := by
          intro t _ x hx
          have hnΩ : x ∉ Ω := by rw [hΩ.frontier_eq] at hx; exact hx.2
          simp [δm, hKx0 t x fun h ↦ hnΩ (hKx_sub h)]
        have h0 := (hasDerivAt_sys_lagrangian_m hΩm hΩb hD Γ (fun k ↦ (hV₁ k).continuousOn)
          (fun p ↦ (hV₂ p).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
          hρ hm hs hφ hpos' i hδm_cd hδm_bc).unique (hm_crit i δm hδm_cd hδm_bc)
        refine (intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun hΩm
          fun x _ ↦ ?_).trans h0
        dsimp only [δm]; rw [real_inner_smul_right, PiLp.inner_apply]
        simp [EuclideanSpace.single, mul_comm]
      intro i t ht x hx
      have hvec : (1 / V₁ i (ρ i t x)) • m i t x - gradient (φ i t) x = 0 := by
        ext j; simp only [PiLp.zero_apply]
        exact h_Ioo (f := fun t x ↦ ((1 / V₁ i (ρ i t x)) • m i t x - gradient (φ i t) x).ofLp j)
          ((ContinuousLinearMap.continuous (EuclideanSpace.proj j)).comp_continuousOn
            ((hm_res_c i).mono (Set.prod_mono Subset.rfl subset_closure))) (hm_res0 i j) t ht x hx
      have hV1 := ((hpos t ht x (subset_closure hx)).1 i).2.ne'
      rw [sub_eq_zero] at hvec
      calc m i t x = V₁ i (ρ i t x) • ((1 / V₁ i (ρ i t x)) • m i t x) := by
            rw [smul_smul, mul_one_div_cancel hV1, one_smul]
        _ = V₁ i (ρ i t x) • gradient (φ i t) x := by rw [hvec]
    have hs_eq : ∀ p, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        s p t x = V₂ p (fun k ↦ ρ k t x) * ∑ j : Fin M, Γ j p * φ j t x := by
      have hs_res0 : ∀ p, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          s p t x / V₂ p (fun l ↦ ρ l t x) - ∑ j : Fin M, Γ j p * φ j t x = 0 := fun p ↦
        eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
          ((hs_res_c p).mono (Set.prod_mono Subset.rfl subset_closure))
          fun ψ hψ _ _ ↦ (hasDerivAt_sys_lagrangian_s hΩm hΩb Γ (fun k ↦ (hV₁ k).continuousOn)
            (fun q ↦ (hV₂ q).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
            hρ hm hs hφ hpos' p hψ).unique (hs_crit p ψ hψ)
      intro p t ht x hx
      have h0 := h_Ioo ((hs_res_c p).mono (Set.prod_mono Subset.rfl subset_closure))
        (hs_res0 p) t ht x hx
      have hV2 := ((hpos t ht x (subset_closure hx)).2 p).ne'
      rw [sub_eq_zero, div_eq_iff hV2, mul_comm] at h0; exact h0
    have hbc_sbpi : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ i (ρ i t x) • gradient (φ i t) x, D.outwardNormal x⟫_ℝ = 0 := by
      intro i t ht x hx
      rw [← eqOn_cl_slice_of_eqOn (fun k ↦ (hV₁ k).continuousOn) hρ hm hφ
        (fun u hu y hy k ↦ ((hpos u hu y hy).1 k).1) hm_eq i t ht x hx]
      exact hbc i t ht x hx
    have hpde_sbpi : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ i u x) t +
          fderivDivergence (fun y ↦ V₁ i (ρ i t y) • gradient (φ i t) y) x -
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x = 0 := by
      have hpde0 : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x -
            ∑ p : Fin R, Γ i p * s p t x = 0 := fun i ↦
        eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ (hpde_res_c i)
          fun ψ hψ _ _ ↦ (hasDerivAt_sys_lagrangian_phi hΩm hΩb Γ (fun k ↦ (hV₁ k).continuousOn)
            (fun p ↦ (hV₂ p).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
            hρ hm hs hφ hpos' i hψ).unique (hφ_crit i ψ hψ)
      intro i t ht x hx
      have h0 := h_Ioo (hpde_res_c i) (hpde0 i) t ht x hx
      have hdiv_eq := fderivDiv_congr_open hΩ (fun y hy ↦ hm_eq i t ht y hy) hx
      have hsum_eq : (∑ p : Fin R, Γ i p * s p t x) =
          ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hs_eq p t ht x hx]; ring
      rw [← hdiv_eq, ← hsum_eq]; exact h0
    have hRel0 : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, R_el i t x = 0 := fun i ↦ by
      refine h_Ioo ((hRel_c i).mono (Set.prod_mono Subset.rfl subset_closure)) ?_
      refine eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
        ((hRel_c i).mono (Set.prod_mono Subset.rfl subset_closure))
        fun δρ hδρ ⟨Kt, _, hKt_sub, hKt0⟩ hKx ↦ ?_
      have h0 := (hder_rho i δρ hδρ).unique (hρ_crit i δρ hδρ ⟨Kt, ‹_›, hKt_sub, hKt0⟩ hKx)
      have hbd0 : ∫ x in Ω, (φ i T x * δρ T x - φ i 0 x * δρ 0 x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
          have hT0 : T ∉ Kt := fun h ↦ (hKt_sub h).2.ne rfl
          have h00 : (0 : ℝ) ∉ Kt := fun h ↦ (hKt_sub h).1.ne' rfl
          simp [hKt0 T x hT0, hKt0 0 x h00]
      rw [hbd0, zero_sub, neg_eq_zero] at h0; exact h0
    have hhj_sbpi : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ i u x) t +
          (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) +
          (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) +
          varFI i (fun k ↦ ρ k t) x = 0 := by
      intro i t ht x hx
      have hr := hRel0 i t ht x hx
      dsimp only [R_el] at hr
      rw [hm_eq i t ht x hx, norm_smul, Real.norm_of_nonneg ((hpos t ht x
        (subset_closure hx)).1 i).2.le, mul_pow] at hr
      have hV1 := ((hpos t ht x (subset_closure hx)).1 i).2.ne'
      have hsum_eq : (∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) ^ 2) *
          fderiv ℝ (V₂ p) (fun l ↦ ρ l t x) (Pi.single i 1)) =
          ∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1) :=
        Finset.sum_congr rfl fun p _ ↦ by
          have hV2 := ((hpos t ht x (subset_closure hx)).2 p).ne'
          have hV2nn := ((hpos t ht x (subset_closure hx)).2 p).le
          rw [hs_eq p t ht x hx, abs_mul, abs_of_nonneg hV2nn, mul_pow]
          field_simp [hV2]
      rw [hsum_eq] at hr; rw [← hr]; field_simp [hV1]
    have hterm_sbpi : ∀ i, ∀ x ∈ Ω,
        φ i T x = - (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) := by
      intro i
      have h0 : ∀ x ∈ Ω, φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x = 0 :=
        eq_zero_of_integral_contDiff_tsupport_space hΩ
          (f := fun x ↦ φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x)
          (((contDiff_slice_snd_kkt (hφ i) T).continuous.continuousOn.add (hvarGE_cont i)).congr
            fun x _ ↦ by dsimp only [Pi.add_apply]; ring)
          fun δρT hδ hc hsub ↦ by
            have h0' := (hder_rhoT i δρT hδ hc hsub).unique (hρT_crit i δρT hδ hc hsub)
            have hvol0 :
                (∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el i t x * ((t / T) * δρT x)) = 0 :=
              intervalIntegral_double_eq_zero_of_forall hT
                (f := fun t x ↦ R_el i t x * ((t / T) * δρT x))
                fun t ht x hx ↦ by simp [hRel0 i t ht x hx]
            linarith [h0', hvol0]
      intro x hx; linarith [h0 x hx]
    rw [isSystemMFCSBPI_iff]
    exact ⟨hm_eq, hs_eq, hbc_sbpi, hpde_sbpi, hhj_sbpi, hinit, hterm_sbpi⟩
  · intro hsbpi
    rw [isSystemMFCSBPI_iff] at hsbpi
    rcases hsbpi with ⟨hm_eq, hs_eq, hbc_sbpi, hpde_sbpi, hhj_sbpi, hinit, hterm_sbpi⟩
    have hbc_m : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0 :=
      fun i t ht x hx ↦ by
        rw [eqOn_cl_slice_of_eqOn (fun k ↦ (hV₁ k).continuousOn) hρ hm hφ
          (fun u hu y hy k ↦ ((hpos u hu y hy).1 k).1) hm_eq i t ht x hx]
        exact hbc_sbpi i t ht x hx
    have hRel0 : ∀ i, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, R_el i t x = 0 := fun i t ht x hx ↦ by
      have hV1 := ((hpos t ht x (subset_closure hx)).1 i).2.ne'
      have hV1nn := ((hpos t ht x (subset_closure hx)).1 i).2.le
      have hsum_eq : (∑ p : Fin R, (|s p t x| ^ 2 / V₂ p (fun l ↦ ρ l t x) ^ 2) *
          fderiv ℝ (V₂ p) (fun l ↦ ρ l t x) (Pi.single i 1)) =
          ∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1) :=
        Finset.sum_congr rfl fun p _ ↦ by
          have hV2 := ((hpos t ht x (subset_closure hx)).2 p).ne'
          have hV2nn := ((hpos t ht x (subset_closure hx)).2 p).le
          rw [hs_eq p t ht x hx, abs_mul, abs_of_nonneg hV2nn, mul_pow]
          field_simp [hV2]
      dsimp only [R_el]
      rw [hm_eq i t ht x hx, norm_smul, Real.norm_of_nonneg hV1nn, mul_pow, hsum_eq,
        ← hhj_sbpi i t ht x hx]
      field_simp [hV1]
    refine ⟨hinit, fun _ _ _ ↦ rfl, hbc_m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i δm hδm hδm_bc
      refine (hasDerivAt_sys_lagrangian_m hΩm hΩb hD Γ (fun k ↦ (hV₁ k).continuousOn)
        (fun p ↦ (hV₂ p).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
        hρ hm hs hφ hpos' i hδm hδm_bc).congr_deriv ?_
      exact intervalIntegral_double_eq_zero_of_forall hT fun t ht x hx ↦ by
        have hV1 := ((hpos t ht x (subset_closure hx)).1 i).2.ne'
        rw [hm_eq i t ht x hx, smul_smul, one_div_mul_cancel hV1, one_smul, sub_self,
          inner_zero_left]
    · intro p δs hδs
      refine (hasDerivAt_sys_lagrangian_s hΩm hΩb Γ (fun k ↦ (hV₁ k).continuousOn)
        (fun q ↦ (hV₂ q).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
        hρ hm hs hφ hpos' p hδs).congr_deriv ?_
      exact intervalIntegral_double_eq_zero_of_forall hT fun t ht x hx ↦ by
        have hV2 := ((hpos t ht x (subset_closure hx)).2 p).ne'
        rw [hs_eq p t ht x hx, mul_div_cancel_left₀ _ hV2, sub_self, zero_mul]
    · intro i δρ hδρ ⟨Kt, _, hKt_sub, hKt0⟩ _
      refine (hder_rho i δρ hδρ).congr_deriv ?_
      have hbd0 : ∫ x in Ω, (φ i T x * δρ T x - φ i 0 x * δρ 0 x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
          have hT0 : T ∉ Kt := fun h ↦ (hKt_sub h).2.ne rfl
          have h00 : (0 : ℝ) ∉ Kt := fun h ↦ (hKt_sub h).1.ne' rfl
          simp [hKt0 T x hT0, hKt0 0 x h00]
      have hvol0 := intervalIntegral_double_eq_zero_of_forall hT (Ω := Ω)
        (f := fun t x ↦ R_el i t x * δρ t x) fun t ht x hx ↦ by simp [hRel0 i t ht x hx]
      rw [hbd0, hvol0, sub_self]
    · intro i δφ hδφ
      refine (hasDerivAt_sys_lagrangian_phi hΩm hΩb Γ (fun k ↦ (hV₁ k).continuousOn)
        (fun p ↦ (hV₂ p).continuousOn) E_ener F_pot G_term varE hT ρ₀ (fun k ↦ ρ k T)
        hρ hm hs hφ hpos' i hδφ).congr_deriv ?_
      exact intervalIntegral_double_eq_zero_of_forall hT fun t ht x hx ↦ by
        have hdiv_eq := fderivDiv_congr_open hΩ (fun y hy ↦ hm_eq i t ht y hy) hx
        have hsum_eq : (∑ p : Fin R, Γ i p * s p t x) =
            ∑ p : Fin R, V₂ p (fun k ↦ ρ k t x) * Γ i p * ∑ j : Fin M, Γ j p * φ j t x :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hs_eq p t ht x hx]; ring
        rw [hdiv_eq, hsum_eq, hpde_sbpi i t ht x hx, zero_mul]
    · intro i δρT hδ hc hsub
      refine (hder_rhoT i δρT hδ hc hsub).congr_deriv ?_
      have hbd0 : ∫ x in Ω, (φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) *
          δρT x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          have := hterm_sbpi i x hx
          simp [show φ i T x + varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x = 0 by linarith]
      have hvol0 := intervalIntegral_double_eq_zero_of_forall hT (Ω := Ω)
        (f := fun t x ↦ R_el i t x * ((t / T) * δρT x)) fun t ht x hx ↦ by
          simp [hRel0 i t ht x hx]
      rw [hbd0, hvol0, sub_self]

end SystemKKTSystem

/-! ### 2. Multi-Species Subgradient Inequality and Global Optimality Sufficiency -/

section Optimality

/-- Multi-species reaction kinetic subgradient inequality on the nonnegative orthant: when
`V` is concave on $\mathbb{R}_+^M$, strictly positive at `r` and `r'`, and differentiable at `r`,
the quadratic perspective function $(s, r) \mapsto |s|^2 / (2 V(r))$ lies above its first-order
tangent hyperplane at $(s, r)$. -/
theorem kinetic_reaction_subgrad_le_sys {M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) V)
    {r r' : Fin M → ℝ} (hr : ∀ k, 0 < r k) (hr' : ∀ k, 0 ≤ r' k)
    (hVp : 0 < V r) (hV'p : 0 < V r') (hdiff : DifferentiableAt ℝ V r) (s s' : ℝ) :
    |s| ^ 2 / (2 * V r) + (s / V r) * (s' - s) -
        ∑ i : Fin M, (|s| ^ 2 / (2 * V r ^ 2)) * fderiv ℝ V r (Pi.single i 1) * (r' i - r i) ≤
      |s'| ^ 2 / (2 * V r') := by
  have hconc_dir : V r' - V r ≤ fderiv ℝ V r (r' - r) := by
    have hline : HasDerivAt (fun t : ℝ ↦ V (r + t • (r' - r))) (fderiv ℝ V r (r' - r)) 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ r + t • (r' - r)) (r' - r) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r' - r)).const_add r
      have hV0 : HasFDerivAt V (fderiv ℝ V r) (r + (0 : ℝ) • (r' - r)) := by
        simpa using hdiff.hasFDerivAt
      exact hV0.comp_hasDerivAt 0 h0
    have htend : Tendsto (fun t : ℝ ↦ (V (r + t • (r' - r)) - V r) / t) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ V r (r' - r))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)).congr
        fun t ↦ by simp [slope_def_field]
    refine ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun t (ht : t ∈ Ioo 0 1) ↦ show V r' - V r ≤ (V (r + t • (r' - r)) - V r) / t from by
        have hcomb := hV.2 (fun k _ ↦ (hr k).le) (fun k _ ↦ hr' k)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        have hpt : (1 - t) • r + t • r' = r + t • (r' - r) := by ext k; simp; ring
        rw [hpt] at hcomb; simp only [smul_eq_mul] at hcomb
        rw [le_div_iff₀ ht.1]; linarith)
  have hlin_expand : fderiv ℝ V r (r' - r) =
      ∑ i : Fin M, fderiv ℝ V r (Pi.single i 1) * (r' i - r i) := by
    have hsum_pi : r' - r = ∑ i : Fin M, (r' i - r i) • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsum_pi, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hconc := hconc_dir.trans_eq hlin_expand
  rw [sq_abs, sq_abs]
  have hid : s' ^ 2 / (2 * V r') - (s ^ 2 / (2 * V r) + (s / V r) * (s' - s)) =
      (s' - (V r' / V r) * s) ^ 2 / (2 * V r') + s ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    field_simp [hVp.ne', hV'p.ne']; ring
  have hsq_nn : 0 ≤ (s' - (V r' / V r) * s) ^ 2 / (2 * V r') := by positivity
  have hsum_eq : (∑ i : Fin M, (s ^ 2 / (2 * V r ^ 2)) * fderiv ℝ V r (Pi.single i 1) *
      (r' i - r i)) =
      (s ^ 2 / (2 * V r ^ 2)) * ∑ i : Fin M, fderiv ℝ V r (Pi.single i 1) * (r' i - r i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : -(∑ i : Fin M, (s ^ 2 / (2 * V r ^ 2)) * fderiv ℝ V r (Pi.single i 1) *
      (r' i - r i)) ≤ s ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    rw [hsum_eq]
    have hmul := mul_le_mul_of_nonneg_left
      (show -(∑ i : Fin M, fderiv ℝ V r (Pi.single i 1) * (r' i - r i)) ≤ V r - V r' by linarith)
      (by positivity : 0 ≤ s ^ 2 / (2 * V r ^ 2))
    linarith [show s ^ 2 / (2 * V r ^ 2) * (V r - V r') =
        s ^ 2 * (V r - V r') / (2 * V r ^ 2) by ring,
      show s ^ 2 / (2 * V r ^ 2) *
          -(∑ i : Fin M, fderiv ℝ V r (Pi.single i 1) * (r' i - r i)) =
        -((s ^ 2 / (2 * V r ^ 2)) *
          ∑ i : Fin M, fderiv ℝ V r (Pi.single i 1) * (r' i - r i)) by ring]
  linarith

/-- Convex global optimality sufficiency: any momentum-admissible solution of the multi-species
`(SBPI)` system globally minimizes `systemMFCMomentumObj` over all admissible trajectories when
`V₁, V₂` are concave and the Fisher-shifted potential and terminal functionals satisfy their
convex subgradient bounds. -/
theorem vmfcKKT_minimizer {d M R : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (Γ : Matrix (Fin M) (Fin R) ℝ) {V₁ V₃ : Fin M → ℝ → ℝ} {V₂ : Fin R → (Fin M → ℝ) → ℝ}
    (hV₁_cd : ∀ i, ContDiffOn ℝ 1 (V₁ i) (Ioi 0))
    (hV₂_cd : ∀ p, ContDiffOn ℝ 1 (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ioi 0))
    (hV₁_conc : ∀ i, ConcaveOn ℝ (Ici 0) (V₁ i))
    (hV₂_conc : ∀ p, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) (V₂ p))
    (hV₁_cont : ∀ i, ContinuousOn (V₁ i) (Ici 0))
    (hV₂_cont : ∀ p, ContinuousOn (V₂ p) (Set.pi univ fun _ : Fin M ↦ Ici 0))
    {E_ener : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {F_pot G_term : (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {varG varFI : Fin M → (Fin M → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {T β : ℝ} (hV₃_cont : ∀ i, β = 0 ∨ ContinuousOn (V₃ i) (Ici 0))
    {ρ₀ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ φ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s)
    (hφ : ∀ i, ContDiff ℝ 1 (Function.uncurry (φ i)))
    (hρ_pos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, ∀ i, 0 < ρ i t x)
    (hvarFI_cont : ∀ i, ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ varFI i (fun k ↦ ρ k q.1) q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hvarE_cont : ∀ ρ' : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiff ℝ 2 (Function.uncurry (ρ' i))) →
      ∀ i, ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE i (ρ' i q.1) q.2)
        (Icc 0 T ×ˢ closure Ω))
    (hF_int : ∀ ρ' m' s', IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' →
      IntervalIntegrable (fun t ↦ F_pot (fun i ↦ ρ' i t)) volume 0 T)
    (hsbpi : IsSystemMFCSBPI Ω D Γ V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s)
    (hfisher_eq : ∀ ρ' : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, ContDiff ℝ 2 (Function.uncurry (ρ' i))) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
        (∀ i, 0 ≤ ρ' i t x ∧ (β = 0 ∨ 0 < V₃ i (ρ' i t x))) ∧
        ∀ p, 0 < V₂ p (fun k ↦ ρ' k t x)) →
      ∀ t ∈ Icc 0 T,
        ∫ x in Ω,
          ((∑ i : Fin M, β ^ 2 * ‖gradient (ρ' i t) x‖ ^ 2 / (2 * V₃ i (ρ' i t x))) +
            ∑ p : Fin R, (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρ' j t) x) ^ 2 *
              V₂ p (fun k ↦ ρ' k t x)) =
        (β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ' i t)
          (fun i ↦ gradient (varE i (ρ' i t))) (fun i ↦ varE i (ρ' i t)))
    (hconv_FI : ∀ ρ' : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ m' s', IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s') →
      ∀ t ∈ Icc 0 T,
        - ∫ x in Ω, (∑ i : Fin M, varFI i (fun k ↦ ρ k t) x * (ρ' i t x - ρ i t x)) ≤
          ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ' i t)
              (fun i ↦ gradient (varE i (ρ' i t))) (fun i ↦ varE i (ρ' i t)) -
            F_pot (fun i ↦ ρ' i t)) -
          ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
              (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t)) -
            F_pot (fun i ↦ ρ i t)))
    (hconv_GE : ∀ ρ' : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ m' s', IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s') →
      ∫ x in Ω, (∑ i : Fin M, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) *
          (ρ' i T x - ρ i T x)) ≤
        (G_term (fun i ↦ ρ' i T) + β * ∑ i : Fin M, E_ener i (ρ' i T)) -
          (G_term (fun i ↦ ρ i T) + β * ∑ i : Fin M, E_ener i (ρ i T))) :
    (∀ ρ' m' s', IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' →
      systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ≤
        systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ' m' s') ∧
    systemMFCMomentumInf Ω D Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ =
      ((systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s : ℝ) : EReal) := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  rw [isSystemMFCMomentumAdmissible_iff] at hadm
  rcases hadm with ⟨hT, hβ, hD, hρ_cd, hm_cd, hs_cd, hpos, hpde, hbc, hinit⟩
  have hadm_base : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ m s := by
    rw [isSystemMFCMomentumAdmissible_iff]
    exact ⟨hT, hβ, hD, hρ_cd, hm_cd, hs_cd, hpos, hpde, hbc, hinit⟩
  rw [isSystemMFCSBPI_iff] at hsbpi
  rcases hsbpi with ⟨hm_eq, hs_eq, _, _, hhj_sbpi, _, hterm_sbpi⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  let U : Set (Fin M → ℝ) := Set.pi univ fun _ : Fin M ↦ Ioi 0
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  let CkFn : (Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) →
      (Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      (Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ρu mu su t x ↦
      (∑ i : Fin M, ‖mu i t x‖ ^ 2 / (2 * V₁ i (ρu i t x))) +
        ∑ p : Fin R, |su p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρu k t x))
  let CfFn : (Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ρu t x ↦
    (∑ i : Fin M, β ^ 2 * ‖gradient (ρu i t) x‖ ^ 2 / (2 * V₃ i (ρu i t x))) +
      ∑ p : Fin R, (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρu j t) x) ^ 2 *
        V₂ p (fun k ↦ ρu k t x)
  have hCk_aux : ∀ (ρu : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (mu : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (su : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, ContDiff ℝ 2 (Function.uncurry (ρu i))) →
      (∀ i, ContDiff ℝ 1 (Function.uncurry (mu i))) →
      (∀ p, ContDiff ℝ 1 (Function.uncurry (su p))) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
        (∀ i, 0 ≤ ρu i t x ∧ 0 < V₁ i (ρu i t x) ∧ (β = 0 ∨ 0 < V₃ i (ρu i t x))) ∧
        ∀ p, 0 < V₂ p (fun k ↦ ρu k t x)) →
      ContinuousOn (Function.uncurry (CkFn ρu mu su)) K := fun ρu mu su hρu hmu hsu hpu ↦ by
    have hρ_v : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ ρu k q.1 q.2) :=
      continuous_pi fun k ↦ (hρu k).continuous
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦
      ((hmu i).continuous.norm.pow 2).continuousOn.div
        (continuousOn_const.mul ((hV₁_cont i).comp (hρu i).continuous.continuousOn
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpu t ht x hx).1 i).1))
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpu t ht x hx).1 i).2.1).ne').add
      (continuousOn_finsetSum Finset.univ fun p _ ↦
        ((hsu p).continuous.abs.pow 2).continuousOn.div
          (continuousOn_const.mul ((hV₂_cont p).comp hρ_v.continuousOn
            fun ⟨t, x⟩ ⟨ht, hx⟩ k _ ↦ ((hpu t ht x hx).1 k).1))
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpu t ht x hx).2 p)).ne')
  have hCf_aux : ∀ (ρu : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, ContDiff ℝ 2 (Function.uncurry (ρu i))) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
        (∀ i, 0 ≤ ρu i t x ∧ (β = 0 ∨ 0 < V₃ i (ρu i t x))) ∧
        ∀ p, 0 < V₂ p (fun k ↦ ρu k t x)) →
      ContinuousOn (Function.uncurry (CfFn ρu)) K := fun ρu hρu hpu ↦ by
    have hρ_v : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fun k ↦ ρu k q.1 q.2) :=
      continuous_pi fun k ↦ (hρu k).continuous
    have h1 : ContinuousOn (Function.uncurry fun t x ↦
        ∑ i : Fin M, β ^ 2 * ‖gradient (ρu i t) x‖ ^ 2 / (2 * V₃ i (ρu i t x))) K :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ by
        rcases eq_or_ne β 0 with rfl | hβne
        · simpa using continuousOn_const
        · have hV3u : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              V₃ i (ρu i q.1 q.2)) K :=
            ((hV₃_cont i).resolve_left hβne).comp (hρu i).continuous.continuousOn
              fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ((hpu t ht x hx).1 i).1
          exact (continuous_const.mul ((continuous_space_gradient_kkt
            ((hρu i).of_le one_le_two)).norm.pow 2)).continuousOn.div
            (continuousOn_const.mul hV3u) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
              (mul_pos two_pos (((hpu t ht x hx).1 i).2.resolve_left hβne)).ne'
    have h2 : ContinuousOn (Function.uncurry fun t x ↦
        ∑ p : Fin R, (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρu j t) x) ^ 2 *
          V₂ p (fun k ↦ ρu k t x)) K :=
      continuousOn_finsetSum Finset.univ fun p _ ↦
        (continuousOn_const.mul ((continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_const.mul (hvarE_cont ρu hρu j)).pow 2)).mul
          ((hV₂_cont p).comp hρ_v.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ k _ ↦ ((hpu t ht x hx).1 k).1)
    exact h1.add h2
  have hobj_aux : ∀ (ρu : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (mu : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (su : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hadmu : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρu mu su)
      (hCku : ContinuousOn (Function.uncurry (CkFn ρu mu su)) K)
      (hCfu : ContinuousOn (Function.uncurry (CfFn ρu)) K),
      systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρu mu su =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, CkFn ρu mu su t x) +
          (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρu i t)
            (fun i ↦ gradient (varE i (ρu i t))) (fun i ↦ varE i (ρu i t)) -
            F_pot (fun i ↦ ρu i t))) +
          (G_term (fun i ↦ ρu i T) + β * ∑ i : Fin M, E_ener i (ρu i T)) -
          β * ∑ i : Fin M, E_ener i (ρ₀ i) := by
    intro ρu mu su hadmu hCku hCfu
    rw [isSystemMFCMomentumAdmissible_iff] at hadmu
    rcases hadmu with ⟨_, _, _, hρu, hmu, hsu, hpu, hpdeu, hbcu, hinitu⟩
    have hadmu' : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρu mu su := by
      rw [isSystemMFCMomentumAdmissible_iff]
      exact ⟨hT, hβ, hD, hρu, hmu, hsu, hpu, hpdeu, hbcu, hinitu⟩
    have hi_ck := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCku
    have hi_cf := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCfu
    have hfish : (∫ t in (0 : ℝ)..T, ∫ x in Ω, CfFn ρu t x) = ∫ t in (0 : ℝ)..T,
        (β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρu i t)
          (fun i ↦ gradient (varE i (ρu i t))) (fun i ↦ varE i (ρu i t)) :=
      intervalIntegral.integral_congr fun t ht ↦ hfisher_eq ρu hρu
        (fun s hs x hx ↦ ⟨fun i ↦ ⟨((hpu s hs x hx).1 i).1, ((hpu s hs x hx).1 i).2.2⟩,
          (hpu s hs x hx).2⟩) t (Set.uIcc_of_le hT.le ▸ ht)
    have hi_fsh : IntervalIntegrable (fun t ↦ (β ^ 2 / 2) *
        systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρu i t)
          (fun i ↦ gradient (varE i (ρu i t))) (fun i ↦ varE i (ρu i t))) volume 0 T :=
      hi_cf.congr fun t ht ↦ hfisher_eq ρu hρu
        (fun s hs x hx ↦ ⟨fun i ↦ ⟨((hpu s hs x hx).1 i).1, ((hpu s hs x hx).1 i).2.2⟩,
          (hpu s hs x hx).2⟩) t (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT.le)
            (Set.right_mem_Icc.mpr hT.le) (Set.Ioc_subset_Icc_self ht))
    have hsplit_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          ((∑ i : Fin M, (‖mu i t x‖ ^ 2 / (2 * V₁ i (ρu i t x)) +
              β ^ 2 * ‖gradient (ρu i t) x‖ ^ 2 / (2 * V₃ i (ρu i t x)))) +
            ∑ p : Fin R, (|su p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρu k t x)) +
              (β ^ 2 / 2) * (∑ j : Fin M, Γ j p * varE j (ρu j t) x) ^ 2 *
                V₂ p (fun k ↦ ρu k t x)))) =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, CkFn ρu mu su t x) +
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, CfFn ρu t x := by
      rw [← intervalIntegral.integral_add hi_ck hi_cf]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCku ht))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCfu ht))]
      exact setIntegral_congr_fun hΩm fun x _ ↦ by
        dsimp only [CkFn, CfFn]; simp only [Finset.sum_add_distrib]; ring
    rw [systemMFCMomentumObj_apply, hsplit_int, hfish,
      intervalIntegral.integral_sub hi_fsh (hF_int ρu mu su hadmu'), Finset.sum_sub_distrib,
      mul_sub]
    ring
  have hmin : ∀ ρ' m' s', IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' →
      systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ≤
        systemMFCMomentumObj Ω Γ V₁ V₃ V₂ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' := by
    intro ρ' m' s' hadm'
    rw [isSystemMFCMomentumAdmissible_iff] at hadm'
    rcases hadm' with ⟨_, _, _, hρ'_cd, hm'_cd, hs'_cd, hpos', hpde', hbc', hinit'⟩
    have hadm_alt : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s' := by
      rw [isSystemMFCMomentumAdmissible_iff]
      exact ⟨hT, hβ, hD, hρ'_cd, hm'_cd, hs'_cd, hpos', hpde', hbc', hinit'⟩
    have hρ1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ i)) := fun i ↦ (hρ_cd i).of_le one_le_two
    have hρ'1 : ∀ i, ContDiff ℝ 1 (Function.uncurry (ρ' i)) := fun i ↦ (hρ'_cd i).of_le one_le_two
    let Dlin : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      (∑ i : Fin M, ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ) +
        (∑ p : Fin R, (s' p t x - s p t x) * ∑ j : Fin M, Γ j p * φ j t x) +
        ∑ i : Fin M, (deriv (fun u ↦ φ i u x) t + varFI i (fun k ↦ ρ k t) x) *
          (ρ' i t x - ρ i t x)
    have hCk_c : ContinuousOn (Function.uncurry (CkFn ρ m s)) K :=
      hCk_aux ρ m s hρ_cd hm_cd hs_cd hpos
    have hCk'_c : ContinuousOn (Function.uncurry (CkFn ρ' m' s')) K :=
      hCk_aux ρ' m' s' hρ'_cd hm'_cd hs'_cd hpos'
    have hCf_c : ContinuousOn (Function.uncurry (CfFn ρ)) K := hCf_aux ρ hρ_cd
      fun t ht x hx ↦ ⟨fun i ↦ ⟨((hpos t ht x hx).1 i).1, ((hpos t ht x hx).1 i).2.2⟩,
        (hpos t ht x hx).2⟩
    have hCf'_c : ContinuousOn (Function.uncurry (CfFn ρ')) K := hCf_aux ρ' hρ'_cd
      fun t ht x hx ↦ ⟨fun i ↦ ⟨((hpos' t ht x hx).1 i).1, ((hpos' t ht x hx).1 i).2.2⟩,
        (hpos' t ht x hx).2⟩
    have hDlin_c : ContinuousOn (Function.uncurry Dlin) K :=
      ((continuousOn_finsetSum Finset.univ fun i _ ↦
        (((hm'_cd i).continuous.sub (hm_cd i).continuous).inner
          (continuous_space_gradient_kkt (hφ i))).continuousOn).add
        (continuousOn_finsetSum Finset.univ fun p _ ↦
          (((hs'_cd p).continuous.sub (hs_cd p).continuous).mul
            (continuous_finsetSum Finset.univ fun j _ ↦
              continuous_const.mul (hφ j).continuous)).continuousOn)).add
        (continuousOn_finsetSum Finset.univ fun i _ ↦
          ((continuous_deriv_time_kkt (hφ i)).continuousOn.add (hvarFI_cont i)).mul
            ((hρ'_cd i).continuous.sub (hρ_cd i).continuous).continuousOn)
    have hpt : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        CkFn ρ m s t x + Dlin t x ≤ CkFn ρ' m' s' t x := fun t ht x hx ↦ by
      have hxcl := subset_closure hx
      have hm_le : (∑ i : Fin M, ‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x))) +
          (∑ i : Fin M, ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ) -
          (∑ i : Fin M, (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) *
            (ρ' i t x - ρ i t x)) ≤
          ∑ i : Fin M, ‖m' i t x‖ ^ 2 / (2 * V₁ i (ρ' i t x)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hd1 := ((hV₁_cd i).differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioi.mem_nhds (hρ_pos t ht x hxcl i))
        have h1 := kinetic_vec_subgrad_le_kkt (hV₁_conc i) (hρ_pos t ht x hxcl i)
          ((hpos' t ht x hxcl).1 i).1 ((hpos t ht x hxcl).1 i).2.1
          ((hpos' t ht x hxcl).1 i).2.1 hd1 (m i t x) (m' i t x)
        have hV1 := ((hpos t ht x hxcl).1 i).2.1.ne'
        have hV1nn := ((hpos t ht x hxcl).1 i).2.1.le
        have hm_n : ‖m i t x‖ ^ 2 / (2 * V₁ i (ρ i t x) ^ 2) =
            (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 := by
          rw [hm_eq i t ht x hx, norm_smul, Real.norm_of_nonneg hV1nn, mul_pow]
          field_simp [hV1]
        have hm_i : ⟪(1 / V₁ i (ρ i t x)) • m i t x, m' i t x - m i t x⟫_ℝ =
            ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ := by
          rw [hm_eq i t ht x hx, smul_smul, one_div_mul_cancel hV1, one_smul, real_inner_comm]
        rw [hm_n, hm_i] at h1; exact h1
      have hs_le : (∑ p : Fin R, |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x))) +
          (∑ p : Fin R, (s' p t x - s p t x) * ∑ j : Fin M, Γ j p * φ j t x) -
          (∑ i : Fin M, (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
            fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) * (ρ' i t x - ρ i t x)) ≤
          ∑ p : Fin R, |s' p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ' k t x)) := by
        have hswap : (∑ p : Fin R, ∑ i : Fin M, (1 / 2 : ℝ) *
              |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
              fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1) * (ρ' i t x - ρ i t x)) =
            ∑ i : Fin M, (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
              fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) * (ρ' i t x - ρ i t x) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ by ring
        rw [← hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hd2 := ((hV₂_cd p).differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds fun k _ ↦ hρ_pos t ht x hxcl k)
        have h2 := kinetic_reaction_subgrad_le_sys (hV₂_conc p) (hρ_pos t ht x hxcl)
          (fun k ↦ ((hpos' t ht x hxcl).1 k).1) ((hpos t ht x hxcl).2 p)
          ((hpos' t ht x hxcl).2 p) hd2 (s p t x) (s' p t x)
        have hV2 := ((hpos t ht x hxcl).2 p).ne'
        have hV2nn := ((hpos t ht x hxcl).2 p).le
        have hs_n : |s p t x| ^ 2 / (2 * V₂ p (fun k ↦ ρ k t x) ^ 2) =
            (1 / 2 : ℝ) * |∑ j : Fin M, Γ j p * φ j t x| ^ 2 := by
          rw [hs_eq p t ht x hx, abs_mul, abs_of_nonneg hV2nn, mul_pow]; field_simp [hV2]
        have hs_i : (s p t x / V₂ p (fun k ↦ ρ k t x)) * (s' p t x - s p t x) =
            (s' p t x - s p t x) * ∑ j : Fin M, Γ j p * φ j t x := by
          rw [hs_eq p t ht x hx, mul_div_cancel_left₀ _ hV2, mul_comm]
        simp_rw [hs_n] at h2; rw [hs_i] at h2; exact h2
      have hhj_sum : (∑ i : Fin M, (deriv (fun u ↦ φ i u x) t + varFI i (fun k ↦ ρ k t) x) *
            (ρ' i t x - ρ i t x)) =
          -(∑ i : Fin M, (1 / 2 : ℝ) * ‖gradient (φ i t) x‖ ^ 2 * deriv (V₁ i) (ρ i t x) *
              (ρ' i t x - ρ i t x)) -
            ∑ i : Fin M, (1 / 2 : ℝ) * (∑ p : Fin R, |∑ j : Fin M, Γ j p * φ j t x| ^ 2 *
              fderiv ℝ (V₂ p) (fun k ↦ ρ k t x) (Pi.single i 1)) * (ρ' i t x - ρ i t x) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        linear_combination (ρ' i t x - ρ i t x) * hhj_sbpi i t ht x hx
      dsimp only [CkFn, Dlin]; linarith
    have hibp_diff := systemKKTLagrangian_ibp hΩm hΩb hD hT (Γ := Γ)
      (ρ := fun i t x ↦ ρ' i t x - ρ i t x) (m := fun i t x ↦ m' i t x - m i t x)
      (s := fun p t x ↦ s' p t x - s p t x)
      (fun i ↦ (hρ'1 i).sub (hρ1 i)) (fun i ↦ (hm'_cd i).sub (hm_cd i))
      (fun p ↦ (hs'_cd p).sub (hs_cd p)) hφ
      (fun i t ht x hx ↦ by rw [inner_sub_left, hbc' i t ht x hx, hbc i t ht x hx, sub_zero])
      (fun i x hx ↦ by rw [hinit' i x hx, hinit i x hx, sub_self])
      (fun _ _ _ ↦ rfl)
    have hdiv_zero : (∑ i : Fin M, ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        φ i t x * (deriv (fun u ↦ ρ' i u x - ρ i u x) t +
          fderivDivergence (fun y ↦ m' i t y - m i t y) x -
          ∑ p : Fin R, Γ i p * (s' p t x - s p t x))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ intervalIntegral_double_eq_zero_of_forall hT
        fun t ht x hx ↦ ?_
      have hd_sub : deriv (fun u ↦ ρ' i u x - ρ i u x) t =
          deriv (fun u ↦ ρ' i u x) t - deriv (fun u ↦ ρ i u x) t :=
        ((hasDerivAt_uncurry_time_kkt (hρ'1 i) t x).sub
          (hasDerivAt_uncurry_time_kkt (hρ1 i) t x)).deriv.trans
          (by rw [(hasDerivAt_uncurry_time_kkt (hρ'1 i) t x).deriv,
            (hasDerivAt_uncurry_time_kkt (hρ1 i) t x).deriv])
      have hdiv_sub : fderivDivergence (fun y ↦ m' i t y - m i t y) x =
          fderivDivergence (m' i t) x - fderivDivergence (m i t) x := by
        simpa [sub_eq_add_neg, neg_one_smul] using fderivDivergence_add_smul_kkt
          ((contDiff_slice_snd_kkt (hm'_cd i) t).differentiable one_ne_zero x)
          ((contDiff_slice_snd_kkt (hm_cd i) t).differentiable one_ne_zero x) (-1)
      have hsum_sub : (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) =
          (∑ p : Fin R, Γ i p * s' p t x) - ∑ p : Fin R, Γ i p * s p t x := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hd_sub, hdiv_sub, hsum_sub]
      linear_combination φ i t x * (hpde' i t ht x hx - hpde i t ht x hx)
    rw [hdiv_zero] at hibp_diff
    have hge_le := hconv_GE ρ' ⟨m', s', hadm_alt⟩
    let D1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ∑ i : Fin M, (deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
        ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
        (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x)
    let D2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ∑ i : Fin M, varFI i (fun k ↦ ρ k t) x * (ρ' i t x - ρ i t x)
    have hD1c : ContinuousOn (Function.uncurry D1) K :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        ((((continuous_deriv_time_kkt (hφ i)).mul ((hρ'_cd i).continuous.sub
          (hρ_cd i).continuous)).add (((hm'_cd i).continuous.sub (hm_cd i).continuous).inner
            (continuous_space_gradient_kkt (hφ i)))).add
          ((continuous_finsetSum Finset.univ fun p _ ↦
            continuous_const.mul ((hs'_cd p).continuous.sub (hs_cd p).continuous)).mul
              (hφ i).continuous)).continuousOn
    have hD2c : ContinuousOn (Function.uncurry D2) K :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        (hvarFI_cont i).mul ((hρ'_cd i).continuous.sub (hρ_cd i).continuous).continuousOn
    have hDlin_split : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Dlin t x) =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, D1 t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, D2 t x := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD1c)
        (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD2c)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hD1c ht))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hD2c ht))]
      refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
      have hswap : (∑ p : Fin R, (s' p t x - s p t x) * ∑ j : Fin M, Γ j p * φ j t x) =
          ∑ i : Fin M, (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      dsimp only [Dlin, D1, D2]; rw [hswap]
      have hsplit : (∑ i : Fin M, (deriv (fun u ↦ φ i u x) t + varFI i (fun k ↦ ρ k t) x) *
            (ρ' i t x - ρ i t x)) =
          (∑ i : Fin M, deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x)) +
            ∑ i : Fin M, varFI i (fun k ↦ ρ k t) x * (ρ' i t x - ρ i t x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hD1_eq : (∑ i : Fin M, (deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
            ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
            (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x)) =
          (∑ i : Fin M, ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ) +
            (∑ i : Fin M, (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x) +
            ∑ i : Fin M, deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) := by
        simp only [Finset.sum_add_distrib]; ring
      rw [hsplit, hD1_eq]; ring
    have hD1_eq : (∫ t in (0 : ℝ)..T, ∫ x in Ω, D1 t x) =
        - ∫ x in Ω, ∑ i : Fin M, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) *
          (ρ' i T x - ρ i T x) := by
      have hD1i : (∫ t in (0 : ℝ)..T, ∫ x in Ω, D1 t x) = ∑ i : Fin M,
          ∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
              ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
              (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x) := by
        have ht_int : ∀ i ∈ (Finset.univ : Finset (Fin M)),
            IntervalIntegrable (fun t ↦ ∫ x in Ω,
              (deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
                ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
                (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x)) volume 0 T := fun i _ ↦
          intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le
            ((((continuous_deriv_time_kkt (hφ i)).mul ((hρ'_cd i).continuous.sub
              (hρ_cd i).continuous)).add (((hm'_cd i).continuous.sub
                (hm_cd i).continuous).inner (continuous_space_gradient_kkt (hφ i)))).add
              ((continuous_finsetSum Finset.univ fun p _ ↦
                continuous_const.mul ((hs'_cd p).continuous.sub (hs_cd p).continuous)).mul
                  (hφ i).continuous)).continuousOn
        rw [← intervalIntegral_sum_syskkt Finset.univ ht_int]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        have hx_int : ∀ i ∈ (Finset.univ : Finset (Fin M)),
            IntegrableOn (fun x ↦ deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
              ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
              (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x) Ω volume := fun i _ ↦
          integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt (H := fun t x ↦
            deriv (fun u ↦ φ i u x) t * (ρ' i t x - ρ i t x) +
              ⟪m' i t x - m i t x, gradient (φ i t) x⟫_ℝ +
              (∑ p : Fin R, Γ i p * (s' p t x - s p t x)) * φ i t x)
            ((((continuous_deriv_time_kkt (hφ i)).mul ((hρ'_cd i).continuous.sub
              (hρ_cd i).continuous)).add (((hm'_cd i).continuous.sub
                (hm_cd i).continuous).inner (continuous_space_gradient_kkt (hφ i)))).add
              ((continuous_finsetSum Finset.univ fun p _ ↦
                continuous_const.mul ((hs'_cd p).continuous.sub (hs_cd p).continuous)).mul
                  (hφ i).continuous)).continuousOn ht)
        rw [integral_finsetSum Finset.univ hx_int]
      have hbd_sum : (∑ i : Fin M, ∫ x in Ω, (φ i T x * (ρ' i T x - ρ i T x) - φ i 0 x * 0)) =
          - ∫ x in Ω, ∑ i : Fin M, (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) *
            (ρ' i T x - ρ i T x) := by
        have hbi : ∀ i ∈ (Finset.univ : Finset (Fin M)),
            IntegrableOn (fun x ↦ (varG i (fun k ↦ ρ k T) x + β * varE i (ρ i T) x) *
              (ρ' i T x - ρ i T x)) Ω volume := fun i _ ↦ by
          have h_eq : IntegrableOn (fun x ↦ - (φ i T x * (ρ' i T x - ρ i T x))) Ω volume :=
            (integrableOn_closure_kkt hΩm hΩb
              (((contDiff_slice_snd_kkt (hφ i) T).continuous.mul
                ((contDiff_slice_snd_kkt (hρ'1 i) T).continuous.sub
                  (contDiff_slice_snd_kkt (hρ1 i) T).continuous)).continuousOn)).neg
          exact h_eq.congr_fun (fun x hx ↦ by dsimp only; rw [hterm_sbpi i x hx]; ring) hΩm
        rw [integral_finsetSum Finset.univ hbi, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← integral_neg]
        exact setIntegral_congr_fun hΩm fun x hx ↦ by rw [hterm_sbpi i x hx]; ring
      rw [Finset.sum_sub_distrib] at hibp_diff
      rw [hD1i]; linarith [hibp_diff, hbd_sum]
    have hck_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, CkFn ρ m s t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Dlin t x) ≤
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, CkFn ρ' m' s' t x := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCk_c)
        (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hDlin_c)]
      refine intervalIntegral.integral_mono_on hT.le
        ((intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCk_c).add
          (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hDlin_c))
        (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCk'_c) fun t ht ↦ ?_
      rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCk_c ht))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hDlin_c ht))]
      exact setIntegral_mono_on
        ((integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCk_c ht)).add
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hDlin_c ht)))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCk'_c ht)) hΩm (hpt t ht)
    have hi_fsh : IntervalIntegrable (fun t ↦ (β ^ 2 / 2) *
        systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
          (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t))) volume 0 T :=
      (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCf_c).congr fun t ht ↦
        hfisher_eq ρ hρ_cd (fun s hs x hx ↦ ⟨fun i ↦ ⟨((hpos s hs x hx).1 i).1,
          ((hpos s hs x hx).1 i).2.2⟩, (hpos s hs x hx).2⟩) t
          (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
            (Set.Ioc_subset_Icc_self ht))
    have hi_fsh' : IntervalIntegrable (fun t ↦ (β ^ 2 / 2) *
        systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ' i t)
          (fun i ↦ gradient (varE i (ρ' i t))) (fun i ↦ varE i (ρ' i t))) volume 0 T :=
      (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCf'_c).congr fun t ht ↦
        hfisher_eq ρ' hρ'_cd (fun s hs x hx ↦ ⟨fun i ↦ ⟨((hpos' s hs x hx).1 i).1,
          ((hpos' s hs x hx).1 i).2.2⟩, (hpos' s hs x hx).2⟩) t
          (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
            (Set.Ioc_subset_Icc_self ht))
    have hfi_int : - ∫ t in (0 : ℝ)..T, ∫ x in Ω, D2 t x ≤
        (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ' i t)
            (fun i ↦ gradient (varE i (ρ' i t))) (fun i ↦ varE i (ρ' i t)) -
          F_pot (fun i ↦ ρ' i t))) -
        (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ (fun i ↦ ρ i t)
            (fun i ↦ gradient (varE i (ρ i t))) (fun i ↦ varE i (ρ i t)) -
          F_pot (fun i ↦ ρ i t))) := by
      rw [← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub (hi_fsh'.sub (hF_int ρ' m' s' hadm_alt))
          (hi_fsh.sub (hF_int ρ m s hadm_base))]
      exact intervalIntegral.integral_mono_on hT.le
        (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD2c).neg
        ((hi_fsh'.sub (hF_int ρ' m' s' hadm_alt)).sub (hi_fsh.sub (hF_int ρ m s hadm_base)))
        (hconv_FI ρ' ⟨m', s', hadm_alt⟩)
    have hobj := hobj_aux ρ m s hadm_base hCk_c hCf_c
    have hobj' := hobj_aux ρ' m' s' hadm_alt hCk'_c hCf'_c
    linarith
  refine ⟨hmin, le_antisymm ?_ ?_⟩
  · rw [systemMFCMomentumInf_apply]
    refine le_trans (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm_base)]
  · rw [systemMFCMomentumInf_apply]
    refine le_iInf fun ρ' ↦ le_iInf fun m' ↦ le_iInf fun s' ↦ ?_
    by_cases hadm' : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ T β ρ₀ ρ' m' s'
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm'), EReal.coe_le_coe_iff]
      exact hmin ρ' m' s' hadm'
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm' h)]; exact le_top

end Optimality

/-! ### 3. Single-Species Reduction and Two-Species Unit-Ball Witness -/

section ReductionAndWitness

private lemma fderiv_fin_one_single_eq {V : ℝ → ℝ} (u : Fin 1 → ℝ) :
    fderiv ℝ (fun r : Fin 1 → ℝ ↦ V (r 0)) u (Pi.single 0 1) = deriv V (u 0) := by
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  by_cases hV : DifferentiableAt ℝ V (u 0)
  · have heq : (fun r : Fin 1 → ℝ ↦ V (r 0)) = V ∘ e1 := funext fun r ↦ by simp [e1]
    have hd := hV.hasDerivAt.comp_hasFDerivAt u (e1.hasFDerivAt (x := u))
    rw [heq, hd.fderiv]; simp [e1]
  · have hnd : ¬ DifferentiableAt ℝ (fun r : Fin 1 → ℝ ↦ V (r 0)) u := fun hcomp ↦ by
      apply hV
      have heq : V = (fun r : Fin 1 → ℝ ↦ V (r 0)) ∘ e1.symm := funext fun x ↦ by simp [e1]
      have heq' : e1.symm (u 0) = u := by ext k; fin_cases k; simp [e1]
      rw [heq]; rw [← heq'] at hcomp
      exact hcomp.comp (u 0) e1.symm.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hV]
    simp

/-- Single-species single-reaction ($M = 1$, $R = 1$, $\Gamma = (1)$) equivalence between
`IsSystemMFCSBPI` and `IsScalarMFCSBPI`. -/
theorem isSystemMFCSBPI_fin_one_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : GaussGreenBundle d} {V₁ V₂ : ℝ → ℝ} {T β : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {varE varG varFI : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSystemMFCSBPI Ω D (Matrix.of ![![(1 : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ V₁) (fun _ r ↦ V₂ (r 0)) T β (fun _ ↦ ρ₀) (fun _ ↦ varE)
        (fun _ u ↦ varG (u 0)) (fun _ u ↦ varFI (u 0))
        (fun _ ↦ ρ) (fun _ ↦ φ) (fun _ ↦ m) (fun _ ↦ s) ↔
      IsScalarMFCSBPI Ω D V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s := by
  rw [isSystemMFCSBPI_iff, isScalarMFCSBPI_iff]
  simp only [Fin.forall_fin_one, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
    Matrix.cons_val_zero, one_mul, mul_assoc, fderiv_fin_one_single_eq]

/-- Genuine two-species single-reaction unit-ball Gauss–Green witness ($d \ge 1$) inhabiting the
velocity and momentum multi-species MFC formulations, mass conservation, `(SBPI)` KKT system,
directional Gâteaux critical-point stationarity, and finite infimum equality. -/
theorem exists_ball_systemKKT_witness {d : ℕ} (hd : 1 ≤ d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
    let Γ : Matrix (Fin 2) (Fin 1) ℝ := pairwiseReactionMatrix ![0] ![1]
    let V₁ : Fin 2 → ℝ → ℝ := fun _ r ↦ r + 1
    let V₂ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ r ↦ (r 0 + r 1) / 2 + 1
    let e : Fin 2 → ℝ → ℝ := fun _ r ↦ (r - 1) ^ 2 / 2
    let V₃ : Fin 2 → ℝ → ℝ := systemV3OfHessian V₁ (fun i ↦ deriv (deriv (e i)))
    let E_ener : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun i ↦ integralFunctional Ω (e i)
    let varE : Fin 2 → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i u x ↦ deriv (e i) (u x)
    let F_pot : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let G_term : (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let varG : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ _ _ ↦ 0
    let varFI : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun _ _ _ ↦ 0
    ∃ (ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (ρ φ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (m : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (s : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsMassConservingMatrix Γ ∧
      IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE 1 1 ρ₀ ρ m s ∧
      IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ 1 1 ρ₀ ρ
        (vmfcMomentumFlux 1 V₁ varE ρ m) (vmfcMomentumSource 1 Γ V₂ varE ρ s) ∧
      IsSystemMFCSBPI Ω D Γ V₁ V₂ 1 1 ρ₀ varE varG varFI ρ φ m s ∧
      IsSystemKKTCriticalPoint Ω D Γ V₁ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s
        (fun k ↦ ρ k 1) φ ∧
      systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE 1 1 ρ₀ =
        systemMFCMomentumInf Ω D Γ V₁ V₃ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ∧
      systemMFCVelocityInf Ω D Γ V₁ V₂ F_pot G_term varE 1 1 ρ₀ < ⊤ := by
  classical
  intro Ω D Γ V₁ V₂ e V₃ E_ener varE F_pot G_term varG varFI
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_m : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_b : Bornology.IsBounded Ω := isBounded_ball
  have hD : IsGaussGreenBoundaryDomain Ω D := isGaussGreenBoundaryDomain_ball hd 0 zero_lt_one
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩ_b
  have hde : ∀ i : Fin 2, deriv (e i) = fun r ↦ r - 1 := fun _ ↦ funext fun r ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 r := (hasDerivAt_id r).sub_const 1
    exact ((hsub.pow 2).div_const 2).congr_deriv (by ring) |>.deriv
  have hd2e : ∀ i : Fin 2, deriv (deriv (e i)) = fun _ ↦ 1 := fun i ↦ by
    rw [hde i]; ext r; simp
  have he_cd : ∀ i : Fin 2, ContDiff ℝ 3 (e i) := fun _ ↦
    ((contDiff_id.sub contDiff_const).pow 2).div_const 2
  have hV₁_cd : ∀ i : Fin 2, ContDiff ℝ 1 (V₁ i) := fun _ ↦ contDiff_id.add contDiff_const
  have hV₂_cd : ∀ p : Fin 1, ContDiff ℝ 1 (V₂ p) := fun _ ↦
    (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).div_const 2).add contDiff_const
  have he2 : (1 : ℝ) = 0 ∨ ∀ i : Fin 2, ∀ r ∈ Ici (0 : ℝ), deriv (deriv (e i)) r ≠ 0 :=
    Or.inr fun i _ _ ↦ by rw [hd2e i]; exact one_ne_zero
  let ρ₀ : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let ρ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 1
  let φ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
  let m : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
  let s : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 0
  have hgrad_varE : ∀ i t, gradient (varE i (ρ i t)) = 0 := fun i _ ↦ by
    ext x; simp [varE, hde i, ρ]
  have hvadm : IsSystemMFCVelocityAdmissible Ω D Γ V₁ V₂ varE 1 1 ρ₀ ρ m s := by
    rw [isSystemMFCVelocityAdmissible_iff]
    exact ⟨zero_lt_one, zero_le_one, hD, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const,
      fun _ ↦ contDiff_const, fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨zero_le_one, by dsimp [V₁, ρ]; norm_num⟩,
        fun _ ↦ by dsimp [V₂, ρ]; norm_num⟩,
      fun i _ _ _ _ ↦ by simp [ρ, m, s, varE, hde, fderivDivergence_apply],
      fun i _ _ _ _ ↦ by simp [m, hgrad_varE i], fun _ _ _ ↦ rfl⟩
  have hmadm : IsSystemMFCMomentumAdmissible Ω D Γ V₁ V₃ V₂ 1 1 ρ₀ ρ
      (vmfcMomentumFlux 1 V₁ varE ρ m) (vmfcMomentumSource 1 Γ V₂ varE ρ s) :=
    (isSystemMFCVelocityAdmissible_iff_momentum hV₁_cd hV₂_cd he_cd he2).mp hvadm
  have hsbpi : IsSystemMFCSBPI Ω D Γ V₁ V₂ 1 1 ρ₀ varE varG varFI ρ φ m s := by
    rw [isSystemMFCSBPI_iff]
    refine ⟨fun _ _ _ _ ↦ by simp [m, φ], fun _ _ _ _ ↦ by simp [s, φ],
      fun _ _ _ _ ↦ by simp [φ], fun _ _ _ _ ↦ by simp [ρ, φ, fderivDivergence_apply],
      fun _ _ _ _ ↦ by simp [φ, varFI], fun _ _ _ ↦ rfl,
      fun i _ _ ↦ by simp [φ, varG, varE, hde i, ρ]⟩
  have hvarFI : ∀ i : Fin 2, ∀ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry η) →
      HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1,
        (((1 : ℝ) ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ
          (fun k ↦ Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)
          (fun k ↦ gradient (varE k
            (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)))
          (fun k ↦ varE k (Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)) -
          F_pot (fun k ↦ Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x) k t)))
        (- ∫ t in (0 : ℝ)..1, ∫ x in Ω, varFI i (fun k ↦ ρ k t) x * η t x) 0 :=
    fun i η hη ↦ by
      have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by simp)
      have hgradη_c := continuous_space_gradient_kkt hη1
      let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 1 ×ˢ closure Ω
      have hKc : IsCompact K := isCompact_Icc.prod hΩ_b.isCompact_closure
      obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn hη1.continuous.continuousOn
      obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn hgradη_c.continuousOn
      have hK0 : (0, (0 : EuclideanSpace ℝ (Fin d))) ∈ K :=
        ⟨left_mem_Icc.mpr zero_le_one, subset_closure (mem_ball_self zero_lt_one)⟩
      have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ hK0)
      have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hK0)
      let C : ℝ := (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * (volume Ω).toReal
      have hC_nn : 0 ≤ C := by positivity
      let ρ_upd : ℝ → Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε ↦
        Function.update ρ i (fun t x ↦ ρ i t x + ε * η t x)
      have hvarE_pert : ∀ (ε t : ℝ) (k : Fin 2), varE k (ρ_upd ε k t) =
          fun z ↦ if k = i then ε * η t z else 0 := fun ε t k ↦ by
        ext z; by_cases hk : k = i <;> simp [varE, ρ_upd, ρ, hk, hde]
      have hgrad_pert : ∀ (ε t : ℝ) (k : Fin 2) (x : EuclideanSpace ℝ (Fin d)),
          gradient (varE k (ρ_upd ε k t)) x = if k = i then ε • gradient (η t) x else 0 :=
        fun ε t k x ↦ by
          rw [hvarE_pert]
          by_cases hk : k = i
          · simp only [hk, ↓reduceIte]
            have hdm : HasDerivAt (fun r : ℝ ↦ ε * r) ε (η t x) := by
              simpa using (hasDerivAt_id (η t x)).const_mul ε
            exact (hdm.comp_hasGradientAt (((contDiff_slice_snd_kkt hη1 t).differentiable
              one_ne_zero x).hasGradientAt)).gradient
          · simp [hk]
      have hΓi : ∀ j : Fin 2, |Γ j 0| ≤ 1 := fun j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Γ]
      have h_fish_eq : ∀ ε t : ℝ, (1 / 2 : ℝ) * systemFisherInfo Ω V₁ V₂ Γ
            (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
            (fun k ↦ varE k (ρ_upd ε k t)) =
          ∫ x in Ω, (1 / 2 : ℝ) *
            (‖ε • gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
              (Γ i 0 * (ε * η t x)) ^ 2 * ((2 + ε * η t x) / 2 + 1)) := fun ε t ↦ by
        rw [systemFisherInfo_apply, ← integral_const_mul]
        refine setIntegral_congr_fun hΩ_m fun x _ ↦ ?_
        have hsum_k : (∑ k : Fin 2, ‖gradient (varE k (ρ_upd ε k t)) x‖ ^ 2 *
              V₁ k (ρ_upd ε k t x)) =
            ‖ε • gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have h0 : (∑ k ∈ Finset.univ.erase i,
              ‖gradient (varE k (ρ_upd ε k t)) x‖ ^ 2 * V₁ k (ρ_upd ε k t x)) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [hgrad_pert, (Finset.mem_erase.mp hk).1]
          rw [h0, add_zero, hgrad_pert]; simp [ρ_upd, ρ]
        have hsum_j : (∑ j : Fin 2, Γ j 0 * varE j (ρ_upd ε j t) x) = Γ i 0 * (ε * η t x) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have h0 : (∑ j ∈ Finset.univ.erase i, Γ j 0 * varE j (ρ_upd ε j t) x) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [hvarE_pert, (Finset.mem_erase.mp hj).1]
          rw [h0, add_zero, hvarE_pert]; simp
        have hV2_eq : V₂ 0 (fun k ↦ ρ_upd ε k t x) = (2 + ε * η t x) / 2 + 1 := by
          have h01 : ρ_upd ε 0 t x + ρ_upd ε 1 t x = 2 + ε * η t x := by
            fin_cases i <;> simp [ρ_upd, ρ] <;> ring
          dsimp only [V₂]; rw [h01]
        simp only [Fintype.sum_unique, Fin.default_eq_zero, hsum_k, hsum_j, hV2_eq]
      have hbd : ∀ ε ∈ ball (0 : ℝ) 1,
          ‖(∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ
              (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
              (fun k ↦ varE k (ρ_upd ε k t)) - F_pot (fun k ↦ ρ_upd ε k t)))‖ ≤ C * ε ^ 2 := by
        intro ε hε
        rw [mem_ball, Real.dist_eq, sub_zero] at hε
        have hε1 : |ε| ≤ 1 := hε.le
        have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω,
            ‖(1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
              (Γ i 0 * (ε * η t x)) ^ 2 * ((2 + ε * η t x) / 2 + 1))‖ ≤
            (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2 := fun t ht x hx ↦ by
          have hKmem : (t, x) ∈ K := ⟨ht, subset_closure hx⟩
          have hη_b : |η t x| ≤ M₁ := hM₁ (t, x) hKmem
          have hg_b : ‖gradient (η t) x‖ ≤ M₂ := hM₂ (t, x) hKmem
          have h1 : |ε * η t x| ≤ M₁ := by
            rw [abs_mul]; simpa using mul_le_mul hε1 hη_b (abs_nonneg _) zero_le_one
          have hV1_bd : |V₁ i (1 + ε * η t x)| ≤ 2 + M₁ := by
            dsimp [V₁]; rw [abs_le]
            constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hV2_bd : |(2 + ε * η t x) / 2 + 1| ≤ 2 + M₁ := by
            rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, hM₁_nn]
          have hsq1 : ‖gradient (η t) x‖ ^ 2 ≤ M₂ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (gradient (η t) x)]) hg_b
          have hsq2 : (Γ i 0 * η t x) ^ 2 ≤ M₁ ^ 2 := by
            have hG : |Γ i 0 * η t x| ≤ M₁ := by
              rw [abs_mul]; simpa using mul_le_mul (hΓi i) hη_b (abs_nonneg _) zero_le_one
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (Γ i 0 * η t x)]) hG
          have hterm1 : |‖gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x)| ≤ M₂ ^ 2 * (2 + M₁) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul hsq1 hV1_bd (abs_nonneg _) (sq_nonneg M₂)
          have hterm2 : |(Γ i 0 * η t x) ^ 2 * ((2 + ε * η t x) / 2 + 1)| ≤
              M₁ ^ 2 * (2 + M₁) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul hsq2 hV2_bd (abs_nonneg _) (sq_nonneg M₁)
          have hadd : |‖gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
              (Γ i 0 * η t x) ^ 2 * ((2 + ε * η t x) / 2 + 1)| ≤
              M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁) :=
            (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
          have hrew : (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
                (Γ i 0 * (ε * η t x)) ^ 2 * ((2 + ε * η t x) / 2 + 1)) =
              (1 / 2 * ε ^ 2) * (‖gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
                (Γ i 0 * η t x) ^ 2 * ((2 + ε * η t x) / 2 + 1)) := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
          rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (by positivity)]
          calc (1 / 2 * ε ^ 2) * |‖gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
                (Γ i 0 * η t x) ^ 2 * ((2 + ε * η t x) / 2 + 1)|
              ≤ (1 / 2 * ε ^ 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) :=
                mul_le_mul_of_nonneg_left hadd (by positivity)
            _ = _ := by ring
        let F_pt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
          (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ i (1 + ε * η t x) +
            (Γ i 0 * (ε * η t x)) ^ 2 * ((2 + ε * η t x) / 2 + 1))
        have hF_c : Continuous (Function.uncurry F_pt) :=
          continuous_const.mul
            ((((((continuous_const (y := ε)).smul hgradη_c).norm.pow 2).mul
              ((continuous_const.add (continuous_const.mul hη1.continuous)).add
                continuous_const))).add
              (((continuous_const.mul (continuous_const.mul hη1.continuous)).pow 2).mul
                (((continuous_const.add (continuous_const.mul hη1.continuous)).div_const 2).add
                  continuous_const)))
        have hint_t : ∀ t ∈ Icc (0 : ℝ) 1, ‖(1 / 2 : ℝ) * systemFisherInfo Ω V₁ V₂ Γ
              (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
              (fun k ↦ varE k (ρ_upd ε k t))‖ ≤ C * ε ^ 2 := fun t ht ↦ by
          rw [h_fish_eq ε t]
          calc ‖∫ x in Ω, F_pt t x‖
              ≤ ∫ x in Ω, ‖F_pt t x‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Ω, (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2 := by
                have hc_t : ContinuousOn (F_pt t) (closure Ω) :=
                  (hF_c.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
                exact setIntegral_mono_on (integrableOn_closure_kkt hΩ_m hΩ_b hc_t).norm
                  (integrable_const ((1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2))
                  hΩ_m (hpt t ht)
            _ = C * ε ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]; dsimp only [C]; ring
        have hint_I : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) *
            systemFisherInfo Ω V₁ V₂ Γ (fun k ↦ ρ_upd ε k t)
              (fun k ↦ gradient (varE k (ρ_upd ε k t))) (fun k ↦ varE k (ρ_upd ε k t)))
            volume 0 1 :=
          (intervalIntegrable_setIntegral_kkt hΩ_m hΩ_b zero_le_one hF_c.continuousOn).congr
            fun t _ ↦ (h_fish_eq ε t).symm
        calc ‖∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ
              (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
              (fun k ↦ varE k (ρ_upd ε k t)) - F_pot (fun k ↦ ρ_upd ε k t))‖
            = ‖∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * systemFisherInfo Ω V₁ V₂ Γ
                (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
                (fun k ↦ varE k (ρ_upd ε k t))‖ := by simp [F_pot]
          _ ≤ ∫ t in (0 : ℝ)..1, ‖(1 / 2 : ℝ) * systemFisherInfo Ω V₁ V₂ Γ
                (fun k ↦ ρ_upd ε k t) (fun k ↦ gradient (varE k (ρ_upd ε k t)))
                (fun k ↦ varE k (ρ_upd ε k t))‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, C * ε ^ 2 :=
              intervalIntegral.integral_mono_on zero_le_one hint_I.norm intervalIntegrable_const
                hint_t
          _ = C * ε ^ 2 := by simp
      have hd0 : HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) *
          systemFisherInfo Ω V₁ V₂ Γ (fun k ↦ ρ_upd ε k t)
            (fun k ↦ gradient (varE k (ρ_upd ε k t))) (fun k ↦ varE k (ρ_upd ε k t)) -
            F_pot (fun k ↦ ρ_upd ε k t))) 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hf0 : (∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) * systemFisherInfo Ω V₁ V₂ Γ
            (fun k ↦ ρ_upd 0 k t) (fun k ↦ gradient (varE k (ρ_upd 0 k t)))
            (fun k ↦ varE k (ρ_upd 0 k t)) - F_pot (fun k ↦ ρ_upd 0 k t))) = 0 := by
          simp [F_pot, systemFisherInfo_apply, varE, hde, ρ_upd, ρ]
        have hlim : Tendsto (fun ε : ℝ ↦ C * |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul C).mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 zero_lt_one))
          self_mem_nhdsWithin] with ε ⟨hε_ball, hε_ne⟩
        have hne : ε ≠ 0 := hε_ne
        rw [hf0, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, zero_add]
        calc |ε|⁻¹ * ‖∫ t in (0 : ℝ)..1, _‖ ≤ |ε|⁻¹ * (C * ε ^ 2) :=
              mul_le_mul_of_nonneg_left (hbd ε hε_ball) (by positivity)
          _ = C * |ε| := by rw [← sq_abs ε, sq]; field_simp [abs_ne_zero.mpr hne]
      simpa [varFI, ρ_upd] using hd0
  have hvarGE : ∀ i : Fin 2, ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ G_term (Function.update (fun k ↦ ρ k 1) i
          (fun x ↦ ρ i 1 x + ε * δρT x)) +
        1 * ∑ k : Fin 2, E_ener k (Function.update (fun k ↦ ρ k 1) i
          (fun x ↦ ρ i 1 x + ε * δρT x) k))
        (∫ x in Ω, (varG i (fun k ↦ ρ k 1) x + 1 * varE i (ρ i 1) x) * δρT x) 0 :=
    fun i δρT _ _ _ ↦ by
      let c : ℝ := ∫ x in Ω, (δρT x) ^ 2 / 2
      have hderiv : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
      refine (hderiv.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
      · simp only [G_term, E_ener, zero_add, one_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : (∑ k ∈ Finset.univ.erase i, integralFunctional Ω (e k)
            (Function.update (fun l ↦ ρ l 1) i (fun x ↦ ρ i 1 x + ε * δρT x) k)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [integralFunctional_apply, e, ρ, (Finset.mem_erase.mp hk).1]
        rw [hrest, add_zero, Function.update_self]
        simp only [integralFunctional_apply, e, ρ, add_sub_cancel_left]
        rw [← integral_const_mul]; exact setIntegral_congr_fun hΩ_m fun x _ ↦ by ring
      · simp [varG, varE, hde i, ρ]
  have hcrit : IsSystemKKTCriticalPoint Ω D Γ V₁ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s
      (fun k ↦ ρ k 1) φ :=
    (vmfcKKT_iff hΩ_open hΩ_b hD Γ (fun k ↦ (hV₁_cd k).contDiffOn)
      (fun p ↦ (hV₂_cd p).contDiffOn) E_ener F_pot G_term varE varG varFI zero_lt_one ρ₀
      (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
      (fun _ ↦ contDiff_const)
      (fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨one_pos, by dsimp [V₁, ρ]; norm_num⟩,
        fun _ ↦ by dsimp [V₂, ρ]; norm_num⟩)
      (fun _ ↦ continuousOn_const) (fun i ↦ (continuousOn_const (c := (0 : ℝ))).congr
        fun x _ ↦ by simp [varG, varE, hde i]) hvarFI hvarGE).mpr hsbpi
  refine ⟨ρ₀, ρ, φ, m, s, isMassConservingMatrix_pairwiseReactionMatrix ![0] ![1],
    hvadm, hmadm, hsbpi, hcrit,
    vmfc2_equiv hΩ_m hΩ_b hV₁_cd hV₂_cd he_cd he2 F_pot G_term ρ₀, ?_⟩
  rw [systemMFCVelocityInf_apply]
  refine lt_of_le_of_lt (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hvadm)]; exact EReal.coe_lt_top _

end ReductionAndWitness

end Papers.arxiv_2306_06287

end

end
