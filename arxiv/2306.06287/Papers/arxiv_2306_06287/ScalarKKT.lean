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

public import Papers.arxiv_2306_06287.ScalarKKTPrep

/-!
# Scalar MFC KKT Optimality Equivalence and Convex Sufficiency (§2.2)

Formalization of the equivalence between directional Gâteaux critical points of
`scalarKKTLagrangian` and the forward-backward reaction-diffusion Hamilton–Jacobi system `(SBPI)`,
together with convex global optimality sufficiency under standard Lean axioms.

## Source correspondence

* `arXiv:2306.06287v1`, Section 2.2 (`smfcKKT`, `(SBPI)`) and Appendix
  (`Proof of Proposition smfcKKT`).
* Main declarations: `smfcKKT_iff` and `smfcKKT_minimizer`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

section ScalarKKTSystem

/-- Equivalence between directional Gâteaux critical points of `scalarKKTLagrangian` and
solutions of the scalar forward-backward reaction-diffusion Hamilton–Jacobi system `(SBPI)`. -/
theorem smfcKKT_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiffOn ℝ 1 V₁ (Ioi 0)) (hV₂ : ContDiffOn ℝ 1 V₂ (Ioi 0))
    (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE varG varFI : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x))
    (hvarFI_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varFI (ρ p.1) p.2)
      (Icc 0 T ×ˢ closure Ω))
    (hvarGE_cont : ContinuousOn (fun x ↦ varG (ρ T) x + β * varE (ρ T) x) Ω)
    (hvarFI : ∀ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ (Function.uncurry η) →
      HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
          (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
          (varE (fun x ↦ ρ t x + ε * η t x)) - F_pot (fun x ↦ ρ t x + ε * η t x)))
        (- ∫ t in (0 : ℝ)..T, ∫ x in Ω, varFI (ρ t) x * η t x) 0)
    (hvarGE : ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ G_term (fun x ↦ ρ T x + ε * δρT x) +
          β * E_ener (fun x ↦ ρ T x + ε * δρT x))
        (∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * δρT x) 0) :
    IsScalarKKTCriticalPoint Ω D V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s (ρ T) φ ↔
      IsScalarMFCSBPI Ω D V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρm : MapsTo (Function.uncurry ρ) K (Ioi 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have hV₁c := hV₁.continuousOn.comp hρ.continuous.continuousOn hρm
  have hV₂c := hV₂.continuousOn.comp hρ.continuous.continuousOn hρm
  have hdV₁c := (hV₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
    hρ.continuous.continuousOn hρm
  have hdV₂c := (hV₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp
    hρ.continuous.continuousOn hρm
  have hm_res_c : ContinuousOn (Function.uncurry fun t x ↦
      (1 / V₁ (ρ t x)) • m t x - gradient (φ t) x) (Icc 0 T ×ˢ closure Ω) :=
    ((continuousOn_const.div hV₁c fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).2.1.ne').smul
      hm.continuous.continuousOn).sub (continuous_space_gradient_kkt hφ).continuousOn
  have hs_res_c : ContinuousOn (Function.uncurry fun t x ↦ s t x / V₂ (ρ t x) - φ t x)
      (Icc 0 T ×ˢ closure Ω) :=
    (hs.continuous.continuousOn.div hV₂c fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
      (hpos t ht x hx).2.2.ne').sub hφ.continuous.continuousOn
  have hpde_res_c : ContinuousOn (Function.uncurry fun t x ↦
      deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x) (Icc 0 T ×ˢ Ω) :=
    (((continuous_deriv_time_kkt hρ).add (continuous_space_fderivDivergence_kkt hm)).sub
      hs.continuous).continuousOn
  let R_el : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    deriv (fun u ↦ φ u x) t + (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x) ^ 2)) * deriv V₁ (ρ t x) +
      (|s t x| ^ 2 / (2 * V₂ (ρ t x) ^ 2)) * deriv V₂ (ρ t x) + varFI (ρ t) x
  have hRel_c : ContinuousOn (Function.uncurry R_el) (Icc 0 T ×ˢ closure Ω) := by
    have h1 := ((hm.continuous.norm.pow 2).continuousOn.div
      (continuousOn_const.mul (hV₁c.pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
        (mul_pos two_pos (sq_pos_of_pos (hpos t ht x hx).2.1)).ne').mul hdV₁c
    have h2 := (((hs.continuous.abs).pow 2).continuousOn.div
      (continuousOn_const.mul (hV₂c.pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
        (mul_pos two_pos (sq_pos_of_pos (hpos t ht x hx).2.2)).ne').mul hdV₂c
    exact (((continuous_deriv_time_kkt hφ).continuousOn.add h1).add h2).add hvarFI_cont
  have hder_rho : ∀ (η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (hη : ContDiff ℝ ∞ (Function.uncurry η)),
      HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + ε * η t x) m s (ρ T) φ)
        ((∫ x in Ω, (φ T x * η T x - φ 0 x * η 0 x)) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * η t x) 0 := fun η hη ↦ by
    have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by simp)
    have hd1 := hasDerivAt_lagrangian_eta_kkt hΩm hΩb hV₁ hV₂ hT hρ hm hs hφ hpos hη1
    have hd2 := hvarFI η hη
    have hd := (hd1.fun_add hd2).add_const (G_term (ρ T) + β * E_ener (ρ T))
    refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) (Eventually.of_forall fun ε ↦ ?_)
    · have hibp := ibp_time_phi_eta_kkt hΩm hΩb hT hφ hη1
      let P1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
        (- (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x) ^ 2)) * deriv V₁ (ρ t x) -
          |s t x| ^ 2 / (2 * V₂ (ρ t x) ^ 2) * deriv V₂ (ρ t x)) * η t x
      let P2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ φ t x * deriv (fun u ↦ η u x) t
      let P3 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ deriv (fun u ↦ φ u x) t * η t x
      let P4 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ varFI (ρ t) x * η t x
      have hP1c : ContinuousOn (Function.uncurry P1) K := by
        have ha := ((hm.continuous.norm.pow 2).continuousOn.div
          (continuousOn_const.mul (hV₁c.pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
            (mul_pos two_pos (sq_pos_of_pos (hpos t ht x hx).2.1)).ne').neg.mul hdV₁c
        have hb := (((hs.continuous.abs).pow 2).continuousOn.div
          (continuousOn_const.mul (hV₂c.pow 2)) fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
            (mul_pos two_pos (sq_pos_of_pos (hpos t ht x hx).2.2)).ne').mul hdV₂c
        exact (ha.sub hb).mul hη1.continuous.continuousOn
      have hP2c : ContinuousOn (Function.uncurry P2) K :=
        (hφ.continuous.mul (continuous_deriv_time_kkt hη1)).continuousOn
      have hP3c : ContinuousOn (Function.uncurry P3) K :=
        ((continuous_deriv_time_kkt hφ).mul hη1.continuous).continuousOn
      have hP4c : ContinuousOn (Function.uncurry P4) K :=
        hvarFI_cont.mul hη1.continuous.continuousOn
      have hRelη_c : ContinuousOn (Function.uncurry fun t x ↦ R_el t x * η t x) K :=
        hRel_c.mul hη1.continuous.continuousOn
      have hi1 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (P1 t x + P2 t x)) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, P1 t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, P2 t x := by
        rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP1c)
          (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hP2c)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        exact integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP1c ht))
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hP2c ht))
      have hi_sum : (∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * η t x) =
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
    · simp only [scalarKKTLagrangian_apply]; ring
  have hder_rhoT : ∀ (δρT : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + (ε * (t / T)) * δρT x) m s (fun x ↦ ρ T x + ε * δρT x) φ)
        ((∫ x in Ω, (φ T x + varG (ρ T) x + β * varE (ρ T) x) * δρT x) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * ((t / T) * δρT x)) 0 := by
    intro δρT hδ hc hsub
    let η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ (t / T) * δρT x
    have hη : ContDiff ℝ ∞ (Function.uncurry η) :=
      (contDiff_fst.div_const T).mul (hδ.comp contDiff_snd)
    have hd_main := hder_rho η hη
    have hd_ge := hvarGE δρT hδ hc hsub
    have hsum : HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + (ε * (t / T)) * δρT x) m s (fun x ↦ ρ T x + ε * δρT x) φ)
        (((∫ x in Ω, (φ T x * η T x - φ 0 x * η 0 x)) -
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * ((t / T) * δρT x)) +
          ∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * δρT x) 0 := by
      refine ((hd_main.sub_const (G_term (ρ T) + β * E_ener (ρ T))).fun_add
        hd_ge).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)
      have hfn : ∀ t x, ρ t x + (ε * (t / T)) * δρT x = ρ t x + ε * η t x :=
        fun t x ↦ by dsimp only [η]; ring
      simp only [scalarKKTLagrangian_apply]; simp_rw [hfn]; ring
    refine hsum.congr_deriv ?_
    have hη0 : ∀ x, η 0 x = 0 := fun x ↦ by simp [η]
    have hηT : ∀ x, η T x = δρT x := fun x ↦ by simp [η, hT.ne']
    have h_ge_eq : (∫ x in Ω, (φ T x * η T x - φ 0 x * η 0 x)) +
        (∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * δρT x) =
        ∫ x in Ω, (φ T x + varG (ρ T) x + β * varE (ρ T) x) * δρT x := by
      have hi1 : IntegrableOn (fun x ↦ φ T x * δρT x) Ω volume :=
        integrableOn_closure_kkt hΩm hΩb
          ((contDiff_slice_snd_kkt hφ T).continuous.mul hδ.continuous).continuousOn
      have hts := hδ.continuous
      have hc0 : (∫ x in Ω, (φ T x * η T x - φ 0 x * η 0 x)) = ∫ x in Ω, φ T x * δρT x :=
        setIntegral_congr_fun hΩm fun x _ ↦ by simp [hη0 x, hηT x]
      have hi2 : IntegrableOn (fun x ↦ (varG (ρ T) x + β * varE (ρ T) x) * δρT x) Ω volume := by
        have hcomp : IsCompact (tsupport δρT) := hc
        have hc_on : ContinuousOn (fun x ↦ (varG (ρ T) x + β * varE (ρ T) x) * δρT x)
            (tsupport δρT) := (hvarGE_cont.mono hsub).mul hts.continuousOn
        have hsupp : ∀ x, x ∉ tsupport δρT → (varG (ρ T) x + β * varE (ρ T) x) * δρT x = 0 :=
          fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
        rw [← show (tsupport δρT).indicator
            (fun x ↦ (varG (ρ T) x + β * varE (ρ T) x) * δρT x) =
            fun x ↦ (varG (ρ T) x + β * varE (ρ T) x) * δρT x by
          ext x; by_cases hx : x ∈ tsupport δρT <;> simp [hx, hsupp x]]
        exact ((hc_on.integrableOn_compact hcomp).integrable_indicator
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
  rw [isScalarKKTCriticalPoint_iff]
  constructor
  · rintro ⟨hinit, _, hbc, hm_crit, hs_crit, hρ_crit, hφ_crit, hρT_crit⟩
    have hm_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m t x = V₁ (ρ t x) • gradient (φ t) x := by
      have hm_res0 : ∀ j : Fin d, ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          ((1 / V₁ (ρ t x)) • m t x - gradient (φ t) x).ofLp j = 0 := fun j ↦ by
        refine eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
          ((ContinuousLinearMap.continuous (EuclideanSpace.proj j)).comp_continuousOn
            (hm_res_c.mono (Set.prod_mono Subset.rfl subset_closure)))
          fun ψ hψ ⟨Kt, hKtc, hKt_sub, hKt0⟩ ⟨Kx, hKxc, hKx_sub, hKx0⟩ ↦ ?_
        let δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t x ↦ ψ t x • EuclideanSpace.single j 1
        have hδm_cd : ContDiff ℝ ∞ (Function.uncurry δm) :=
          hψ.smul contDiff_const
        have hδm_bc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0 := by
          intro t _ x hx
          have hnΩ : x ∉ Ω := by rw [hΩ.frontier_eq] at hx; exact hx.2
          have h0 : ψ t x = 0 := hKx0 t x fun h ↦ hnΩ (hKx_sub h)
          simp [δm, h0]
        have h0 := (hasDerivAt_lagrangian_m_kkt hΩm hΩb hD hV₁.continuousOn hV₂.continuousOn
          E_ener F_pot G_term varE hT hρ hm hs hφ
          (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
          hδm_cd hδm_bc).unique (hm_crit δm hδm_cd hδm_bc)
        refine (intervalIntegral.integral_congr fun t _ ↦ setIntegral_congr_fun hΩm
          fun x _ ↦ ?_).trans h0
        dsimp only [δm]; rw [real_inner_smul_right, PiLp.inner_apply]
        simp [EuclideanSpace.single, mul_comm]
      intro t ht x hx
      have hvec : (1 / V₁ (ρ t x)) • m t x - gradient (φ t) x = 0 := by
        ext j; simp only [PiLp.zero_apply]
        exact h_Ioo (f := fun t x ↦ ((1 / V₁ (ρ t x)) • m t x - gradient (φ t) x).ofLp j)
          ((ContinuousLinearMap.continuous (EuclideanSpace.proj j)).comp_continuousOn
            (hm_res_c.mono (Set.prod_mono Subset.rfl subset_closure))) (hm_res0 j) t ht x hx
      have hV1 := (hpos t ht x (subset_closure hx)).2.1.ne'
      rw [sub_eq_zero] at hvec
      calc m t x = V₁ (ρ t x) • ((1 / V₁ (ρ t x)) • m t x) := by
            rw [smul_smul, mul_one_div_cancel hV1, one_smul]
        _ = V₁ (ρ t x) • gradient (φ t) x := by rw [hvec]
    have hs_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, s t x = V₂ (ρ t x) * φ t x := by
      have hs_res0 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, s t x / V₂ (ρ t x) - φ t x = 0 :=
        eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
          (hs_res_c.mono (Set.prod_mono Subset.rfl subset_closure))
          fun ψ hψ _ _ ↦
            (hasDerivAt_lagrangian_s_kkt hΩm hΩb hV₁.continuousOn hV₂.continuousOn
              E_ener F_pot G_term varE hT hρ hm hs hφ
              (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
              hψ).unique (hs_crit ψ hψ)
      intro t ht x hx
      have h0 := h_Ioo (hs_res_c.mono (Set.prod_mono Subset.rfl subset_closure)) hs_res0 t ht x hx
      have hV2 := (hpos t ht x (subset_closure hx)).2.2.ne'
      rw [sub_eq_zero, div_eq_iff hV2] at h0; linarith
    have hbc_sbpi : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ (ρ t x) • gradient (φ t) x, D.outwardNormal x⟫_ℝ = 0 := by
      intro t ht x hx
      have hm_cont_cl : ContinuousOn (m t) (closure Ω) :=
        (contDiff_slice_snd_kkt hm t).continuous.continuousOn
      have hVgrad_cont_cl : ContinuousOn (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) (closure Ω) :=
        (hV₁c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩).smul
          ((continuous_space_gradient_kkt hφ).comp
            (continuous_const.prodMk continuous_id)).continuousOn
      have heq_cl := Set.EqOn.of_subset_closure (fun y hy ↦ hm_eq t ht y hy) hm_cont_cl
        hVgrad_cont_cl subset_closure Subset.rfl
      have hx_eq : m t x = V₁ (ρ t x) • gradient (φ t) x := heq_cl (frontier_subset_closure hx)
      rw [← hx_eq]; exact hbc t ht x hx
    have hpde_sbpi : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ u x) t +
          fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x - V₂ (ρ t x) * φ t x = 0 := by
      have hpde0 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
          deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0 :=
        eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ hpde_res_c fun ψ hψ _ _ ↦
          (hasDerivAt_lagrangian_phi_kkt hΩm hΩb hV₁.continuousOn hV₂.continuousOn
            E_ener F_pot G_term varE hT hρ hm hs hφ
            (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
            hψ).unique (hφ_crit ψ hψ)
      intro t ht x hx
      have h0 := h_Ioo hpde_res_c hpde0 t ht x hx
      have hdiv_eq : fderivDivergence (m t) x =
          fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x := by
        rw [fderivDivergence_apply, fderivDivergence_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hev : (fun y ↦ (m t y).ofLp j) =ᶠ[𝓝 x]
            fun y ↦ (V₁ (ρ t y) • gradient (φ t) y).ofLp j :=
          Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ congrArg (·.ofLp j) (hm_eq t ht y hy)
        rw [hev.fderiv_eq]
      rw [← hdiv_eq, ← hs_eq t ht x hx]; exact h0
    have hRel0 : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, R_el t x = 0 := by
      refine h_Ioo (hRel_c.mono (Set.prod_mono Subset.rfl subset_closure)) ?_
      refine eq_zero_of_integral_contDiff_tsupport_time_space hT hΩ
        (hRel_c.mono (Set.prod_mono Subset.rfl subset_closure))
        fun δρ hδρ ⟨Kt, _, hKt_sub, hKt0⟩ hKx ↦ ?_
      have h0 := (hder_rho δρ hδρ).unique (hρ_crit δρ hδρ ⟨Kt, ‹_›, hKt_sub, hKt0⟩ hKx)
      have hbd0 : ∫ x in Ω, (φ T x * δρ T x - φ 0 x * δρ 0 x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
          have hT0 : T ∉ Kt := fun h ↦ (hKt_sub h).2.ne rfl
          have h00 : (0 : ℝ) ∉ Kt := fun h ↦ (hKt_sub h).1.ne' rfl
          simp [hKt0 T x hT0, hKt0 0 x h00]
      rw [hbd0, zero_sub, neg_eq_zero] at h0; exact h0
    have hhj_sbpi : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ u x) t + (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 * deriv V₁ (ρ t x) +
          (1 / 2 : ℝ) * |φ t x| ^ 2 * deriv V₂ (ρ t x) + varFI (ρ t) x = 0 := by
      intro t ht x hx
      have hr : deriv (fun u ↦ φ u x) t + (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x) ^ 2)) * deriv V₁ (ρ t x) +
          (|s t x| ^ 2 / (2 * V₂ (ρ t x) ^ 2)) * deriv V₂ (ρ t x) + varFI (ρ t) x = 0 :=
        hRel0 t ht x hx
      rw [hm_eq t ht x hx, hs_eq t ht x hx, norm_smul, Real.norm_of_nonneg (hpos t ht x
        (subset_closure hx)).2.1.le, mul_pow, abs_mul,
        abs_of_nonneg (hpos t ht x (subset_closure hx)).2.2.le, mul_pow] at hr
      have hV1 := (hpos t ht x (subset_closure hx)).2.1.ne'
      have hV2 := (hpos t ht x (subset_closure hx)).2.2.ne'
      rw [← hr]; field_simp [hV1, hV2]
    have hterm_sbpi : ∀ x ∈ Ω, φ T x = - (varG (ρ T) x + β * varE (ρ T) x) := by
      have h0 : ∀ x ∈ Ω, φ T x + varG (ρ T) x + β * varE (ρ T) x = 0 :=
        eq_zero_of_integral_contDiff_tsupport_space hΩ
          (f := fun x ↦ φ T x + varG (ρ T) x + β * varE (ρ T) x)
          (((contDiff_slice_snd_kkt hφ T).continuous.continuousOn.add hvarGE_cont).congr
            fun x _ ↦ by dsimp only [Pi.add_apply]; ring)
          fun δρT hδ hc hsub ↦ by
            have h0' := (hder_rhoT δρT hδ hc hsub).unique (hρT_crit δρT hδ hc hsub)
            have hvol0 : ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * ((t / T) * δρT x) = 0 :=
              (intervalIntegral.integral_congr fun t ht ↦
                setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
                  rw [Set.uIcc_of_le hT.le] at ht; simp [hRel0 t ht x hx]).trans
                intervalIntegral.integral_zero
            rw [hvol0, sub_zero] at h0'; exact h0'
      intro x hx; linarith [h0 x hx]
    rw [isScalarMFCSBPI_iff]
    exact ⟨hm_eq, hs_eq, hbc_sbpi, hpde_sbpi, hhj_sbpi, hinit, hterm_sbpi⟩
  · intro hsbpi
    rw [isScalarMFCSBPI_iff] at hsbpi
    rcases hsbpi with ⟨hm_eq, hs_eq, hbc_sbpi, hpde_sbpi, hhj_sbpi, hinit, hterm_sbpi⟩
    have hbc_m : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0 := by
      intro t ht x hx
      have hm_cont_cl : ContinuousOn (m t) (closure Ω) :=
        (contDiff_slice_snd_kkt hm t).continuous.continuousOn
      have hVgrad_cont_cl : ContinuousOn (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) (closure Ω) :=
        (hV₁c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨ht, hy⟩).smul
          ((continuous_space_gradient_kkt hφ).comp
            (continuous_const.prodMk continuous_id)).continuousOn
      have heq_cl := Set.EqOn.of_subset_closure (fun y hy ↦ hm_eq t ht y hy) hm_cont_cl
        hVgrad_cont_cl subset_closure Subset.rfl
      have hx_eq : m t x = V₁ (ρ t x) • gradient (φ t) x := heq_cl (frontier_subset_closure hx)
      rw [hx_eq]; exact hbc_sbpi t ht x hx
    have hRel0 : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, R_el t x = 0 := fun t ht x hx ↦ by
      have hV1 := (hpos t ht x (subset_closure hx)).2.1.ne'
      have hV2 := (hpos t ht x (subset_closure hx)).2.2.ne'
      have hV1nn := (hpos t ht x (subset_closure hx)).2.1.le
      have hV2nn := (hpos t ht x (subset_closure hx)).2.2.le
      dsimp only [R_el]
      rw [hm_eq t ht x hx, hs_eq t ht x hx, norm_smul, Real.norm_of_nonneg hV1nn, mul_pow,
        abs_mul, abs_of_nonneg hV2nn, mul_pow]
      have hhj := hhj_sbpi t ht x hx
      rw [← hhj]; field_simp [hV1, hV2]
    refine ⟨hinit, fun _ _ ↦ rfl, hbc_m, ?_, ?_, ?_, ?_, ?_⟩
    · intro δm hδm hδm_bc
      refine (hasDerivAt_lagrangian_m_kkt hΩm hΩb hD hV₁.continuousOn hV₂.continuousOn
        E_ener F_pot G_term varE hT hρ hm hs hφ
        (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
        hδm hδm_bc).congr_deriv ?_
      exact (intervalIntegral.integral_congr fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [Set.uIcc_of_le hT.le] at ht
          have hV1 := (hpos t ht x (subset_closure hx)).2.1.ne'
          rw [hm_eq t ht x hx, smul_smul, one_div_mul_cancel hV1, one_smul, sub_self,
            inner_zero_left]).trans intervalIntegral.integral_zero
    · intro δs hδs
      refine (hasDerivAt_lagrangian_s_kkt hΩm hΩb hV₁.continuousOn hV₂.continuousOn
        E_ener F_pot G_term varE hT hρ hm hs hφ
        (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
        hδs).congr_deriv ?_
      exact (intervalIntegral.integral_congr fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [Set.uIcc_of_le hT.le] at ht
          have hV2 := (hpos t ht x (subset_closure hx)).2.2.ne'
          rw [hs_eq t ht x hx, mul_div_cancel_left₀ _ hV2, sub_self, zero_mul]).trans
        intervalIntegral.integral_zero
    · intro δρ hδρ ⟨Kt, _, hKt_sub, hKt0⟩ _
      refine (hder_rho δρ hδρ).congr_deriv ?_
      have hbd0 : ∫ x in Ω, (φ T x * δρ T x - φ 0 x * δρ 0 x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
          have hT0 : T ∉ Kt := fun h ↦ (hKt_sub h).2.ne rfl
          have h00 : (0 : ℝ) ∉ Kt := fun h ↦ (hKt_sub h).1.ne' rfl
          simp [hKt0 T x hT0, hKt0 0 x h00]
      have hvol0 : ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * δρ t x = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            rw [Set.uIcc_of_le hT.le] at ht; simp [hRel0 t ht x hx]).trans
          intervalIntegral.integral_zero
      rw [hbd0, hvol0, sub_self]
    · intro δφ hδφ
      refine (hasDerivAt_lagrangian_phi_kkt hΩm hΩb hV₁.continuousOn hV₂.continuousOn
        E_ener F_pot G_term varE hT hρ hm hs hφ
        (fun t ht x hx ↦ ⟨(hpos t ht x hx).1, (hpos t ht x hx).2.1, (hpos t ht x hx).2.2⟩)
        hδφ).congr_deriv ?_
      exact (intervalIntegral.integral_congr fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          rw [Set.uIcc_of_le hT.le] at ht
          have hdiv_eq : fderivDivergence (m t) x =
              fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x := by
            rw [fderivDivergence_apply, fderivDivergence_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hev : (fun y ↦ (m t y).ofLp j) =ᶠ[𝓝 x]
                fun y ↦ (V₁ (ρ t y) • gradient (φ t) y).ofLp j :=
              Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
                congrArg (·.ofLp j) (hm_eq t ht y hy)
            rw [hev.fderiv_eq]
          rw [hdiv_eq, hs_eq t ht x hx, hpde_sbpi t ht x hx, zero_mul]).trans
        intervalIntegral.integral_zero
    · intro δρT hδ hc hsub
      refine (hder_rhoT δρT hδ hc hsub).congr_deriv ?_
      have hbd0 : ∫ x in Ω, (φ T x + varG (ρ T) x + β * varE (ρ T) x) * δρT x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          have := hterm_sbpi x hx
          simp [show φ T x + varG (ρ T) x + β * varE (ρ T) x = 0 by linarith]
      have hvol0 : ∫ t in (0 : ℝ)..T, ∫ x in Ω, R_el t x * ((t / T) * δρT x) = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            rw [Set.uIcc_of_le hT.le] at ht; simp [hRel0 t ht x hx]).trans
          intervalIntegral.integral_zero
      rw [hbd0, hvol0, sub_self]

theorem concaveOn_le_add_deriv_kkt {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Ici 0) V)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hdiff : DifferentiableAt ℝ V r) :
    V r' - V r ≤ deriv V r * (r' - r) := by
  have hline : HasDerivAt (fun t : ℝ ↦ V (r + t * (r' - r))) (deriv V r * (r' - r)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ r + t * (r' - r)) (1 * (r' - r)) 0 :=
      ((hasDerivAt_id 0).mul_const (r' - r)).const_add r
    rw [one_mul] at h0
    have hdV : HasDerivAt V (deriv V r) (r + 0 * (r' - r)) := by simpa using hdiff.hasDerivAt
    exact hdV.comp 0 h0
  have htend : Tendsto (fun t : ℝ ↦ (V (r + t * (r' - r)) - V r) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv V r * (r' - r))) :=
    ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)).congr
      fun t ↦ by simp [slope_def_field]
  refine ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun t (ht : t ∈ Ioo 0 1) ↦ show V r' - V r ≤ (V (r + t * (r' - r)) - V r) / t from by
      have hcomb := hV.2 hr.le hr' (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      simp only [smul_eq_mul] at hcomb
      rw [show (1 - t) * r + t * r' = r + t * (r' - r) by ring] at hcomb
      rw [le_div_iff₀ ht.1]; linarith)

theorem kinetic_vec_subgrad_le_kkt {d : ℕ} {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Ici 0) V)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hVp : 0 < V r) (hV'p : 0 < V r')
    (hdiff : DifferentiableAt ℝ V r) (m m' : EuclideanSpace ℝ (Fin d)) :
    ‖m‖ ^ 2 / (2 * V r) + ⟪(1 / V r) • m, m' - m⟫_ℝ -
        (‖m‖ ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r) ≤
      ‖m'‖ ^ 2 / (2 * V r') := by
  have hconc := concaveOn_le_add_deriv_kkt hV hr hr' hdiff
  have hid : ‖m'‖ ^ 2 / (2 * V r') - (‖m‖ ^ 2 / (2 * V r) + ⟪(1 / V r) • m, m' - m⟫_ℝ) =
      ‖m' - (V r' / V r) • m‖ ^ 2 / (2 * V r') + ‖m‖ ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    simp only [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_sub_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [real_inner_comm m' m]
    field_simp [hVp.ne', hV'p.ne']; ring
  have hsq_nn : 0 ≤ ‖m' - (V r' / V r) • m‖ ^ 2 / (2 * V r') := by positivity
  have hterm : -((‖m‖ ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r)) ≤
      ‖m‖ ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show -(deriv V r * (r' - r)) ≤ V r - V r' by linarith)
      (by positivity : 0 ≤ ‖m‖ ^ 2 / (2 * V r ^ 2))
    linarith [show ‖m‖ ^ 2 / (2 * V r ^ 2) * (V r - V r') =
      ‖m‖ ^ 2 * (V r - V r') / (2 * V r ^ 2) by ring,
      show ‖m‖ ^ 2 / (2 * V r ^ 2) * -(deriv V r * (r' - r)) =
        -((‖m‖ ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r)) by ring]
  linarith

theorem kinetic_scalar_subgrad_le_kkt {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Ici 0) V)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (hVp : 0 < V r) (hV'p : 0 < V r')
    (hdiff : DifferentiableAt ℝ V r) (s s' : ℝ) :
    |s| ^ 2 / (2 * V r) + (s / V r) * (s' - s) -
        (|s| ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r) ≤
      |s'| ^ 2 / (2 * V r') := by
  have hconc := concaveOn_le_add_deriv_kkt hV hr hr' hdiff
  rw [sq_abs, sq_abs]
  have hid : s' ^ 2 / (2 * V r') - (s ^ 2 / (2 * V r) + (s / V r) * (s' - s)) =
      (s' - (V r' / V r) * s) ^ 2 / (2 * V r') + s ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    field_simp [hVp.ne', hV'p.ne']; ring
  have hsq_nn : 0 ≤ (s' - (V r' / V r) * s) ^ 2 / (2 * V r') := by positivity
  have hterm : -((s ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r)) ≤
      s ^ 2 * (V r - V r') / (2 * V r ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show -(deriv V r * (r' - r)) ≤ V r - V r' by linarith)
      (by positivity : 0 ≤ s ^ 2 / (2 * V r ^ 2))
    linarith [show s ^ 2 / (2 * V r ^ 2) * (V r - V r') =
      s ^ 2 * (V r - V r') / (2 * V r ^ 2) by ring,
      show s ^ 2 / (2 * V r ^ 2) * -(deriv V r * (r' - r)) =
        -((s ^ 2 / (2 * V r ^ 2)) * deriv V r * (r' - r)) by ring]
  linarith

/-- Convex global optimality sufficiency: any momentum-admissible solution of `(SBPI)` globally
minimizes `scalarMFCMomentumObj` over all admissible trajectories when `V₁, V₂` are concave and
the Fisher-shifted potential and terminal functionals satisfy their convex subgradient bounds. -/
theorem smfcKKT_minimizer {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {V₁ V₂ V₃ : ℝ → ℝ} (hV₁_cd : ContDiffOn ℝ 1 V₁ (Ioi 0))
    (hV₂_cd : ContDiffOn ℝ 1 V₂ (Ioi 0))
    (hV₁_conc : ConcaveOn ℝ (Ici 0) V₁) (hV₂_conc : ConcaveOn ℝ (Ici 0) V₂)
    (hV₁_cont : ContinuousOn V₁ (Ici 0)) (hV₂_cont : ContinuousOn V₂ (Ici 0))
    {E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE varG varFI : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {T β : ℝ} (hV₃_cont : β = 0 ∨ ContinuousOn V₃ (Ici 0))
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hρ_pos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x)
    (hvarFI_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varFI (ρ p.1) p.2)
      (Icc 0 T ×ˢ closure Ω))
    (hvarE_cont : ∀ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 (Function.uncurry ρ') →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ varE (ρ' p.1) p.2)
        (Icc 0 T ×ˢ closure Ω))
    (hF_int : ∀ ρ' m' s', IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' →
      IntervalIntegrable (fun t ↦ F_pot (ρ' t)) volume 0 T)
    (hsbpi : IsScalarMFCSBPI Ω D V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s)
    (hfisher_eq : ∀ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 (Function.uncurry ρ') →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ ρ' t x ∧ (β = 0 ∨ 0 < V₃ (ρ' t x))) →
      ∀ t ∈ Icc 0 T,
        ∫ x in Ω, (β ^ 2 * ‖gradient (ρ' t) x‖ ^ 2 / (2 * V₃ (ρ' t x)) +
          (β ^ 2 / 2) * (varE (ρ' t) x) ^ 2 * V₂ (ρ' t x)) =
        (β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t) (gradient (varE (ρ' t))) (varE (ρ' t)))
    (hconv_FI : ∀ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ m' s', IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s') →
      ∀ t ∈ Icc 0 T,
        - ∫ x in Ω, varFI (ρ t) x * (ρ' t x - ρ t x) ≤
          ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t)
              (gradient (varE (ρ' t))) (varE (ρ' t)) - F_pot (ρ' t)) -
            ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t)
              (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t)))
    (hconv_GE : ∀ ρ' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ m' s', IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s') →
      ∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * (ρ' T x - ρ T x) ≤
        (G_term (ρ' T) + β * E_ener (ρ' T)) - (G_term (ρ T) + β * E_ener (ρ T))) :
    (∀ ρ' m' s', IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' →
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s ≤
        scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s') ∧
    scalarMFCMomentumInf Ω D V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ =
      ((scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s : ℝ) : EReal) := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  rw [isScalarMFCMomentumAdmissible_iff] at hadm
  rcases hadm with ⟨hT, hβ, hD, hρ_cd, hm_cd, hs_cd, hpos, hpde, hbc, hinit⟩
  have hadm_base : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s :=
    isScalarMFCMomentumAdmissible_iff.mpr
      ⟨hT, hβ, hD, hρ_cd, hm_cd, hs_cd, hpos, hpde, hbc, hinit⟩
  rw [isScalarMFCSBPI_iff] at hsbpi
  rcases hsbpi with ⟨hm_eq, hs_eq, _, _, hhj_sbpi, _, hterm_sbpi⟩
  have hmin : ∀ ρ' m' s', IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' →
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s ≤
        scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' := by
    intro ρ' m' s' hadm'
    rw [isScalarMFCMomentumAdmissible_iff] at hadm'
    rcases hadm' with ⟨_, _, _, hρ'_cd, hm'_cd, hs'_cd, hpos', hpde', hbc', hinit'⟩
    have hadm_alt : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s' :=
      isScalarMFCMomentumAdmissible_iff.mpr
        ⟨hT, hβ, hD, hρ'_cd, hm'_cd, hs'_cd, hpos', hpde', hbc', hinit'⟩
    have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ_cd.of_le one_le_two
    have hρ'1 : ContDiff ℝ 1 (Function.uncurry ρ') := hρ'_cd.of_le one_le_two
    let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
    have hρm : MapsTo (Function.uncurry ρ) K (Ici 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
    have hρ'm : MapsTo (Function.uncurry ρ') K (Ici 0) :=
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos' t ht x hx).1
    have hV₁c := hV₁_cont.comp hρ_cd.continuous.continuousOn hρm
    have hV₂c := hV₂_cont.comp hρ_cd.continuous.continuousOn hρm
    have hV₁'c := hV₁_cont.comp hρ'_cd.continuous.continuousOn hρ'm
    have hV₂'c := hV₂_cont.comp hρ'_cd.continuous.continuousOn hρ'm
    let Ck : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x))
    let Ck' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ‖m' t x‖ ^ 2 / (2 * V₁ (ρ' t x)) + |s' t x| ^ 2 / (2 * V₂ (ρ' t x))
    let Cf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
        (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)
    let Cf' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      β ^ 2 * ‖gradient (ρ' t) x‖ ^ 2 / (2 * V₃ (ρ' t x)) +
        (β ^ 2 / 2) * (varE (ρ' t) x) ^ 2 * V₂ (ρ' t x)
    let Dlin : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ⟪m' t x - m t x, gradient (φ t) x⟫_ℝ + (s' t x - s t x) * φ t x +
        (deriv (fun u ↦ φ u x) t + varFI (ρ t) x) * (ρ' t x - ρ t x)
    have hCk_c : ContinuousOn (Function.uncurry Ck) K :=
      ((hm_cd.continuous.norm.pow 2).continuousOn.div (continuousOn_const.mul hV₁c)
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.1).ne').add
        (((hs_cd.continuous.abs).pow 2).continuousOn.div (continuousOn_const.mul hV₂c)
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.2.1).ne')
    have hCk'_c : ContinuousOn (Function.uncurry Ck') K :=
      ((hm'_cd.continuous.norm.pow 2).continuousOn.div (continuousOn_const.mul hV₁'c)
        fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos' t ht x hx).2.1).ne').add
        (((hs'_cd.continuous.abs).pow 2).continuousOn.div (continuousOn_const.mul hV₂'c)
          fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos' t ht x hx).2.2.1).ne')
    have hCf_aux : ∀ (ρu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ 2 (Function.uncurry ρu) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
          0 ≤ ρu t x ∧ 0 < V₁ (ρu t x) ∧ 0 < V₂ (ρu t x) ∧ (β = 0 ∨ 0 < V₃ (ρu t x))) →
        ContinuousOn (Function.uncurry fun t x ↦
          β ^ 2 * ‖gradient (ρu t) x‖ ^ 2 / (2 * V₃ (ρu t x)) +
            (β ^ 2 / 2) * (varE (ρu t) x) ^ 2 * V₂ (ρu t x)) K := fun ρu hρu hpu ↦ by
      have hρum : MapsTo (Function.uncurry ρu) K (Ici 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpu t ht x hx).1
      have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          β ^ 2 * ‖gradient (ρu p.1) p.2‖ ^ 2 / (2 * V₃ (ρu p.1 p.2))) K := by
        rcases eq_or_ne β 0 with rfl | hβne
        · simpa using continuousOn_const
        · have hV3u : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₃ (ρu p.1 p.2)) K :=
            (hV₃_cont.resolve_left hβne).comp hρu.continuous.continuousOn hρum
          exact (continuous_const.mul ((continuous_space_gradient_kkt
            (hρu.of_le one_le_two)).norm.pow 2)).continuousOn.div (continuousOn_const.mul hV3u)
            fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos ((hpu t ht x hx).2.2.2.resolve_left hβne)).ne'
      have h2 := ((continuousOn_const (c := β ^ 2 / 2)).mul ((hvarE_cont ρu hρu).pow 2)).mul
        (hV₂_cont.comp hρu.continuous.continuousOn hρum)
      exact h1.add h2
    have hCf_c : ContinuousOn (Function.uncurry Cf) K := hCf_aux ρ hρ_cd hpos
    have hCf'_c : ContinuousOn (Function.uncurry Cf') K := hCf_aux ρ' hρ'_cd hpos'
    have hDlin_c : ContinuousOn (Function.uncurry Dlin) K :=
      ((((hm'_cd.continuous.sub hm_cd.continuous).inner (continuous_space_gradient_kkt hφ)).add
        ((hs'_cd.continuous.sub hs_cd.continuous).mul hφ.continuous)).continuousOn.add
        (((continuous_deriv_time_kkt hφ).continuousOn.add hvarFI_cont).mul
          (hρ'_cd.continuous.sub hρ_cd.continuous).continuousOn))
    have hpt : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, Ck t x + Dlin t x ≤ Ck' t x := fun t ht x hx ↦ by
      have hxcl := subset_closure hx
      have hd1 := (hV₁_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (hρ_pos t ht x hxcl))
      have hd2 := (hV₂_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (hρ_pos t ht x hxcl))
      have h1 := kinetic_vec_subgrad_le_kkt hV₁_conc (hρ_pos t ht x hxcl) (hpos' t ht x hxcl).1
        (hpos t ht x hxcl).2.1 (hpos' t ht x hxcl).2.1 hd1 (m t x) (m' t x)
      have h2 := kinetic_scalar_subgrad_le_kkt hV₂_conc (hρ_pos t ht x hxcl) (hpos' t ht x hxcl).1
        (hpos t ht x hxcl).2.2.1 (hpos' t ht x hxcl).2.2.1 hd2 (s t x) (s' t x)
      have hV1 := (hpos t ht x hxcl).2.1.ne'; have hV2 := (hpos t ht x hxcl).2.2.1.ne'
      have hV1nn := (hpos t ht x hxcl).2.1.le; have hV2nn := (hpos t ht x hxcl).2.2.1.le
      have hhj := hhj_sbpi t ht x hx
      have hm_n : ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x) ^ 2) = (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 := by
        rw [hm_eq t ht x hx, norm_smul, Real.norm_of_nonneg hV1nn, mul_pow]
        field_simp [hV1]
      have hs_n : |s t x| ^ 2 / (2 * V₂ (ρ t x) ^ 2) = (1 / 2 : ℝ) * |φ t x| ^ 2 := by
        rw [hs_eq t ht x hx, abs_mul, abs_of_nonneg hV2nn, mul_pow]
        field_simp [hV2]
      have hm_i : ⟪(1 / V₁ (ρ t x)) • m t x, m' t x - m t x⟫_ℝ =
          ⟪m' t x - m t x, gradient (φ t) x⟫_ℝ := by
        rw [hm_eq t ht x hx, smul_smul, one_div_mul_cancel hV1, one_smul, real_inner_comm]
      have hs_i : (s t x / V₂ (ρ t x)) * (s' t x - s t x) = (s' t x - s t x) * φ t x := by
        rw [hs_eq t ht x hx, mul_div_cancel_left₀ _ hV2, mul_comm]
      have hsub := add_le_add h1 h2
      rw [hm_n, hs_n, hm_i, hs_i] at hsub
      have h0 : (deriv (fun u ↦ φ u x) t + varFI (ρ t) x) * (ρ' t x - ρ t x) =
          -((1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 * deriv V₁ (ρ t x) * (ρ' t x - ρ t x) +
            (1 / 2 : ℝ) * |φ t x| ^ 2 * deriv V₂ (ρ t x) * (ρ' t x - ρ t x)) := by
        linear_combination (ρ' t x - ρ t x) * hhj
      dsimp only [Ck, Ck', Dlin]; linarith
    have hibp_diff := scalarKKTLagrangian_ibp hΩm hΩb hD hT
      (ρ := fun t x ↦ ρ' t x - ρ t x) (m := fun t x ↦ m' t x - m t x)
      (s := fun t x ↦ s' t x - s t x)
      (show ContDiff ℝ 1 (Function.uncurry fun t x ↦ ρ' t x - ρ t x) from hρ'1.sub hρ1)
      (show ContDiff ℝ 1 (Function.uncurry fun t x ↦ m' t x - m t x) from hm'_cd.sub hm_cd)
      (show ContDiff ℝ 1 (Function.uncurry fun t x ↦ s' t x - s t x) from hs'_cd.sub hs_cd)
      hφ
      (fun t ht x hx ↦ by rw [inner_sub_left, hbc' t ht x hx, hbc t ht x hx, sub_zero])
      (fun x hx ↦ by rw [hinit' x hx, hinit x hx, sub_self])
      (fun _ _ ↦ rfl)
    have hdiv_zero : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        φ t x * (deriv (fun u ↦ ρ' u x - ρ u x) t +
          fderivDivergence (fun y ↦ m' t y - m t y) x - (s' t x - s t x))) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_).trans
          intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hT.le] at ht
      have hd_sub : deriv (fun u ↦ ρ' u x - ρ u x) t =
          deriv (fun u ↦ ρ' u x) t - deriv (fun u ↦ ρ u x) t :=
        ((hasDerivAt_uncurry_time_kkt hρ'1 t x).sub
          (hasDerivAt_uncurry_time_kkt hρ1 t x)).deriv.trans
          (by rw [(hasDerivAt_uncurry_time_kkt hρ'1 t x).deriv,
            (hasDerivAt_uncurry_time_kkt hρ1 t x).deriv])
      have hdiv_sub : fderivDivergence (fun y ↦ m' t y - m t y) x =
          fderivDivergence (m' t) x - fderivDivergence (m t) x := by
        have h := fderivDivergence_add_smul_kkt
          ((contDiff_slice_snd_kkt hm'_cd t).differentiable one_ne_zero x)
          ((contDiff_slice_snd_kkt hm_cd t).differentiable one_ne_zero x) (-1)
        simpa [sub_eq_add_neg, neg_one_smul] using h
      dsimp only; rw [hd_sub, hdiv_sub]
      linear_combination φ t x * (hpde' t ht x hx - hpde t ht x hx)
    rw [hdiv_zero] at hibp_diff
    have hge_le := hconv_GE ρ' ⟨m', s', hadm_alt⟩
    have hterm_id : ∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * (ρ' T x - ρ T x) =
        - ∫ x in Ω, (φ T x * (ρ' T x - ρ T x) - φ 0 x * (0 : ℝ)) := by
      rw [← integral_neg]; refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
      rw [hterm_sbpi x hx]; ring
    have hDlin_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Dlin t x) =
        -(∫ x in Ω, (varG (ρ T) x + β * varE (ρ T) x) * (ρ' T x - ρ T x)) +
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, varFI (ρ t) x * (ρ' t x - ρ t x) := by
      let D1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
        deriv (fun u ↦ φ u x) t * (ρ' t x - ρ t x) + ⟪m' t x - m t x, gradient (φ t) x⟫_ℝ +
          (s' t x - s t x) * φ t x
      let D2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ varFI (ρ t) x * (ρ' t x - ρ t x)
      have hD1c : ContinuousOn (Function.uncurry D1) K :=
        (((continuous_deriv_time_kkt hφ).mul (hρ'_cd.continuous.sub hρ_cd.continuous)).add
          ((hm'_cd.continuous.sub hm_cd.continuous).inner (continuous_space_gradient_kkt hφ))).add
          ((hs'_cd.continuous.sub hs_cd.continuous).mul hφ.continuous) |>.continuousOn
      have hD2c : ContinuousOn (Function.uncurry D2) K :=
        hvarFI_cont.mul (hρ'_cd.continuous.sub hρ_cd.continuous).continuousOn
      have hsplit : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Dlin t x) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, D1 t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, D2 t x := by
        rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD1c)
          (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD2c)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hD1c ht))
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hD2c ht))]
        exact setIntegral_congr_fun hΩm fun x _ ↦ by dsimp only [Dlin, D1, D2]; ring
      dsimp only [D1, D2] at hsplit; rw [hsplit, hterm_id]; linarith
    have hck_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck t x) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Dlin t x) ≤ ∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck' t x := by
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
    have hfish : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Cf t x) = ∫ t in (0 : ℝ)..T,
        (β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) :=
      intervalIntegral.integral_congr fun t ht ↦
        hfisher_eq ρ hρ_cd (fun s hs x hx ↦ ⟨(hpos s hs x hx).1, (hpos s hs x hx).2.2.2⟩) t
          (Set.uIcc_of_le hT.le ▸ ht)
    have hfish' : (∫ t in (0 : ℝ)..T, ∫ x in Ω, Cf' t x) = ∫ t in (0 : ℝ)..T,
        (β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t) (gradient (varE (ρ' t))) (varE (ρ' t)) :=
      intervalIntegral.integral_congr fun t ht ↦
        hfisher_eq ρ' hρ'_cd (fun s hs x hx ↦ ⟨(hpos' s hs x hx).1, (hpos' s hs x hx).2.2.2⟩) t
          (Set.uIcc_of_le hT.le ▸ ht)
    have hi_cf := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCf_c
    have hi_cf' := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCf'_c
    have hi_fsh : IntervalIntegrable (fun t ↦
        (β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)))
        volume 0 T :=
      hi_cf.congr fun t ht ↦
        hfisher_eq ρ hρ_cd (fun s hs x hx ↦ ⟨(hpos s hs x hx).1, (hpos s hs x hx).2.2.2⟩) t
          (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
            (Set.Ioc_subset_Icc_self ht))
    have hi_fsh' : IntervalIntegrable (fun t ↦
        (β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t) (gradient (varE (ρ' t))) (varE (ρ' t)))
        volume 0 T :=
      hi_cf'.congr fun t ht ↦
        hfisher_eq ρ' hρ'_cd (fun s hs x hx ↦ ⟨(hpos' s hs x hx).1, (hpos' s hs x hx).2.2.2⟩) t
          (Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hT.le) (Set.right_mem_Icc.mpr hT.le)
            (Set.Ioc_subset_Icc_self ht))
    have hD2c' : ContinuousOn (Function.uncurry fun t x ↦ varFI (ρ t) x * (ρ' t x - ρ t x)) K :=
      hvarFI_cont.mul (hρ'_cd.continuous.sub hρ_cd.continuous).continuousOn
    have hfi_var : IntervalIntegrable (fun t ↦
        - ∫ x in Ω, varFI (ρ t) x * (ρ' t x - ρ t x)) volume 0 T :=
      (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hD2c').neg
    have hfi_int : - ∫ t in (0 : ℝ)..T, ∫ x in Ω, varFI (ρ t) x * (ρ' t x - ρ t x) ≤
        (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t)
            (gradient (varE (ρ' t))) (varE (ρ' t)) - F_pot (ρ' t))) -
          (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t)
            (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t))) := by
      rw [← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub (hi_fsh'.sub (hF_int ρ' m' s' hadm_alt))
          (hi_fsh.sub (hF_int ρ m s hadm_base))]
      exact intervalIntegral.integral_mono_on hT.le hfi_var
        ((hi_fsh'.sub (hF_int ρ' m' s' hadm_alt)).sub (hi_fsh.sub (hF_int ρ m s hadm_base)))
        (hconv_FI ρ' ⟨m', s', hadm_alt⟩)
    have hobj : scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ m s =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck t x) +
          (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t)
            (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t))) +
          (G_term (ρ T) + β * E_ener (ρ T)) - β * E_ener ρ₀ := by
      rw [scalarMFCMomentumObj_apply,
        show (∫ t in (0 : ℝ)..T, ∫ x in Ω, (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) +
            |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
            β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
            (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x))) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, Cf t x by
        rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCk_c)
          hi_cf]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCk_c ht))
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCf_c ht))]
        exact setIntegral_congr_fun hΩm fun x _ ↦ by dsimp only [Ck, Cf]; ring,
        hfish, intervalIntegral.integral_sub hi_fsh (hF_int ρ m s hadm_base)]
      ring
    have hobj' : scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot G_term varE T β ρ₀ ρ' m' s' =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck' t x) +
          (∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ' t)
            (gradient (varE (ρ' t))) (varE (ρ' t)) - F_pot (ρ' t))) +
          (G_term (ρ' T) + β * E_ener (ρ' T)) - β * E_ener ρ₀ := by
      rw [scalarMFCMomentumObj_apply,
        show (∫ t in (0 : ℝ)..T, ∫ x in Ω, (‖m' t x‖ ^ 2 / (2 * V₁ (ρ' t x)) +
            |s' t x| ^ 2 / (2 * V₂ (ρ' t x)) +
            β ^ 2 * ‖gradient (ρ' t) x‖ ^ 2 / (2 * V₃ (ρ' t x)) +
            (β ^ 2 / 2) * (varE (ρ' t) x) ^ 2 * V₂ (ρ' t x))) =
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, Ck' t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, Cf' t x by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hCk'_c) hi_cf']
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCk'_c ht))
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hCf'_c ht))]
        exact setIntegral_congr_fun hΩm fun x _ ↦ by dsimp only [Ck', Cf']; ring,
        hfish', intervalIntegral.integral_sub hi_fsh' (hF_int ρ' m' s' hadm_alt)]
      ring
    linarith
  refine ⟨hmin, le_antisymm ?_ ?_⟩
  · rw [scalarMFCMomentumInf_apply]
    refine le_trans (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm_base)]
  · rw [scalarMFCMomentumInf_apply]
    refine le_iInf fun ρ' ↦ le_iInf fun m' ↦ le_iInf fun s' ↦ ?_
    by_cases hadm' : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ' m' s'
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm'), EReal.coe_le_coe_iff]
      exact hmin ρ' m' s' hadm'
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm' h)]; exact le_top

end ScalarKKTSystem

end Papers.arxiv_2306_06287
end
end
