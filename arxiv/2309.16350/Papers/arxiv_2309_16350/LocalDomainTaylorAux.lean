module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalDomainHolder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Bounded-Domain Local Intrinsic Hölder Structural Theory (`InDomainLocalIntrinsicHolder`)

Proves foundational analytic properties directly for the literal bounded-subdomain local spaces
`InDomainLocalIntrinsicHolder` (`def:intrinsic_alpha_Holder_local`, `def:C_alpha_spaces_local`):
continuity (`continuousOn_of_inDomainLocalIntrinsicHolder`), congruence
(`inDomainLocalIntrinsicHolder_congrOn`, `domainIntrinsicHolderSeminorm_congrOn`,
`domainInhomogeneousNorm_congrOn`), zero and linear combination bounds
(`inDomainLocalIntrinsicHolder_zero`, `inDomainLocalIntrinsicHolder_lincomb`,
`inDomainLocalIntrinsicHolder_lincomb_finset`), Remark `15` monotonicity
(`inDomainLocalIntrinsicHolder_mono`, `domainInhomogeneousNorm_mono`), and derivative-step /
multi-index iteration lemmas used in `LocalDomainTaylor.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Continuity, Congruence, Linearity, and Monotonicity for Bounded-Domain Spaces -/

/-- Around any point $w \in \Omega$, there is an open precompact ball-neighborhood
$U \in \mathrm{IsBoundedDomainSubset}\ B\ \Omega$. -/
theorem exists_ball_boundedDomainSubset (B : BlockDrift d)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {w : KolmogorovGroup B.toCLM} (hw : w ∈ Ω) :
    ∃ U : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω U ∧ w ∈ U := by
  let e := homeomorphProdKolmogorovGroup B.toCLM
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (e.isOpenMap Ω hΩ) (e w) ⟨w, hw, rfl⟩
  let B₀ : Set (ℝ × (VecSpace d × VecSpace d)) := Metric.ball (e w) (r / 2)
  let U : Set (KolmogorovGroup B.toCLM) := e ⁻¹' B₀
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_conn : IsConnected B₀ :=
    (convex_ball (e w) (r / 2)).isConnected (Metric.nonempty_ball.mpr (by positivity))
  have hU_open : IsOpen U := hB₀_open.preimage e.continuous
  have hU_conn : IsConnected U := by
    have heq : U = e.symm '' B₀ := by
      ext z; constructor
      · intro hz; exact ⟨e z, hz, e.symm_apply_apply z⟩
      · rintro ⟨w, hw, rfl⟩; simpa [U] using hw
    rw [heq]; exact hB₀_conn.image e.symm e.symm.continuous.continuousOn
  have hcl_eq : closure U = e ⁻¹' closure B₀ := (e.preimage_closure B₀).symm
  have hcl_B₀ : closure B₀ ⊆ Metric.closedBall (e w) (r / 2) :=
    Metric.closure_ball_subset_closedBall
  have hcl_comp : IsCompact (closure U) := by
    rw [hcl_eq]
    have hcomp : IsCompact (closure B₀) :=
      (isCompact_closedBall (e w) (r / 2)).of_isClosed_subset isClosed_closure hcl_B₀
    exact (e.symm.isCompact_image (s := closure B₀)).mpr hcomp |>.of_isClosed_subset
      (e.isClosed_preimage.mpr isClosed_closure) (by
        intro z hz; exact ⟨e z, hz, e.symm_apply_apply z⟩)
  have hcl_sub : closure U ⊆ Ω := fun z hz ↦ by
    rw [hcl_eq] at hz
    have hmem : e z ∈ Metric.ball (e w) r :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hcl_B₀ hz)).trans_lt (half_lt_self hr))
    obtain ⟨q, hq, hqe⟩ := hr_ball hmem
    rwa [e.injective hqe] at hq
  exact ⟨U, (isBoundedDomainSubset_def B Ω U).mpr ⟨hU_open, hU_conn, hcl_comp, hcl_sub⟩,
    by simp [U, B₀, hr]⟩

/-- Every $u \in C^\alpha_{\mathrm{dom}}(\Omega)$ is jointly continuous on $\Omega$. -/
theorem continuousOn_of_inDomainLocalIntrinsicHolder {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    ContinuousOn u Ω := by
  intro w hw
  obtain ⟨U, hU, hwU⟩ := exists_ball_boundedDomainSubset B hΩ hw
  obtain ⟨hU_open, _, hU_comp, hU_sub⟩ := (isBoundedDomainSubset_def B Ω U).mp hU
  have huU := inDomainLocalIntrinsicHolder_restrict hΩ hU_comp hU_sub hu
  have hcontU := continuousOn_of_inLocalIntrinsicHolder hB hU_open hθ hα huU
  exact (hcontU.continuousAt (hU_open.mem_nhds hwU)).continuousWithinAt

private abbrev DomFlowQuots (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Set ℝ :=
  {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω (closure Ω₀) ∧
    r = |u (flow τ z) - u z| / |τ| ^ e}

private lemma domFlowQuots_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup (DomFlowQuots B Ω Ω₀ flow e u) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)

private abbrev DomHY (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if a ≤ θ then InDomainLocalYHolder B Ω θ a u
  else (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
    InDomainLocalIntrinsicHolder B Ω θ (a - θ) (YBDeriv B u)

private abbrev DomHZ (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if a ≤ 1 then ∀ i : Fin d, InDomainLocalZHolder B Ω i a u
  else (∀ (i : Fin d), ∀ z ∈ Ω,
      DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
    ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (a - 1) (ZBiDeriv B i u)

private abbrev DomSY (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a u
  else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - θ) (YBDeriv B u)

private abbrev DomNY (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a u
  else domainInhomogeneousNorm B Ω Ω₀ θ (a - θ) (YBDeriv B u)

private abbrev DomSZ (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  ∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a u
    else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i u)

private abbrev DomNZ (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ a : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  ∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a u
    else domainInhomogeneousNorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i u)

private lemma domSplitY_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ DomSY B Ω Ω₀ θ α u ∧ 0 ≤ DomNY B Ω Ω₀ θ α u := by
  by_cases h : α ≤ θ <;> simp only [DomSY, DomNY, h, ↓reduceIte]
  · exact ⟨domainYHolderSeminorm_nonneg _ _ _ _ _ _, domainYHolderSeminorm_nonneg _ _ _ _ _ _⟩
  · exact ⟨domainIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _,
      domainInhomogeneousNorm_nonneg _ _ _ _ _ _⟩

private lemma domSplitZ_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ DomSZ B Ω Ω₀ θ α u ∧ 0 ≤ DomNZ B Ω Ω₀ θ α u := by
  by_cases h : α ≤ 1 <;> simp only [DomSZ, DomNZ, h, ↓reduceIte]
  · exact ⟨Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _,
      Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _⟩
  · exact ⟨Finset.sum_nonneg fun _ _ ↦ domainIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _,
      Finset.sum_nonneg fun _ _ ↦ domainInhomogeneousNorm_nonneg _ _ _ _ _ _⟩

private lemma domSupAbs_nonneg {B : BlockDrift d} (Ω₀ : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup ((fun z ↦ |u z|) '' Ω₀) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

private lemma dom_ceil_sub_lt {m c α : ℝ} (hm : 0 < m) (hc : m ≤ c) (hα : c < α) :
    Nat.ceil ((α - c) / m) < Nat.ceil (α / m) := by
  have h1 : (α - c) / m ≤ α / m - 1 := by
    rw [div_sub_one hm.ne', div_le_div_iff_of_pos_right hm]; linarith
  by_contra hle; push Not at hle
  have h2 : (Nat.ceil (α / m) : ℝ) ≤ (Nat.ceil ((α - c) / m) : ℝ) := Nat.cast_le.mpr hle
  linarith [Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hα) hm).le, Nat.le_ceil (α / m)]

/-- Strong induction principle matching the recursive branching of `InDomainLocalIntrinsicHolder`.
-/
theorem dom_split_induction (B : BlockDrift d) (θ : ℝ) (hθ0 : 0 < θ)
    (P : ℝ → (KolmogorovGroup B.toCLM → ℝ) → Prop)
    (hstep : ∀ α u, 0 < α → (θ < α → P (α - θ) (YBDeriv B u)) →
      (1 < α → ∀ i : Fin d, P (α - 1) (ZBiDeriv B i u)) → P α u) :
    ∀ α u, 0 < α → P α u := by
  have hm : 0 < min 1 θ := lt_min zero_lt_one hθ0
  have hN : ∀ n : ℕ, ∀ α u, 0 < α → Nat.ceil (α / min 1 θ) ≤ n → P α u := by
    intro n; induction n with
    | zero =>
      intro α u hα hn
      exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα hm)) hn) (Nat.lt_irrefl 0)
    | succ n ih =>
      intro α u hα hn
      exact hstep α u hα
        (fun hθα ↦ ih (α - θ) (YBDeriv B u) (sub_pos.mpr hθα)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (dom_ceil_sub_lt hm (min_le_right 1 θ) hθα) hn)))
        (fun h1α i ↦ ih (α - 1) (ZBiDeriv B i u) (sub_pos.mpr h1α)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (dom_ceil_sub_lt hm (min_le_left 1 θ) h1α) hn)))
  exact fun α u hα ↦ hN (Nat.ceil (α / min 1 θ)) α u hα le_rfl

private lemma domFlow_deriv0_eqOn {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hflow : ∀ z ∈ Ω, ∀ τ, |τ| < exitRadius B Ω z → flow τ z ∈ Ω)
    {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    Set.EqOn (fun z ↦ deriv (fun τ ↦ f (flow τ z)) 0)
      (fun z ↦ deriv (fun τ ↦ g (flow τ z)) 0) Ω ∧
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0 ↔
        DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) := by
  have heq : ∀ z ∈ Ω, (fun τ ↦ f (flow τ z)) =ᶠ[nhds 0] (fun τ ↦ g (flow τ z)) := fun z hz ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (exitRadius_pos hΩ hz)) fun τ hτ ↦
      hfg (hflow z hz τ (by simpa [Real.dist_eq] using hτ))
  exact ⟨fun z hz ↦ (heq z hz).deriv_eq, fun z hz ↦ (heq z hz).differentiableAt_iff⟩

private lemma domFlowQuots_eq_of_eqOn {B : BlockDrift d} {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hflow : ∀ z ∈ closure Ω₀, ∀ τ : ℝ, |τ| < domainExitRadius B Ω (closure Ω₀) → flow τ z ∈ Ω)
    (hΩ₀sub : Ω₀ ⊆ Ω) (e : ℝ) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    DomFlowQuots B Ω Ω₀ flow e f = DomFlowQuots B Ω Ω₀ flow e g := by
  ext r
  constructor <;> rintro ⟨z, hz, τ, h0, hlt, rfl⟩ <;> refine ⟨z, hz, τ, h0, hlt, ?_⟩
  · rw [hfg (hflow z (subset_closure hz) τ hlt), hfg (hΩ₀sub hz)]
  · rw [← hfg (hflow z (subset_closure hz) τ hlt), ← hfg (hΩ₀sub hz)]

private lemma domain_congrOn_aux {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hΩ₀sub : Ω₀ ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    (InDomainLocalIntrinsicHolder B Ω θ α f ↔ InDomainLocalIntrinsicHolder B Ω θ α g) ∧
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ α f = domainIntrinsicHolderSeminorm B Ω Ω₀ θ α g ∧
      domainInhomogeneousNorm B Ω Ω₀ θ α f = domainInhomogeneousNorm B Ω Ω₀ θ α g := by
  have himg : ∀ u v : KolmogorovGroup B.toCLM → ℝ, Set.EqOn u v Ω →
      (fun z ↦ |u z|) '' Ω₀ = (fun z ↦ |v z|) '' Ω₀ := fun u v huv ↦ by
    ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [← huv (hΩ₀sub hz), h]⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by rw [huv (hΩ₀sub hz), h]⟩⟩
  refine dom_split_induction B θ hθ
    (fun a u ↦ ∀ v, Set.EqOn u v Ω →
      (InDomainLocalIntrinsicHolder B Ω θ a u ↔ InDomainLocalIntrinsicHolder B Ω θ a v) ∧
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ a u = domainIntrinsicHolderSeminorm B Ω Ω₀ θ a v ∧
      domainInhomogeneousNorm B Ω Ω₀ θ a u = domainInhomogeneousNorm B Ω Ω₀ θ a v)
    (fun a u ha ihY ihZ v huv ↦ ?_) α f hα g hfg
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha,
    inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha,
    domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ ha,
    domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ ha,
    domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ ha,
    domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ ha, himg u v huv]
  have hY : (DomHY B Ω θ a u ↔ DomHY B Ω θ a v) ∧
      DomSY B Ω Ω₀ θ a u = DomSY B Ω Ω₀ θ a v ∧ DomNY B Ω Ω₀ θ a u = DomNY B Ω Ω₀ θ a v := by
    by_cases haθ : a ≤ θ
    · have hs : ∀ Ω' : Set (KolmogorovGroup B.toCLM), Ω' ⊆ Ω →
          DomFlowQuots B Ω Ω' (expYB B) (a / θ) u =
            DomFlowQuots B Ω Ω' (expYB B) (a / θ) v := fun Ω' hΩ' ↦
        domFlowQuots_eq_of_eqOn
          (fun _ hz _ hτ ↦ expYB_mem_of_lt_domainExitRadius hz hτ) hΩ' (a / θ) huv
      simp only [DomHY, DomSY, DomNY, haθ, ↓reduceIte, inDomainLocalYHolder_def,
        domainYHolderSeminorm_def]
      exact ⟨forall_congr' fun Ω' ↦ imp_congr_right fun hΩ' ↦
          iff_of_eq (congrArg BddAbove (hs Ω' hΩ'.subset)),
        congrArg sSup (hs Ω₀ hΩ₀sub), congrArg sSup (hs Ω₀ hΩ₀sub)⟩
    · obtain ⟨hYe, hYd⟩ := domFlow_deriv0_eqOn hΩ
        (fun _ _ _ hτ ↦ expYB_mem_of_lt_exitRadius hτ) huv
      obtain ⟨i1, i2, i3⟩ := ihY (lt_of_not_ge haθ) (YBDeriv B v) fun z hz ↦ by
        rw [YBDeriv_def, YBDeriv_def]; exact hYe hz
      simp only [DomHY, DomSY, DomNY, haθ, ↓reduceIte]
      exact ⟨and_congr (forall₂_congr hYd) i1, i2, i3⟩
  have hZ : (DomHZ B Ω θ a u ↔ DomHZ B Ω θ a v) ∧
      DomSZ B Ω Ω₀ θ a u = DomSZ B Ω Ω₀ θ a v ∧ DomNZ B Ω Ω₀ θ a u = DomNZ B Ω Ω₀ θ a v := by
    by_cases ha1 : a ≤ 1
    · have hz : ∀ i : Fin d, (InDomainLocalZHolder B Ω i a u ↔ InDomainLocalZHolder B Ω i a v) ∧
          domainZHolderSeminorm B Ω Ω₀ i a u = domainZHolderSeminorm B Ω Ω₀ i a v := fun i ↦ by
        have hs : ∀ Ω' : Set (KolmogorovGroup B.toCLM), Ω' ⊆ Ω →
            DomFlowQuots B Ω Ω' (expZB B (coordBasis i)) a u =
              DomFlowQuots B Ω Ω' (expZB B (coordBasis i)) a v := fun Ω' hΩ' ↦
          domFlowQuots_eq_of_eqOn
            (fun _ hz _ hτ ↦ expZB_mem_of_lt_domainExitRadius hz i hτ) hΩ' a huv
        simp only [inDomainLocalZHolder_def, domainZHolderSeminorm_def]
        exact ⟨forall_congr' fun Ω' ↦ imp_congr_right fun hΩ' ↦
            iff_of_eq (congrArg BddAbove (hs Ω' hΩ'.subset)),
          congrArg sSup (hs Ω₀ hΩ₀sub)⟩
      simp only [DomHZ, DomSZ, DomNZ, ha1, ↓reduceIte]
      exact ⟨forall_congr' fun i ↦ (hz i).1,
        Finset.sum_congr rfl fun i _ ↦ (hz i).2, Finset.sum_congr rfl fun i _ ↦ (hz i).2⟩
    · have hZd := fun i ↦ domFlow_deriv0_eqOn hΩ
        (fun _ _ _ hτ ↦ expZB_mem_of_lt_exitRadius i hτ) huv
      have iZ := fun i ↦ ihZ (lt_of_not_ge ha1) i (ZBiDeriv B i v) fun z hz ↦ by
        rw [ZBiDeriv_apply, ZBDeriv_def, ZBiDeriv_apply, ZBDeriv_def]; exact (hZd i).1 hz
      simp only [DomHZ, DomSZ, DomNZ, ha1, ↓reduceIte]
      exact ⟨and_congr (forall_congr' fun i ↦ forall₂_congr (hZd i).2)
          (forall_congr' fun i ↦ (iZ i).1),
        Finset.sum_congr rfl fun i _ ↦ (iZ i).2.1, Finset.sum_congr rfl fun i _ ↦ (iZ i).2.2⟩
  exact ⟨and_congr hY.1 hZ.1, congrArg₂ (· + ·) hY.2.1 hZ.2.1,
    congrArg _ (congrArg₂ (· + ·) hY.2.2 hZ.2.2)⟩

/-- Congruence on `Ω` for `InDomainLocalIntrinsicHolder`. -/
theorem inDomainLocalIntrinsicHolder_congrOn {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ}
    {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    InDomainLocalIntrinsicHolder B Ω θ α f ↔ InDomainLocalIntrinsicHolder B Ω θ α g := by
  by_cases h : 0 < θ ∧ 0 < α
  · exact (domain_congrOn_aux hΩ (Set.empty_subset Ω) h.1 h.2 hfg).1
  · exact iff_of_false (fun hu ↦ h (inDomainLocalIntrinsicHolder_pos hu))
      (fun hu ↦ h (inDomainLocalIntrinsicHolder_pos hu))

/-- Congruence on `Ω` for `domainIntrinsicHolderSeminorm` when `Ω₀ ⊆ Ω`. -/
theorem domainIntrinsicHolderSeminorm_congrOn {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hΩ₀sub : Ω₀ ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α f = domainIntrinsicHolderSeminorm B Ω Ω₀ θ α g :=
  (domain_congrOn_aux hΩ hΩ₀sub hθ hα hfg).2.1

/-- Congruence on `Ω` for `domainInhomogeneousNorm` when `Ω₀ ⊆ Ω`. -/
theorem domainInhomogeneousNorm_congrOn {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hΩ₀sub : Ω₀ ⊆ Ω) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) {f g : KolmogorovGroup B.toCLM → ℝ} (hfg : Set.EqOn f g Ω) :
    domainInhomogeneousNorm B Ω Ω₀ θ α f = domainInhomogeneousNorm B Ω Ω₀ θ α g :=
  (domain_congrOn_aux hΩ hΩ₀sub hθ hα hfg).2.2

/-- The zero function lies in `InDomainLocalIntrinsicHolder` with vanishing seminorm and norm. -/
theorem inDomainLocalIntrinsicHolder_zero (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    InDomainLocalIntrinsicHolder B Ω θ α 0 ∧
      ∀ Ω₀, domainIntrinsicHolderSeminorm B Ω Ω₀ θ α 0 = 0 ∧
        domainInhomogeneousNorm B Ω Ω₀ θ α 0 = 0 := by
  have hz0 : ∀ (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e : ℝ)
      (Ω₀ : Set (KolmogorovGroup B.toCLM)),
      BddAbove (DomFlowQuots B Ω Ω₀ flow e 0) ∧ sSup (DomFlowQuots B Ω Ω₀ flow e 0) = 0 := by
    intro flow e Ω₀
    have hsub : DomFlowQuots B Ω Ω₀ flow e 0 ⊆ {0} := by
      rintro r ⟨_, _, _, _, _, rfl⟩; simp
    exact ⟨⟨0, fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hsub hr)]⟩,
      le_antisymm (Real.sSup_le (fun r hr ↦ by rw [Set.mem_singleton_iff.mp (hsub hr)]) le_rfl)
        (domFlowQuots_nonneg B Ω Ω₀ flow e 0)⟩
  have hsup0 : ∀ Ω₀ : Set (KolmogorovGroup B.toCLM), sSup ((fun z ↦ |(0 : ℝ)|) '' Ω₀) = 0 :=
    fun Ω₀ ↦ le_antisymm (Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; simp) le_rfl)
      (domSupAbs_nonneg Ω₀ 0)
  refine dom_split_induction B θ hθ
    (fun a u ↦ u = 0 → InDomainLocalIntrinsicHolder B Ω θ a 0 ∧
      ∀ Ω₀, domainIntrinsicHolderSeminorm B Ω Ω₀ θ a 0 = 0 ∧
        domainInhomogeneousNorm B Ω Ω₀ θ a 0 = 0)
    (fun a u ha ihY ihZ hu ↦ ?_) α 0 hα rfl
  subst hu
  have hy0 : YBDeriv B 0 = 0 := funext fun z ↦ by
    rw [YBDeriv_def]; change deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0; simp
  have hz0_eq : ∀ i : Fin d, ZBiDeriv B i 0 = 0 := fun i ↦ funext fun z ↦ by
    rw [ZBiDeriv_apply, ZBDeriv_def]; change deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0; simp
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha]
  refine ⟨⟨?_, ?_⟩, fun Ω₀ ↦ ?_⟩
  · by_cases haθ : a ≤ θ <;> simp only [haθ, ↓reduceIte]
    · rw [inDomainLocalYHolder_def]; intro Ω₀ _; exact (hz0 _ _ Ω₀).1
    · refine ⟨fun z _ ↦ differentiableAt_const 0, ?_⟩
      rw [hy0]; exact (ihY (lt_of_not_ge haθ) hy0).1
  · by_cases ha1 : a ≤ 1 <;> simp only [ha1, ↓reduceIte]
    · simp only [inDomainLocalZHolder_def]; intro i Ω₀ _; exact (hz0 _ _ Ω₀).1
    · refine ⟨fun i z _ ↦ differentiableAt_const 0, fun i ↦ ?_⟩
      rw [hz0_eq i]; exact (ihZ (lt_of_not_ge ha1) i (hz0_eq i)).1
  · rw [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ ha,
      domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ ha,
      show sSup ((fun z ↦ |(0 : KolmogorovGroup B.toCLM → ℝ) z|) '' Ω₀) = 0 by simpa using hsup0 Ω₀]
    have hY_s : (if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a 0
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - θ) (YBDeriv B 0)) = 0 ∧
      (if a ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ a 0
        else domainInhomogeneousNorm B Ω Ω₀ θ (a - θ) (YBDeriv B 0)) = 0 := by
      by_cases haθ : a ≤ θ <;> simp only [haθ, ↓reduceIte]
      · simp only [domainYHolderSeminorm_def]; exact ⟨(hz0 _ _ Ω₀).2, (hz0 _ _ Ω₀).2⟩
      · rw [hy0]; exact (ihY (lt_of_not_ge haθ) hy0).2 Ω₀
    have hZ_s : (∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a 0
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i 0)) = 0 ∧
      (∑ i : Fin d, if a ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i a 0
        else domainInhomogeneousNorm B Ω Ω₀ θ (a - 1) (ZBiDeriv B i 0)) = 0 := by
      by_cases ha1 : a ≤ 1 <;> simp only [ha1, ↓reduceIte]
      · simp only [domainZHolderSeminorm_def]
        exact ⟨Finset.sum_eq_zero fun i _ ↦ (hz0 _ _ Ω₀).2,
          Finset.sum_eq_zero fun i _ ↦ (hz0 _ _ Ω₀).2⟩
      · exact ⟨Finset.sum_eq_zero fun i _ ↦ by
            rw [hz0_eq i]; exact ((ihZ (lt_of_not_ge ha1) i (hz0_eq i)).2 Ω₀).1,
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hz0_eq i]; exact ((ihZ (lt_of_not_ge ha1) i (hz0_eq i)).2 Ω₀).2⟩
    constructor <;> linarith [hY_s.1, hY_s.2, hZ_s.1, hZ_s.2]

private lemma domFlow_lincomb {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (e c₁ c₂ : ℝ)
    {f g : KolmogorovGroup B.toCLM → ℝ}
    (hf : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow e f))
    (hg : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow e g)) :
    (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow e (c₁ • f + c₂ • g))) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        sSup (DomFlowQuots B Ω Ω₀ flow e (c₁ • f + c₂ • g)) ≤
          |c₁| * sSup (DomFlowQuots B Ω Ω₀ flow e f) +
            |c₂| * sSup (DomFlowQuots B Ω Ω₀ flow e g) := by
  have hb : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      BddAbove (DomFlowQuots B Ω Ω₀ flow e (c₁ • f + c₂ • g)) ∧
        sSup (DomFlowQuots B Ω Ω₀ flow e (c₁ • f + c₂ • g)) ≤
          |c₁| * sSup (DomFlowQuots B Ω Ω₀ flow e f) +
            |c₂| * sSup (DomFlowQuots B Ω Ω₀ flow e g) := by
    intro Ω₀ hΩ₀
    let M := |c₁| * sSup (DomFlowQuots B Ω Ω₀ flow e f) +
      |c₂| * sSup (DomFlowQuots B Ω Ω₀ flow e g)
    have hM : ∀ r ∈ DomFlowQuots B Ω Ω₀ flow e (c₁ • f + c₂ • g), r ≤ M := by
      rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
      refine (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mpr ?_
      have hbf := (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mp
        (le_csSup (hf Ω₀ hΩ₀) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
      have hbg := (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 e)).mp
        (le_csSup (hg Ω₀ hΩ₀) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
      have hsp : (c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z =
          c₁ * (f (flow τ z) - f z) + c₂ * (g (flow τ z) - g z) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have htri : |(c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z| ≤
          |c₁| * |f (flow τ z) - f z| + |c₂| * |g (flow τ z) - g z| := by
        rw [hsp]; simpa [abs_mul] using
          abs_add_le (c₁ * (f (flow τ z) - f z)) (c₂ * (g (flow τ z) - g z))
      calc |(c₁ • f + c₂ • g) (flow τ z) - (c₁ • f + c₂ • g) z|
        _ ≤ |c₁| * (sSup (DomFlowQuots B Ω Ω₀ flow e f) * |τ| ^ e) +
            |c₂| * (sSup (DomFlowQuots B Ω Ω₀ flow e g) * |τ| ^ e) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hbf (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hbg (abs_nonneg _)))
        _ = M * |τ| ^ e := by dsimp [M]; ring
    exact ⟨⟨M, hM⟩, Real.sSup_le hM (add_nonneg (mul_nonneg (abs_nonneg _)
      (domFlowQuots_nonneg ..)) (mul_nonneg (abs_nonneg _) (domFlowQuots_nonneg ..)))⟩
  exact ⟨fun Ω₀ hΩ₀ ↦ (hb Ω₀ hΩ₀).1, fun Ω₀ hΩ₀ ↦ (hb Ω₀ hΩ₀).2⟩

private lemma dom_deriv0_lincomb {B : BlockDrift d} (Ω : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (c₁ c₂ : ℝ)
    {f g : KolmogorovGroup B.toCLM → ℝ}
    (hf : ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0)
    (hg : ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) :
    (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0) ∧
    Set.EqOn (fun z ↦ deriv (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0)
      (c₁ • (fun z ↦ deriv (fun τ ↦ f (flow τ z)) 0) +
        c₂ • (fun z ↦ deriv (fun τ ↦ g (flow τ z)) 0)) Ω :=
  ⟨fun z hz ↦ ((hf z hz).const_mul c₁).add ((hg z hz).const_mul c₂), fun z hz ↦
    (deriv_fun_add ((hf z hz).const_mul c₁) ((hg z hz).const_mul c₂)).trans
      (congrArg₂ (· + ·) (deriv_const_mul _ (hf z hz)) (deriv_const_mul _ (hg z hz)))⟩

private lemma dom_sum_lincomb {ι : Type*} (s : Finset ι) (c₁ c₂ : ℝ) (f1 f2 f12 : ι → ℝ)
    (h : ∀ i ∈ s, f12 i ≤ |c₁| * f1 i + |c₂| * f2 i) :
    ∑ i ∈ s, f12 i ≤ |c₁| * ∑ i ∈ s, f1 i + |c₂| * ∑ i ∈ s, f2 i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h

/-- Linear-combination stability and triangle inequalities for `InDomainLocalIntrinsicHolder`,
`domainIntrinsicHolderSeminorm`, and `domainInhomogeneousNorm`. -/
theorem inDomainLocalIntrinsicHolder_lincomb {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) {θ α : ℝ} (c₁ c₂ : ℝ) {u v : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ α u)
    (hv : InDomainLocalIntrinsicHolder B Ω θ α v) :
    InDomainLocalIntrinsicHolder B Ω θ α (c₁ • u + c₂ • v) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ α (c₁ • u + c₂ • v) ≤
          |c₁| * domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u +
            |c₂| * domainIntrinsicHolderSeminorm B Ω Ω₀ θ α v) ∧
      (B.NonDegenerate → ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ α (c₁ • u + c₂ • v) ≤
          |c₁| * domainInhomogeneousNorm B Ω Ω₀ θ α u +
            |c₂| * domainInhomogeneousNorm B Ω Ω₀ θ α v) := by
  obtain ⟨hθ0, hα0⟩ := inDomainLocalIntrinsicHolder_pos hu
  refine dom_split_induction B θ hθ0
    (fun a f ↦ ∀ g, InDomainLocalIntrinsicHolder B Ω θ a f →
      InDomainLocalIntrinsicHolder B Ω θ a g →
      InDomainLocalIntrinsicHolder B Ω θ a (c₁ • f + c₂ • g) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
          |c₁| * domainIntrinsicHolderSeminorm B Ω Ω₀ θ a f +
            |c₂| * domainIntrinsicHolderSeminorm B Ω Ω₀ θ a g) ∧
      (B.NonDegenerate → ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
          |c₁| * domainInhomogeneousNorm B Ω Ω₀ θ a f +
            |c₂| * domainInhomogeneousNorm B Ω Ω₀ θ a g))
    (fun a f ha ihY ihZ g hf hg ↦ ?_) α u hα0 v hu hv
  have hf_ori := hf; have hg_ori := hg
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ0 ha] at hf hg ⊢
  have hY : DomHY B Ω θ a (c₁ • f + c₂ • g) ∧ ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      DomSY B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
        |c₁| * DomSY B Ω Ω₀ θ a f + |c₂| * DomSY B Ω Ω₀ θ a g ∧
      (B.NonDegenerate → DomNY B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
        |c₁| * DomNY B Ω Ω₀ θ a f + |c₂| * DomNY B Ω Ω₀ θ a g) := by
    by_cases haθ : a ≤ θ <;> simp only [DomHY, DomSY, DomNY, haθ, ↓reduceIte] at hf hg ⊢
    · have hl := domFlow_lincomb (expYB B) (a / θ) c₁ c₂
        ((inDomainLocalYHolder_def _ _ _ _ _).mp hf.1)
        ((inDomainLocalYHolder_def _ _ _ _ _).mp hg.1)
      exact ⟨(inDomainLocalYHolder_def _ _ _ _ _).mpr hl.1, fun Ω₀ hΩ₀ ↦
        ⟨by simpa only [domainYHolderSeminorm_def] using hl.2 Ω₀ hΩ₀,
         fun _ ↦ by simpa only [domainYHolderSeminorm_def] using hl.2 Ω₀ hΩ₀⟩⟩
    · have haθ' := lt_of_not_ge haθ
      obtain ⟨i1, i2, i3⟩ := ihY haθ' _ hf.1.2 hg.1.2
      obtain ⟨hd, hy_d⟩ := dom_deriv0_lincomb Ω (expYB B) c₁ c₂ hf.1.1 hg.1.1
      have hy_eq' : Set.EqOn (YBDeriv B (c₁ • f + c₂ • g))
          (c₁ • YBDeriv B f + c₂ • YBDeriv B g) Ω := fun z hz ↦ by
        rw [YBDeriv_def]
        simpa only [YBDeriv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy_d hz
      refine ⟨⟨hd, (inDomainLocalIntrinsicHolder_congrOn hΩ hy_eq').mpr i1⟩, fun Ω₀ hΩ₀ ↦
        ⟨(domainIntrinsicHolderSeminorm_congrOn hΩ hΩ₀.subset hθ0 (sub_pos.mpr haθ')
            hy_eq').symm ▸ i2 Ω₀ hΩ₀,
         fun hB ↦ (domainInhomogeneousNorm_congrOn hΩ hΩ₀.subset hθ0 (sub_pos.mpr haθ')
            hy_eq').symm ▸ i3 hB Ω₀ hΩ₀⟩⟩
  have hZ : DomHZ B Ω θ a (c₁ • f + c₂ • g) ∧ ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      DomSZ B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
        |c₁| * DomSZ B Ω Ω₀ θ a f + |c₂| * DomSZ B Ω Ω₀ θ a g ∧
      (B.NonDegenerate → DomNZ B Ω Ω₀ θ a (c₁ • f + c₂ • g) ≤
        |c₁| * DomNZ B Ω Ω₀ θ a f + |c₂| * DomNZ B Ω Ω₀ θ a g) := by
    by_cases ha1 : a ≤ 1 <;> simp only [DomHZ, DomSZ, DomNZ, ha1, ↓reduceIte] at hf hg ⊢
    · have hz := fun i ↦ domFlow_lincomb (expZB B (coordBasis i)) a c₁ c₂
        ((inDomainLocalZHolder_def _ _ _ _ _).mp (hf.2 i))
        ((inDomainLocalZHolder_def _ _ _ _ _).mp (hg.2 i))
      refine ⟨fun i ↦ (inDomainLocalZHolder_def _ _ _ _ _).mpr (hz i).1, fun Ω₀ hΩ₀ ↦
        ⟨dom_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦ ?_,
         fun _ ↦ dom_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦ ?_⟩⟩ <;>
        simpa only [domainZHolderSeminorm_def] using (hz i).2 Ω₀ hΩ₀
    · have ha1' := lt_of_not_ge ha1
      have hdz := fun i ↦
        dom_deriv0_lincomb Ω (expZB B (coordBasis i)) c₁ c₂ (hf.2.1 i) (hg.2.1 i)
      have hz_eq : ∀ i, Set.EqOn (ZBiDeriv B i (c₁ • f + c₂ • g))
          (c₁ • ZBiDeriv B i f + c₂ • ZBiDeriv B i g) Ω := fun i z hz ↦ by
        rw [ZBiDeriv_apply, ZBDeriv_def]
        simpa only [ZBiDeriv_apply, ZBDeriv_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hdz i).2 hz
      have hrec := fun i ↦ ihZ ha1' i _ (hf.2.2 i) (hg.2.2 i)
      refine ⟨⟨fun i ↦ (hdz i).1, fun i ↦ (inDomainLocalIntrinsicHolder_congrOn hΩ (hz_eq i)).mpr
          (hrec i).1⟩, fun Ω₀ hΩ₀ ↦ ⟨dom_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦
            (domainIntrinsicHolderSeminorm_congrOn hΩ hΩ₀.subset hθ0 (sub_pos.mpr ha1')
              (hz_eq i)).symm ▸ (hrec i).2.1 Ω₀ hΩ₀,
        fun hB ↦ dom_sum_lincomb Finset.univ c₁ c₂ _ _ _ fun i _ ↦
          (domainInhomogeneousNorm_congrOn hΩ hΩ₀.subset hθ0 (sub_pos.mpr ha1')
            (hz_eq i)).symm ▸ (hrec i).2.2 hB Ω₀ hΩ₀⟩⟩
  refine ⟨⟨hY.1, hZ.1⟩, fun Ω₀ hΩ₀ ↦ ?_, fun hB Ω₀ hΩ₀ ↦ ?_⟩
  · simp only [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ0 ha]
    linarith [(hY.2 Ω₀ hΩ₀).1, (hZ.2 Ω₀ hΩ₀).1]
  · have hf_cont := continuousOn_of_inDomainLocalIntrinsicHolder hB hΩ hθ0 ha hf_ori
    have hg_cont := continuousOn_of_inDomainLocalIntrinsicHolder hB hΩ hθ0 ha hg_ori
    have hs_le : sSup ((fun z ↦ |(c₁ • f + c₂ • g) z|) '' Ω₀) ≤
        |c₁| * sSup ((fun z ↦ |f z|) '' Ω₀) + |c₂| * sSup ((fun z ↦ |g z|) '' Ω₀) := by
      refine Real.sSup_le (fun _ ⟨z, hz, hz_eq⟩ ↦ ?_) (add_nonneg
        (mul_nonneg (abs_nonneg _) (domSupAbs_nonneg Ω₀ f))
        (mul_nonneg (abs_nonneg _) (domSupAbs_nonneg Ω₀ g)))
      subst hz_eq
      obtain ⟨_, _, hΩ₀_comp, hΩ₀_sub⟩ := (isBoundedDomainSubset_def B Ω Ω₀).mp hΩ₀
      have hfb := (hΩ₀_comp.bddAbove_image (hf_cont.mono hΩ₀_sub).norm).mono
        (Set.image_mono subset_closure)
      have hgb := (hΩ₀_comp.bddAbove_image (hg_cont.mono hΩ₀_sub).norm).mono
        (Set.image_mono subset_closure)
      have hf_le := le_csSup hfb ⟨z, hz, rfl⟩
      have hg_le := le_csSup hgb ⟨z, hz, rfl⟩
      simp only [Real.norm_eq_abs] at hf_le hg_le
      have htri : |(c₁ • f + c₂ • g) z| ≤ |c₁| * |f z| + |c₂| * |g z| := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul] using
          abs_add_le (c₁ * f z) (c₂ * g z)
      nlinarith [abs_nonneg c₁, abs_nonneg c₂]
    simp only [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ0 ha]
    linarith [(hY.2 Ω₀ hΩ₀).2 hB, (hZ.2 Ω₀ hΩ₀).2 hB]

/-- Finite-sum linear-combination stability and bounds for `InDomainLocalIntrinsicHolder`. -/
theorem inDomainLocalIntrinsicHolder_lincomb_finset {ι : Type*} {B : BlockDrift d}
    (hB : B.NonDegenerate) {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ a : ℝ}
    (hθ : 0 < θ) (ha : 0 < a) (s : Finset ι) (c : ι → ℝ)
    (f : ι → KolmogorovGroup B.toCLM → ℝ)
    (hf : ∀ i ∈ s, InDomainLocalIntrinsicHolder B Ω θ a (f i)) :
    InDomainLocalIntrinsicHolder B Ω θ a (∑ i ∈ s, c i • f i) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ a (∑ i ∈ s, c i • f i) ≤
          ∑ i ∈ s, |c i| * domainIntrinsicHolderSeminorm B Ω Ω₀ θ a (f i)) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ a (∑ i ∈ s, c i • f i) ≤
          ∑ i ∈ s, |c i| * domainInhomogeneousNorm B Ω Ω₀ θ a (f i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have hz := inDomainLocalIntrinsicHolder_zero B Ω hθ ha
    exact ⟨hz.1, fun Ω₀ _ ↦ le_of_eq (hz.2 Ω₀).1, fun Ω₀ _ ↦ le_of_eq (hz.2 Ω₀).2⟩
  | @insert i s his ih =>
    have hfs : ∀ j ∈ s, InDomainLocalIntrinsicHolder B Ω θ a (f j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨ih_reg, ih_sem, ih_norm⟩ := ih hfs
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hc_reg, hc_sem, hc_norm⟩ := inDomainLocalIntrinsicHolder_lincomb hΩ (c i) 1 hfi ih_reg
    simp only [Finset.sum_insert his]
    refine ⟨?_, fun Ω₀ hΩ₀ ↦ ?_, fun Ω₀ hΩ₀ ↦ ?_⟩
    · simpa using hc_reg
    · have h1 := hc_sem Ω₀ hΩ₀
      simp only [one_smul, abs_one, one_mul] at h1
      exact h1.trans (add_le_add le_rfl (ih_sem Ω₀ hΩ₀))
    · have h1 := hc_norm hB Ω₀ hΩ₀
      simp only [one_smul, abs_one, one_mul] at h1
      exact h1.trans (add_le_add le_rfl (ih_norm Ω₀ hΩ₀))

private lemma domFlowQuots_rpow_le_of_le_one {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) {u : KolmogorovGroup B.toCLM → ℝ}
    (hbdd : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow e₂ u)) :
    (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow e₁ u)) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        sSup (DomFlowQuots B Ω Ω₀ flow e₁ u) ≤ sSup (DomFlowQuots B Ω Ω₀ flow e₂ u) := by
  have hmem : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      ∀ r ∈ DomFlowQuots B Ω Ω₀ flow e₁ u, r ≤ sSup (DomFlowQuots B Ω Ω₀ flow e₂ u) := by
    intro Ω₀ hΩ₀; rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
    have hpow := Real.rpow_le_rpow_of_exponent_ge hτ0
      (hτδ.le.trans (domainExitRadius_le_one B hΩ₀.nonempty_closure)) he
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hτ0 e₂) hpow).trans
      (le_csSup (hbdd Ω₀ hΩ₀) ⟨z, hz, τ, hτ0, hτδ, rfl⟩)
  exact ⟨fun Ω₀ hΩ₀ ↦ ⟨_, hmem Ω₀ hΩ₀⟩,
    fun Ω₀ hΩ₀ ↦ Real.sSup_le (hmem Ω₀ hΩ₀) (domFlowQuots_nonneg B Ω Ω₀ flow e₂ u)⟩

private lemma domFlow_mvt_le {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (h0 : ∀ w, flow 0 w = w) (hadd : ∀ σ τ w, flow (σ + τ) w = flow τ (flow σ w))
    {f : KolmogorovGroup B.toCLM → ℝ} (hD : ∀ w ∈ Ω, DifferentiableAt ℝ (fun r ↦ f (flow r w)) 0)
    {z : KolmogorovGroup B.toCLM} {τ M : ℝ}
    (hmem : ∀ s ∈ Set.uIcc 0 τ, flow s z ∈ Ω)
    (hM : ∀ s ∈ Set.uIcc 0 τ, |deriv (fun r ↦ f (flow r (flow s z))) 0| ≤ M) :
    |f (flow τ z) - f z| ≤ M * |τ| := by
  have hderiv : ∀ s ∈ Set.uIcc 0 τ,
      HasDerivAt (fun r ↦ f (flow r z)) (deriv (fun r ↦ f (flow r (flow s z))) 0) s := by
    intro s hs
    have hd : HasDerivAt (fun r : ℝ ↦ r + (-s)) 1 s := by
      simpa using (hasDerivAt_id s).add_const (-s)
    have h0' : HasDerivAt (fun r ↦ f (flow r (flow s z)))
        (deriv (fun r ↦ f (flow r (flow s z))) 0) ((fun r : ℝ ↦ r + (-s)) s) := by
      dsimp only; rw [add_neg_cancel]; exact (hD (flow s z) (hmem s hs)).hasDerivAt
    have heq : (fun r ↦ f (flow (r + (-s)) (flow s z))) = fun r ↦ f (flow r z) := funext fun r ↦ by
      rw [← hadd s (r + (-s)) z, add_add_neg_cancel'_right]
    simpa [Function.comp_def, heq] using h0'.comp s hd
  have h := (convex_uIcc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hM s hs) right_mem_uIcc left_mem_uIcc
  rw [abs_sub_comm]; simpa only [h0, Real.norm_eq_abs, zero_sub, abs_neg] using h

private lemma domFlow_mono_mvt_step {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (h0 : ∀ w, flow 0 w = w) (hadd : ∀ σ τ w, flow (σ + τ) w = flow τ (flow σ w))
    (hmem : ∀ K, K ⊆ Ω → ∀ z ∈ K, ∀ s, |s| < domainExitRadius B Ω K → flow s z ∈ Ω)
    {θ c α' α γ C₀ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hα'c : α' ≤ c) (hcα : c < α)
    (hγ : 0 < γ) (hC₀ : 0 ≤ C₀) (u Df : KolmogorovGroup B.toCLM → ℝ)
    (hD : ∀ w ∈ Ω, DifferentiableAt ℝ (fun r ↦ u (flow r w)) 0)
    (hDf_eq : ∀ w ∈ Ω, deriv (fun r ↦ u (flow r w)) 0 = Df w) (hDf_cont : ContinuousOn Df Ω)
    (hDf_norm : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      domainInhomogeneousNorm B Ω Ω₀ θ γ Df ≤ C₀ * domainInhomogeneousNorm B Ω Ω₀ θ (α - c) Df)
    (hDf_inc : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → ∀ z ∈ Ω₀, ∀ s,
      |s| < domainExitRadius B Ω (closure Ω₀) →
      |Df (flow s z) - Df z| ≤ domainInhomogeneousNorm B Ω Ω₀ θ γ Df * |s| ^ (γ / c)) :
    (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomFlowQuots B Ω Ω₀ flow (α' / c) u)) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        sSup (DomFlowQuots B Ω Ω₀ flow (α' / c) u) ≤
          (C₀ + 1) * domainInhomogeneousNorm B Ω Ω₀ θ (α - c) Df := by
  have hmem_bd : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
      ∀ r ∈ DomFlowQuots B Ω Ω₀ flow (α' / c) u,
        r ≤ (C₀ + 1) * domainInhomogeneousNorm B Ω Ω₀ θ (α - c) Df := by
    intro Ω₀ hΩ₀; rintro _ ⟨z, hz, τ, hτ0, hτδ, rfl⟩
    obtain ⟨_, _, _, hΩ₀_sub⟩ := (isBoundedDomainSubset_def B Ω Ω₀).mp hΩ₀
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hτ0 (α' / c))).mpr ?_
    have hpow : |τ| ≤ |τ| ^ (α' / c) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hτ0
        (hτδ.le.trans (domainExitRadius_le_one B hΩ₀.nonempty_closure)) ((div_le_one hc).mpr hα'c)
    have hs_abs_le : ∀ {s : ℝ}, s ∈ Set.uIcc 0 τ → |s| ≤ |τ| := by
      intro s hs
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have hmvt := domFlow_mvt_le (τ := τ)
      (M := (C₀ + 1) * domainInhomogeneousNorm B Ω Ω₀ θ (α - c) Df)
      h0 hadd hD (fun s hs ↦ hmem (closure Ω₀) hΩ₀_sub z (subset_closure hz) s
        (lt_of_le_of_lt (hs_abs_le hs) hτδ))
      fun s hs ↦ by
        have hlt := lt_of_le_of_lt (hs_abs_le hs) hτδ
        rw [hDf_eq _ (hmem (closure Ω₀) hΩ₀_sub z (subset_closure hz) s hlt)]
        have hs1 := Real.rpow_le_one (abs_nonneg s)
          (hlt.le.trans (domainExitRadius_le_one B hΩ₀.nonempty_closure)) (div_pos hγ hc).le
        have hpt := abs_le_domainInhomogeneousNorm hΩ₀ hθ (sub_pos.mpr hcα)
          (hDf_cont.mono hΩ₀_sub) hz
        have htri : |Df (flow s z)| ≤ |Df (flow s z) - Df z| + |Df z| := by
          simpa using abs_sub_le (Df (flow s z)) (Df z) 0
        have hinc_le := (mul_le_of_le_one_right (domainInhomogeneousNorm_nonneg _ _ _ _ _ _) hs1)
          |>.trans (hDf_norm Ω₀ hΩ₀)
        linarith [hDf_inc Ω₀ hΩ₀ z hz s hlt]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (by positivity) (domainInhomogeneousNorm_nonneg _ _ _ _ _ _)))
  exact ⟨fun Ω₀ hΩ₀ ↦ ⟨_, hmem_bd Ω₀ hΩ₀⟩, fun Ω₀ hΩ₀ ↦
    Real.sSup_le (hmem_bd Ω₀ hΩ₀)
      (mul_nonneg (by positivity) (domainInhomogeneousNorm_nonneg _ _ _ _ _ _))⟩

private lemma domainYHolderSeminorm_le_norm_of_le (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγθ : γ ≤ θ)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    domainYHolderSeminorm B Ω Ω₀ θ γ u ≤ domainInhomogeneousNorm B Ω Ω₀ θ γ u := by
  rw [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ hγ]; simp only [hγθ, ↓reduceIte]
  linarith [domSupAbs_nonneg Ω₀ u, (domSplitZ_nonneg B Ω Ω₀ θ γ u).2]

private lemma domainZHolderSeminorm_le_norm_of_le (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (i : Fin d) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainZHolderSeminorm B Ω Ω₀ i γ u ≤ domainInhomogeneousNorm B Ω Ω₀ θ γ u := by
  have h := domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm B Ω Ω₀ θ γ u
  rw [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ hγ] at h; simp only [hγ1, ↓reduceIte] at h
  exact (Finset.single_le_sum (f := fun j ↦ domainZHolderSeminorm B Ω Ω₀ j γ u)
    (fun j _ ↦ domainZHolderSeminorm_nonneg B Ω Ω₀ j γ u) (Finset.mem_univ i)).trans
    (by linarith [(domSplitY_nonneg B Ω Ω₀ θ γ u).1])

private lemma domain_mono_aux {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ : ℝ} (hθ : 0 < θ) :
    ∀ (n : ℕ) (α : ℝ), 0 < α → Nat.ceil (α / min 1 θ) ≤ n →
      ∀ α' : ℝ, 0 < α' → α' < α → ∃ C ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
        InDomainLocalIntrinsicHolder B Ω θ α u →
        InDomainLocalIntrinsicHolder B Ω θ α' u ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          domainInhomogeneousNorm B Ω Ω₀ θ α' u ≤ C * domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  intro n; induction n with
  | zero =>
    intro α hα hn
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα (lt_min zero_lt_one hθ))) hn)
      (Nat.lt_irrefl 0)
  | succ n ih =>
    intro α hα hn α' hα' hα'α
    have hm_pos : 0 < min 1 θ := lt_min zero_lt_one hθ
    have hstep_le : ∀ {c : ℝ}, min 1 θ ≤ c → c < α → Nat.ceil ((α - c) / min 1 θ) ≤ n :=
      fun hc hca ↦ Nat.le_of_lt_succ (lt_of_lt_of_le (dom_ceil_sub_lt hm_pos hc hca) hn)
    have hmin_cap : ∀ (c : ℝ) (hc : 0 < c) (hc_min : min 1 θ ≤ c) (hcα : c < α),
        ∃ C₀ ≥ (1 : ℝ), ∀ f : KolmogorovGroup B.toCLM → ℝ,
          InDomainLocalIntrinsicHolder B Ω θ (α - c) f → ContinuousOn f Ω ∧
          InDomainLocalIntrinsicHolder B Ω θ (min (α - c) c) f ∧
          ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
            domainInhomogeneousNorm B Ω Ω₀ θ (min (α - c) c) f ≤
              C₀ * domainInhomogeneousNorm B Ω Ω₀ θ (α - c) f := fun c hc hc_min hcα ↦ by
      have ih_mono := ih (α - c) (sub_pos.mpr hcα) (hstep_le hc_min hcα)
      by_cases hsub : α - c ≤ c
      · refine ⟨1, le_rfl, fun f hf ↦ ?_⟩; rw [min_eq_left hsub]
        exact ⟨continuousOn_of_inDomainLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hcα) hf, hf,
          fun Ω₀ _ ↦ by rw [one_mul]⟩
      · obtain ⟨C₀, hC₀, hfn⟩ := ih_mono c hc (lt_of_not_ge hsub)
        refine ⟨C₀, hC₀, fun f hf ↦ ?_⟩; rw [min_eq_right (lt_of_not_ge hsub).le]
        exact ⟨continuousOn_of_inDomainLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hcα) hf,
          hfn f hf⟩
    obtain ⟨CY, hCY1, hCY_fn⟩ : ∃ CY ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
        InDomainLocalIntrinsicHolder B Ω θ α u → DomHY B Ω θ α' u ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          DomNY B Ω Ω₀ θ α' u ≤ CY * DomNY B Ω Ω₀ θ α u := by
      by_cases hα'θ : α' ≤ θ <;> by_cases hαθ : α ≤ θ
      · refine ⟨1, le_rfl, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hαθ, ↓reduceIte] at hu
        have hq := domFlowQuots_rpow_le_of_le_one (div_le_div_of_nonneg_right hα'α.le hθ.le)
          ((inDomainLocalYHolder_def B Ω θ α u).mp hu.1)
        simp only [DomHY, DomNY, hα'θ, hαθ, ↓reduceIte, inDomainLocalYHolder_def,
          domainYHolderSeminorm_def, one_mul]; exact hq
      · have hθα := lt_of_not_ge hαθ
        obtain ⟨C₀, _, hC₀_fn⟩ := hmin_cap θ hθ (min_le_right 1 θ) hθα
        refine ⟨C₀ + 1, by linarith, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hαθ, ↓reduceIte] at hu
        obtain ⟨hcont_Df, hDf_in, hDf_norm⟩ := hC₀_fn (YBDeriv B u) hu.1.2
        have hγ_le : min (α - θ) θ ≤ θ := min_le_right _ _
        have hγ_pos : 0 < min (α - θ) θ := lt_min (sub_pos.mpr hθα) hθ
        have hY_in : InDomainLocalYHolder B Ω θ (min (α - θ) θ) (YBDeriv B u) := by
          rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hγ_pos] at hDf_in
          simp only [hγ_le, ↓reduceIte] at hDf_in; exact hDf_in.1
        have hmvt := domFlow_mono_mvt_step (expYB_zero B) (expYB_add B)
          (fun _ _ _ hz s hs ↦ expYB_mem_of_lt_domainExitRadius hz hs) hθ hθ hα'θ hθα hγ_pos
          (by linarith) u (YBDeriv B u) hu.1.1 (fun w _ ↦ (YBDeriv_def B u w).symm) hcont_Df
          hDf_norm fun Ω₀ hΩ₀ z hz s hs ↦
            (abs_expYB_sub_le_domainYHolderSeminorm hΩ₀ hθ hγ_pos hY_in hz hs).trans
              (mul_le_mul_of_nonneg_right
                (domainYHolderSeminorm_le_norm_of_le B Ω Ω₀ hθ hγ_pos hγ_le _) (by positivity))
        simp only [DomHY, DomNY, hα'θ, hαθ, ↓reduceIte, inDomainLocalYHolder_def,
          domainYHolderSeminorm_def]
        exact hmvt
      · exact absurd hα'α (by linarith [lt_of_not_ge hα'θ])
      · have hθα' := lt_of_not_ge hα'θ; have hθα := hθα'.trans hα'α
        have ihY_mono := ih (α - θ) (sub_pos.mpr hθα) (hstep_le (min_le_right 1 θ) hθα)
        obtain ⟨CY, hCY1, hCY_fn⟩ := ihY_mono (α' - θ) (sub_pos.mpr hθα') (by linarith)
        refine ⟨CY, hCY1, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hαθ, ↓reduceIte] at hu
        obtain ⟨hreg, hnorm⟩ := hCY_fn (YBDeriv B u) hu.1.2
        simp only [DomHY, DomNY, hα'θ, hαθ, ↓reduceIte]
        exact ⟨⟨hu.1.1, hreg⟩, hnorm⟩
    obtain ⟨CZ, hCZ1, hCZ_fn⟩ : ∃ CZ ≥ (1 : ℝ), ∀ u : KolmogorovGroup B.toCLM → ℝ,
        InDomainLocalIntrinsicHolder B Ω θ α u → DomHZ B Ω θ α' u ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          DomNZ B Ω Ω₀ θ α' u ≤ CZ * DomNZ B Ω Ω₀ θ α u := by
      by_cases hα'1 : α' ≤ 1 <;> by_cases hα1 : α ≤ 1
      · refine ⟨1, le_rfl, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hα1, ↓reduceIte] at hu
        have hq := fun i ↦ domFlowQuots_rpow_le_of_le_one hα'α.le
          ((inDomainLocalZHolder_def B Ω i α u).mp (hu.2 i))
        simp only [DomHZ, DomNZ, hα'1, hα1, ↓reduceIte, inDomainLocalZHolder_def,
          domainZHolderSeminorm_def, Finset.mul_sum, one_mul]
        exact ⟨fun i ↦ (hq i).1, fun Ω₀ hΩ₀ ↦ Finset.sum_le_sum fun i _ ↦
          by simpa only [one_mul] using (hq i).2 Ω₀ hΩ₀⟩
      · have h1α := lt_of_not_ge hα1
        obtain ⟨C₀, _, hC₀_fn⟩ := hmin_cap 1 zero_lt_one (min_le_left 1 θ) h1α
        refine ⟨C₀ + 1, by linarith, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hα1, ↓reduceIte] at hu
        have hγ_le : min (α - 1) 1 ≤ 1 := min_le_right _ _
        have hγ_pos : 0 < min (α - 1) 1 := lt_min (sub_pos.mpr h1α) zero_lt_one
        have hmvt : ∀ i : Fin d,
            (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
              BddAbove (DomFlowQuots B Ω Ω₀ (expZB B (coordBasis i)) α' u)) ∧
            ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
              sSup (DomFlowQuots B Ω Ω₀ (expZB B (coordBasis i)) α' u) ≤
                (C₀ + 1) * domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) := fun i ↦ by
          obtain ⟨hcont_Df, hDf_in, hDf_norm⟩ := hC₀_fn (ZBiDeriv B i u) (hu.2.2 i)
          have hZ_in : InDomainLocalZHolder B Ω i (min (α - 1) 1) (ZBiDeriv B i u) := by
            rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hγ_pos] at hDf_in
            simp only [hγ_le, ↓reduceIte] at hDf_in; exact hDf_in.2 i
          simpa only [div_one] using domFlow_mono_mvt_step (expZB_zero B (coordBasis i))
            (expZB_add B (coordBasis i))
            (fun _ _ _ hz s hs ↦ expZB_mem_of_lt_domainExitRadius hz i hs)
            hθ zero_lt_one hα'1 h1α hγ_pos (by linarith) u (ZBiDeriv B i u) (hu.2.1 i)
            (fun w _ ↦ by rw [ZBiDeriv_apply, ZBDeriv_def]) hcont_Df hDf_norm
            fun Ω₀ hΩ₀ z hz s hs ↦ by
              simpa only [div_one] using
                (abs_expZB_sub_le_domainZHolderSeminorm hΩ₀ hγ_pos hZ_in hz hs).trans
                  (mul_le_mul_of_nonneg_right
                    (domainZHolderSeminorm_le_norm_of_le B Ω Ω₀ hθ hγ_pos hγ_le i _)
                    (by positivity))
        simp only [DomHZ, DomNZ, hα'1, hα1, ↓reduceIte, inDomainLocalZHolder_def,
          domainZHolderSeminorm_def, Finset.mul_sum]
        exact ⟨fun i ↦ (hmvt i).1, fun Ω₀ hΩ₀ ↦
          Finset.sum_le_sum fun i _ ↦ (hmvt i).2 Ω₀ hΩ₀⟩
      · exact absurd hα'α (by linarith [lt_of_not_ge hα'1])
      · have h1α' := lt_of_not_ge hα'1; have h1α := h1α'.trans hα'α
        have ihZ_mono := ih (α - 1) (sub_pos.mpr h1α) (hstep_le (min_le_left 1 θ) h1α)
        obtain ⟨CZ, hCZ1, hCZ_fn⟩ := ihZ_mono (α' - 1) (sub_pos.mpr h1α') (by linarith)
        refine ⟨CZ, hCZ1, fun u hu ↦ ?_⟩
        rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα] at hu
        simp only [hα1, ↓reduceIte] at hu
        have hrec := fun i ↦ hCZ_fn (ZBiDeriv B i u) (hu.2.2 i)
        simp only [DomHZ, DomNZ, hα'1, hα1, ↓reduceIte, Finset.mul_sum]
        exact ⟨⟨hu.2.1, fun i ↦ (hrec i).1⟩, fun Ω₀ hΩ₀ ↦
          Finset.sum_le_sum fun i _ ↦ (hrec i).2 Ω₀ hΩ₀⟩
    refine ⟨max CY CZ, le_trans hCY1 (le_max_left CY CZ), fun u hu ↦ ?_⟩
    obtain ⟨hYr, hYn⟩ := hCY_fn u hu; obtain ⟨hZr, hZn⟩ := hCZ_fn u hu
    refine ⟨(inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα' u).mpr ⟨hYr, hZr⟩,
      fun Ω₀ hΩ₀ ↦ ?_⟩
    rw [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ hα',
      domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ hα]
    have hs_le := le_mul_of_one_le_left (domSupAbs_nonneg Ω₀ u) (hCY1.trans (le_max_left CY CZ))
    have hY_le := (hYn Ω₀ hΩ₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left CY CZ) (domSplitY_nonneg B Ω Ω₀ θ α u).2)
    have hZ_le := (hZn Ω₀ hΩ₀).trans
      (mul_le_mul_of_nonneg_right (le_max_right CY CZ) (domSplitZ_nonneg B Ω Ω₀ θ α u).2)
    linarith

/-- Remark `15` space inclusion for bounded-domain local spaces:
$C^\alpha_{\mathrm{dom}}(\Omega) \subseteq C^{\alpha'}_{\mathrm{dom}}(\Omega)$ for
$0 < \alpha' \le \alpha$. -/
theorem inDomainLocalIntrinsicHolder_mono {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α' α : ℝ} (hθ : 0 < θ) (hα' : 0 < α')
    (hα'α : α' ≤ α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    InDomainLocalIntrinsicHolder B Ω θ α' u := by
  rcases eq_or_lt_of_le hα'α with rfl | hlt; · exact hu
  exact ((domain_mono_aux hB hΩ hθ (Nat.ceil (α / min 1 θ)) α (hα'.trans hlt) le_rfl
    α' hα' hlt).choose_spec.2 u hu).1

/-- Inhomogeneous norm monotonicity for bounded-domain local spaces:
$\|u\|_{\widetilde{C}^{\alpha'}(\Omega_0)} \le C \|u\|_{\widetilde{C}^\alpha(\Omega_0)}$
with $C \ge 1$ independent of $u$ and $\Omega_0$. -/
theorem domainInhomogeneousNorm_mono {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α' α : ℝ} (hθ : 0 < θ) (hα' : 0 < α')
    (hα'α : α' ≤ α) :
    ∃ C ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
      InDomainLocalIntrinsicHolder B Ω θ α u →
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ α' u ≤ C * domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  rcases eq_or_lt_of_le hα'α with rfl | hlt
  · exact ⟨1, le_rfl, fun _ _ _ ↦ by rw [one_mul]⟩
  obtain ⟨C, hC1, hfn⟩ :=
    domain_mono_aux hB hΩ hθ (Nat.ceil (α / min 1 θ)) α (hα'.trans hlt) le_rfl α' hα' hlt
  exact ⟨C, hC1, fun hu ↦ (hfn _ hu).2⟩

/-! ### 2. Derivative Step Lemmas and Multi-Index Inductions for Bounded-Domain Spaces -/

/-- One drift derivative step `YBDeriv` for `InDomainLocalIntrinsicHolder` when
$\vartheta < \alpha$. -/
theorem domainStepYB_of_theta_lt {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα : θ < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    (∀ z ∈ Ω, HasDerivAt (fun r ↦ u (expYB B r z)) (YBDeriv B u z) 0) ∧
      InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
      (∀ Ω₀, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) ≤
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u) ∧
      ∀ Ω₀, domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) ≤
        domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  have hα0 : 0 < α := hθ.trans hα
  have hu' := (inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα0 u).mp hu
  have hnot : ¬ α ≤ θ := not_le.mpr hα
  simp only [hnot, ↓reduceIte] at hu'
  refine ⟨fun z hz ↦ by rw [YBDeriv_def]; exact (hu'.1.1 z hz).hasDerivAt,
    hu'.1.2, fun Ω₀ ↦ ?_, fun Ω₀ ↦ ?_⟩
  · rw [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ hα0]
    simp only [hnot, ↓reduceIte]; linarith [(domSplitZ_nonneg B Ω Ω₀ θ α u).1]
  · rw [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ hα0]
    simp only [hnot, ↓reduceIte]
    linarith [domSupAbs_nonneg Ω₀ u, (domSplitZ_nonneg B Ω Ω₀ θ α u).2]

/-- One velocity coordinate derivative step `ZBiDeriv` for `InDomainLocalIntrinsicHolder` when
$1 < \alpha$. -/
theorem domainStepZBi_of_one_lt {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    (∀ (i : Fin d), ∀ z ∈ Ω,
        HasDerivAt (fun r ↦ u (expZB B (coordBasis i) r z)) (ZBiDeriv B i u z) 0) ∧
      (∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)) ∧
      (∀ Ω₀, ∑ i : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) ≤
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u) ∧
      ∀ Ω₀, ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) ≤
        domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hu' := (inDomainLocalIntrinsicHolder_iff_split B Ω hθ hα0 u).mp hu
  have hnot : ¬ α ≤ 1 := not_le.mpr hα
  simp only [hnot, ↓reduceIte] at hu'
  refine ⟨fun i z hz ↦ by rw [ZBiDeriv_apply, ZBDeriv_def]; exact (hu'.2.1 i z hz).hasDerivAt,
    hu'.2.2, fun Ω₀ ↦ ?_, fun Ω₀ ↦ ?_⟩
  · rw [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ hα0]
    simp only [hnot, ↓reduceIte]; linarith [(domSplitY_nonneg B Ω Ω₀ θ α u).1]
  · rw [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ hα0]
    simp only [hnot, ↓reduceIte]
    linarith [domSupAbs_nonneg Ω₀ u, (domSplitY_nonneg B Ω Ω₀ θ α u).2]

/-- Multi-index fold iteration along a nodup coordinate list from a single-step estimate under
`InDomainLocalIntrinsicHolder`. -/
theorem domFoldDiffExists_of_step {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {Diff : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → Prop}
    {Deriv : Fin d → (KolmogorovGroup B.toCLM → ℝ) → KolmogorovGroup B.toCLM → ℝ}
    {θ α step : ℝ} (hstep_pos : 0 < step)
    (N1 N2 : Set (KolmogorovGroup B.toCLM) → ℝ → (KolmogorovGroup B.toCLM → ℝ) → ℝ)
    (hN1 : ∀ Ω₀ δ f, 0 ≤ N1 Ω₀ δ f) (hN2 : ∀ Ω₀ δ f, 0 ≤ N2 Ω₀ δ f)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ},
      step < δ → δ ≤ α → InDomainLocalIntrinsicHolder B Ω θ δ f →
      (∀ i, ∀ z ∈ Ω, Diff i f z) ∧
      (∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (δ - step) (Deriv i f)) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        ∑ i : Fin d, N1 Ω₀ (δ - step) (Deriv i f) ≤ N1 Ω₀ δ f) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        ∑ i : Fin d, N2 Ω₀ (δ - step) (Deriv i f) ≤ N2 Ω₀ δ f)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u)
    (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      LocalFoldDiffExists Diff Deriv Ω idx l u ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ∧
        (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          N1 Ω₀ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤ N1 Ω₀ α u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          N2 Ω₀ (α - step * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u) ≤ N2 Ω₀ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [localFoldDiffExists_nil, List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero,
      List.foldr_nil]
    exact ⟨trivial, hu, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : step * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ step * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hfd, hreg0, hsem0, hnorm0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (Deriv j)^[idx j] f) u
    let δ₀ := α - step * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → (∀ m < r, ∀ z ∈ Ω, Diff i ((Deriv i)^[m] f₀) z) ∧
        InDomainLocalIntrinsicHolder B Ω θ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ∧
        (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          N1 Ω₀ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤ N1 Ω₀ α u) ∧
        ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
          N2 Ω₀ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) ≤ N2 Ω₀ α u := by
      intro r; induction r with
      | zero =>
        intro _; exact ⟨fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
          by simpa [δ₀, f₀] using hreg0, fun Ω₀ hΩ₀ ↦ by simpa [δ₀, f₀] using hsem0 Ω₀ hΩ₀,
          fun Ω₀ hΩ₀ ↦ by simpa [δ₀, f₀] using hnorm0 Ω₀ hΩ₀⟩
      | succ r ihr =>
        intro hr; obtain ⟨hm, hreg_r, hsem_r, hnorm_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : step < δ₀ - step * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - step * (r : ℝ) ≤ α := by
          have : 0 ≤ step * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg hstep_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ step * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨hd_r, hreg_n, hsum_n, hnsum_n⟩ := hstep hgt hle_α hreg_r
        have hsingle : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
            N1 Ω₀ (δ₀ - step * (r : ℝ) - step) (Deriv i ((Deriv i)^[r] f₀)) ≤
              N1 Ω₀ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) := fun Ω₀ hΩ₀ ↦
          (Finset.single_le_sum (f := fun m ↦ N1 Ω₀ (δ₀ - step * (r : ℝ) - step)
              (Deriv m ((Deriv i)^[r] f₀))) (fun m _ ↦ hN1 Ω₀ _ _) (Finset.mem_univ i)).trans
            (hsum_n Ω₀ hΩ₀)
        have hnsingle : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
            N2 Ω₀ (δ₀ - step * (r : ℝ) - step) (Deriv i ((Deriv i)^[r] f₀)) ≤
              N2 Ω₀ (δ₀ - step * (r : ℝ)) ((Deriv i)^[r] f₀) := fun Ω₀ hΩ₀ ↦
          (Finset.single_le_sum (f := fun m ↦ N2 Ω₀ (δ₀ - step * (r : ℝ) - step)
              (Deriv m ((Deriv i)^[r] f₀))) (fun m _ ↦ hN2 Ω₀ _ _) (Finset.mem_univ i)).trans
            (hnsum_n Ω₀ hΩ₀)
        have heq_sub : δ₀ - step * (r : ℝ) - step = δ₀ - step * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        exact ⟨fun m hmlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hmlt).elim (hm m) (fun h ↦ h ▸ hd_r i),
          hreg_n i, fun Ω₀ hΩ₀ ↦ (hsingle Ω₀ hΩ₀).trans (hsem_r Ω₀ hΩ₀),
          fun Ω₀ hΩ₀ ↦ (hnsingle Ω₀ hΩ₀).trans (hnorm_r Ω₀ hΩ₀)⟩
    obtain ⟨hdiff_i, hreg_f, hsem_f, hnorm_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - step * (idx i : ℝ) = α - step * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot, localFoldDiffExists_cons]
    exact ⟨⟨hfd, hdiff_i⟩, hreg_f, hsem_f, hnorm_f⟩

/-- Existence, bounded-domain regularity, and seminorm/norm bounds for velocity partial
derivatives $\partial_v^\beta u$ when $|\beta| < \alpha$. -/
theorem domainPartialVExists_of_inDomainLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u)
    {β : Fin d → ℕ} (hβ : (multiNorm β : ℝ) < α) :
    localPartialVExists B Ω β u ∧
      InDomainLocalIntrinsicHolder B Ω θ (α - (multiNorm β : ℝ)) (partialVB B β u) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - (multiNorm β : ℝ)) (partialVB B β u) ≤
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ (α - (multiNorm β : ℝ)) (partialVB B β u) ≤
          domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  have hmain := domFoldDiffExists_of_step zero_lt_one
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainInhomogeneousNorm B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ δ f)
    (fun Ω₀ δ f ↦ domainInhomogeneousNorm_nonneg B Ω Ω₀ θ δ f)
    (fun {f δ} h1 _ hf ↦ by
      have hs := domainStepZBi_of_one_lt hθ h1 hf
      exact ⟨fun i z hz ↦ (zBiDifferentiableAt_def B i f z).mpr (hs.1 i z hz).differentiableAt,
        hs.2.1, fun Ω₀ _ ↦ hs.2.2.1 Ω₀, fun Ω₀ _ ↦ hs.2.2.2 Ω₀⟩)
    hu β (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hβ)
  have hsum : (1 : ℝ) * ∑ j ∈ (List.finRange d).toFinset, (β j : ℝ) = (multiNorm β : ℝ) := by
    simp [multiNorm_apply, List.toFinset_finRange]
  have hpv : (List.finRange d).foldr (fun i f ↦ (ZBiDeriv B i)^[β i] f) u = partialVB B β u :=
    funext fun z ↦ (partialVB_apply B β u z).symm
  rw [hsum, hpv] at hmain
  rw [localPartialVExists_def]
  exact hmain

/-- Existence, bounded-domain regularity, and seminorm/norm bounds for iterated drift
derivatives $Y_B^k u$ when $\vartheta k < \alpha$. -/
theorem domainIterYExists_of_inDomainLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u)
    {k : ℕ} (hk : θ * (k : ℝ) < α) :
    localIterYExists B Ω k u ∧
      InDomainLocalIntrinsicHolder B Ω θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ∧
      (∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ≤
          domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u) ∧
      ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ →
        domainInhomogeneousNorm B Ω Ω₀ θ (α - θ * (k : ℝ)) (iterYBDeriv B k u) ≤
          domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  induction k with
  | zero =>
    refine ⟨localIterYExists_zero B Ω u, ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
      simp [iterYBDeriv_zero, hu]
  | succ k ih =>
    have hk' : θ * (k : ℝ) < α := by
      have : θ * (k : ℝ) ≤ θ * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) hθ.le
      linarith
    obtain ⟨hex, hreg, hsem, hnorm⟩ := ih hk'
    have hgt : θ < α - θ * (k : ℝ) := by push_cast at hk; linarith
    obtain ⟨hd, hreg', hsem', hnorm'⟩ := domainStepYB_of_theta_lt hθ hgt hreg
    have heq_sub : α - θ * (k : ℝ) - θ = α - θ * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq_sub, ← iterYBDeriv_succ] at hreg' hsem' hnorm'
    exact ⟨(localIterYExists_succ B Ω k u).mpr ⟨hex,
        fun z hz ↦ (yBDifferentiableAt_def B (iterYBDeriv B k u) z).mpr (hd z hz).differentiableAt⟩,
      hreg', fun Ω₀ hΩ₀ ↦ (hsem' Ω₀).trans (hsem Ω₀ hΩ₀),
      fun Ω₀ hΩ₀ ↦ (hnorm' Ω₀).trans (hnorm Ω₀ hΩ₀)⟩

end Papers.arxiv_2309_16350
