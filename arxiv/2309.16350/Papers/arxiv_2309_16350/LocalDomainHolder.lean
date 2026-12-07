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

public import Papers.arxiv_2309_16350.LocalTaylor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected

/-!
# Bounded-Domain Local Intrinsic Hölder Spaces (`def:C_alpha_spaces_local`)

Formalizes the literal Section 5 bounded-subdomain definitions from
Manfredini–Pagliarani–Polidoro (`arXiv:2309.16350v2`), where local spaces on an open domain
$\Omega$ quantify over bounded connected open subsets $\Omega_0$ with
$\overline{\Omega_0} \subseteq \Omega$ (`IsBoundedDomainSubset`), bridges them to the
compact-subset local spaces `InLocalIntrinsicHolder`, and establishes strict separation between the
two notions (`exists_inDomainLocalIntrinsicHolder_not_inLocalZHolder`). Theorem 16
(`th:main_loc`) for `InDomainLocalIntrinsicHolder` is proved in `LocalDomainTaylor.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Bounded-Subdomain Local Definitions (`def:intrinsic_alpha_Holder_local`) -/

section BoundedDomainDefinitions

/-- Bounded connected open subset $\Omega_0$ with compact closure
$\overline{\Omega_0} \subseteq \Omega$, matching the test domains in Section 5 Definitions
`13`–`14` and Theorem `16` (`th:main_loc`). -/
def IsBoundedDomainSubset (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) : Prop :=
  IsOpen Ω₀ ∧ IsConnected Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω

theorem isBoundedDomainSubset_def (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) :
    IsBoundedDomainSubset B Ω Ω₀ ↔
      IsOpen Ω₀ ∧ IsConnected Ω₀ ∧ IsCompact (closure Ω₀) ∧ closure Ω₀ ⊆ Ω := Iff.rfl

theorem IsBoundedDomainSubset.nonempty {B : BlockDrift d} {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    (h : IsBoundedDomainSubset B Ω Ω₀) : Ω₀.Nonempty := h.2.1.nonempty

theorem IsBoundedDomainSubset.nonempty_closure {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (h : IsBoundedDomainSubset B Ω Ω₀) :
    (closure Ω₀).Nonempty := h.nonempty.closure

theorem IsBoundedDomainSubset.subset {B : BlockDrift d} {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    (h : IsBoundedDomainSubset B Ω Ω₀) : Ω₀ ⊆ Ω := subset_closure.trans h.2.2.2

private def DomainFlowSet (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (exp : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Set ℝ :=
  {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω (closure Ω₀) ∧
    r = |u (flow τ z) - u z| / |τ| ^ exp}

private lemma domainFlowSeminorm_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM) (exp : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : 0 ≤ sSup (DomainFlowSet B Ω Ω₀ flow exp u) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity)

private lemma abs_flow_sub_le_domain {B : BlockDrift d} {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (h0 : ∀ z, flow 0 z = z) {exp : ℝ} (hexp : exp ≠ 0) {u : KolmogorovGroup B.toCLM → ℝ}
    (hbdd : BddAbove (DomainFlowSet B Ω Ω₀ flow exp u)) {z : KolmogorovGroup B.toCLM}
    (hz : z ∈ Ω₀) {τ : ℝ} (hτ : |τ| < domainExitRadius B Ω (closure Ω₀)) :
    |u (flow τ z) - u z| ≤ sSup (DomainFlowSet B Ω Ω₀ flow exp u) * |τ| ^ exp := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp [h0, Real.zero_rpow hexp]
  have hmem : |u (flow τ z) - u z| / |τ| ^ exp ∈ DomainFlowSet B Ω Ω₀ flow exp u :=
    ⟨z, hz, τ, abs_pos.mpr hτ0, hτ, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hτ0) _)).mp (le_csSup hbdd hmem)

/-- Bounded-domain directional velocity Hölder seminorm $\|u\|_{C^a_{Z_i}(\Omega_0)}$
(Definition `13`, `def:intrinsic_alpha_Holder_local`). -/
def domainZHolderSeminorm (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (i : Fin d)
    (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  sSup (DomainFlowSet B Ω Ω₀ (expZB B (coordBasis i)) a u)

theorem domainZHolderSeminorm_def (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (i : Fin d) (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainZHolderSeminorm B Ω Ω₀ i a u =
      sSup {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω (closure Ω₀) ∧
        r = |u (expZB B (coordBasis i) τ z) - u z| / |τ| ^ a} := by
  rw [domainZHolderSeminorm]; rfl

theorem domainZHolderSeminorm_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (i : Fin d) (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ domainZHolderSeminorm B Ω Ω₀ i a u := domainFlowSeminorm_nonneg B Ω Ω₀ _ a u

/-- Bounded-domain directional velocity Hölder space $u \in C^a_{Z_i}(\Omega)$ (Definition `13`,
`def:intrinsic_alpha_Holder_local`). -/
def InDomainLocalZHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (i : Fin d)
    (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ Ω₀ : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω Ω₀ →
    BddAbove (DomainFlowSet B Ω Ω₀ (expZB B (coordBasis i)) a u)

theorem inDomainLocalZHolder_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (i : Fin d) (a : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalZHolder B Ω i a u =
      ∀ Ω₀ : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω Ω₀ →
        BddAbove {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
          |τ| < domainExitRadius B Ω (closure Ω₀) ∧
          r = |u (expZB B (coordBasis i) τ z) - u z| / |τ| ^ a} := by
  rw [InDomainLocalZHolder]; rfl

theorem abs_expZB_sub_le_domainZHolderSeminorm {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {i : Fin d} {a : ℝ} (ha : 0 < a) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalZHolder B Ω i a u) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω₀) {τ : ℝ}
    (hτ : |τ| < domainExitRadius B Ω (closure Ω₀)) :
    |u (expZB B (coordBasis i) τ z) - u z| ≤ domainZHolderSeminorm B Ω Ω₀ i a u * |τ| ^ a :=
  abs_flow_sub_le_domain (expZB_zero B _) ha.ne' (hu Ω₀ hΩ₀) hz hτ

/-- Bounded-domain directional drift Hölder seminorm $\|u\|_{C^\alpha_Y(\Omega_0)}$
(Definition `13`, `def:intrinsic_alpha_Holder_local`). -/
def domainYHolderSeminorm (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  sSup (DomainFlowSet B Ω Ω₀ (expYB B) (α / θ) u)

theorem domainYHolderSeminorm_def (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainYHolderSeminorm B Ω Ω₀ θ α u =
      sSup {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω (closure Ω₀) ∧
        r = |u (expYB B τ z) - u z| / |τ| ^ (α / θ)} := by
  rw [domainYHolderSeminorm]; rfl

theorem domainYHolderSeminorm_nonneg (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ domainYHolderSeminorm B Ω Ω₀ θ α u := domainFlowSeminorm_nonneg B Ω Ω₀ _ (α / θ) u

/-- Bounded-domain directional drift Hölder space $u \in C^\alpha_Y(\Omega)$ (Definition `13`,
`def:intrinsic_alpha_Holder_local`). -/
def InDomainLocalYHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ Ω₀ : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω Ω₀ →
    BddAbove (DomainFlowSet B Ω Ω₀ (expYB B) (α / θ) u)

theorem inDomainLocalYHolder_def (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalYHolder B Ω θ α u =
      ∀ Ω₀ : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω Ω₀ →
        BddAbove {r : ℝ | ∃ z ∈ Ω₀, ∃ τ : ℝ, 0 < |τ| ∧
          |τ| < domainExitRadius B Ω (closure Ω₀) ∧
          r = |u (expYB B τ z) - u z| / |τ| ^ (α / θ)} := by
  rw [InDomainLocalYHolder]; rfl

theorem abs_expYB_sub_le_domainYHolderSeminorm {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalYHolder B Ω θ α u) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω₀) {τ : ℝ}
    (hτ : |τ| < domainExitRadius B Ω (closure Ω₀)) :
    |u (expYB B τ z) - u z| ≤ domainYHolderSeminorm B Ω Ω₀ θ α u * |τ| ^ (α / θ) :=
  abs_flow_sub_le_domain (expYB_zero B) (div_pos hα hθ).ne' (hu Ω₀ hΩ₀) hz hτ

private lemma dom_ceil_div_sub_lt {m c α : ℝ} (hm : 0 < m) (hc : m ≤ c) (hα : c < α) :
    Nat.ceil ((α - c) / m) < Nat.ceil (α / m) := by
  have h1 : (α - c) / m ≤ α / m - 1 := by
    rw [div_sub_one hm.ne', div_le_div_iff_of_pos_right hm]; linarith
  by_contra hle; push Not at hle
  have h2 : (Nat.ceil (α / m) : ℝ) ≤ (Nat.ceil ((α - c) / m) : ℝ) := Nat.cast_le.mpr hle
  linarith [Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hα) hm).le, Nat.le_ceil (α / m)]

private lemma dom_dec_YB {θ α : ℝ} (hθ0 : 0 < θ) (h : θ < α) :
    Nat.ceil ((α - θ) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  dom_ceil_div_sub_lt (lt_min zero_lt_one hθ0) (min_le_right 1 θ) h

private lemma dom_dec_ZB {θ α : ℝ} (hθ0 : 0 < θ) (h : 1 < α) :
    Nat.ceil ((α - 1) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  dom_ceil_div_sub_lt (lt_min zero_lt_one hθ0) (min_le_left 1 θ) h

private abbrev DomDiffYB (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0

private abbrev DomDiffZB (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM))
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  ∀ (i : Fin d), ∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0

/-- Bounded-domain local intrinsic Hölder space $u \in C^\alpha(\Omega)$ (Section 5 Definition `14`,
`def:C_alpha_spaces_local`), quantifying over bounded connected open subsets $\Omega_0$ with
$\overline{\Omega_0} \subseteq \Omega$. -/
def InDomainLocalIntrinsicHolder (B : BlockDrift d) (Ω : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ)
    (u : KolmogorovGroup B.toCLM → ℝ) : Prop :=
  if h : 0 < θ ∧ 0 < α then
    if h1 : α ≤ min 1 θ then
      InDomainLocalYHolder B Ω θ α u ∧ ∀ i : Fin d, InDomainLocalZHolder B Ω i α u
    else if h2 : α ≤ max 1 θ then
      if hθ : θ < 1 then
        DomDiffYB B Ω u ∧ InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
          ∀ i : Fin d, InDomainLocalZHolder B Ω i α u
      else
        InDomainLocalYHolder B Ω θ α u ∧ DomDiffZB B Ω u ∧
          ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)
    else
      DomDiffYB B Ω u ∧ InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        DomDiffZB B Ω u ∧ ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)
  else False
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dom_dec_ZB h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dom_dec_YB h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dom_dec_ZB h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

/-- Bounded-domain intrinsic Hölder seminorm $\|u\|_{C^\alpha(\Omega_0)}$ (Section 5 Definition
`14`, `def:C_alpha_spaces_local`). -/
def domainIntrinsicHolderSeminorm (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if _h : 0 < θ ∧ 0 < α then
    if _h1 : α ≤ min 1 θ then
      domainYHolderSeminorm B Ω Ω₀ θ α u + ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u
    else if _h2 : α ≤ max 1 θ then
      if _hθ : θ < 1 then
        domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
          ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u
      else
        domainYHolderSeminorm B Ω Ω₀ θ α u +
          ∑ i : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)
    else
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)
  else 0
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB _h.1 (lt_of_not_ge (min_eq_right _hθ.le ▸ _h1))
  | exact dom_dec_ZB _h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt _hθ) ▸ _h1))
  | exact dom_dec_YB _h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge _h2))
  | exact dom_dec_ZB _h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge _h2))

/-- Inhomogeneous bounded-domain local norm $\|u\|_{\widetilde{C}^\alpha(\Omega_0)}$ obtained by
adding $\sup_{z \in \Omega_0} |u(z)|$ at each recursive level. -/
def domainInhomogeneousNorm (B : BlockDrift d) (Ω Ω₀ : Set (KolmogorovGroup B.toCLM))
    (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) : ℝ :=
  if _h : 0 < θ ∧ 0 < α then
    sSup ((fun z ↦ |u z|) '' Ω₀) +
      if _h1 : α ≤ min 1 θ then
        domainYHolderSeminorm B Ω Ω₀ θ α u + ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u
      else if _h2 : α ≤ max 1 θ then
        if _hθ : θ < 1 then
          domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
            ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u
        else
          domainYHolderSeminorm B Ω Ω₀ θ α u +
            ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)
      else
        domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
          ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)
  else 0
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB _h.1 (lt_of_not_ge (min_eq_right _hθ.le ▸ _h1))
  | exact dom_dec_ZB _h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt _hθ) ▸ _h1))
  | exact dom_dec_YB _h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge _h2))
  | exact dom_dec_ZB _h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge _h2))

private lemma dom_mid_lt_conds {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ θ < 1 :=
  ⟨⟨hθ0, hθ0.trans hα1⟩, by rw [min_eq_right hθ.le]; exact not_le_of_gt hα1,
    hα2.trans (le_max_left 1 θ), hθ⟩

private lemma dom_mid_gt_conds {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ ¬ (θ < 1) :=
  ⟨⟨zero_lt_one.trans hθ, zero_lt_one.trans hα1⟩,
    by rw [min_eq_left hθ.le]; exact not_le_of_gt hα1,
    hα2.trans (le_max_right 1 θ), not_lt_of_gt hθ⟩

private lemma dom_gt_max_conds {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ ¬ (α ≤ max 1 θ) :=
  ⟨⟨hθ, lt_of_le_of_lt (le_max_of_le_left zero_le_one) hα⟩,
    not_le_of_gt (lt_of_le_of_lt (min_le_of_left_le (le_max_left 1 θ)) hα), not_le_of_gt hα⟩

theorem inDomainLocalIntrinsicHolder_iff_le_min (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalIntrinsicHolder B Ω θ α u ↔
      InDomainLocalYHolder B Ω θ α u ∧ ∀ i : Fin d, InDomainLocalZHolder B Ω i α u := by
  rw [InDomainLocalIntrinsicHolder]; simp [hθ, hα, h1]

theorem domainIntrinsicHolderSeminorm_eq_le_min (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u =
      domainYHolderSeminorm B Ω Ω₀ θ α u + ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u := by
  rw [domainIntrinsicHolderSeminorm]; simp [hθ, hα, h1]

theorem inDomainLocalIntrinsicHolder_iff_mid_lt (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (hα1 : θ < α) (hα2 : α ≤ 1) (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalIntrinsicHolder B Ω θ α u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        ∀ i : Fin d, InDomainLocalZHolder B Ω i α u := by
  rw [InDomainLocalIntrinsicHolder]; simp [dom_mid_lt_conds hθ0 hθ hα1 hα2]

theorem domainIntrinsicHolderSeminorm_eq_mid_lt (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (hα1 : θ < α) (hα2 : α ≤ 1) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u =
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u := by
  rw [domainIntrinsicHolderSeminorm]; simp [dom_mid_lt_conds hθ0 hθ hα1 hα2]

theorem inDomainLocalIntrinsicHolder_iff_mid_gt (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α)
    (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalIntrinsicHolder B Ω θ α u ↔
      InDomainLocalYHolder B Ω θ α u ∧
        (∀ (i : Fin d), ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
        ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u) := by
  rw [InDomainLocalIntrinsicHolder]; simp [dom_mid_gt_conds hθ hα1 hα2]

theorem domainIntrinsicHolderSeminorm_eq_mid_gt (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α)
    (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u =
      domainYHolderSeminorm B Ω Ω₀ θ α u +
        ∑ i : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) := by
  rw [domainIntrinsicHolderSeminorm]; simp [dom_mid_gt_conds hθ hα1 hα2]

theorem inDomainLocalIntrinsicHolder_iff_gt_max (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalIntrinsicHolder B Ω θ α u ↔
      (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
        InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u) ∧
        (∀ (i : Fin d), ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
        ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u) := by
  rw [InDomainLocalIntrinsicHolder]; simp [dom_gt_max_conds hθ hα]

theorem domainIntrinsicHolderSeminorm_eq_gt_max (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u =
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) := by
  rw [domainIntrinsicHolderSeminorm]; simp [dom_gt_max_conds hθ hα]

private lemma dom_regimes {θ α : ℝ} :
    (α ≤ min 1 θ) ∨ (θ < 1 ∧ θ < α ∧ α ≤ 1) ∨ (1 < θ ∧ 1 < α ∧ α ≤ θ) ∨ (max 1 θ < α) := by
  by_cases h1 : α ≤ min 1 θ
  · exact Or.inl h1
  · by_cases h2 : α ≤ max 1 θ
    · by_cases hθ : θ < 1
      · refine Or.inr (Or.inl ⟨hθ, ?_, ?_⟩)
        · rw [min_eq_right hθ.le] at h1; exact lt_of_not_ge h1
        · rwa [max_eq_left hθ.le] at h2
      · have hθ1 : 1 ≤ θ := le_of_not_gt hθ
        have h1α : 1 < α := by rw [min_eq_left hθ1] at h1; exact lt_of_not_ge h1
        have hαθ : α ≤ θ := by rwa [max_eq_right hθ1] at h2
        exact Or.inr (Or.inr (Or.inl ⟨lt_of_lt_of_le h1α hαθ, h1α, hαθ⟩))
    · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h2)))

theorem inDomainLocalIntrinsicHolder_pos {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InDomainLocalIntrinsicHolder B Ω θ α u) :
    0 < θ ∧ 0 < α := by
  rw [InDomainLocalIntrinsicHolder] at hu; split_ifs at hu <;> assumption

theorem domainIntrinsicHolderSeminorm_nonneg (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u := by
  rw [domainIntrinsicHolderSeminorm]; split_ifs with h h1 h2 hθ
  · exact add_nonneg (domainYHolderSeminorm_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _)
  · exact add_nonneg (domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u))
      (Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _)
  · exact add_nonneg (domainYHolderSeminorm_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun i _ ↦
        domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u))
  · exact add_nonneg (domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u))
      (Finset.sum_nonneg fun i _ ↦
        domainIntrinsicHolderSeminorm_nonneg B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u))
  · exact le_rfl
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dom_dec_ZB h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dom_dec_YB h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dom_dec_ZB h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

theorem domainInhomogeneousNorm_eq_le_min (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (h1 : α ≤ min 1 θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u = sSup ((fun z ↦ |u z|) '' Ω₀) +
      (domainYHolderSeminorm B Ω Ω₀ θ α u + ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u) := by
  rw [domainInhomogeneousNorm]; simp [hθ, hα, h1]

theorem domainInhomogeneousNorm_eq_mid_lt (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ0 : 0 < θ) (hθ : θ < 1)
    (hα1 : θ < α) (hα2 : α ≤ 1) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u = sSup ((fun z ↦ |u z|) '' Ω₀) +
      (domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u) := by
  rw [domainInhomogeneousNorm]; simp [dom_mid_lt_conds hθ0 hθ hα1 hα2]

theorem domainInhomogeneousNorm_eq_mid_gt (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 1 < θ) (hα1 : 1 < α)
    (hα2 : α ≤ θ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u = sSup ((fun z ↦ |u z|) '' Ω₀) +
      (domainYHolderSeminorm B Ω Ω₀ θ α u +
        ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)) := by
  rw [domainInhomogeneousNorm]; simp [dom_mid_gt_conds hθ hα1 hα2]

theorem domainInhomogeneousNorm_eq_gt_max (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : max 1 θ < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u = sSup ((fun z ↦ |u z|) '' Ω₀) +
      (domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u) +
        ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)) := by
  rw [domainInhomogeneousNorm]; simp [dom_gt_max_conds hθ hα]

theorem domainInhomogeneousNorm_nonneg (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    0 ≤ domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  rw [domainInhomogeneousNorm]; split_ifs with h h1 h2 hθ
  · refine add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_nonneg (domainYHolderSeminorm_nonneg _ _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _))
  · refine add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_nonneg (domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u))
        (Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _))
  · refine add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_nonneg (domainYHolderSeminorm_nonneg _ _ _ _ _ _)
        (Finset.sum_nonneg fun i _ ↦
          domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)))
  · refine add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_nonneg (domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u))
        (Finset.sum_nonneg fun i _ ↦
          domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)))
  · exact le_rfl
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dom_dec_ZB h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dom_dec_YB h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dom_dec_ZB h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

theorem domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) (θ α : ℝ) (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u ≤ domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  rw [domainIntrinsicHolderSeminorm, domainInhomogeneousNorm]
  split_ifs with h h1 h2 hθ
  · exact le_add_of_nonneg_left (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
  · exact le_add_of_nonneg_of_le (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_le_add (domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm B Ω Ω₀ θ (α - θ)
        (YBDeriv B u)) le_rfl)
  · exact le_add_of_nonneg_of_le (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
        domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm B Ω Ω₀ θ (α - 1)
          (ZBiDeriv B i u)))
  · exact le_add_of_nonneg_of_le (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
      (add_le_add (domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm B Ω Ω₀ θ (α - θ)
        (YBDeriv B u)) (Finset.sum_le_sum fun i _ ↦
          domainIntrinsicHolderSeminorm_le_domainInhomogeneousNorm B Ω Ω₀ θ (α - 1)
            (ZBiDeriv B i u)))
  · exact le_rfl
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dom_dec_YB h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dom_dec_ZB h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dom_dec_YB h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dom_dec_ZB h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

theorem abs_le_domainInhomogeneousNorm {B : BlockDrift d} {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : ContinuousOn u (closure Ω₀))
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω₀) :
    |u z| ≤ domainInhomogeneousNorm B Ω Ω₀ θ α u := by
  have hbdd : BddAbove ((fun w ↦ |u w|) '' Ω₀) :=
    (hΩ₀.2.2.1.bddAbove_image hu.norm).mono (Set.image_mono subset_closure)
  have hle : |u z| ≤ sSup ((fun w ↦ |u w|) '' Ω₀) := le_csSup hbdd ⟨z, hz, rfl⟩
  rcases dom_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hα1, hα2⟩ | ⟨hθ1, hα1, hα2⟩ | hmax
  · rw [domainInhomogeneousNorm_eq_le_min B Ω Ω₀ hθ hα h1]
    have hy := domainYHolderSeminorm_nonneg B Ω Ω₀ θ α u
    have hz_sum : 0 ≤ ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u :=
      Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _
    linarith
  · rw [domainInhomogeneousNorm_eq_mid_lt B Ω Ω₀ hθ hθ1 hα1 hα2]
    have hy := domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u)
    have hz_sum : 0 ≤ ∑ i : Fin d, domainZHolderSeminorm B Ω Ω₀ i α u :=
      Finset.sum_nonneg fun _ _ ↦ domainZHolderSeminorm_nonneg _ _ _ _ _ _
    linarith
  · rw [domainInhomogeneousNorm_eq_mid_gt B Ω Ω₀ hθ1 hα1 hα2]
    have hy := domainYHolderSeminorm_nonneg B Ω Ω₀ θ α u
    have hz_sum : 0 ≤ ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) :=
      Finset.sum_nonneg fun _ _ ↦ domainInhomogeneousNorm_nonneg _ _ _ _ _ _
    linarith
  · rw [domainInhomogeneousNorm_eq_gt_max B Ω Ω₀ hθ hmax]
    have hy := domainInhomogeneousNorm_nonneg B Ω Ω₀ θ (α - θ) (YBDeriv B u)
    have hz_sum : 0 ≤ ∑ i : Fin d, domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) :=
      Finset.sum_nonneg fun _ _ ↦ domainInhomogeneousNorm_nonneg _ _ _ _ _ _
    linarith

theorem inDomainLocalIntrinsicHolder_iff_split (B : BlockDrift d)
    (Ω : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    InDomainLocalIntrinsicHolder B Ω θ α u ↔
      (if α ≤ θ then InDomainLocalYHolder B Ω θ α u else
        (∀ z ∈ Ω, DifferentiableAt ℝ (fun τ : ℝ ↦ u (expYB B τ z)) 0) ∧
          InDomainLocalIntrinsicHolder B Ω θ (α - θ) (YBDeriv B u)) ∧
      (if α ≤ 1 then ∀ i : Fin d, InDomainLocalZHolder B Ω i α u else
        (∀ i : Fin d, ∀ z ∈ Ω,
          DifferentiableAt ℝ (fun τ : ℝ ↦ u (expZB B (coordBasis i) τ z)) 0) ∧
          ∀ i : Fin d, InDomainLocalIntrinsicHolder B Ω θ (α - 1) (ZBiDeriv B i u)) := by
  rcases dom_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hα1, hα2⟩ | ⟨hθ1, hα1, hα2⟩ | hmax
  · have hαθ : α ≤ θ := h1.trans (min_le_right 1 θ)
    have hα1 : α ≤ 1 := h1.trans (min_le_left 1 θ)
    rw [inDomainLocalIntrinsicHolder_iff_le_min B Ω hθ hα h1]; simp [hαθ, hα1]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt hα1
    rw [inDomainLocalIntrinsicHolder_iff_mid_lt B Ω hθ hθ1 hα1 hα2]; simp [hαθ, hα2]; tauto
  · have hα1' : ¬ α ≤ 1 := not_le_of_gt hα1
    rw [inDomainLocalIntrinsicHolder_iff_mid_gt B Ω hθ1 hα1 hα2]; simp [hα1', hα2]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt ((le_max_right 1 θ).trans_lt hmax)
    have hα1' : ¬ α ≤ 1 := not_le_of_gt ((le_max_left 1 θ).trans_lt hmax)
    rw [inDomainLocalIntrinsicHolder_iff_gt_max B Ω hθ hmax]; simp [hαθ, hα1']; tauto

theorem domainIntrinsicHolderSeminorm_eq_split (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u =
      (if α ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ α u
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - θ) (YBDeriv B u)) +
      ∑ i : Fin d, if α ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i α u
        else domainIntrinsicHolderSeminorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u) := by
  rcases dom_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hα1, hα2⟩ | ⟨hθ1, hα1, hα2⟩ | hmax
  · have hαθ : α ≤ θ := h1.trans (min_le_right 1 θ)
    have hα1 : α ≤ 1 := h1.trans (min_le_left 1 θ)
    rw [domainIntrinsicHolderSeminorm_eq_le_min B Ω Ω₀ hθ hα h1]; simp [hαθ, hα1]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt hα1
    rw [domainIntrinsicHolderSeminorm_eq_mid_lt B Ω Ω₀ hθ hθ1 hα1 hα2]; simp [hαθ, hα2]
  · have hα1' : ¬ α ≤ 1 := not_le_of_gt hα1
    rw [domainIntrinsicHolderSeminorm_eq_mid_gt B Ω Ω₀ hθ1 hα1 hα2]; simp [hα1', hα2]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt ((le_max_right 1 θ).trans_lt hmax)
    have hα1' : ¬ α ≤ 1 := not_le_of_gt ((le_max_left 1 θ).trans_lt hmax)
    rw [domainIntrinsicHolderSeminorm_eq_gt_max B Ω Ω₀ hθ hmax]; simp [hαθ, hα1']

theorem domainInhomogeneousNorm_eq_split (B : BlockDrift d)
    (Ω Ω₀ : Set (KolmogorovGroup B.toCLM)) {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u = sSup ((fun z ↦ |u z|) '' Ω₀) +
      ((if α ≤ θ then domainYHolderSeminorm B Ω Ω₀ θ α u
        else domainInhomogeneousNorm B Ω Ω₀ θ (α - θ) (YBDeriv B u)) +
      ∑ i : Fin d, if α ≤ 1 then domainZHolderSeminorm B Ω Ω₀ i α u
        else domainInhomogeneousNorm B Ω Ω₀ θ (α - 1) (ZBiDeriv B i u)) := by
  rcases dom_regimes (θ := θ) (α := α) with h1 | ⟨hθ1, hα1, hα2⟩ | ⟨hθ1, hα1, hα2⟩ | hmax
  · have hαθ : α ≤ θ := h1.trans (min_le_right 1 θ)
    have hα1 : α ≤ 1 := h1.trans (min_le_left 1 θ)
    rw [domainInhomogeneousNorm_eq_le_min B Ω Ω₀ hθ hα h1]; simp [hαθ, hα1]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt hα1
    rw [domainInhomogeneousNorm_eq_mid_lt B Ω Ω₀ hθ hθ1 hα1 hα2]; simp [hαθ, hα2]
  · have hα1' : ¬ α ≤ 1 := not_le_of_gt hα1
    rw [domainInhomogeneousNorm_eq_mid_gt B Ω Ω₀ hθ1 hα1 hα2]; simp [hα1', hα2]
  · have hαθ : ¬ α ≤ θ := not_le_of_gt ((le_max_right 1 θ).trans_lt hmax)
    have hα1' : ¬ α ≤ 1 := not_le_of_gt ((le_max_left 1 θ).trans_lt hmax)
    rw [domainInhomogeneousNorm_eq_gt_max B Ω Ω₀ hθ hmax]; simp [hαθ, hα1']

private lemma domain_split_induction (B : BlockDrift d) (θ : ℝ) (hθ0 : 0 < θ)
    (P : ℝ → (KolmogorovGroup B.toCLM → ℝ) → Prop)
    (hstep : ∀ α u, 0 < α → (θ < α → P (α - θ) (YBDeriv B u)) →
      (1 < α → ∀ i : Fin d, P (α - 1) (ZBiDeriv B i u)) → P α u) :
    ∀ α u, 0 < α → P α u := by
  have hN : ∀ n : ℕ, ∀ α u, 0 < α → Nat.ceil (α / min 1 θ) ≤ n → P α u := by
    intro n; induction n with
    | zero =>
      intro α u hα hn
      exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα (lt_min zero_lt_one hθ0))) hn)
        (Nat.lt_irrefl 0)
    | succ n ih =>
      intro α u hα hn
      exact hstep α u hα
        (fun hθα ↦ ih (α - θ) (YBDeriv B u) (sub_pos.mpr hθα)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (dom_dec_YB hθ0 hθα) hn)))
        (fun h1α i ↦ ih (α - 1) (ZBiDeriv B i u) (sub_pos.mpr h1α)
          (Nat.le_of_lt_succ (lt_of_lt_of_le (dom_dec_ZB hθ0 h1α) hn)))
  exact fun α u hα ↦ hN (Nat.ceil (α / min 1 θ)) α u hα le_rfl

end BoundedDomainDefinitions

/-! ### 2. Compact-Subset to Bounded-Domain Bridge and Restriction to Precompact Open Sets -/

section DomainBridges

private lemma domainFlowSet_subset_local {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)}
    {flow : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM} {exp : ℝ}
    {u : KolmogorovGroup B.toCLM → ℝ} :
    DomainFlowSet B Ω Ω₀ flow exp u ⊆
      {r : ℝ | ∃ z ∈ closure Ω₀, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω (closure Ω₀) ∧
        r = |u (flow τ z) - u z| / |τ| ^ exp} := by
  rintro r ⟨z, hz, τ, hτ0, hτlt, rfl⟩
  exact ⟨z, subset_closure hz, τ, hτ0, hτlt, rfl⟩

theorem domainZHolderSeminorm_le_localZHolderSeminorm {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {i : Fin d} {a : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalZHolder B Ω i a u) :
    domainZHolderSeminorm B Ω Ω₀ i a u ≤ localZHolderSeminorm B Ω (closure Ω₀) i a u := by
  rw [domainZHolderSeminorm, localZHolderSeminorm_def]
  have hbdd := (inLocalZHolder_def B Ω i a u).mp hu (closure Ω₀) hΩ₀.2.2.1 hΩ₀.nonempty_closure
    hΩ₀.2.2.2
  refine Real.sSup_le (fun r hr ↦ le_csSup hbdd (domainFlowSet_subset_local hr))
    (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity))

theorem domainYHolderSeminorm_le_localYHolderSeminorm {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalYHolder B Ω θ α u) :
    domainYHolderSeminorm B Ω Ω₀ θ α u ≤ localYHolderSeminorm B Ω (closure Ω₀) θ α u := by
  rw [domainYHolderSeminorm, localYHolderSeminorm_def]
  have hbdd := (inLocalYHolder_def B Ω θ α u).mp hu (closure Ω₀) hΩ₀.2.2.1 hΩ₀.nonempty_closure
    hΩ₀.2.2.2
  refine Real.sSup_le (fun r hr ↦ le_csSup hbdd (domainFlowSet_subset_local hr))
    (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; positivity))

theorem inLocalZHolder_implies_inDomainLocalZHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {i : Fin d} {a : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalZHolder B Ω i a u) : InDomainLocalZHolder B Ω i a u := fun Ω₀ hΩ₀ ↦
  ((inLocalZHolder_def B Ω i a u).mp hu (closure Ω₀) hΩ₀.2.2.1 hΩ₀.nonempty_closure
    hΩ₀.2.2.2).mono domainFlowSet_subset_local

theorem inLocalYHolder_implies_inDomainLocalYHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalYHolder B Ω θ α u) : InDomainLocalYHolder B Ω θ α u := fun Ω₀ hΩ₀ ↦
  ((inLocalYHolder_def B Ω θ α u).mp hu (closure Ω₀) hΩ₀.2.2.1 hΩ₀.nonempty_closure
    hΩ₀.2.2.2).mono domainFlowSet_subset_local

theorem inLocalIntrinsicHolder_implies_inDomainLocalIntrinsicHolder {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InLocalIntrinsicHolder B Ω θ α u) : InDomainLocalIntrinsicHolder B Ω θ α u := by
  obtain ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu
  refine domain_split_induction B θ hθ
    (fun a f ↦ InLocalIntrinsicHolder B Ω θ a f → InDomainLocalIntrinsicHolder B Ω θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha]
  constructor
  · by_cases haθ : a ≤ θ
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact inLocalYHolder_implies_inDomainLocalYHolder hf.1
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact ⟨hf.1.1, ihY (lt_of_not_ge haθ) hf.1.2⟩
  · by_cases ha1 : a ≤ 1
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact fun i ↦ inLocalZHolder_implies_inDomainLocalZHolder (hf.2 i)
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact ⟨hf.2.1, fun i ↦ ihZ (lt_of_not_ge ha1) i (hf.2.2 i)⟩

theorem domainIntrinsicHolderSeminorm_le_localIntrinsicHolderSeminorm {B : BlockDrift d}
    {Ω Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    domainIntrinsicHolderSeminorm B Ω Ω₀ θ α u ≤
      localIntrinsicHolderSeminorm B Ω (closure Ω₀) θ α u := by
  obtain ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu
  refine domain_split_induction B θ hθ
    (fun a f ↦ InLocalIntrinsicHolder B Ω θ a f →
      domainIntrinsicHolderSeminorm B Ω Ω₀ θ a f ≤
        localIntrinsicHolderSeminorm B Ω (closure Ω₀) θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [domainIntrinsicHolderSeminorm_eq_split B Ω Ω₀ hθ ha,
    localIntrinsicHolderSeminorm_eq_split B Ω (closure Ω₀) hθ ha]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
  · by_cases haθ : a ≤ θ
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact domainYHolderSeminorm_le_localYHolderSeminorm hΩ₀ hf.1
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact ihY (lt_of_not_ge haθ) hf.1.2
  · by_cases ha1 : a ≤ 1
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact domainZHolderSeminorm_le_localZHolderSeminorm hΩ₀ (hf.2 i)
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact ihZ (lt_of_not_ge ha1) i (hf.2.2 i)

theorem domainInhomogeneousNorm_le_localInhomogeneousNorm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {Ω₀ : Set (KolmogorovGroup B.toCLM)} (hΩ₀ : IsBoundedDomainSubset B Ω Ω₀)
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) :
    domainInhomogeneousNorm B Ω Ω₀ θ α u ≤ localInhomogeneousNorm B Ω (closure Ω₀) θ α u := by
  obtain ⟨hθ, hα⟩ := inLocalIntrinsicHolder_pos hu
  refine domain_split_induction B θ hθ
    (fun a f ↦ InLocalIntrinsicHolder B Ω θ a f →
      domainInhomogeneousNorm B Ω Ω₀ θ a f ≤ localInhomogeneousNorm B Ω (closure Ω₀) θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  have hcont : ContinuousOn f Ω := continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ ha hf
  have hbdd : BddAbove ((fun z ↦ |f z|) '' closure Ω₀) :=
    hΩ₀.2.2.1.bddAbove_image (hcont.mono hΩ₀.2.2.2).norm
  have hsup_le : sSup ((fun z ↦ |f z|) '' Ω₀) ≤ sSup ((fun z ↦ |f z|) '' closure Ω₀) :=
    Real.sSup_le (fun r hr ↦ le_csSup hbdd ((Set.image_mono subset_closure) hr))
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity))
  rw [inLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [domainInhomogeneousNorm_eq_split B Ω Ω₀ hθ ha,
    localInhomogeneousNorm_eq_split B Ω (closure Ω₀) hθ ha]
  refine add_le_add hsup_le (add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_))
  · by_cases haθ : a ≤ θ
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact domainYHolderSeminorm_le_localYHolderSeminorm hΩ₀ hf.1
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact ihY (lt_of_not_ge haθ) hf.1.2
  · by_cases ha1 : a ≤ 1
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact domainZHolderSeminorm_le_localZHolderSeminorm hΩ₀ (hf.2 i)
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact ihZ (lt_of_not_ge ha1) i (hf.2.2 i)

private lemma exists_ball_boundedDomainSubset (B : BlockDrift d)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    {w : KolmogorovGroup B.toCLM} (hw : w ∈ Ω) :
    ∃ U : Set (KolmogorovGroup B.toCLM), IsBoundedDomainSubset B Ω U ∧ w ∈ U := by
  let e := homeomorphProdKolmogorovGroup B.toCLM
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.isOpen_iff.mp (e.isOpenMap Ω hΩ) (e w) ⟨w, hw, rfl⟩
  let r : ℝ := r₁ / 2
  have hr : 0 < r := half_pos hr₁
  let U : Set (KolmogorovGroup B.toCLM) := e.symm '' Metric.ball (e w) r
  have hUo : IsOpen U := e.symm.isOpenMap _ Metric.isOpen_ball
  have hUc : IsConnected U :=
    ((convex_ball (e w) r).isConnected (Metric.nonempty_ball.mpr hr)).image
      e.symm e.symm.continuous.continuousOn
  have hcl_im : closure U = e.symm '' Metric.closedBall (e w) r := by
    dsimp [U]; rw [← e.symm.image_closure, closure_ball (e w) hr.ne']
  have hKc : IsCompact (closure U) := by
    rw [hcl_im]; exact (isCompact_closedBall (e w) r).image e.symm.continuous
  have hKΩ : closure U ⊆ Ω := by
    rw [hcl_im]
    rintro z ⟨p, hp, rfl⟩
    have hp_lt : p ∈ Metric.ball (e w) r₁ :=
      Metric.closedBall_subset_ball (half_lt_self hr₁) hp
    obtain ⟨q, hqΩ, hqe⟩ := hr₁_ball hp_lt
    rwa [← e.symm_apply_apply q, hqe] at hqΩ
  exact ⟨U, ⟨hUo, hUc, hKc, hKΩ⟩, ⟨e w, Metric.mem_ball_self hr, e.symm_apply_apply w⟩⟩

private lemma flow_iter_step_eq {B : BlockDrift d}
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ0 : ∀ z, φ 0 z = z) (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ τ (φ σ z))
    (s : ℝ) (z : KolmogorovGroup B.toCLM) :
    ∀ k : ℕ, φ ((k : ℝ) * s) z = (φ s)^[k] z
  | 0 => by simp [hφ0]
  | k + 1 => by
    have heq : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
    rw [heq, hφ_add, flow_iter_step_eq hφ0 hφ_add s z k, Function.iterate_succ_apply']

private lemma domainFlow_restrict_bddAbove {B : BlockDrift d}
    {Ω Ω₁ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω)
    (hΩ₁c : IsCompact (closure Ω₁)) (hΩ₁sub : closure Ω₁ ⊆ Ω)
    {φ : ℝ → KolmogorovGroup B.toCLM → KolmogorovGroup B.toCLM}
    (hφ0 : ∀ z, φ 0 z = z) (hφ_add : ∀ σ τ z, φ (σ + τ) z = φ τ (φ σ z))
    (hφ_mem : ∀ K, K ⊆ Ω₁ → ∀ z ∈ K, ∀ τ, |τ| < domainExitRadius B Ω₁ K → φ τ z ∈ Ω₁)
    {exp : ℝ} (hexp : exp ≠ 0) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : ∀ Ω₀, IsBoundedDomainSubset B Ω Ω₀ → BddAbove (DomainFlowSet B Ω Ω₀ φ exp u)) :
    ∀ K : Set (KolmogorovGroup B.toCLM), IsCompact K → K.Nonempty → K ⊆ Ω₁ →
      BddAbove {r : ℝ | ∃ z ∈ K, ∃ τ : ℝ, 0 < |τ| ∧ |τ| < domainExitRadius B Ω₁ K ∧
        r = |u (φ τ z) - u z| / |τ| ^ exp} := by
  intro K hK hKne hKΩ₁
  have hcover : closure Ω₁ ⊆ ⋃ U : {U : Set (KolmogorovGroup B.toCLM) //
      IsBoundedDomainSubset B Ω U}, U.1 := fun w hw ↦ by
    obtain ⟨U, hU, hwU⟩ := exists_ball_boundedDomainSubset B hΩ (hΩ₁sub hw)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hwU⟩
  obtain ⟨S, hScover⟩ := hΩ₁c.elim_finite_subcover
    (fun U : {U : Set (KolmogorovGroup B.toCLM) // IsBoundedDomainSubset B Ω U} ↦ U.1)
    (fun U ↦ U.2.1) hcover
  by_cases hSne : S.Nonempty
  · let δ_min : ℝ := S.inf' hSne fun U ↦ domainExitRadius B Ω (closure U.1)
    have hδ_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]; intro U _
      exact domainExitRadius_pos hΩ U.2.2.2.1 U.2.nonempty_closure U.2.2.2.2
    obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hδ_pos
    let N₁ : ℕ := N + 1
    have hN_lt' : 1 / (N₁ : ℝ) < δ_min := by simpa [N₁] using hN_lt
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
    let M_sup : ℝ := S.sup' hSne fun U ↦ sSup (DomainFlowSet B Ω U.1 φ exp u)
    have hM_nn : 0 ≤ M_sup :=
      let ⟨U₀, hU₀⟩ := hSne
      (domainFlowSeminorm_nonneg B Ω U₀.1 φ exp u).trans
        (Finset.le_sup' (fun U : {U : Set (KolmogorovGroup B.toCLM) //
          IsBoundedDomainSubset B Ω U} ↦ sSup (DomainFlowSet B Ω U.1 φ exp u)) hU₀)
    refine ⟨(N₁ : ℝ) * M_sup / (N₁ : ℝ) ^ exp, ?_⟩
    rintro r ⟨z, hzK, τ, hτ0, hτlt, rfl⟩
    let s : ℝ := τ / (N₁ : ℝ)
    have hs_pos : 0 < |s| := abs_pos.mpr (div_ne_zero (abs_pos.mp hτ0) hN₁_pos.ne')
    have hs_lt_δ : |s| < δ_min := by
      have hτ1 : |τ| ≤ 1 := hτlt.le.trans (domainExitRadius_le_one B hKne)
      have hs1 : |s| ≤ 1 / (N₁ : ℝ) := by
        simp only [s, abs_div, Nat.abs_cast]; exact div_le_div_of_nonneg_right hτ1 hN₁_pos.le
      exact hs1.trans_lt hN_lt'
    have hstep_le : ∀ k : ℕ, k < N₁ → |u (φ ((k + 1 : ℕ) • s) z) - u (φ (k • s) z)| ≤
        M_sup * |s| ^ exp := fun k hk ↦ by
      have hks_lt : |((k : ℕ) : ℝ) * s| < domainExitRadius B Ω₁ K := by
        have hk_le : (k : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hk.le
        have h_abs : |((k : ℕ) : ℝ) * s| = ((k : ℝ) / (N₁ : ℝ)) * |τ| := by
          simp only [s, abs_mul, Nat.abs_cast, abs_div]; ring
        rw [h_abs]
        have hk1 : (k : ℝ) / (N₁ : ℝ) ≤ 1 := (div_le_one hN₁_pos).mpr hk_le
        calc ((k : ℝ) / (N₁ : ℝ)) * |τ| ≤ 1 * |τ| := mul_le_mul_of_nonneg_right hk1 hτ0.le
          _ = |τ| := one_mul _
          _ < domainExitRadius B Ω₁ K := hτlt
      have hzk_Ω₁ : φ ((k : ℝ) * s) z ∈ Ω₁ := hφ_mem K hKΩ₁ z hzK _ hks_lt
      have hzk_cl : φ ((k : ℝ) * s) z ∈ closure Ω₁ := subset_closure hzk_Ω₁
      obtain ⟨U, hUS, hzkU⟩ := Set.mem_iUnion₂.mp (hScover hzk_cl)
      have hs_lt_U : |s| < domainExitRadius B Ω (closure U.1) :=
        hs_lt_δ.trans_le (Finset.inf'_le _ hUS)
      have hinc := abs_flow_sub_le_domain hφ0 hexp (hu U.1 U.2) hzkU hs_lt_U
      have hSU_le : sSup (DomainFlowSet B Ω U.1 φ exp u) ≤ M_sup :=
        Finset.le_sup' (fun U : {U : Set (KolmogorovGroup B.toCLM) //
          IsBoundedDomainSubset B Ω U} ↦ sSup (DomainFlowSet B Ω U.1 φ exp u)) hUS
      have hiter_eq : φ ((k + 1 : ℕ) • s) z = φ s (φ (k • s) z) := by
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [show ((k : ℝ) + 1) * s = (k : ℝ) * s + s by ring, hφ_add]
      rw [hiter_eq]
      simp only [nsmul_eq_mul] at hzkU ⊢
      exact hinc.trans (mul_le_mul_of_nonneg_right hSU_le (Real.rpow_nonneg (abs_nonneg s) _))
    have htele : u (φ τ z) - u z =
        ∑ k ∈ Finset.range N₁, (u (φ ((k + 1 : ℕ) • s) z) - u (φ (k • s) z)) := by
      rw [Finset.sum_range_sub (fun k ↦ u (φ (k • s) z)) N₁]
      have hN₁s : N₁ • s = τ := by
        simp only [nsmul_eq_mul, s]; exact mul_div_cancel₀ τ hN₁_pos.ne'
      rw [hN₁s, zero_smul, hφ0]
    have htri : |u (φ τ z) - u z| ≤
        ∑ k ∈ Finset.range N₁, |u (φ ((k + 1 : ℕ) • s) z) - u (φ (k • s) z)| := by
      rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
    have hsum_le : ∑ k ∈ Finset.range N₁, |u (φ ((k + 1 : ℕ) • s) z) - u (φ (k • s) z)| ≤
        (N₁ : ℝ) * (M_sup * |s| ^ exp) := by
      have := Finset.sum_le_sum fun k hk ↦ hstep_le k (Finset.mem_range.mp hk)
      simpa using this
    have hpow_s : |s| ^ exp = |τ| ^ exp / (N₁ : ℝ) ^ exp := by
      simp only [s, abs_div, abs_of_pos hN₁_pos]
      exact Real.div_rpow (abs_nonneg τ) hN₁_pos.le exp
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hτ0 _)]
    calc |u (φ τ z) - u z|
      _ ≤ (N₁ : ℝ) * (M_sup * |s| ^ exp) := htri.trans hsum_le
      _ = ((N₁ : ℝ) * M_sup / (N₁ : ℝ) ^ exp) * |τ| ^ exp := by rw [hpow_s]; ring
  · obtain ⟨z₀, hz₀⟩ := hKne
    exact absurd (hScover (subset_closure (hKΩ₁ hz₀))) (by
      simp [Finset.not_nonempty_iff_eq_empty.mp hSne])

theorem inDomainLocalZHolder_restrict {B : BlockDrift d} {Ω Ω₁ : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hΩ₁c : IsCompact (closure Ω₁)) (hΩ₁sub : closure Ω₁ ⊆ Ω)
    {i : Fin d} {a : ℝ} (ha : 0 < a) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalZHolder B Ω i a u) : InLocalZHolder B Ω₁ i a u := by
  rw [inLocalZHolder_def]
  exact domainFlow_restrict_bddAbove hΩ hΩ₁c hΩ₁sub (expZB_zero B _) (expZB_add B _)
    (fun _ _ _ hz _ hτ ↦ expZB_mem_of_lt_domainExitRadius hz i hτ) ha.ne' hu

theorem inDomainLocalYHolder_restrict {B : BlockDrift d} {Ω Ω₁ : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hΩ₁c : IsCompact (closure Ω₁)) (hΩ₁sub : closure Ω₁ ⊆ Ω)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalYHolder B Ω θ α u) : InLocalYHolder B Ω₁ θ α u := by
  rw [inLocalYHolder_def]
  exact domainFlow_restrict_bddAbove hΩ hΩ₁c hΩ₁sub (expYB_zero B) (expYB_add B)
    (fun _ _ _ hz _ hτ ↦ expYB_mem_of_lt_domainExitRadius hz hτ) (div_pos hα hθ).ne' hu

theorem inDomainLocalIntrinsicHolder_restrict {B : BlockDrift d}
    {Ω Ω₁ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hΩ₁c : IsCompact (closure Ω₁))
    (hΩ₁sub : closure Ω₁ ⊆ Ω) {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ}
    (hu : InDomainLocalIntrinsicHolder B Ω θ α u) : InLocalIntrinsicHolder B Ω₁ θ α u := by
  obtain ⟨hθ, hα⟩ := inDomainLocalIntrinsicHolder_pos hu
  have hΩ₁Ω : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁sub
  refine domain_split_induction B θ hθ
    (fun a f ↦ InDomainLocalIntrinsicHolder B Ω θ a f → InLocalIntrinsicHolder B Ω₁ θ a f)
    (fun a f ha ihY ihZ hf ↦ ?_) α u hα hu
  rw [inDomainLocalIntrinsicHolder_iff_split B Ω hθ ha] at hf
  rw [inLocalIntrinsicHolder_iff_split B Ω₁ hθ ha]
  constructor
  · by_cases haθ : a ≤ θ
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact inDomainLocalYHolder_restrict hΩ hΩ₁c hΩ₁sub hθ ha hf.1
    · simp only [haθ, ↓reduceIte] at hf ⊢
      exact ⟨fun z hz ↦ hf.1.1 z (hΩ₁Ω hz), ihY (lt_of_not_ge haθ) hf.1.2⟩
  · by_cases ha1 : a ≤ 1
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact fun i ↦ inDomainLocalZHolder_restrict hΩ hΩ₁c hΩ₁sub ha (hf.2 i)
    · simp only [ha1, ↓reduceIte] at hf ⊢
      exact ⟨fun i z hz ↦ hf.2.1 i z (hΩ₁Ω hz),
        fun i ↦ ihZ (lt_of_not_ge ha1) i (hf.2.2 i)⟩

end DomainBridges

/-! ### 3. Strict Separation Counterexample: `InDomainLocalIntrinsicHolder` vs. `InLocalZHolder` -/

section SeparationCounterexample

private def hornDomain : Set (KolmogorovGroup (galileanBlockDrift 1).toCLM) :=
  {z | |z.ξ.2.ofLp 0| < 1 ∧ |z.t| < (1 - |z.ξ.2.ofLp 0|) ^ 2 ∧ |z.ξ.1.ofLp 0| < 1}

private lemma mem_hornDomain_iff (z : KolmogorovGroup (galileanBlockDrift 1).toCLM) :
    z ∈ hornDomain ↔
      |z.ξ.2.ofLp 0| < 1 ∧ |z.t| < (1 - |z.ξ.2.ofLp 0|) ^ 2 ∧ |z.ξ.1.ofLp 0| < 1 := Iff.rfl

private lemma isOpen_hornDomain : IsOpen hornDomain := by
  have hv : Continuous fun z : KolmogorovGroup (galileanBlockDrift 1).toCLM ↦ z.ξ.2.ofLp 0 :=
    (PiLp.continuous_apply 2 _ 0).comp
      (continuous_snd.comp (continuous_kolmogorovGroup_ξ (galileanBlockDrift 1).toCLM))
  have hx : Continuous fun z : KolmogorovGroup (galileanBlockDrift 1).toCLM ↦ z.ξ.1.ofLp 0 :=
    (PiLp.continuous_apply 2 _ 0).comp
      (continuous_fst.comp (continuous_kolmogorovGroup_ξ (galileanBlockDrift 1).toCLM))
  have ht : Continuous (KolmogorovGroup.t : KolmogorovGroup (galileanBlockDrift 1).toCLM → ℝ) :=
    continuous_kolmogorovGroup_t _
  have h1 : IsOpen {z : KolmogorovGroup (galileanBlockDrift 1).toCLM | |z.ξ.2.ofLp 0| < 1} :=
    isOpen_lt hv.abs continuous_const
  have h2 : IsOpen {z : KolmogorovGroup (galileanBlockDrift 1).toCLM |
      |z.t| < (1 - |z.ξ.2.ofLp 0|) ^ 2} :=
    isOpen_lt ht.abs ((continuous_const.sub hv.abs).pow 2)
  have h3 : IsOpen {z : KolmogorovGroup (galileanBlockDrift 1).toCLM | |z.ξ.1.ofLp 0| < 1} :=
    isOpen_lt hx.abs continuous_const
  exact h1.inter (h2.inter h3)

private lemma isConnected_hornDomain : IsConnected hornDomain := by
  let e := homeomorphProdKolmogorovGroup (galileanBlockDrift 1).toCLM
  have h1mem : (1 : KolmogorovGroup (galileanBlockDrift 1).toCLM) ∈ hornDomain := by
    rw [mem_hornDomain_iff]
    simp [KolmogorovGroup.one_t, KolmogorovGroup.one_ξ]
  refine IsPathConnected.isConnected ⟨1, h1mem, fun z hz ↦ ?_⟩
  let γ : Path 1 z :=
    { toFun := fun s ↦ ⟨(s : ℝ) * z.t, ((s : ℝ) • z.ξ.1, (s : ℝ) • z.ξ.2)⟩
      continuous_toFun := by
        have hc : Continuous (fun s : unitInterval ↦ (s : ℝ)) := continuous_subtype_val
        have hg : Continuous (fun s : unitInterval ↦
            ((s : ℝ) * z.t, ((s : ℝ) • z.ξ.1, (s : ℝ) • z.ξ.2))) :=
          (hc.mul continuous_const).prodMk
            ((hc.smul continuous_const).prodMk (hc.smul continuous_const))
        refine e.comp_continuous_iff.mp ?_
        have heq : (e ∘ fun s : unitInterval ↦
            (⟨(s : ℝ) * z.t, ((s : ℝ) • z.ξ.1, (s : ℝ) • z.ξ.2)⟩ :
              KolmogorovGroup (galileanBlockDrift 1).toCLM)) =
            fun s : unitInterval ↦ ((s : ℝ) * z.t, ((s : ℝ) • z.ξ.1, (s : ℝ) • z.ξ.2)) :=
          funext fun s ↦ by
            dsimp only [e, Function.comp_def]; rw [homeomorphProdKolmogorovGroup_apply]
        rw [heq]
        exact hg
      source' := by ext <;> simp [KolmogorovGroup.one_t, KolmogorovGroup.one_ξ]
      target' := by ext <;> simp }
  refine ⟨γ, fun s ↦ ?_⟩
  rw [mem_hornDomain_iff] at hz ⊢
  rcases hz with ⟨hv, ht, hx⟩
  have hγt : (γ s).t = (s : ℝ) * z.t := rfl
  have hγx : (γ s).ξ.1 = (s : ℝ) • z.ξ.1 := rfl
  have hγv : (γ s).ξ.2 = (s : ℝ) • z.ξ.2 := rfl
  rw [hγv, hγt, hγx]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hvs : |((s : ℝ) • z.ξ.2).ofLp 0| = (s : ℝ) * |z.ξ.2.ofLp 0| := by
    simp [abs_mul, abs_of_nonneg hs0]
  have hvs_le : (s : ℝ) * |z.ξ.2.ofLp 0| ≤ |z.ξ.2.ofLp 0| :=
    mul_le_of_le_one_left (abs_nonneg _) hs1
  refine ⟨?_, ?_, ?_⟩
  · rw [hvs]; exact hvs_le.trans_lt hv
  · rw [hvs, abs_mul, abs_of_nonneg hs0]
    have hts : (s : ℝ) * |z.t| ≤ |z.t| := mul_le_of_le_one_left (abs_nonneg _) hs1
    have hsq : (1 - |z.ξ.2.ofLp 0|) ^ 2 ≤ (1 - (s : ℝ) * |z.ξ.2.ofLp 0|) ^ 2 := by
      have h0 : 0 ≤ 1 - |z.ξ.2.ofLp 0| := by linarith
      nlinarith
    exact (hts.trans_lt ht).trans_le hsq
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans_lt hx

private def hornFun (z : KolmogorovGroup (galileanBlockDrift 1).toCLM) : ℝ :=
  (1 - z.ξ.2.ofLp 0)⁻¹

/-- Strict separation between bounded-domain local spaces (Definitions `13`–`14`) and
compact-subset local spaces: on the open connected horn domain `hornDomain`,
$u(t, x, v) = (1 - v)^{-1}$ lies in
`InDomainLocalIntrinsicHolder (galileanBlockDrift 1) hornDomain 1 (1 / 2)`, whereas along
the compact singleton $K = \{1\} \subseteq \mathrm{hornDomain}$ its exit radius is $1$ and $u$ fails
to lie in `InLocalZHolder (galileanBlockDrift 1) hornDomain 0 (1 / 2)` (hence fails to lie in
`InLocalIntrinsicHolder`). -/
theorem exists_inDomainLocalIntrinsicHolder_not_inLocalZHolder :
    ∃ (B : BlockDrift 1) (_hB : B.NonDegenerate)
      (Ω : Set (KolmogorovGroup B.toCLM)) (_hΩ : IsOpen Ω) (_hΩc : IsConnected Ω)
      (u : KolmogorovGroup B.toCLM → ℝ),
      InDomainLocalIntrinsicHolder B Ω 1 (1 / 2) u ∧
        ¬ InLocalZHolder B Ω 0 (1 / 2) u ∧
        ¬ InLocalIntrinsicHolder B Ω 1 (1 / 2) u := by
  let B := galileanBlockDrift 1
  have hY_dom : InDomainLocalIntrinsicHolder B hornDomain 1 (1 / 2) hornFun := by
    rw [inDomainLocalIntrinsicHolder_iff_le_min B hornDomain zero_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)]
    refine ⟨fun Ω₀ _ ↦ ⟨0, by
      rintro r ⟨z, _, τ, _, _, rfl⟩
      simp [hornFun, expYB_ξ, B, galileanBlockDrift_toCLM, exp_smul_galileanShearCLM_apply]⟩,
      fun i ↦ ?_⟩
    obtain rfl := Fin.eq_zero i
    intro Ω₀ hΩ₀
    have hv_cont : Continuous
        fun z : KolmogorovGroup B.toCLM ↦ |z.ξ.2.ofLp 0| :=
      ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_snd.comp (continuous_kolmogorovGroup_ξ B.toCLM))).abs
    obtain ⟨z_max, hz_max_cl, hmax⟩ := hΩ₀.2.2.1.exists_isMaxOn hΩ₀.nonempty_closure
      hv_cont.continuousOn
    let M : ℝ := |z_max.ξ.2.ofLp 0|
    have hM_lt1 : M < 1 := (hΩ₀.2.2.2 hz_max_cl).1
    have hM_pos : 0 < M := by
      obtain ⟨w, hwΩ₀⟩ := hΩ₀.nonempty
      let e := homeomorphProdKolmogorovGroup B.toCLM
      obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (e.isOpenMap Ω₀ hΩ₀.1) (e w) ⟨w, hwΩ₀, rfl⟩
      let w₁ : KolmogorovGroup B.toCLM :=
        ⟨w.t, (w.ξ.1, w.ξ.2 + EuclideanSpace.single 0 (r / 2))⟩
      let w₂ : KolmogorovGroup B.toCLM :=
        ⟨w.t, (w.ξ.1, w.ξ.2 - EuclideanSpace.single 0 (r / 2))⟩
      have hw_mem : ∀ s : VecSpace 1, ‖s‖ < r →
          (⟨w.t, (w.ξ.1, w.ξ.2 + s)⟩ : KolmogorovGroup B.toCLM) ∈ Ω₀ := fun s hs ↦ by
        have hmem : e ⟨w.t, (w.ξ.1, w.ξ.2 + s)⟩ ∈ Metric.ball (e w) r := by
          rw [Metric.mem_ball, homeomorphProdKolmogorovGroup_apply,
            homeomorphProdKolmogorovGroup_apply, Prod.dist_eq, Real.dist_eq, Prod.dist_eq,
            dist_eq_norm, dist_eq_norm, sub_self, abs_zero, sub_self, norm_zero,
            add_sub_cancel_left]
          exact max_lt hr (max_lt hr hs)
        obtain ⟨q, hq, hqe⟩ := hr_ball hmem
        rwa [← e.symm_apply_apply q, hqe, e.symm_apply_apply] at hq
      have hsingle_norm : ‖EuclideanSpace.single (0 : Fin 1) (r / 2)‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
      have hw₁_mem : w₁ ∈ Ω₀ := hw_mem _ (by rw [hsingle_norm]; linarith)
      have hw₂_mem : w₂ ∈ Ω₀ := by
        change (⟨w.t, (w.ξ.1, w.ξ.2 + -EuclideanSpace.single 0 (r / 2))⟩ :
          KolmogorovGroup B.toCLM) ∈ Ω₀
        exact hw_mem _ (by rw [norm_neg, hsingle_norm]; linarith)
      have hdiff_r : |w₁.ξ.2.ofLp 0 - w₂.ξ.2.ofLp 0| = r := by
        simp [w₁, w₂, abs_of_pos hr]
      have htri : r ≤ |w₁.ξ.2.ofLp 0| + |w₂.ξ.2.ofLp 0| := by
        rw [← hdiff_r]; exact abs_sub _ _
      have hm1 : |w₁.ξ.2.ofLp 0| ≤ M := hmax (subset_closure hw₁_mem)
      have hm2 : |w₂.ξ.2.ofLp 0| ≤ M := hmax (subset_closure hw₂_mem)
      linarith
    have hδ_le : domainExitRadius B hornDomain (closure Ω₀) ≤ (1 - M) ^ 2 := by
      have h1 := domainExitRadius_le_exitRadius B (Ω := hornDomain) hz_max_cl
      refine h1.trans ?_
      rw [exitRadius_def]
      refine Real.sSup_le ?_ (sq_nonneg (1 - M))
      rintro δ₀ ⟨hδ₀0, _, hδ₀_mem⟩
      let τ : ℝ := if 0 ≤ z_max.t then δ₀ else -δ₀
      have hτ_mem : τ ∈ Set.Icc (-δ₀) δ₀ := by
        by_cases ht0 : 0 ≤ z_max.t <;> simp [τ, ht0, hδ₀0.le]
      have hY_mem : expYB B τ z_max ∈ hornDomain := (hδ₀_mem τ hτ_mem).1
      have hYt : |z_max.t + τ| < (1 - M) ^ 2 := by
        simpa [hornDomain, M, B, galileanBlockDrift_toCLM,
          exp_smul_galileanShearCLM_apply] using hY_mem.2.1
      have hδ₀_le_t : δ₀ ≤ |z_max.t + τ| := by
        by_cases ht0 : 0 ≤ z_max.t
        · simp only [τ, ht0, ↓reduceIte]
          rw [abs_of_nonneg (by linarith)]; linarith
        · have ht_neg : z_max.t < 0 := lt_of_not_ge ht0
          simp only [τ, ht0, ↓reduceIte]
          rw [abs_of_nonpos (by linarith)]; linarith
      exact hδ₀_le_t.trans hYt.le
    refine ⟨1 / (M * (1 - M) ^ 2), ?_⟩
    rintro r ⟨z, hzΩ₀, τ, hτ0, hτlt, rfl⟩
    have hz_v : |z.ξ.2.ofLp 0| ≤ M := hmax (subset_closure hzΩ₀)
    have h1v : 1 - M ≤ 1 - z.ξ.2.ofLp 0 := by linarith [(abs_le.mp hz_v).2]
    have h1v_pos : 0 < 1 - M := sub_pos.mpr hM_lt1
    have hτ_le_1M : |τ| ≤ (1 - M) ^ 2 := hτlt.le.trans hδ_le
    have h1vt : M * (1 - M) ≤ 1 - (z.ξ.2.ofLp 0 + τ) := by
      have hz_ub : z.ξ.2.ofLp 0 ≤ M := (abs_le.mp hz_v).2
      have hτ_ub : τ ≤ (1 - M) ^ 2 := (abs_le.mp hτ_le_1M).2
      nlinarith
    have hM1M_pos : 0 < M * (1 - M) := mul_pos hM_pos h1v_pos
    have hdiff_eq : |hornFun (expZB B (coordBasis 0) τ z) - hornFun z| =
        |τ| / ((1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0)) := by
      have hpos1 : 0 < 1 - (z.ξ.2.ofLp 0 + τ) := lt_of_lt_of_le hM1M_pos h1vt
      have hpos2 : 0 < 1 - z.ξ.2.ofLp 0 := lt_of_lt_of_le h1v_pos h1v
      have h1a : 1 - (z.ξ.2.ofLp 0 + τ) ≠ 0 := hpos1.ne'
      have h1b : 1 - z.ξ.2.ofLp 0 ≠ 0 := hpos2.ne'
      simp only [hornFun, expZB_ξ, PiLp.add_apply, PiLp.smul_apply, coordBasis_apply, ↓reduceIte,
        smul_eq_mul, mul_one]
      have heq : (1 - (z.ξ.2.ofLp 0 + τ))⁻¹ - (1 - z.ξ.2.ofLp 0)⁻¹ =
          τ / ((1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0)) := by
        field_simp; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hpos1 hpos2)]
    have hτ_le1 : |τ| ≤ 1 := hτlt.le.trans (domainExitRadius_le_one B hΩ₀.nonempty_closure)
    have htau_div : |τ| / |τ| ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hτ0 _)]
      calc |τ| = |τ| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |τ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ0 hτ_le1 (by norm_num)
    have hden_ge : M * (1 - M) ^ 2 ≤ (1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0) := by
      calc M * (1 - M) ^ 2 = (M * (1 - M)) * (1 - M) := by ring
        _ ≤ (1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0) :=
          mul_le_mul h1vt h1v h1v_pos.le (by linarith)
    rw [hdiff_eq, div_div, mul_comm ((1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0)),
      ← div_div]
    calc (|τ| / |τ| ^ (1 / 2 : ℝ)) / ((1 - (z.ξ.2.ofLp 0 + τ)) * (1 - z.ξ.2.ofLp 0))
      _ ≤ 1 / (M * (1 - M) ^ 2) :=
        div_le_div₀ zero_le_one htau_div (by positivity) hden_ge
  have hnotZ : ¬ InLocalZHolder B hornDomain 0 (1 / 2) hornFun := by
    intro hZ
    have h1mem : (1 : KolmogorovGroup B.toCLM) ∈ hornDomain := by
      dsimp only [B]; rw [mem_hornDomain_iff]
      simp [KolmogorovGroup.one_t, KolmogorovGroup.one_ξ]
    have hbdd := (inLocalZHolder_def B hornDomain 0 (1 / 2) hornFun).mp hZ {1}
      isCompact_singleton (Set.singleton_nonempty 1) (Set.singleton_subset_iff.mpr h1mem)
    obtain ⟨M, hM⟩ := hbdd
    have hExit : domainExitRadius B hornDomain ({1} : Set (KolmogorovGroup B.toCLM)) = 1 := by
      have heq1 : domainExitRadius B hornDomain ({1} : Set (KolmogorovGroup B.toCLM)) =
          exitRadius B hornDomain 1 := by
        rw [domainExitRadius_def, Set.image_singleton, csInf_singleton]
      rw [heq1]
      refine le_antisymm (exitRadius_le_one _ _ _) ?_
      have h_all : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ < 1 →
          ∀ τ ∈ Set.Icc (-δ₀) δ₀, expYB B τ 1 ∈ hornDomain ∧
            ∀ i : Fin 1, expZB B (coordBasis i) τ 1 ∈ hornDomain := by
        intro δ₀ hδ₀0 hδ₀1 τ hτ
        have hτ_abs : |τ| ≤ δ₀ := abs_le.mpr hτ
        have hτ_lt1 : |τ| < 1 := hτ_abs.trans_lt hδ₀1
        constructor
        · dsimp only [B]; rw [mem_hornDomain_iff]
          simp only [expYB_ξ, galileanBlockDrift_toCLM, KolmogorovGroup.one_ξ, map_zero,
            Prod.snd_zero, PiLp.zero_apply, abs_zero, expYB_t, KolmogorovGroup.one_t,
            zero_add, sub_zero, one_pow, Prod.fst_zero]
          exact ⟨zero_lt_one, hτ_lt1, zero_lt_one⟩
        · intro i; obtain rfl := Fin.eq_zero i
          dsimp only [B]; rw [mem_hornDomain_iff]
          simp only [expZB_t, expZB_ξ, KolmogorovGroup.one_t, KolmogorovGroup.one_ξ,
            Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, zero_add,
            PiLp.smul_apply, coordBasis_apply, ↓reduceIte, smul_eq_mul, mul_one, abs_zero]
          exact ⟨hτ_lt1, sq_pos_of_pos (sub_pos.mpr hτ_lt1), zero_lt_one⟩
      by_contra hlt
      have h_lt1 : exitRadius B hornDomain 1 < 1 := lt_of_not_ge hlt
      let δ₀ : ℝ := max (1 / 2) ((exitRadius B hornDomain 1 + 1) / 2)
      have hδ₀0 : 0 < δ₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hδ₀1 : δ₀ < 1 := max_lt (by norm_num) (by linarith)
      have hδ₀_gt : exitRadius B hornDomain 1 < δ₀ :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hδ₀_mem : δ₀ ≤ exitRadius B hornDomain 1 := by
        rw [exitRadius_def]
        exact le_csSup ⟨1, fun _ h ↦ h.2.1⟩ ⟨hδ₀0, hδ₀1.le, h_all δ₀ hδ₀0 hδ₀1⟩
      linarith
    let K_m : ℝ := max M 0 + 3
    let τ : ℝ := 1 - 1 / K_m
    have hKm_ge : 3 ≤ K_m := by linarith [le_max_right M 0]
    have hτ_ge : 2 / 3 ≤ τ := by
      have hinv : 1 / K_m ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hKm_ge
      dsimp [τ]; linarith
    have hτ_pos : 0 < τ := by linarith
    have hτ_lt1 : τ < 1 := by
      have : 0 < 1 / K_m := by positivity
      dsimp [τ]; linarith
    have hτ_exit : |τ| < domainExitRadius B hornDomain ({1} : Set (KolmogorovGroup B.toCLM)) := by
      rw [hExit, abs_of_pos hτ_pos]; exact hτ_lt1
    have hmem_flow :
        |hornFun (expZB B (coordBasis 0) τ 1) - hornFun 1| / |τ| ^ (1 / 2 : ℝ) ∈
          {r : ℝ | ∃ z ∈ ({1} : Set (KolmogorovGroup B.toCLM)), ∃ τ' : ℝ,
            0 < |τ'| ∧ |τ'| < domainExitRadius B hornDomain {1} ∧
            r = |hornFun (expZB B (coordBasis 0) τ' z) - hornFun z| / |τ'| ^ (1 / 2 : ℝ)} :=
      ⟨1, Set.mem_singleton 1, τ, abs_pos.mpr hτ_pos.ne', hτ_exit, rfl⟩
    have hval_ge : K_m - 1 ≤
        |hornFun (expZB B (coordBasis 0) τ 1) - hornFun 1| / |τ| ^ (1 / 2 : ℝ) := by
      have h1τ : 1 - τ = 1 / K_m := by dsimp [τ]; ring
      have hinv : (1 - τ)⁻¹ = K_m := by rw [h1τ, one_div, inv_inv]
      have hfun : hornFun (expZB B (coordBasis 0) τ 1) - hornFun 1 = K_m - 1 := by
        simp [hornFun, expZB_ξ, KolmogorovGroup.one_ξ, hinv]
      rw [hfun, abs_of_nonneg (by linarith)]
      have hpow_le : |τ| ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (by rw [abs_of_pos hτ_pos]; exact hτ_lt1.le) (by norm_num)
      exact le_div_self (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr hτ_pos.ne') _) hpow_le
    have hM_ge := hM hmem_flow
    linarith [le_max_left M 0]
  refine ⟨B, galileanBlockDrift_nonDegenerate 1, hornDomain, isOpen_hornDomain,
    isConnected_hornDomain, hornFun, hY_dom, hnotZ, fun hIn ↦ ?_⟩
  rw [inLocalIntrinsicHolder_iff_le_min B hornDomain zero_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ≤ min 1 1)] at hIn
  exact hnotZ (hIn.2 0)

end SeparationCounterexample

end Papers.arxiv_2309_16350
