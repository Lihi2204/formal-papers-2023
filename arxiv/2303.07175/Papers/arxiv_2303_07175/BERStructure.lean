/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.ConstrainedSaddle

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-!
# NESS Minimization and BER Duality Structures for Reduced B-Functions

Formalizes NESS minimization (`pr:NESS.Min.Lag`) with its sign and outer-saddle repairs,
and the BER duality structure characterization (`de:DualityStruct`, `pr:CondsDualStruc`,
`th:Lred.DualityStr`) for reduced B-functions `bFunRed`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2303_07175

section Helpers

private lemma ne_bot_of_nonneg {a : EReal} (ha : 0 ≤ a) : a ≠ ⊥ := fun h ↦ by simp [h] at ha

private lemma ne_bot_of_le_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hab : a ≤ b) : b ≠ ⊥ :=
  fun hb ↦ ha (le_bot_iff.mp (hb ▸ hab))

private lemma ereal_neg_coe_sub (r : ℝ) {a : EReal} (ha : a ≠ ⊥) :
    -((r : EReal) - a) = ((-r : ℝ) : EReal) + a := by
  induction a with
  | bot => exact absurd rfl ha
  | top => simp
  | coe _ =>
    simp only [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma ereal_neg_sub_coe {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    -(a - (r : EReal)) = -a + (r : EReal) := by
  induction a with
  | bot => exact absurd rfl ha
  | top => simp
  | coe _ =>
    simp only [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

private lemma ereal_biInf_sub_coe {ι : Type*} (S : Set ι) (f : ι → EReal) (r : ℝ) :
    (⨅ i ∈ S, f i) - (r : EReal) = ⨅ i ∈ S, (f i - (r : EReal)) := by
  refine le_antisymm (le_iInf₂ fun i hi ↦ EReal.sub_le_sub (iInf₂_le i hi) le_rfl) ?_
  generalize hm : (⨅ i ∈ S, (f i - (r : EReal))) = m; induction m with
  | bot => exact bot_le
  | top =>
    suffices ∀ i ∈ S, f i = ⊤ by
      rw [le_antisymm le_top (le_iInf₂ fun i hi ↦ (this i hi).ge), EReal.top_sub_coe]
    intro i hi; have hi' := hm ▸ iInf₂_le i hi; rw [top_le_iff] at hi'; by_contra hne
    rcases eq_or_ne (f i) ⊥ with hb | hb
    · simp [hb] at hi'
    · lift f i to ℝ using ⟨hne, hb⟩ with s
      rw [← EReal.coe_sub] at hi'; exact EReal.coe_ne_top _ hi'
  | coe c =>
    have hle : ((c + r : ℝ) : EReal) ≤ ⨅ i ∈ S, f i := le_iInf₂ fun i hi ↦ by
      have hi' := hm ▸ iInf₂_le i hi
      rcases eq_or_ne (f i) ⊤ with ht | ht
      · rw [ht]; exact le_top
      · have hb : f i ≠ ⊥ := fun hb ↦ by
          rw [hb, EReal.bot_sub] at hi'; exact EReal.coe_ne_bot c (le_bot_iff.mp hi')
        lift f i to ℝ using ⟨ht, hb⟩ with s; rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hi'
        exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hsub := EReal.sub_le_sub hle (le_refl (r : EReal))
    rwa [← EReal.coe_sub, add_sub_cancel_right] at hsub

private lemma ereal_sub_coe_eq_zero_iff {d : EReal} {r : ℝ} (hle : (r : EReal) ≤ d) :
    d - (r : EReal) = 0 ↔ d = (r : EReal) := by
  induction d with
  | bot => exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot r)
  | top => simp
  | coe _ => rw [← EReal.coe_sub, EReal.coe_eq_zero, EReal.coe_eq_coe_iff, sub_eq_zero]

private lemma precomp_DE_eval {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    {η : StrongDual ℝ Y} {u : X} (hu : ContinuousLinearMap.precomp ℝ P (DE u) = -η) (y : Y) :
    η y = (-DE u) (P y) := by
  have h := congrArg (fun f : StrongDual ℝ Y ↦ f y) hu
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, neg_apply] at h ⊢
  linarith

private lemma convex_epigraph_add_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + (c : EReal) ≤ (p.2 : EReal)} := by
  have hiff (z : EReal) (r : ℝ) : z + (c : EReal) ≤ (r : EReal) ↔ z ≤ ((r - c : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).symm
  rintro ⟨x, s⟩ hp ⟨y, t⟩ hq a b ha hb hab; simp only [Set.mem_ofPred_eq, hiff] at hp hq ⊢
  have hc := hf (x := (x, s - c)) (y := (y, t - c)) hp hq ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hc ⊢
  rwa [show a * s + b * t - c = a * (s - c) + b * (t - c) by
    calc a * s + b * t - c = a * s + b * t - (a + b) * c := by rw [hab, one_mul]
      _ = a * (s - c) + b * (t - c) := by ring]

private lemma lowerSemicontinuous_add_const {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : LowerSemicontinuous f) (c : ℝ) : LowerSemicontinuous (fun x ↦ f x + (c : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage] at hf ⊢; intro r; induction r with
  | bot =>
    rw [show (fun x ↦ f x + (c : EReal)) ⁻¹' Iic ⊥ = f ⁻¹' Iic ⊥ by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff]
      exact ⟨fun h ↦ (EReal.add_eq_bot_iff.mp h).resolve_right (EReal.coe_ne_bot c),
        fun h ↦ by rw [h, EReal.bot_add]⟩]; exact hf ⊥
  | top =>
    rw [show (fun x ↦ f x + (c : EReal)) ⁻¹' Iic ⊤ = Set.univ by ext x; simp]
    exact isClosed_univ
  | coe s =>
    rw [show (fun x ↦ f x + (c : EReal)) ⁻¹' Iic (s : EReal) = f ⁻¹' Iic ((s - c : ℝ) : EReal) by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).symm]
    exact hf ((s - c : ℝ) : EReal)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma e2_single_coord (a b : ℝ) :
    ((a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) : E2) 0 = a) ∧
    ((a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) : E2) 1 = b) := by
  simp [EuclideanSpace.single]

private lemma e2_dual_pairing (ξ : StrongDual ℝ E2) (v : E2) :
    let z := (InnerProductSpace.toDual ℝ E2).symm ξ
    ξ v = z 0 * v 0 + z 1 * v 1 := by
  intro z
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [show ξ v = inner ℝ z v by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]]
  conv_lhs => rw [hv]
  rw [inner_add_right, inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]; simp only [starRingEnd_apply, star_trivial, one_mul]; ring

private lemma e2_toDual_apply (w v : E2) :
    InnerProductSpace.toDual ℝ E2 w v = w 0 * v 0 + w 1 * v 1 := by
  simpa using e2_dual_pairing (InnerProductSpace.toDual ℝ E2 w) v

private lemma convexOn_half_sq_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun v ↦ (1 / 2 : ℝ) * (L v) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul, map_add, map_smul]
  have hid : a * ((1 / 2 : ℝ) * (L x) ^ 2) + b * ((1 / 2 : ℝ) * (L y) ^ 2) -
      (1 / 2 : ℝ) * (a * L x + b * L y) ^ 2 = (1 / 2 : ℝ) * a * b * (L x - L y) ^ 2 := by
    calc a * ((1 / 2 : ℝ) * (L x) ^ 2) + b * ((1 / 2 : ℝ) * (L y) ^ 2) -
          (1 / 2 : ℝ) * (a * L x + b * L y) ^ 2
        = a * ((1 / 2 : ℝ) * (L x) ^ 2) * (a + b) + b * ((1 / 2 : ℝ) * (L y) ^ 2) * (a + b) -
            (1 / 2 : ℝ) * (a * L x + b * L y) ^ 2 := by rw [hab, mul_one, mul_one]
      _ = (1 / 2 : ℝ) * a * b * (L x - L y) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L x - L y))]

private lemma isDissipPotential_congr {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {R R' : X → X → EReal} (hR : IsDissipPotential R)
    (h : ∀ u v, R u v = R' u v) : IsDissipPotential R' := by
  convert hR using 2; exact funext fun u ↦ funext fun v ↦ (h u v).symm

end Helpers

/-! ### NESS as minimizers and errata counterexamples -/

section NESSMinimizer

section General

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Repaired minimization objective for NESS: $\mathcal{R}(u, \mathbb{P} y) -
\langle \eta, y \rangle_Y + \mathcal{R}^*(u, -\mathrm{D}\mathcal{E}(u))$. -/
def nessMinObjective (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (u : X) (y : Y) : EReal :=
  R u (P y) - (η y : EReal) + dissipConj R u (-DE u)

/-- Definitional equality for `nessMinObjective`. -/
theorem nessMinObjective_def (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (u : X) (y : Y) :
    nessMinObjective R DE P η u y = R u (P y) - (η y : EReal) + dissipConj R u (-DE u) := (rfl)

/-- Pointwise evaluation formula for `nessMinObjective`. -/
@[simp, grind =]
theorem nessMinObjective_apply (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : Y →L[ℝ] X)
    (η : StrongDual ℝ Y) (u : X) (y : Y) :
    nessMinObjective R DE P η u y = R u (P y) - (η y : EReal) + dissipConj R u (-DE u) := (rfl)

/-- Along feasible `u` with $\mathbb{P}^* \mathrm{D}\mathcal{E}(u) = -\eta$, the repaired
minimization objective `nessMinObjective` is nonnegative everywhere. -/
theorem nessMinObjective_nonneg {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y} {u : X}
    (hu : ContinuousLinearMap.precomp ℝ P (DE u) = -η) (y : Y) :
    0 ≤ nessMinObjective R DE P η u y := by
  rw [nessMinObjective_apply, precomp_DE_eval hu y, sub_eq_add_neg, add_right_comm,
    ← sub_eq_add_neg]
  have hfy := fenchelYoung_dissipRate hR u (P y) (-DE u); rw [dissipRate_apply] at hfy
  have hsub := EReal.sub_le_sub hfy (le_refl (((-DE u) (P y) : ℝ) : EReal))
  rwa [← EReal.coe_sub, sub_self, EReal.coe_zero] at hsub

/-- Null-minimizer characterization: for feasible `u`, `nessMinObjective` vanishes at `(u, y)`
iff `(u, y, η)` solves `IsNESSEqn`. -/
theorem nessMinObjective_eq_zero_iff_isNESSEqn {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y} {u : X}
    (hu : ContinuousLinearMap.precomp ℝ P (DE u) = -η) (y : Y) :
    nessMinObjective R DE P η u y = 0 ↔ IsNESSEqn R DE P u y η := by
  rw [nessMinObjective_apply, precomp_DE_eval hu y, sub_eq_add_neg, add_right_comm,
    ← sub_eq_add_neg, ← dissipRate_apply,
    ereal_sub_coe_eq_zero_iff (fenchelYoung_dissipRate hR u (P y) (-DE u)),
    dissipRate_eq_pairing_iff_mem_subdifferential,
    ← mem_subdifferential_dissipConj_iff hR u (P y) (-DE u), isNESSEqn_iff]
  exact ⟨fun h ↦ ⟨h, hu⟩, fun h ↦ h.1⟩

/-- Helper deriving Maas–Mielke strong duality at a fixed state `u` from reflexivity and
continuity qualification. -/
theorem sInf_dissipConj_eq_iSup_port_of_qualification {R : X → X → EReal}
    (hR : IsDissipPotential R)
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (P : Y →L[ℝ] X) (η : StrongDual ℝ Y) (u : X)
    (hqual : ∃ (y₀ : Y) (U : Set X) (M : ℝ), U ∈ 𝓝 (P y₀) ∧ ∀ x ∈ U, R u x ≤ (M : EReal)) :
    (⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}, dissipConj R u ξ) =
      ⨆ y : Y, (η y : EReal) - R u (P y) := by
  have hd := dissipConj_portPrimalDissip_eq_sInf ⟨fun _ v ↦ hR.nonneg u v, fun _ ↦ hR.zero_eq u,
    fun _ ↦ hR.lowerSemicontinuous u, fun _ ↦ hR.convex_epigraph u⟩ hX hY P hqual η
  simp only [dissipConj_apply] at hd ⊢; rw [← hd, TauCeti.fenchelConjugate_apply]
  simp only [TauCeti.strongDualPairing_apply, portPrimalDissip_apply]

/-- Converse NESS minimization characterization: if `(uBar, ξBar)` is a constrained saddle
point, `yBar` attains `⨆ y, ⟨η, y⟩ - R(uBar, P y)`, and strong duality holds at every
feasible `u`, then `(uBar, yBar)` minimizes `nessMinObjective` over feasible `(u, y)`. -/
theorem isMinOn_nessMinObjective_of_isConstrainedSaddle {R : X → X → EReal}
    (hR : IsDissipPotential R) {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {ξBar : StrongDual ℝ X} {yBar : Y}
    (hs : IsConstrainedSaddle R DE P η uBar ξBar)
    (hyBar : IsMaxOn (fun y ↦ (η y : EReal) - R uBar (P y)) Set.univ yBar)
    (hdual : ∀ u : X, ContinuousLinearMap.precomp ℝ P (DE u) = -η →
      (⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}, dissipConj R u ξ) =
        ⨆ y : Y, (η y : EReal) - R u (P y)) :
    IsMinOn (Function.uncurry (nessMinObjective R DE P η))
      ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η} ×ˢ Set.univ) (uBar, yBar) := by
  rintro ⟨u, y⟩ ⟨hu, _⟩
  change nessMinObjective R DE P η uBar yBar ≤ nessMinObjective R DE P η u y
  simp only [nessMinObjective_apply]
  rcases eq_or_ne (dissipConj R u (-DE u)) ⊤ with hutop | hutop
  · rw [hutop, EReal.add_top_of_ne_bot (by
      rw [sub_eq_add_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hR.ne_bot u (P y), EReal.coe_ne_bot _⟩)]; exact le_top
  have huBar_top : dissipConj R uBar (-DE uBar) ≠ ⊤ := fun htop ↦ by
    have hle := (hs.2.2 u hu ξBar hs.2.1).1
    rw [bFun_apply, bFun_apply, htop, EReal.sub_top, le_bot_iff] at hle
    lift dissipConj R u (-DE u) to ℝ using ⟨hutop, dissipConj_ne_bot hR u (-DE u)⟩ with ru
    rcases eq_or_ne (dissipConj R u ξBar) ⊤ with htop2 | htop2
    · rw [htop2, EReal.top_sub_coe] at hle; simp at hle
    · lift dissipConj R u ξBar to ℝ using ⟨htop2, dissipConj_ne_bot hR u ξBar⟩ with su
      rw [← EReal.coe_sub] at hle; exact EReal.coe_ne_bot _ hle
  obtain ⟨rBar, hrBar⟩ : ∃ r : ℝ, dissipConj R uBar (-DE uBar) = r :=
    ⟨_, (EReal.coe_toReal huBar_top (dissipConj_ne_bot hR uBar (-DE uBar))).symm⟩
  obtain ⟨ru, hru⟩ : ∃ r : ℝ, dissipConj R u (-DE u) = r :=
    ⟨_, (EReal.coe_toReal hutop (dissipConj_ne_bot hR u (-DE u))).symm⟩
  let V₀ : Set (StrongDual ℝ X) := {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
  have hsup_uBar : ((η yBar : EReal) - R uBar (P yBar)) = ⨅ ξ ∈ V₀, dissipConj R uBar ξ := by
    rw [hdual uBar hs.1]; exact le_antisymm
      (le_iSup (fun v ↦ (η v : EReal) - R uBar (P v)) yBar) (iSup_le fun v ↦ hyBar (mem_univ v))
  have hle_u : ((η y : EReal) - R u (P y)) ≤ ⨅ ξ ∈ V₀, dissipConj R u ξ := by
    rw [hdual u hu]; exact le_iSup (fun v ↦ (η v : EReal) - R u (P v)) y
  have hsub_eq (w : X) (z : Y) : R w (P z) - (η z : EReal) = -((η z : EReal) - R w (P z)) := by
    rw [ereal_neg_coe_sub (η z) (hR.ne_bot w (P z)), add_comm, sub_eq_add_neg, EReal.coe_neg]
  have hne_bot_inf (w : X) : (⨅ ξ ∈ V₀, dissipConj R w ξ) ≠ ⊥ :=
    ne_bot_of_nonneg (le_iInf₂ fun ξ _ ↦ dissipConj_nonneg hR w ξ)
  have hinf_eq (w : X) (r : ℝ) (hr : dissipConj R w (-DE w) = r) :
      (⨅ ξ ∈ V₀, bFun R DE w ξ) = (⨅ ξ ∈ V₀, dissipConj R w ξ) - (r : EReal) := by
    rw [ereal_biInf_sub_coe V₀ (dissipConj R w) r]
    exact iInf_congr fun ξ ↦ iInf_congr fun _ ↦ by rw [bFun_apply, hr]
  have hinf_cmp : ⨅ ξ ∈ V₀, bFun R DE u ξ ≤ ⨅ ξ ∈ V₀, bFun R DE uBar ξ :=
    (iInf₂_le ξBar hs.2.1).trans
      ((hs.2.2 u hu ξBar hs.2.1).1.trans (le_iInf₂ fun ξ hξ ↦ (hs.2.2 uBar hs.1 ξ hξ).2))
  calc R uBar (P yBar) - (η yBar : EReal) + dissipConj R uBar (-DE uBar)
      = -(⨅ ξ ∈ V₀, dissipConj R uBar ξ) + (rBar : EReal) := by rw [hsub_eq, hsup_uBar, hrBar]
    _ = -(⨅ ξ ∈ V₀, bFun R DE uBar ξ) := by
          rw [hinf_eq uBar rBar hrBar, ereal_neg_sub_coe (hne_bot_inf uBar) rBar]
    _ ≤ -(⨅ ξ ∈ V₀, bFun R DE u ξ) := EReal.neg_le_neg_iff.mpr hinf_cmp
    _ = -(⨅ ξ ∈ V₀, dissipConj R u ξ) + (ru : EReal) := by
          rw [hinf_eq u ru hru, ereal_neg_sub_coe (hne_bot_inf u) ru]
    _ ≤ R u (P y) - (η y : EReal) + dissipConj R u (-DE u) := by
          rw [hsub_eq u y, hru]; exact add_le_add (EReal.neg_le_neg_iff.mpr hle_u) le_rfl

/-- Repaired forward implication for general state-dependent dissipation: given a dual
minimizer `ξBar` at `uBar` together with the outer saddle inequality over feasible `u`,
`(uBar, ξBar)` is a constrained saddle point. -/
theorem isConstrainedSaddle_of_argmin_outer {R : X → X → EReal}
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {ξBar : StrongDual ℝ X}
    (huBar : ContinuousLinearMap.precomp ℝ P (DE uBar) = -η)
    (hξBar : ContinuousLinearMap.precomp ℝ P ξBar = η)
    (hξBar_min : ∀ ξ : StrongDual ℝ X, ContinuousLinearMap.precomp ℝ P ξ = η →
      dissipConj R uBar ξBar ≤ dissipConj R uBar ξ)
    (houter : ∀ u : X, ContinuousLinearMap.precomp ℝ P (DE u) = -η →
      bFun R DE u ξBar ≤ bFun R DE uBar ξBar) :
    IsConstrainedSaddle R DE P η uBar ξBar :=
  ⟨huBar, hξBar, fun u hu ξ hξ ↦ ⟨houter u hu, EReal.sub_le_sub (hξBar_min ξ hξ) le_rfl⟩⟩

/-- Repaired forward implication for state-independent dissipation `R₀`: any global minimizer
`(uBar, yBar)` of `nessMinObjective` with finite value, paired with any dual minimizer `ξBar`
over `{ξ | P^* ξ = η}`, yields a constrained saddle point `(uBar, ξBar)`. -/
theorem isConstrainedSaddle_of_isMinOn_nessMinObjective {R₀ : X → EReal}
    (hR : IsDissipPotential (fun _ : X ↦ R₀))
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {yBar : Y} {ξBar : StrongDual ℝ X}
    (huBar : ContinuousLinearMap.precomp ℝ P (DE uBar) = -η)
    (hmin : IsMinOn (Function.uncurry (nessMinObjective (fun _ : X ↦ R₀) DE P η))
      ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η} ×ˢ Set.univ) (uBar, yBar))
    (hfin_obj : nessMinObjective (fun _ : X ↦ R₀) DE P η uBar yBar ≠ ⊤)
    (hξBar : ContinuousLinearMap.precomp ℝ P ξBar = η)
    (hξBar_min : ∀ ξ : StrongDual ℝ X, ContinuousLinearMap.precomp ℝ P ξ = η →
      dissipConj (fun _ : X ↦ R₀) uBar ξBar ≤ dissipConj (fun _ : X ↦ R₀) uBar ξ) :
    IsConstrainedSaddle (fun _ : X ↦ R₀) DE P η uBar ξBar := by
  refine isConstrainedSaddle_of_argmin_outer huBar hξBar hξBar_min fun u hu ↦ ?_
  have hle : nessMinObjective (fun _ : X ↦ R₀) DE P η uBar yBar ≤
      nessMinObjective (fun _ : X ↦ R₀) DE P η u yBar := hmin (Set.mk_mem_prod hu (mem_univ yBar))
  simp only [nessMinObjective_apply] at hle hfin_obj
  have hR_top : R₀ (P yBar) ≠ ⊤ := fun htop ↦ hfin_obj (by
    rw [htop, EReal.top_sub_coe, EReal.top_add_of_ne_bot (dissipConj_ne_bot hR uBar (-DE uBar))])
  lift R₀ (P yBar) to ℝ using ⟨hR_top, hR.ne_bot 0 (P yBar)⟩ with rP
  have hDE_min : dissipConj (fun _ : X ↦ R₀) uBar (-DE uBar) ≤
      dissipConj (fun _ : X ↦ R₀) u (-DE u) := by
    rcases eq_or_ne (dissipConj (fun _ : X ↦ R₀) u (-DE u)) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · have huBar_top : dissipConj (fun _ : X ↦ R₀) uBar (-DE uBar) ≠ ⊤ := fun htop2 ↦
        hfin_obj (by rw [htop2, ← EReal.coe_sub, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
      lift dissipConj (fun _ : X ↦ R₀) uBar (-DE uBar) to ℝ using
        ⟨huBar_top, dissipConj_ne_bot hR uBar (-DE uBar)⟩ with r1
      lift dissipConj (fun _ : X ↦ R₀) u (-DE u) to ℝ using
        ⟨htop, dissipConj_ne_bot hR u (-DE u)⟩ with r2
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  rw [bFun_apply, bFun_apply]; exact EReal.sub_le_sub le_rfl hDE_min

/-- For general state-dependent `R`, any feasible null-minimizer `(uBar, yBar)` already solves
`IsNESSEqn` and makes `-DE uBar` a minimizer of `dissipConj R uBar` on `{ξ | P^* ξ = η}`. -/
theorem isNESSEqn_of_nessMinObjective_eq_zero {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {yBar : Y} (huBar : ContinuousLinearMap.precomp ℝ P (DE uBar) = -η)
    (hnull : nessMinObjective R DE P η uBar yBar = 0) :
    IsNESSEqn R DE P uBar yBar η ∧
      ∀ ξ : StrongDual ℝ X, ContinuousLinearMap.precomp ℝ P ξ = η →
        dissipConj R uBar (-DE uBar) ≤ dissipConj R uBar ξ := by
  have heqn := (nessMinObjective_eq_zero_iff_isNESSEqn hR huBar yBar).mp hnull
  refine ⟨heqn, fun ξ hξ ↦ ?_⟩
  have hsub := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing.flip heqn.1 ξ
  have hpair : TauCeti.strongDualPairing.flip (ξ - -DE uBar) (P yBar) = 0 := by
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, sub_apply, neg_apply]
    have h1 : ξ (P yBar) = η yBar := congrArg (fun f : StrongDual ℝ Y ↦ f yBar) hξ
    have h2 := precomp_DE_eval huBar yBar; rw [neg_apply] at h2; linarith
  simpa only [hpair, EReal.coe_zero, add_zero] using hsub

/-- For state-independent dissipation `R₀`, any feasible null-minimizer `(uBar, yBar)` gives
both a NESS solution and a null constrained saddle point `(uBar, -DE uBar)` unconditionally. -/
theorem isNullConstrainedSaddle_of_nessMinObjective_eq_zero_stateIndep {R₀ : X → EReal}
    (hR : IsDissipPotential (fun _ : X ↦ R₀))
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {yBar : Y} (huBar : ContinuousLinearMap.precomp ℝ P (DE uBar) = -η)
    (hnull : nessMinObjective (fun _ : X ↦ R₀) DE P η uBar yBar = 0) :
    IsNESSEqn (fun _ : X ↦ R₀) DE P uBar yBar η ∧
      IsNullConstrainedSaddle (fun _ : X ↦ R₀) DE P η uBar (-DE uBar) := by
  obtain ⟨heqn, hξmin⟩ := isNESSEqn_of_nessMinObjective_eq_zero hR huBar hnull
  have hmin : IsMinOn (Function.uncurry (nessMinObjective (fun _ : X ↦ R₀) DE P η))
      ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η} ×ˢ Set.univ) (uBar, yBar) := by
    rintro ⟨u, y⟩ ⟨hu, _⟩; change nessMinObjective _ _ _ _ _ _ ≤ _
    rw [hnull]; exact nessMinObjective_nonneg hR hu y
  have hsad := isConstrainedSaddle_of_isMinOn_nessMinObjective hR huBar hmin
    (by rw [hnull]; exact EReal.zero_ne_top) (by rw [map_neg, huBar, neg_neg]) hξmin
  exact ⟨heqn, isNullConstrainedSaddle_of_eq_neg_deriv hR
    (TauCeti.ne_top_of_mem_subdifferential _ heqn.1) hsad⟩

end General

section Counterexamples

/-- Counterexample showing the sign mismatch in the NESS minimization objective (`+ ⟨η, y⟩_Y` vs
`- ⟨η, y⟩_Y`): for `R v = exp v - v - 1`, `DE u = -id`, `P = id`, `η = id`, the positive-sign
objective is strictly negative at `y = -1`, while the repaired `nessMinObjective` is nonnegative
everywhere and vanishes at `y = Real.log 2`. -/
theorem minNess_sign_mismatch_counterexample :
    let R : ℝ → ℝ → EReal := fun _ v ↦ ((Real.exp v - v - 1 : ℝ) : EReal)
    let DE : ℝ → StrongDual ℝ ℝ := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
    let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let η : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    IsDissipPotential R ∧ (∀ u : ℝ, ContinuousLinearMap.precomp ℝ P (DE u) = -η) ∧
      (∀ u : ℝ, dissipConj R u (-DE u) = ((2 * Real.log 2 - 1 : ℝ) : EReal)) ∧
      R 0 (P (-1)) + (η (-1) : EReal) + dissipConj R 0 (-DE 0) < 0 ∧
      (∀ u y : ℝ, 0 ≤ nessMinObjective R DE P η u y) ∧
      (∀ u : ℝ, nessMinObjective R DE P η u (Real.log 2) = 0) := by
  intro R DE P η
  have hR : IsDissipPotential R := ⟨fun _ v ↦ EReal.coe_nonneg.mpr
      (by linarith [Real.add_one_le_exp v]),
    fun _ ↦ by simp only [R, Real.exp_zero, sub_zero, sub_self, EReal.coe_zero],
    fun _ ↦ (continuous_coe_real_ereal.comp
      ((Real.continuous_exp.sub continuous_id).sub continuous_const)).lowerSemicontinuous,
    fun _ ↦ by
      have hconv : ConvexOn ℝ Set.univ (fun v : ℝ ↦ Real.exp v - v - 1) := by
        convert convexOn_exp.sub ((ContinuousLinearMap.id ℝ ℝ).toLinearMap.concaveOn
          convex_univ |>.add (concaveOn_const 1 convex_univ)) using 2 with v
        change _ = Real.exp v - (v + 1); ring
      simpa only [Set.mem_univ, ite_true, R] using
        TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv⟩
  have hfeas : ∀ u : ℝ, ContinuousLinearMap.precomp ℝ P (DE u) = -η :=
    fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [DE, P, η]
  have hconj : ∀ u : ℝ, dissipConj R u (-DE u) = ((2 * Real.log 2 - 1 : ℝ) : EReal) := fun u ↦ by
    rw [show -DE u = ContinuousLinearMap.id ℝ ℝ from ContinuousLinearMap.ext fun _ ↦ by simp [DE],
      dissipConj_apply]
    refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ ?_) ?_
    · rw [TauCeti.strongDualPairing_apply, ContinuousLinearMap.id_apply]
      dsimp only [R]; rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hexp := Real.add_one_le_exp (v - Real.log 2)
      rw [Real.exp_sub, Real.exp_log two_pos] at hexp; linarith
    · have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (R u)
        (Real.log 2) (ContinuousLinearMap.id ℝ ℝ)
      rw [TauCeti.strongDualPairing_apply, ContinuousLinearMap.id_apply] at hsub
      dsimp only [R] at hsub; rw [Real.exp_log two_pos, ← EReal.coe_sub] at hsub
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hsub
  refine ⟨hR, hfeas, hconj, ?_, fun u y ↦ nessMinObjective_nonneg hR (hfeas u) y, fun u ↦ ?_⟩
  · rw [hconj 0]; dsimp only [R, P, η]; simp only [ContinuousLinearMap.id_apply]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    have hlog : Real.log 2 < 3 / 4 := Real.log_lt_iff_lt_exp two_pos |>.mpr (by
      have hpow : (9 / 8 : ℝ) ^ 6 ≤ (Real.exp (1 / 8)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]) 6
      rw [← Real.exp_nat_mul, show (6 : ℕ) * (1 / 8 : ℝ) = 3 / 4 by norm_num] at hpow
      linarith [show (2 : ℝ) < (9 / 8 : ℝ) ^ 6 by norm_num])
    have hexp_neg : Real.exp (-1) ≤ 27 / 64 := by
      have hpow : (4 / 3 : ℝ) ^ 3 ≤ (Real.exp (1 / 3)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)]) 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num] at hpow
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [show (64 / 27 : ℝ) ≤ (4 / 3 : ℝ) ^ 3 by norm_num]
    linarith
  · rw [nessMinObjective_apply, hconj u]; dsimp only [R, P, η]
    simp only [ContinuousLinearMap.id_apply, Real.exp_log two_pos, ← EReal.coe_sub,
      ← EReal.coe_add, EReal.coe_eq_zero]; ring

private lemma isDissipPotential_pointwise {X : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] {R : X → X → EReal}
    (h : ∀ u, IsDissipPotential (fun _ : X ↦ R u)) : IsDissipPotential R :=
  ⟨fun u v ↦ (h u).nonneg u v, fun u ↦ (h u).zero_eq u,
    fun u ↦ (h u).lowerSemicontinuous u, fun u ↦ (h u).convex_epigraph u⟩

private lemma isDissipPotential_quad2d (a b c d : ℝ) :
    IsDissipPotential (fun _ : E2 ↦ fun v : E2 ↦
      (((1 / 2 : ℝ) * (a * v 0 + b * v 1) ^ 2 +
        (1 / 2 : ℝ) * (c * v 0 + d * v 1) ^ 2 : ℝ) : EReal)) := by
  let L₀ :=
    InnerProductSpace.toDual ℝ E2 (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1)
  let L₁ :=
    InnerProductSpace.toDual ℝ E2 (c • EuclideanSpace.single 0 1 + d • EuclideanSpace.single 1 1)
  have hL₀ (v : E2) : L₀ v = a * v 0 + b * v 1 := by
    dsimp only [L₀]; rw [e2_toDual_apply, (e2_single_coord a b).1, (e2_single_coord a b).2]
  have hL₁ (v : E2) : L₁ v = c * v 0 + d * v 1 := by
    dsimp only [L₁]; rw [e2_toDual_apply, (e2_single_coord c d).1, (e2_single_coord c d).2]
  simp only [← hL₀, ← hL₁]
  refine ⟨fun _ _ ↦ EReal.coe_nonneg.mpr (by positivity), fun _ ↦ by simp [map_zero],
    fun _ ↦ (continuous_coe_real_ereal.comp ((((L₀.continuous).pow 2).const_mul (1 / 2 : ℝ)).add
      (((L₁.continuous).pow 2).const_mul (1 / 2 : ℝ)))).lowerSemicontinuous, fun _ ↦ ?_⟩
  simpa only [Set.mem_univ, ite_true, Pi.add_apply, ContinuousLinearMap.coe_coe] using
    TauCeti.convexOn_iff_convex_epigraph_ite.mp
      ((convexOn_half_sq_linear L₀.toLinearMap).add (convexOn_half_sq_linear L₁.toLinearMap))

private lemma dissipConj_quad2d_a (a : ℝ) (ξ : StrongDual ℝ E2) :
    let z := (InnerProductSpace.toDual ℝ E2).symm ξ
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun v : E2 ↦ (((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1 + a * v 0) ^ 2 : ℝ) : EReal))
      ξ = (((1 / 2 : ℝ) * (z 0 - a * z 1) ^ 2 + (1 / 2 : ℝ) * (z 1) ^ 2 : ℝ) : EReal) := by
  intro z; refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ by
    rw [TauCeti.strongDualPairing_apply, e2_dual_pairing ξ v, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; change z 0 * v 0 + z 1 * v 1 - _ ≤ _
    nlinarith [sq_nonneg (v 0 - (z 0 - a * z 1)), sq_nonneg (v 1 + a * v 0 - z 1)]) ?_
  let v₀ := z 0 - a * z 1; let v₁ := z 1 - a * v₀
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (fun v : E2 ↦
    (((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1 + a * v 0) ^ 2 : ℝ) : EReal))
    (v₀ • EuclideanSpace.single 0 1 + v₁ • EuclideanSpace.single 1 1) ξ
  rw [TauCeti.strongDualPairing_apply, e2_dual_pairing, ← EReal.coe_sub] at hsub
  obtain ⟨hv0, hv1⟩ := e2_single_coord v₀ v₁
  refine le_trans (EReal.coe_le_coe_iff.mpr (le_of_eq ?_)) hsub
  change _ = z 0 * _ + z 1 * _ - _; rw [hv0, hv1]; simp only [v₀, v₁]; ring

private lemma dissipConj_quad2d_b (c : ℝ) (ξ : StrongDual ℝ E2) :
    let z := (InnerProductSpace.toDual ℝ E2).symm ξ
    TauCeti.fenchelConjugate TauCeti.strongDualPairing
      (fun v : E2 ↦ (((1 / 2 : ℝ) * (v 0 + c * v 1) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 : ℝ) : EReal))
      ξ = (((1 / 2 : ℝ) * (z 0) ^ 2 + (1 / 2 : ℝ) * (c * z 0 - z 1) ^ 2 : ℝ) : EReal) := by
  intro z; refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun v ↦ by
    rw [TauCeti.strongDualPairing_apply, e2_dual_pairing ξ v, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; change z 0 * v 0 + z 1 * v 1 - _ ≤ _
    nlinarith [sq_nonneg (v 0 + c * v 1 - z 0), sq_nonneg (v 1 - (z 1 - c * z 0))]) ?_
  let v₁ := z 1 - c * z 0; let v₀ := z 0 - c * v₁
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (fun v : E2 ↦
    (((1 / 2 : ℝ) * (v 0 + c * v 1) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 : ℝ) : EReal))
    (v₀ • EuclideanSpace.single 0 1 + v₁ • EuclideanSpace.single 1 1) ξ
  rw [TauCeti.strongDualPairing_apply, e2_dual_pairing, ← EReal.coe_sub] at hsub
  obtain ⟨hv0, hv1⟩ := e2_single_coord v₀ v₁
  refine le_trans (EReal.coe_le_coe_iff.mpr (le_of_eq ?_)) hsub
  change _ = z 0 * _ + z 1 * _ - _; rw [hv0, hv1]; simp only [v₀, v₁]; ring

private lemma minNess_precomp_iff (ξ : StrongDual ℝ E2) :
    ContinuousLinearMap.precomp ℝ ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 (1 : ℝ) : E2)) ξ = ContinuousLinearMap.id ℝ ℝ ↔
      ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 = 1 := by
  let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let P : ℝ →L[ℝ] E2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let η : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hξP (y : ℝ) : ContinuousLinearMap.precomp ℝ P ξ y =
      y * ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 := by
    rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      e2_dual_pairing ξ (P y)]
    have hp0 : (P y) 0 = y := by simp [P, e₀, EuclideanSpace.single]
    have hp1 : (P y) 1 = 0 := by simp [P, e₀, EuclideanSpace.single]
    rw [hp0, hp1]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun y ↦ by rw [hξP y, h, mul_one]; rfl⟩
  have h1 := congrArg (fun f : StrongDual ℝ ℝ ↦ f 1) h
  change ContinuousLinearMap.precomp ℝ P ξ 1 = η 1 at h1; rw [hξP 1] at h1; simpa [η] using h1

private lemma e2_dual_eq_of_coords {ξ : StrongDual ℝ E2} {w : E2}
    (h0 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 = w 0)
    (h1 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 1 = w 1) :
    ξ = InnerProductSpace.toDual ℝ E2 w :=
  (InnerProductSpace.toDual ℝ E2).symm.injective (by
    rw [LinearIsometryEquiv.symm_apply_apply]; ext i; fin_cases i <;> simp [h0, h1])

private lemma minNess_forward_witness1 :
    let X := EuclideanSpace ℝ (Fin 2)
    let e₀ : X := EuclideanSpace.single 0 (1 : ℝ)
    let P : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    let η : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (R₁ : X → X → EReal) (DE₁ : X → StrongDual ℝ X) (ξBar₁ : StrongDual ℝ X),
      IsDissipPotential R₁ ∧ (∀ u, ContinuousLinearMap.precomp ℝ P (DE₁ u) = -η) ∧
      (∀ u y, nessMinObjective R₁ DE₁ P η 0 (1 / 2) ≤ nessMinObjective R₁ DE₁ P η u y) ∧
      (∀ u y, nessMinObjective R₁ DE₁ P η u y = nessMinObjective R₁ DE₁ P η 0 (1 / 2) →
        u = 0 ∧ y = 1 / 2) ∧
      ContinuousLinearMap.precomp ℝ P ξBar₁ = η ∧
      (∀ ξ, ContinuousLinearMap.precomp ℝ P ξ = η →
        dissipConj R₁ 0 ξBar₁ ≤ dissipConj R₁ 0 ξ ∧
          (dissipConj R₁ 0 ξ = dissipConj R₁ 0 ξBar₁ → ξ = ξBar₁)) ∧
      bFun R₁ DE₁ 0 ξBar₁ < bFun R₁ DE₁ ((2 : ℝ) • e₀) ξBar₁ ∧
      ¬ IsConstrainedSaddle R₁ DE₁ P η 0 ξBar₁ := by
  intro X e₀ P η; let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁ : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hP (y : ℝ) : P y 0 = y ∧ P y 1 = 0 := by
    dsimp only [P]; constructor
    · rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul, he₀.1, mul_one]
    · rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul, he₀.2, mul_zero]
  have heq_dual {ξ : StrongDual ℝ E2} {c0 c1 : ℝ}
      (h0 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 = c0)
      (h1 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 1 = c1) :
      ξ = InnerProductSpace.toDual ℝ E2 (c0 • e₀ + c1 • e₁) := by
    refine e2_dual_eq_of_coords ?_ ?_
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.1, he₁.1]; linarith
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.2, he₁.2]; linarith
  let a : E2 → ℝ := fun u ↦ 1 + (u 0) ^ 2 + (u 1) ^ 2
  let R₁ : E2 → E2 → EReal := fun u v ↦
    (((1 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1 + a u * v 0) ^ 2 : ℝ) : EReal)
  let DE₁ : E2 → StrongDual ℝ E2 := fun _ ↦ -(InnerProductSpace.toDual ℝ E2) e₀
  let ξBar₁ := InnerProductSpace.toDual ℝ E2 ((1 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁)
  have hDE₁_feas (u : E2) : ContinuousLinearMap.precomp ℝ P (DE₁ u) = -η := by
    rw [show DE₁ u = -(InnerProductSpace.toDual ℝ E2) e₀ from rfl, map_neg, neg_inj,
      minNess_precomp_iff, LinearIsometryEquiv.symm_apply_apply, he₀.1]
  have hDE₁_conj (u : E2) : dissipConj R₁ u (-DE₁ u) = ((1 / 2 : ℝ) : EReal) := by
    rw [dissipConj_apply, dissipConj_quad2d_a (a u) (-DE₁ u),
      show (InnerProductSpace.toDual ℝ E2).symm (-DE₁ u) = e₀ by simp [DE₁],
      he₀.1, he₀.2]; norm_num
  have hobj₁ (u : E2) (y : ℝ) : nessMinObjective R₁ DE₁ P η u y =
      (((1 / 2 : ℝ) * (1 + (a u) ^ 2) * y ^ 2 - y + 1 / 2 : ℝ) : EReal) := by
    rw [nessMinObjective_apply, hDE₁_conj u]; dsimp only [R₁, η]
    rw [ContinuousLinearMap.id_apply, (hP y).1, (hP y).2, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]; ring
  have ha0 : a 0 = 1 := by simp [a]
  have ha_ge (u : E2) : 1 ≤ a u := by dsimp only [a]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hξBar₁_z : ((InnerProductSpace.toDual ℝ E2).symm ξBar₁) 0 = 1 ∧
      ((InnerProductSpace.toDual ℝ E2).symm ξBar₁) 1 = 1 / 2 := by
    dsimp only [ξBar₁]; rw [LinearIsometryEquiv.symm_apply_apply]; constructor
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.1, he₁.1]; ring
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.2, he₁.2]; ring
  have hξBar₁_feas : ContinuousLinearMap.precomp ℝ P ξBar₁ = η :=
    (minNess_precomp_iff ξBar₁).mpr hξBar₁_z.1
  have ha2 : a ((2 : ℝ) • e₀) = 5 := by
    dsimp only [a]; rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      he₀.1, he₀.2]; norm_num
  have hgap : bFun R₁ DE₁ 0 ξBar₁ < bFun R₁ DE₁ ((2 : ℝ) • e₀) ξBar₁ := by
    rw [bFun_apply, bFun_apply, hDE₁_conj 0, hDE₁_conj ((2 : ℝ) • e₀), dissipConj_apply,
      dissipConj_apply, dissipConj_quad2d_a (a 0) ξBar₁,
      dissipConj_quad2d_a (a ((2 : ℝ) • e₀)) ξBar₁, ha2,
      ha0, hξBar₁_z.1, hξBar₁_z.2, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    norm_num
  refine ⟨R₁, DE₁, ξBar₁, isDissipPotential_pointwise fun u ↦ isDissipPotential_congr
    (isDissipPotential_quad2d 1 0 (a u) 1) fun _ v ↦ by dsimp only [R₁]; congr 2 <;> ring,
    hDE₁_feas, fun u y ↦ ?_, fun u y heq ↦ ?_, hξBar₁_feas, fun ξ hξ ↦ ?_, hgap, fun hs ↦
      not_lt_of_ge (hs.2.2 ((2 : ℝ) • e₀) (hDE₁_feas ((2 : ℝ) • e₀)) ξBar₁ hξBar₁_feas).1 hgap⟩
  · rw [hobj₁, hobj₁, EReal.coe_le_coe_iff, ha0]
    nlinarith [sq_nonneg (y - 1 / 2), sq_nonneg (a u - 1), ha_ge u, sq_nonneg y]
  · rw [hobj₁, hobj₁, EReal.coe_eq_coe_iff, ha0] at heq
    have hterm2 : 0 ≤ ((a u) ^ 2 - 1) * y ^ 2 := mul_nonneg (by nlinarith [ha_ge u]) (sq_nonneg y)
    have hy : y = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    subst hy; have hau : a u = 1 := by nlinarith [ha_ge u]
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 0 := by dsimp only [a] at hau; linarith
    have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1)])
    have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0)])
    exact ⟨by ext i; fin_cases i <;> simp [hu0, hu1], rfl⟩
  · have hz0 := (minNess_precomp_iff ξ).mp hξ
    rw [dissipConj_apply, dissipConj_apply, dissipConj_quad2d_a (a 0) ξBar₁,
      dissipConj_quad2d_a (a 0) ξ, ha0, hξBar₁_z.1, hξBar₁_z.2, hz0]
    set z := (InnerProductSpace.toDual ℝ E2).symm ξ
    refine ⟨EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (z 1 - 1 / 2)]), fun heq ↦ ?_⟩
    rw [EReal.coe_eq_coe_iff] at heq
    exact heq_dual hz0 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

private lemma minNess_forward_witness2 :
    let X := EuclideanSpace ℝ (Fin 2)
    let e₀ : X := EuclideanSpace.single 0 (1 : ℝ)
    let P : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    let η : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (R₂ : X → X → EReal) (DE₂ : X → StrongDual ℝ X) (uBar₂ : X) (ξBar₂ : StrongDual ℝ X),
      IsDissipPotential R₂ ∧ (∀ u, ContinuousLinearMap.precomp ℝ P (DE₂ u) = -η) ∧
      nessMinObjective R₂ DE₂ P η uBar₂ 1 = 0 ∧
      (∀ u y, nessMinObjective R₂ DE₂ P η u y = 0 → u = uBar₂ ∧ y = 1) ∧
      ContinuousLinearMap.precomp ℝ P ξBar₂ = η ∧
      (∀ ξ, ContinuousLinearMap.precomp ℝ P ξ = η →
        dissipConj R₂ uBar₂ ξBar₂ ≤ dissipConj R₂ uBar₂ ξ ∧
          (dissipConj R₂ uBar₂ ξ = dissipConj R₂ uBar₂ ξBar₂ → ξ = ξBar₂)) ∧
      bFun R₂ DE₂ uBar₂ ξBar₂ < bFun R₂ DE₂ 0 ξBar₂ ∧
      ¬ IsConstrainedSaddle R₂ DE₂ P η uBar₂ ξBar₂ := by
  intro X e₀ P η; let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁ : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  have hP (y : ℝ) : P y 0 = y ∧ P y 1 = 0 := by
    dsimp only [P]; constructor
    · rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul, he₀.1, mul_one]
    · rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        smul_eq_mul, he₀.2, mul_zero]
  have heq_dual {ξ : StrongDual ℝ E2} {c0 c1 : ℝ}
      (h0 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 = c0)
      (h1 : ((InnerProductSpace.toDual ℝ E2).symm ξ) 1 = c1) :
      ξ = InnerProductSpace.toDual ℝ E2 (c0 • e₀ + c1 • e₁) := by
    refine e2_dual_eq_of_coords ?_ ?_
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.1, he₁.1]; linarith
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.2, he₁.2]; linarith
  let c : E2 → ℝ := fun u ↦ u 1 - (u 0 - 1) ^ 2 - (u 1 - 1) ^ 2
  let R₂ : E2 → E2 → EReal := fun u v ↦
    (((1 / 2 : ℝ) * (v 0 + c u * v 1) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2 : ℝ) : EReal)
  let DE₂ : E2 → StrongDual ℝ E2 := fun u ↦ -(InnerProductSpace.toDual ℝ E2) (e₀ + (u 1) • e₁)
  let uBar₂ : E2 := e₀ + e₁
  let ξBar₂ := InnerProductSpace.toDual ℝ E2 ((1 : ℝ) • e₀ + (1 : ℝ) • e₁)
  have hDE₂_feas (u : E2) : ContinuousLinearMap.precomp ℝ P (DE₂ u) = -η := by
    rw [show DE₂ u = -(InnerProductSpace.toDual ℝ E2) (e₀ + (u 1) • e₁) from rfl, map_neg, neg_inj,
      minNess_precomp_iff, LinearIsometryEquiv.symm_apply_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, he₀.1, he₁.1]; ring_nf
  have hDE₂_conj (u : E2) : dissipConj R₂ u (-DE₂ u) =
      (((1 / 2 : ℝ) + (1 / 2 : ℝ) * ((u 0 - 1) ^ 2 + (u 1 - 1) ^ 2) ^ 2 : ℝ) : EReal) := by
    have hw0 : (e₀ + (u 1) • e₁) 0 = 1 := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀.1, he₁.1]; ring
    have hw1 : (e₀ + (u 1) • e₁) 1 = u 1 := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀.2, he₁.2]; ring
    rw [dissipConj_apply, dissipConj_quad2d_b (c u) (-DE₂ u),
      show (InnerProductSpace.toDual ℝ E2).symm (-DE₂ u) = e₀ + (u 1) • e₁ by simp [DE₂],
      hw0, hw1, EReal.coe_eq_coe_iff]
    dsimp only [c]; ring
  have hobj₂ (u : E2) (y : ℝ) : nessMinObjective R₂ DE₂ P η u y =
      (((1 / 2 : ℝ) * (y - 1) ^ 2 +
        (1 / 2 : ℝ) * ((u 0 - 1) ^ 2 + (u 1 - 1) ^ 2) ^ 2 : ℝ) : EReal) := by
    rw [nessMinObjective_apply, hDE₂_conj u]; dsimp only [R₂, η]
    rw [ContinuousLinearMap.id_apply, (hP y).1, (hP y).2, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]; ring
  have huBar₂_coord : uBar₂ 0 = 1 ∧ uBar₂ 1 = 1 := by
    dsimp only [uBar₂]; constructor
    · rw [PiLp.add_apply, he₀.1, he₁.1]; ring
    · rw [PiLp.add_apply, he₀.2, he₁.2]; ring
  have hξBar₂_z : ((InnerProductSpace.toDual ℝ E2).symm ξBar₂) 0 = 1 ∧
      ((InnerProductSpace.toDual ℝ E2).symm ξBar₂) 1 = 1 := by
    dsimp only [ξBar₂]; rw [LinearIsometryEquiv.symm_apply_apply]; constructor
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.1, he₁.1]; ring
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀.2, he₁.2]; ring
  have hξBar₂_feas : ContinuousLinearMap.precomp ℝ P ξBar₂ = η :=
    (minNess_precomp_iff ξBar₂).mpr hξBar₂_z.1
  have hcBar : c uBar₂ = 1 := by simp [c, huBar₂_coord.1, huBar₂_coord.2]
  have hgap₂ : bFun R₂ DE₂ uBar₂ ξBar₂ < bFun R₂ DE₂ 0 ξBar₂ := by
    rw [bFun_apply, bFun_apply, hDE₂_conj uBar₂, hDE₂_conj 0, dissipConj_apply,
      dissipConj_apply, dissipConj_quad2d_b (c uBar₂) ξBar₂, dissipConj_quad2d_b (c 0) ξBar₂,
      show c 0 = -2 by simp [c]; norm_num, huBar₂_coord.1, huBar₂_coord.2, hcBar,
      hξBar₂_z.1, hξBar₂_z.2, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    norm_num
  refine ⟨R₂, DE₂, uBar₂, ξBar₂, isDissipPotential_pointwise fun u ↦ isDissipPotential_congr
    (isDissipPotential_quad2d 1 (c u) 0 1) fun _ v ↦ by dsimp only [R₂]; congr 2 <;> ring,
    hDE₂_feas, by rw [hobj₂, huBar₂_coord.1, huBar₂_coord.2]; norm_num, fun u y heq ↦ ?_,
    hξBar₂_feas, fun ξ hξ ↦ ?_, hgap₂, fun hs ↦ not_lt_of_ge
      (hs.2.2 0 (hDE₂_feas 0) ξBar₂ hξBar₂_feas).1 hgap₂⟩
  · rw [hobj₂, EReal.coe_eq_zero] at heq
    have hs1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (y - 1) ^ 2 := by positivity
    have hs2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((u 0 - 1) ^ 2 + (u 1 - 1) ^ 2) ^ 2 := by positivity
    have hy0 : (y - 1) ^ 2 = 0 := by linarith
    have hy : y = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hy0)
    have hsq : ((u 0 - 1) ^ 2 + (u 1 - 1) ^ 2) ^ 2 = 0 := by linarith
    have hsum : (u 0 - 1) ^ 2 + (u 1 - 1) ^ 2 = 0 := sq_eq_zero_iff.mp hsq
    have hu0 : u 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1 - 1)]))
    have hu1 : u 1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0 - 1)]))
    exact ⟨by ext i; fin_cases i <;> simp [hu0, hu1, huBar₂_coord.1, huBar₂_coord.2], hy⟩
  · have hz0 := (minNess_precomp_iff ξ).mp hξ
    rw [dissipConj_apply, dissipConj_apply, dissipConj_quad2d_b (c uBar₂) ξBar₂,
      dissipConj_quad2d_b (c uBar₂) ξ, hcBar, hξBar₂_z.1, hξBar₂_z.2, hz0]
    set z := (InnerProductSpace.toDual ℝ E2).symm ξ
    refine ⟨EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg (1 - z 1)]), fun heq ↦ ?_⟩
    rw [EReal.coe_eq_coe_iff] at heq
    have hsqz : (1 - z 1) ^ 2 = 0 := by nlinarith
    exact heq_dual hz0 (by linarith [sq_eq_zero_iff.mp hsqz])

/-- Counterexamples demonstrating that the unguarded forward implication from minimizers to
constrained saddle points fails even for smooth state-dependent quadratic dissipation potentials
and integrable energies: both a duality-gap witness and a null-minimizer witness fail the outer
saddle inequality. -/
theorem minNess_forward_counterexample :
    let X := EuclideanSpace ℝ (Fin 2)
    let e₀ : X := EuclideanSpace.single 0 (1 : ℝ)
    let P : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
    let η : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
    (∃ (R₁ : X → X → EReal) (DE₁ : X → StrongDual ℝ X) (ξBar₁ : StrongDual ℝ X),
      IsDissipPotential R₁ ∧ (∀ u, ContinuousLinearMap.precomp ℝ P (DE₁ u) = -η) ∧
      (∀ u y, nessMinObjective R₁ DE₁ P η 0 (1 / 2) ≤ nessMinObjective R₁ DE₁ P η u y) ∧
      (∀ u y, nessMinObjective R₁ DE₁ P η u y = nessMinObjective R₁ DE₁ P η 0 (1 / 2) →
        u = 0 ∧ y = 1 / 2) ∧
      ContinuousLinearMap.precomp ℝ P ξBar₁ = η ∧
      (∀ ξ, ContinuousLinearMap.precomp ℝ P ξ = η →
        dissipConj R₁ 0 ξBar₁ ≤ dissipConj R₁ 0 ξ ∧
          (dissipConj R₁ 0 ξ = dissipConj R₁ 0 ξBar₁ → ξ = ξBar₁)) ∧
      bFun R₁ DE₁ 0 ξBar₁ < bFun R₁ DE₁ ((2 : ℝ) • e₀) ξBar₁ ∧
      ¬ IsConstrainedSaddle R₁ DE₁ P η 0 ξBar₁) ∧
    (∃ (R₂ : X → X → EReal) (DE₂ : X → StrongDual ℝ X) (uBar₂ : X) (ξBar₂ : StrongDual ℝ X),
      IsDissipPotential R₂ ∧ (∀ u, ContinuousLinearMap.precomp ℝ P (DE₂ u) = -η) ∧
      nessMinObjective R₂ DE₂ P η uBar₂ 1 = 0 ∧
      (∀ u y, nessMinObjective R₂ DE₂ P η u y = 0 → u = uBar₂ ∧ y = 1) ∧
      ContinuousLinearMap.precomp ℝ P ξBar₂ = η ∧
      (∀ ξ, ContinuousLinearMap.precomp ℝ P ξ = η →
        dissipConj R₂ uBar₂ ξBar₂ ≤ dissipConj R₂ uBar₂ ξ ∧
          (dissipConj R₂ uBar₂ ξ = dissipConj R₂ uBar₂ ξBar₂ → ξ = ξBar₂)) ∧
      bFun R₂ DE₂ uBar₂ ξBar₂ < bFun R₂ DE₂ 0 ξBar₂ ∧
      ¬ IsConstrainedSaddle R₂ DE₂ P η uBar₂ ξBar₂) :=
  ⟨minNess_forward_witness1, minNess_forward_witness2⟩

end Counterexamples

end NESSMinimizer

/-! ### BER duality structure and reduced B-functions -/

section BERStructure

/-- A function $\mathscr{K} : Y \times Y^* \to [-\infty, \infty]$ has a BER structure
`(DE_Y, R_Y)` if `R_Y` is a dissipation potential and `K = bFun R_Y DE_Y`. -/
def HasBERStructure {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (K : Y → StrongDual ℝ Y → EReal) (DE_Y : Y → StrongDual ℝ Y)
    (R_Y : Y → Y → EReal) : Prop :=
  IsDissipPotential R_Y ∧ ∀ y η, K y η = bFun R_Y DE_Y y η

/-- Definitional equality for `HasBERStructure`. -/
theorem hasBERStructure_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (K : Y → StrongDual ℝ Y → EReal) (DE_Y : Y → StrongDual ℝ Y) (R_Y : Y → Y → EReal) :
    HasBERStructure K DE_Y R_Y =
      (IsDissipPotential R_Y ∧ ∀ y η, K y η = bFun R_Y DE_Y y η) := (rfl)

/-- Logical characterization of `HasBERStructure`. -/
@[simp, grind =]
theorem hasBERStructure_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Y → StrongDual ℝ Y → EReal} {DE_Y : Y → StrongDual ℝ Y} {R_Y : Y → Y → EReal} :
    HasBERStructure K DE_Y R_Y ↔ IsDissipPotential R_Y ∧ ∀ y η, K y η = bFun R_Y DE_Y y η :=
  (Iff.rfl)

/-- Necessary conditions for a BER structure. -/
theorem conds_of_hasBERStructure {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousSMul ℝ Y] {K : Y → StrongDual ℝ Y → EReal} {DE_Y : Y → StrongDual ℝ Y}
    {R_Y : Y → Y → EReal} (hBER : HasBERStructure K DE_Y R_Y)
    (hfin : ∀ y : Y, dissipConj R_Y y (-DE_Y y) ≠ ⊤) (y : Y) :
    (∀ η : StrongDual ℝ Y, K y 0 ≤ K y η) ∧
      Convex ℝ {p : StrongDual ℝ Y × ℝ | K y p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (K y) ∧ K y (-DE_Y y) = 0 ∧ K y 0 ≠ ⊤ ∧ K y 0 ≠ ⊥ := by
  obtain ⟨hR, hK⟩ := hBER
  obtain ⟨r, hr⟩ : ∃ r : ℝ, dissipConj R_Y y (-DE_Y y) = r :=
    ⟨_, (EReal.coe_toReal (hfin y) (dissipConj_ne_bot hR y (-DE_Y y))).symm⟩
  have hshift (η : StrongDual ℝ Y) : K y η = dissipConj R_Y y η + ((-r : ℝ) : EReal) := by
    rw [hK y η, bFun_apply, hr, sub_eq_add_neg, EReal.coe_neg]
  refine ⟨fun η ↦ by rw [hK y 0, hK y η]; exact bFun_zero_le hR DE_Y y η,
    (funext hshift : K y = _) ▸ convex_epigraph_add_const (dissipConj_convex_epigraph R_Y y) (-r),
    (funext hshift : K y = _) ▸
      lowerSemicontinuous_add_const (dissipConj_lowerSemicontinuous R_Y y) (-r),
    by rw [hK y (-DE_Y y)]; exact bFun_neg_deriv hR DE_Y y (hfin y),
    by rw [hshift 0, dissipConj_zero hR y, zero_add]; exact EReal.coe_ne_top _,
    by rw [hshift 0, dissipConj_zero hR y, zero_add]; exact EReal.coe_ne_bot _⟩

/-- Sufficient conditions for a BER structure on a reflexive normed space, constructing `R_Y`
explicitly via the Fenchel conjugate of `η ↦ K y η - K y 0`. -/
theorem hasBERStructure_of_conds {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Y → StrongDual ℝ Y → EReal} {DE_Y : Y → StrongDual ℝ Y}
    (hconds : ∀ y : Y, (∀ η : StrongDual ℝ Y, K y 0 ≤ K y η) ∧
      Convex ℝ {p : StrongDual ℝ Y × ℝ | K y p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (K y) ∧ K y (-DE_Y y) = 0 ∧ K y 0 ≠ ⊤ ∧ K y 0 ≠ ⊥) :
    let R_Y : Y → Y → EReal := fun y v ↦
      TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip (fun η ↦ K y η - K y 0) v
    HasBERStructure K DE_Y R_Y ∧ ∀ y η, dissipConj R_Y y η = K y η - K y 0 := by
  intro R_Y
  have hK₀_nonneg (y : Y) (η : StrongDual ℝ Y) : 0 ≤ K y η - K y 0 := by
    obtain ⟨hmin, _, _, _, htop, hbot⟩ := hconds y; lift K y 0 to ℝ using ⟨htop, hbot⟩ with r₀
    simpa [← EReal.coe_sub] using EReal.sub_le_sub (hmin η) (le_refl (r₀ : EReal))
  have hR_nonneg (y v : Y) : 0 ≤ R_Y y v := by
    obtain ⟨_, _, _, _, htop, hbot⟩ := hconds y
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, K y 0 = r := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ K y η - K y 0) 0 v
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, zero_apply, EReal.coe_zero,
      hr₀, ← EReal.coe_sub, sub_self, EReal.coe_zero, zero_sub, neg_zero] at hsub
    simpa only [← hr₀] using hsub
  have hR : IsDissipPotential R_Y := ⟨hR_nonneg, fun y ↦ le_antisymm
    (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing.flip fun η ↦ by
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero,
        zero_sub]; simpa using EReal.neg_le_neg_iff.mpr (hK₀_nonneg y η)) (hR_nonneg y 0),
    fun y ↦ TauCeti.lowerSemicontinuous_fenchelConjugate TauCeti.strongDualPairing.flip
      (fun η ↦ η.continuous.congr fun x ↦ by
        rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]) _,
    fun y ↦ TauCeti.convex_epigraph_fenchelConjugate TauCeti.strongDualPairing.flip _⟩
  have hconj (y : Y) (η : StrongDual ℝ Y) : dissipConj R_Y y η = K y η - K y 0 := by
    obtain ⟨_, hconv, hlsc, _, htop, hbot⟩ := hconds y
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, K y 0 = r := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
    have hshift (η' : StrongDual ℝ Y) : K y η' - K y 0 = K y η' + ((-r₀ : ℝ) : EReal) := by
      rw [hr₀, sub_eq_add_neg, EReal.coe_neg]
    exact congrFun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq
      (B := TauCeti.strongDualPairing.flip) (fun ℓ ↦ let ⟨v, hv⟩ := hY ℓ; ⟨v, fun η' ↦ by
        rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, ← NormedSpace.dual_def]
        exact congrArg (fun f : StrongDual ℝ (StrongDual ℝ Y) ↦ f η') hv⟩)
      (by simp only [hshift]; exact convex_epigraph_add_const hconv (-r₀))
      (by simp only [funext hshift]; exact lowerSemicontinuous_add_const hlsc (-r₀))
      (fun η' ↦ ne_bot_of_nonneg (hK₀_nonneg y η'))) η
  refine ⟨⟨hR, fun y η ↦ ?_⟩, hconj⟩
  obtain ⟨hmin, _, _, hDE0, htop, hbot⟩ := hconds y
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, K y 0 = r := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  rw [bFun_apply, hconj y η, hconj y (-DE_Y y), hDE0, hr₀,
    show (0 : EReal) - (r₀ : EReal) = ((-r₀ : ℝ) : EReal) by rw [zero_sub, EReal.coe_neg],
    sub_eq_add_neg, ← EReal.coe_neg, neg_neg]
  rcases eq_or_ne (K y η) ⊤ with hKtop | hKtop
  · rw [hKtop, EReal.top_sub_coe, EReal.top_add_coe]
  · have hKbot : K y η ≠ ⊥ := fun hb ↦ by
      have hm := hmin η; rw [hb, hr₀, le_bot_iff] at hm; exact EReal.coe_ne_bot r₀ hm
    lift K y η to ℝ using ⟨hKtop, hKbot⟩ with s
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring

/-- Complete equivalence characterization of BER structure on a reflexive real normed space. -/
theorem exists_hasBERStructure_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (K : Y → StrongDual ℝ Y → EReal) (DE_Y : Y → StrongDual ℝ Y) :
    (∃ R_Y : Y → Y → EReal, HasBERStructure K DE_Y R_Y ∧
        ∀ y : Y, dissipConj R_Y y (-DE_Y y) ≠ ⊤) ↔
      ∀ y : Y, (∀ η : StrongDual ℝ Y, K y 0 ≤ K y η) ∧
        Convex ℝ {p : StrongDual ℝ Y × ℝ | K y p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous (K y) ∧ K y (-DE_Y y) = 0 ∧ K y 0 ≠ ⊤ ∧ K y 0 ≠ ⊥ := by
  refine ⟨fun ⟨R_Y, hBER, hfin⟩ y ↦ conds_of_hasBERStructure hBER hfin y, fun hconds ↦ ?_⟩
  obtain ⟨hBER, hconj⟩ := hasBERStructure_of_conds hY hconds
  refine ⟨_, hBER, fun y ↦ ?_⟩
  obtain ⟨_, _, _, hDE0, htop, hbot⟩ := hconds y
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, K y 0 = r := ⟨_, (EReal.coe_toReal htop hbot).symm⟩
  rw [hconj y (-DE_Y y), hDE0, hr₀, zero_sub, ← EReal.coe_neg]; exact EReal.coe_ne_top _

/-- Reduced B-function $\mathscr{B}_{\mathrm{red}}(y, \eta) :=
\sup_{P u = y} \inf_{\mathbb{P}^* \xi = \eta} \mathfrak{B}(u, \xi)$. -/
def bFunRed {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : X →L[ℝ] Y)
    (P_port : Y →L[ℝ] X) (y : Y) (η : StrongDual ℝ Y) : EReal :=
  ⨆ u ∈ {u : X | P u = y},
    ⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P_port ξ = η}, bFun R DE u ξ

/-- Definitional equality for `bFunRed`. -/
theorem bFunRed_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : X →L[ℝ] Y)
    (P_port : Y →L[ℝ] X) (y : Y) (η : StrongDual ℝ Y) :
    bFunRed R DE P P_port y η =
      ⨆ u ∈ {u : X | P u = y},
        ⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P_port ξ = η},
          bFun R DE u ξ := (rfl)

/-- Pointwise evaluation formula for `bFunRed`. -/
@[grind =]
theorem bFunRed_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (R : X → X → EReal) (DE : X → StrongDual ℝ X) (P : X →L[ℝ] Y)
    (P_port : Y →L[ℝ] X) (y : Y) (η : StrongDual ℝ Y) :
    bFunRed R DE P P_port y η =
      ⨆ u ∈ {u : X | P u = y},
        ⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P_port ξ = η},
          bFun R DE u ξ := (rfl)

/-- Verification of the BER structure conditions for `bFunRed`. -/
theorem bFunRed_conds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : X →L[ℝ] Y} {P_port : Y →L[ℝ] X}
    {DE_Y : Y → StrongDual ℝ Y}
    (hcompat : ∀ u : X, ContinuousLinearMap.precomp ℝ P_port (DE u) = DE_Y (P u))
    (hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤)
    (hnull : ∀ y : Y, ∃ uBar ξBar, P uBar = y ∧
      IsNullConstrainedSaddle R DE P_port (-DE_Y y) uBar ξBar)
    (y : Y) :
    (∀ η : StrongDual ℝ Y, bFunRed R DE P P_port y 0 ≤ bFunRed R DE P P_port y η) ∧
      Convex ℝ {p : StrongDual ℝ Y × ℝ | bFunRed R DE P P_port y p.1 ≤ (p.2 : EReal)} ∧
      bFunRed R DE P P_port y (-DE_Y y) = 0 ∧
      bFunRed R DE P P_port y 0 ≠ ⊤ ∧ bFunRed R DE P P_port y 0 ≠ ⊥ := by
  have hpart_a (η : StrongDual ℝ Y) : bFunRed R DE P P_port y 0 ≤ bFunRed R DE P P_port y η := by
    rw [bFunRed_apply, bFunRed_apply]
    refine iSup₂_le fun u hu ↦ le_trans (le_iInf₂ fun ξ _ ↦
      (iInf₂_le (0 : StrongDual ℝ X)
        (map_zero (ContinuousLinearMap.precomp ℝ P_port))).trans (bFun_zero_le hR DE u ξ))
      (le_iSup_of_le u (le_iSup_of_le hu le_rfl))
  obtain ⟨uBar, ξBar, huBarP, hnull_sad⟩ := hnull y
  have hpart_c : bFunRed R DE P P_port y (-DE_Y y) = 0 := by
    rw [bFunRed_apply]; refine le_antisymm (iSup₂_le fun u hu ↦ ?_) ?_
    · exact (iInf₂_le ξBar hnull_sad.1.2.1).trans
        ((hnull_sad.1.2.2 u (by rw [hcompat u, hu, neg_neg]) ξBar
          hnull_sad.1.2.1).1.trans hnull_sad.2.le)
    · exact le_trans (le_iInf₂ fun ξ hξ ↦
        hnull_sad.2.symm.le.trans (hnull_sad.1.2.2 uBar hnull_sad.1.1 ξ hξ).2)
        (le_iSup_of_le uBar (le_iSup_of_le huBarP le_rfl))
  refine ⟨hpart_a, ?_, hpart_c, fun htop ↦ ?_, ?_⟩
  · let N : X → StrongDual ℝ Y → EReal := fun u η ↦
      ⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P_port ξ = η}, bFun R DE u ξ
    rw [show {p : StrongDual ℝ Y × ℝ | bFunRed R DE P P_port y p.1 ≤ (p.2 : EReal)} =
        ⋂ u : X, ⋂ (_ : P u = y), {p : StrongDual ℝ Y × ℝ | N u p.1 ≤ (p.2 : EReal)} by
      ext ⟨η, r⟩; simp only [Set.mem_ofPred_eq, Set.mem_iInter, bFunRed_apply, iSup₂_le_iff, N]]
    refine convex_iInter fun u ↦ convex_iInter fun _ ↦
      fun ⟨η₀, r₀⟩ h₀ ⟨η₁, r₁⟩ h₁ a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₀ h₁ ⊢
    obtain ⟨rDE, hrDE⟩ : ∃ r : ℝ, dissipConj R u (-DE u) = r :=
      ⟨_, (EReal.coe_toReal (hfin u (-DE u)) (dissipConj_ne_bot hR u (-DE u))).symm⟩
    have hb_conv : Convex ℝ {q : StrongDual ℝ X × ℝ | bFun R DE u q.1 ≤ (q.2 : EReal)} := by
      have heq : bFun R DE u = fun ξ ↦ dissipConj R u ξ + ((-rDE : ℝ) : EReal) :=
        funext fun ξ ↦ by rw [bFun_apply, hrDE, sub_eq_add_neg, EReal.coe_neg]
      simpa only [heq] using convex_epigraph_add_const (dissipConj_convex_epigraph R u) (-rDE)
    have hfor_eps (ε : ℝ) (hε : 0 < ε) :
        N u (a • η₀ + b • η₁) ≤ ((a * r₀ + b * r₁ + ε : ℝ) : EReal) := by
      have hlt₀ := lt_of_le_of_lt h₀ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₀ hε))
      have hlt₁ := lt_of_le_of_lt h₁ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₁ hε))
      simp only [N, iInf_lt_iff] at hlt₀ hlt₁
      obtain ⟨ξ₀, hξ₀, hb₀⟩ := hlt₀; obtain ⟨ξ₁, hξ₁, hb₁⟩ := hlt₁
      have hcomb := hb_conv (x := (ξ₀, r₀ + ε)) (y := (ξ₁, r₁ + ε)) hb₀.le hb₁.le ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hcomb
      have har : a * (r₀ + ε) + b * (r₁ + ε) = a * r₀ + b * r₁ + ε := by
        calc a * (r₀ + ε) + b * (r₁ + ε) = a * r₀ + b * r₁ + (a + b) * ε := by ring
          _ = a * r₀ + b * r₁ + ε := by rw [hab, one_mul]
      rw [har] at hcomb
      exact (iInf₂_le (a • ξ₀ + b • ξ₁) (by
        change ContinuousLinearMap.precomp ℝ P_port (a • ξ₀ + b • ξ₁) = a • η₀ + b • η₁
        rw [map_add, map_smul, map_smul, hξ₀, hξ₁])).trans hcomb
    generalize N u (a • η₀ + b • η₁) = m at hfor_eps ⊢; induction m with
    | bot => exact bot_le
    | top =>
      have h1 := hfor_eps 1 one_pos; rw [top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)
    | coe _ =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (hfor_eps ε hε)
  · have hle := hpart_a (-DE_Y y); rw [htop, hpart_c, top_le_iff] at hle
    exact EReal.zero_ne_top hle
  · obtain ⟨rBar, hrBar⟩ : ∃ r : ℝ, dissipConj R uBar (-DE uBar) = r :=
      ⟨_, (EReal.coe_toReal (hfin uBar (-DE uBar)) (dissipConj_ne_bot hR uBar (-DE uBar))).symm⟩
    refine ne_bot_of_le_of_ne_bot (EReal.coe_ne_bot (-rBar)) ?_
    rw [bFunRed_apply]; exact le_trans (le_iInf₂ fun ξ _ ↦ by
      rw [EReal.coe_neg, ← hrBar, ← bFun_zero hR DE uBar]; exact bFun_zero_le hR DE uBar ξ)
      (le_iSup_of_le uBar (le_iSup_of_le huBarP le_rfl))

/-- Main BER structure theorem for reduced B-functions: under compatibility, finiteness,
existence of null-saddles, reflexivity of `Y`, and lower semicontinuity of `bFunRed`, the
reduced B-function `bFunRed` has a BER structure `(DE_Y, R_Y)` with
`R_Y^*(y, η) = bFunRed y η - bFunRed y 0`. -/
theorem hasBERStructure_bFunRed {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : X → X → EReal} (hR : IsDissipPotential R)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {DE : X → StrongDual ℝ X} {P : X →L[ℝ] Y} {P_port : Y →L[ℝ] X}
    {DE_Y : Y → StrongDual ℝ Y}
    (hcompat : ∀ u : X, ContinuousLinearMap.precomp ℝ P_port (DE u) = DE_Y (P u))
    (hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤)
    (hnull : ∀ y : Y, ∃ uBar ξBar, P uBar = y ∧
      IsNullConstrainedSaddle R DE P_port (-DE_Y y) uBar ξBar)
    (hlsc : ∀ y : Y, LowerSemicontinuous (bFunRed R DE P P_port y)) :
    ∃ R_Y : Y → Y → EReal, HasBERStructure (bFunRed R DE P P_port) DE_Y R_Y ∧
      ∀ y η, dissipConj R_Y y η = bFunRed R DE P P_port y η - bFunRed R DE P P_port y 0 :=
  ⟨_, hasBERStructure_of_conds hY fun y ↦
    let ⟨ha, hb, hc, htop, hbot⟩ := bFunRed_conds hR hcompat hfin hnull y
    ⟨ha, hb, hlsc y, hc, htop, hbot⟩⟩

end BERStructure

end Papers.arxiv_2303_07175

end

end
