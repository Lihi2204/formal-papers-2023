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

public import Papers.arxiv_2303_07175.Basic
public import PaperLib.Optimization.Convex.FenchelRockafellar
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Papers.arxiv_2303_07175.SaddleExamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Normed.Module.Dual.Adjoint

/-!
# Constrained Saddle Points, Maas–Mielke Duality, NESS Minimization, and BER Structures

Formalizes constrained saddle-point theory, constrained Fenchel conjugate duality (`le:MaaMie20`),
the port-relation characterization (`pr:PortRelaSIDiss`), null-saddles and Euler–Lagrange
existence (`th:ExiCSP`), NESS minimization (`pr:NESS.Min.Lag`), and BER duality structures for
reduced B-functions (`de:DualityStruct`, `pr:CondsDualStruc`, `th:Lred.DualityStr`).

## Formalization Notes

1. Constrained Fenchel duality (`le:MaaMie20`, `ltx:1147–1164`): stated without a qualification
   condition or properness; `maasMielke_qualification_counterexample` constructs a proper convex
   lsc dissipation potential on `ℝ²` with a strict duality gap `0 < ⊤`.
2. NESS minimization (`pr:NESS.Min.Lag`, `ltx:1078–1141`): `eq:Min.NESS` writes `+ ⟨η, y⟩_Y`
   instead of `- ⟨η, y⟩_Y` (`minNess_sign_mismatch_counterexample`), and the forward implication
   from minimizers to constrained saddle points fails without an outer saddle inequality or
   state-independence (`minNess_forward_counterexample`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2303_07175

/-! ### Extended-real, dual-separation, and Euclidean helpers -/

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

private lemma ereal_neg_iInf {ι : Sort*} (f : ι → EReal) : -(⨅ i, f i) = ⨆ i, -f i :=
  le_antisymm (by
    rw [← neg_neg (⨆ i, -f i), EReal.neg_le_neg_iff]
    exact le_iInf fun i ↦ by
      rw [← neg_neg (f i)]
      exact EReal.neg_le_neg_iff.mpr (le_iSup (fun j ↦ -f j) i))
    (iSup_le fun i ↦ EReal.neg_le_neg_iff.mpr (iInf_le f i))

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

private lemma eq_of_forall_dual_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (h : ∀ ξ : StrongDual ℝ X, ξ x = ξ y) : x = y := by
  by_contra hne; obtain ⟨g, _, hgx⟩ := exists_dual_vector'' ℝ (x - y)
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp
    (by simpa [show g (x - y) = 0 by rw [map_sub, h g, sub_self]] using hgx.symm)))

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

/-! ### Maas–Mielke constrained conjugate duality -/

section MaasMielkeDuality

section General

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Predual adjoint `B^* : Z^* →L[ℝ] X` of a bounded linear operator `B : X^* →L[ℝ] Z`
on a reflexive real normed space `X`. -/
def precompAdjoint (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (B : StrongDual ℝ X →L[ℝ] Z) : StrongDual ℝ Z →L[ℝ] X :=
  (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X))
    hX).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.precomp ℝ B)

/-- Definitional equality for `precompAdjoint`. -/
theorem precompAdjoint_def (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (B : StrongDual ℝ X →L[ℝ] Z) :
    precompAdjoint hX B =
      (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X))
        hX).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.precomp ℝ B) := (rfl)

/-- Pointwise evaluation formula for `precompAdjoint`. -/
@[grind =]
theorem precompAdjoint_apply (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (B : StrongDual ℝ X →L[ℝ] Z) (Λ : StrongDual ℝ Z) :
    precompAdjoint hX B Λ =
      (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X))
        hX).symm (ContinuousLinearMap.precomp ℝ B Λ) := (rfl)

/-- Adjoint pairing identity $\langle \xi, B^* \Lambda \rangle =
\langle \Lambda, B \xi \rangle$. -/
@[simp, grind =]
theorem apply_precompAdjoint (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (B : StrongDual ℝ X →L[ℝ] Z) (Λ : StrongDual ℝ Z) (ξ : StrongDual ℝ X) :
    ξ (precompAdjoint hX B Λ) = Λ (B ξ) := by
  let e := LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hX
  have he : e (precompAdjoint hX B Λ) = ContinuousLinearMap.precomp ℝ B Λ := by
    rw [precompAdjoint_apply]; exact e.apply_symm_apply _
  have hcoe : (e (precompAdjoint hX B Λ)) ξ = ξ (precompAdjoint hX B Λ) := by
    rw [LinearIsometryEquiv.coe_ofSurjective _ hX]; rfl
  rw [← hcoe, he]; rfl

/-- Weak duality for constrained Fenchel conjugates:
$\sup_{\Lambda \in Z^*} (\langle \Lambda, z \rangle - \Psi(B^* \Lambda)) \le
\inf_{B \xi = z} \Psi^*(\xi)$. -/
theorem maasMielke_weak_duality (Ψ : X → EReal) (B : StrongDual ℝ X →L[ℝ] Z)
    (Bstar : StrongDual ℝ Z →L[ℝ] X)
    (hB : ∀ (Λ : StrongDual ℝ Z) (ξ : StrongDual ℝ X), ξ (Bstar Λ) = Λ (B ξ)) (z : Z) :
    (⨆ Λ : StrongDual ℝ Z, ((Λ z : ℝ) : EReal) - Ψ (Bstar Λ)) ≤
      ⨅ ξ ∈ {ξ : StrongDual ℝ X | B ξ = z},
        TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ := by
  refine iSup_le fun Λ ↦ le_iInf₂ fun ξ hξ ↦ ?_
  have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing Ψ (Bstar Λ) ξ
  rwa [TauCeti.strongDualPairing_apply, hB Λ ξ, hξ] at hsub

/-- Strong duality for constrained Fenchel conjugates under convexity and continuity
qualification at a point in the range of `B^*`. -/
theorem maasMielke_duality {Ψ : X → EReal}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hΨ_conv : Convex ℝ {p : X × ℝ | Ψ p.1 ≤ (p.2 : EReal)})
    (hΨ_bot : ∀ x, Ψ x ≠ ⊥) (B : StrongDual ℝ X →L[ℝ] Z)
    (hqual : ∃ (Λ₀ : StrongDual ℝ Z) (U : Set X) (M : ℝ),
      U ∈ 𝓝 (precompAdjoint hX B Λ₀) ∧ ∀ x ∈ U, Ψ x ≤ (M : EReal)) (z : Z) :
    (⨅ ξ ∈ {ξ : StrongDual ℝ X | B ξ = z},
        TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ) =
      ⨆ Λ : StrongDual ℝ Z, ((Λ z : ℝ) : EReal) - Ψ (precompAdjoint hX B Λ) := by
  classical
  let A := precompAdjoint hX B; let f : StrongDual ℝ Z → EReal := fun Λ ↦ ((-Λ z : ℝ) : EReal)
  have hf_conv : Convex ℝ {p : StrongDual ℝ Z × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨Λ₁, r₁⟩ h₁ ⟨Λ₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, f, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    change -(a * Λ₁ z + b * Λ₂ z) ≤ a * r₁ + b * r₂; nlinarith
  obtain ⟨Λ₀, U, M, hU, hUM⟩ := hqual
  have hduality := TauCeti.fenchelPrimalVal_eq_fenchelDualVal hf_conv hΨ_conv
    (TauCeti.hasFenchelQualification_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, hΨ_bot, Λ₀, U, M, hU, EReal.coe_ne_top _, hUM⟩)
  have hprimal : -TauCeti.fenchelPrimalVal f Ψ A =
      ⨆ Λ : StrongDual ℝ Z, ((Λ z : ℝ) : EReal) - Ψ (A Λ) := by
    rw [TauCeti.fenchelPrimalVal_def, ereal_neg_iInf]
    exact iSup_congr fun Λ ↦ by rw [← ereal_neg_coe_sub (Λ z) (hΨ_bot (A Λ)), neg_neg]
  have hconj_f (ξ : StrongDual ℝ X) :
      TauCeti.fenchelConjugate TauCeti.strongDualPairing f (-ξ.comp A) =
        if B ξ = z then (0 : EReal) else ⊤ := by
    have hterm (Λ : StrongDual ℝ Z) : (TauCeti.strongDualPairing Λ (-ξ.comp A) : EReal) - f Λ =
        ((Λ (z - B ξ) : ℝ) : EReal) := by
      rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply,
        apply_precompAdjoint, ← EReal.coe_sub]; congr 1; rw [map_sub]; ring
    split_ifs with hBz
    · refine le_antisymm (TauCeti.fenchelConjugate_le TauCeti.strongDualPairing fun Λ ↦ by
        rw [hterm, hBz, sub_self, map_zero, EReal.coe_zero]) ?_
      have h0 := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f 0 (-ξ.comp A)
      rwa [hterm 0, hBz, sub_self, map_zero, EReal.coe_zero] at h0
    · refine eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun r _ ↦ ?_)
      obtain ⟨g, _, hgnorm⟩ := exists_dual_vector'' ℝ (z - B ξ)
      have hpos : 0 < ‖z - B ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hBz))
      let Λ : StrongDual ℝ Z := ((|r| + 1) / ‖z - B ξ‖) • g
      have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing f Λ (-ξ.comp A)
      rw [hterm, show Λ (z - B ξ) = |r| + 1 by
        simp only [Λ, smul_apply, smul_eq_mul, hgnorm]; exact div_mul_cancel₀ _ hpos.ne'] at hsub
      exact (EReal.coe_le_coe_iff.mpr (by linarith [le_abs_self r])).trans hsub
  have hΨ_A_top : Ψ (A Λ₀) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top M) (hUM (A Λ₀) (mem_of_mem_nhds hU))
  have hdual : -TauCeti.fenchelDualVal f Ψ A = ⨅ ξ ∈ {ξ : StrongDual ℝ X | B ξ = z},
      TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ := by
    rw [TauCeti.fenchelDualVal_def, ← ereal_neg_iInf, neg_neg]
    refine le_antisymm (le_iInf₂ fun ξ hξ ↦ (iInf_le _ ξ).trans (by
      change B ξ = z at hξ; rw [hconj_f ξ, ite_eq_left_iff.mpr (fun h ↦ absurd hξ h), zero_add]))
      (le_iInf fun ξ ↦ ?_)
    by_cases hξ : B ξ = z
    · rw [hconj_f ξ, ite_eq_left_iff.mpr (fun h ↦ absurd hξ h), zero_add]; exact iInf₂_le ξ hξ
    · rw [hconj_f ξ, ite_eq_right_iff.mpr (fun h ↦ absurd h hξ),
        EReal.top_add_of_ne_bot (TauCeti.fenchelConjugate_ne_bot _ hΨ_A_top ξ)]; exact le_top
  exact hdual.symm.trans ((congrArg Neg.neg hduality).symm.trans hprimal)

end General

section Counterexample

private lemma convex_hyperbolic_dual_set :
    Convex ℝ {ξ : StrongDual ℝ E2 |
      let y := (InnerProductSpace.toDual ℝ E2).symm ξ
      0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 + 1 ∧ 1 ≤ (1 - y 0) * (y 1 + 1)} := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab; dsimp only [Set.mem_ofPred_eq] at hξ₁ hξ₂ ⊢
  set y₁ := (InnerProductSpace.toDual ℝ E2).symm ξ₁
  set y₂ := (InnerProductSpace.toDual ℝ E2).symm ξ₂
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hξ₁ with ⟨_, h1_1, _, h1_prod⟩; rcases hξ₂ with ⟨_, h2_1, _, h2_prod⟩
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  set u₁ := 1 - y₁ 0; set v₁ := y₁ 1 + 1; set u₂ := 1 - y₂ 0; set v₂ := y₂ 1 + 1
  have hu₁ : 0 < u₁ := lt_of_le_of_ne (sub_nonneg.mpr h1_1) fun h ↦ by
    rw [← h, zero_mul] at h1_prod; linarith
  have hu₂ : 0 < u₂ := lt_of_le_of_ne (sub_nonneg.mpr h2_1) fun h ↦ by
    rw [← h, zero_mul] at h2_prod; linarith
  have hcross : 2 ≤ u₁ * v₂ + u₂ * v₁ := (mul_le_mul_iff_right₀ (mul_pos hu₁ hu₂)).mp (by
    rw [show u₁ * u₂ * (u₁ * v₂ + u₂ * v₁) = u₁ ^ 2 * (u₂ * v₂) + u₂ ^ 2 * (u₁ * v₁) by ring]
    nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg u₁, sq_nonneg u₂])
  rw [show 1 - (a * y₁ 0 + b * y₂ 0) = a * u₁ + b * u₂ by
      calc 1 - (a * y₁ 0 + b * y₂ 0) = (a + b) - (a * y₁ 0 + b * y₂ 0) := by rw [hab]
        _ = a * u₁ + b * u₂ := by simp only [u₁, u₂]; ring,
    show a * y₁ 1 + b * y₂ 1 + 1 = a * v₁ + b * v₂ by
      calc a * y₁ 1 + b * y₂ 1 + 1 = a * y₁ 1 + b * y₂ 1 + (a + b) := by rw [hab]
        _ = a * v₁ + b * v₂ := by simp only [v₁, v₂]; ring]
  have h12 : a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 ≤
      a ^ 2 * (u₁ * v₁) + b ^ 2 * (u₂ * v₂) + a * b * (u₁ * v₂ + u₂ * v₁) := by gcongr
  have h1 : a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 = 1 := by
    calc a ^ 2 * 1 + b ^ 2 * 1 + a * b * 2 = (a + b) ^ 2 := by ring
      _ = 1 := by rw [hab, one_pow]
  linarith

/-- Counterexample showing that Maas–Mielke duality fails without a qualification condition,
even in `ℝ²` for a proper, convex, lower semicontinuous dissipation potential: the primal
infimum is `⊤` while the dual supremum is `0`. -/
theorem maasMielke_qualification_counterexample :
    let X := EuclideanSpace ℝ (Fin 2)
    let e₀ : X := EuclideanSpace.single 0 (1 : ℝ)
    let B : StrongDual ℝ X →L[ℝ] ℝ := NormedSpace.inclusionInDoubleDual ℝ X e₀
    let hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    ∃ Ψ : X → EReal, IsDissipPotential (fun _ : X ↦ Ψ) ∧
      (⨅ ξ ∈ {ξ : StrongDual ℝ X | B ξ = 1},
        TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ) = ⊤ ∧
      (⨆ Λ : StrongDual ℝ ℝ, ((Λ 1 : ℝ) : EReal) - Ψ (precompAdjoint hX B Λ)) = 0 ∧
      (⨆ Λ : StrongDual ℝ ℝ, ((Λ 1 : ℝ) : EReal) - Ψ (precompAdjoint hX B Λ)) <
        ⨅ ξ ∈ {ξ : StrongDual ℝ X | B ξ = 1},
          TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ := by
  intro X e₀ B hX; change ∃ Ψ : E2 → EReal, _; let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  let C : Set (StrongDual ℝ E2) := {ξ |
    let y := (InnerProductSpace.toDual ℝ E2).symm ξ
    0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 + 1 ∧ 1 ≤ (1 - y 0) * (y 1 + 1)}
  let φ : StrongDual ℝ E2 → EReal := fun ξ ↦ if ξ ∈ C then 0 else ⊤
  let Ψ := TauCeti.fenchelConjugate TauCeti.strongDualPairing.flip φ
  have hΨ_nonneg (x : E2) : 0 ≤ Ψ x := by
    simpa [φ, show (0 : StrongDual ℝ E2) ∈ C by simp [C]] using
      TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip φ 0 x
  have hΨ_zero : Ψ 0 = 0 := le_antisymm (TauCeti.fenchelConjugate_le _ fun ξ ↦ by
    rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_zero, EReal.coe_zero, zero_sub]
    dsimp only [φ]; split_ifs <;> simp) (hΨ_nonneg 0)
  have hC_closed : IsClosed C := by
    have hg := (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearEquiv.continuous
    have hc (i : Fin 2) := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp hg
    rw [show C = (fun ξ ↦ ((InnerProductSpace.toDual ℝ E2).symm ξ) 0) ⁻¹' Ici 0 ∩
        (fun ξ ↦ ((InnerProductSpace.toDual ℝ E2).symm ξ) 0) ⁻¹' Iic 1 ∩
        (fun ξ ↦ ((InnerProductSpace.toDual ℝ E2).symm ξ) 1 + 1) ⁻¹' Ici 0 ∩
        (fun ξ ↦ (1 - ((InnerProductSpace.toDual ℝ E2).symm ξ) 0) *
          (((InnerProductSpace.toDual ℝ E2).symm ξ) 1 + 1)) ⁻¹' Ici 1 by ext ξ; simp [C, and_assoc]]
    exact (((isClosed_Ici.preimage (hc 0)).inter (isClosed_Iic.preimage (hc 0))).inter
      (isClosed_Ici.preimage ((hc 1).add continuous_const))).inter
      (isClosed_Ici.preimage ((continuous_const.sub (hc 0)).mul ((hc 1).add continuous_const)))
  have hφ_conv : Convex ℝ {p : StrongDual ℝ E2 × ℝ | φ p.1 ≤ (p.2 : EReal)} := by
    simpa [φ] using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := C)
      (u := fun _ ↦ (0 : ℝ))).mp (convexOn_const 0 convex_hyperbolic_dual_set)
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a; induction a with
    | bot => rw [show φ ⁻¹' Iic ⊥ = ∅ by ext ξ; simp [φ]; split_ifs <;> simp]; exact isClosed_empty
    | top => rw [show φ ⁻¹' Iic ⊤ = Set.univ by ext ξ; simp]; exact isClosed_univ
    | coe r =>
      by_cases hr : 0 ≤ r
      · rw [show φ ⁻¹' Iic (r : EReal) = C by
          ext ξ; simp only [Set.mem_preimage, Set.mem_Iic, φ]; split_ifs with h <;> simp [h, hr]]
        exact hC_closed
      · rw [show φ ⁻¹' Iic (r : EReal) = ∅ by
          ext ξ; simp only [Set.mem_preimage, Set.mem_Iic, φ]; split_ifs
          · exact iff_of_false (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hr))) (by simp)
          · simp]; exact isClosed_empty
  have hΨ_conj : TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ = φ :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := TauCeti.strongDualPairing.flip)
      (fun ℓ ↦ let ⟨x, hx⟩ := hX ℓ; ⟨x, fun ξ ↦ by
        rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, ← NormedSpace.dual_def]
        exact congrArg (fun f : StrongDual ℝ (StrongDual ℝ E2) ↦ f ξ) hx⟩)
      hφ_conv hφ_lsc (fun ξ ↦ by dsimp only [φ]; split_ifs <;> simp)
  have hprimal : (⨅ ξ ∈ {ξ : StrongDual ℝ E2 | B ξ = 1},
      TauCeti.fenchelConjugate TauCeti.strongDualPairing Ψ ξ) = ⊤ := by
    rw [hΨ_conj]; refine le_antisymm le_top (le_iInf₂ fun ξ hξ ↦ ?_)
    have hnot : ξ ∉ C := fun hmem ↦ by
      have hin : ((InnerProductSpace.toDual ℝ E2).symm ξ) 0 = 1 := by
        have hp := e2_dual_pairing ξ e₀; change ξ e₀ = 1 at hξ
        have h0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
        have h1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
        dsimp only at hp; rw [h0, h1] at hp; linarith
      have hprod := hmem.2.2.2; rw [hin, sub_self, zero_mul] at hprod; linarith
    simp [φ, hnot]
  have hBstar (Λ : StrongDual ℝ ℝ) : precompAdjoint hX B Λ = (Λ 1) • e₀ := by
    refine eq_of_forall_dual_eq fun ξ ↦ ?_; rw [apply_precompAdjoint, map_smul, smul_eq_mul]
    have hBξ : B ξ = (B ξ) • (1 : ℝ) := by simp
    change Λ (B ξ) = Λ 1 * ξ e₀; rw [hBξ, map_smul, smul_eq_mul]; exact mul_comm _ _
  have hdual : (⨆ Λ : StrongDual ℝ ℝ, ((Λ 1 : ℝ) : EReal) - Ψ (precompAdjoint hX B Λ)) = 0 := by
    refine le_antisymm (iSup_le fun Λ ↦ ?_) (le_trans (by simp [hBstar 0, hΨ_zero]) (le_iSup
      (fun Λ : StrongDual ℝ ℝ ↦ ((Λ 1 : ℝ) : EReal) - Ψ (precompAdjoint hX B Λ)) 0))
    rw [hBstar Λ]; by_cases hlam : Λ 1 ≤ 0
    · simpa [sub_zero] using EReal.sub_le_sub (EReal.coe_nonpos.mpr hlam) (hΨ_nonneg ((Λ 1) • e₀))
    · have hpos : 0 < Λ 1 := lt_of_not_ge hlam
      rcases eq_or_ne (Ψ ((Λ 1) • e₀)) ⊤ with htop | htop
      · rw [htop, EReal.sub_top]; exact bot_le
      · lift Ψ ((Λ 1) • e₀) to ℝ using ⟨htop, ne_bot_of_nonneg (hΨ_nonneg _)⟩ with r hr_eq
        rw [← EReal.coe_sub, EReal.coe_nonpos]; by_contra hlt; have hrlt : r < Λ 1 := by linarith
        let t : ℝ := min (1 / 2) ((Λ 1 - r) / (2 * Λ 1))
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hrlt) (by positivity))
        let ξₜ := InnerProductSpace.toDual ℝ E2 ((1 - t) • e₀ + (1 / t - 1) • e₁)
        obtain ⟨hy₀, hy₁⟩ := e2_single_coord (1 - t) (1 / t - 1)
        have hξₜ_mem : ξₜ ∈ C := by
          change 0 ≤ ((InnerProductSpace.toDual ℝ E2).symm ξₜ) 0 ∧ _
          rw [LinearIsometryEquiv.symm_apply_apply]
          refine ⟨by linarith [hy₀, min_le_left (1 / 2 : ℝ) ((Λ 1 - r) / (2 * Λ 1))],
            by linarith [hy₀], by rw [hy₁, sub_add_cancel]; positivity, ?_⟩
          rw [hy₀, hy₁]; have htne : t ≠ 0 := ht_pos.ne'
          rw [show (1 - (1 - t)) * (1 / t - 1 + 1) = 1 by field_simp; ring]
        have hsub :=
          TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing.flip φ ξₜ ((Λ 1) • e₀)
        rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply, map_smul, smul_eq_mul,
          show ξₜ e₀ = 1 - t by
            dsimp only [ξₜ]; rw [e2_toDual_apply]
            have he0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
            have he1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
            rw [he0, he1]; linarith [hy₀]] at hsub
        simp only [φ, hξₜ_mem, ite_true, sub_zero] at hsub
        change ((Λ 1 * (1 - t) : ℝ) : EReal) ≤ Ψ ((Λ 1) • e₀) at hsub
        rw [← hr_eq, EReal.coe_le_coe_iff] at hsub
        have h1 := mul_le_mul_of_nonneg_left (min_le_right _ _ : t ≤ _) hpos.le
        have hne : Λ 1 ≠ 0 := hpos.ne'
        have h2 : Λ 1 * ((Λ 1 - r) / (2 * Λ 1)) = (Λ 1 - r) / 2 := by field_simp
        linarith
  exact ⟨Ψ, ⟨fun _ ↦ hΨ_nonneg, fun _ ↦ hΨ_zero,
    fun _ ↦ TauCeti.lowerSemicontinuous_fenchelConjugate _ (fun ξ ↦ ξ.continuous.congr fun x ↦ by
      rw [LinearMap.flip_apply, TauCeti.strongDualPairing_apply]) φ,
    fun _ ↦ TauCeti.convex_epigraph_fenchelConjugate _ φ⟩,
    hprimal, hdual, by rw [hdual, hprimal]; exact EReal.zero_lt_top⟩

end Counterexample

end MaasMielkeDuality

/-! ### Port relation for state-independent dissipation -/

section PortRelation

/-- Induced port dissipation potential $\mathsf{R}_Y(v) := \mathcal{R}_0(\mathbb{P} v)$. -/
def portPrimalDissip {X Y : Type*} (R₀ : X → EReal) (P : Y → X) (v : Y) : EReal := R₀ (P v)

/-- Definitional equality for `portPrimalDissip`. -/
theorem portPrimalDissip_def {X Y : Type*} (R₀ : X → EReal) (P : Y → X) (v : Y) :
    portPrimalDissip R₀ P v = R₀ (P v) := (rfl)

/-- Pointwise evaluation formula for `portPrimalDissip`. -/
@[simp, grind =]
theorem portPrimalDissip_apply {X Y : Type*} (R₀ : X → EReal) (P : Y → X) (v : Y) :
    portPrimalDissip R₀ P v = R₀ (P v) := (rfl)

/-- Pulling back a state-independent dissipation potential along a continuous linear port map
yields a dissipation potential on the port space. -/
theorem isDissipPotential_portPrimalDissip {X Y : Type*}
    [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y]
    {R₀ : X → EReal} (hR : IsDissipPotential (fun _ : X ↦ R₀)) (P : Y →L[ℝ] X) :
    IsDissipPotential (fun _ : Y ↦ portPrimalDissip R₀ P) := by
  refine ⟨fun _ v ↦ hR.nonneg 0 (P v), fun _ ↦ by simp [map_zero, hR.zero_eq 0],
    fun _ ↦ (hR.lowerSemicontinuous 0).comp P.continuous, fun _ ↦ ?_⟩
  let L : Y × ℝ →ₗ[ℝ] X × ℝ := P.toLinearMap.prodMap LinearMap.id
  rw [show {p : Y × ℝ | portPrimalDissip R₀ P p.1 ≤ (p.2 : EReal)} =
      L ⁻¹' {q : X × ℝ | R₀ q.1 ≤ (q.2 : EReal)} by ext ⟨v, r⟩; simp [L]]
  exact (hR.convex_epigraph 0).linear_preimage L

/-- Port relation in subdifferential form: for state-independent dissipation `R₀`, any solution
`(u, y, η)` of the NESS equation satisfies `y ∈ ∂ (portPrimalDissip R₀ P)^*(η)`. -/
theorem isNESSEqn_port_subdifferential {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R₀ : X → EReal} (hR : IsDissipPotential (fun _ : X ↦ R₀))
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {u : X} {y : Y} {η : StrongDual ℝ Y}
    (hness : IsNESSEqn (fun _ : X ↦ R₀) DE P u y η) :
    y ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj (fun _ : Y ↦ portPrimalDissip R₀ P) 0) η := by
  obtain ⟨hsub, hport⟩ := hness
  have hsubX := (mem_subdifferential_dissipConj_iff hR u (P y) (-DE u)).mp hsub
  rw [TauCeti.mem_subdifferential_iff] at hsubX
  refine (mem_subdifferential_dissipConj_iff (isDissipPotential_portPrimalDissip hR P) 0 y η).mpr ?_
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨hsubX.1, hsubX.2.1, fun y' ↦ ?_⟩
  have hpair : (-DE u) (P y' - P y) = η (y' - y) := by
    rw [← map_sub P y' y, ← precomp_DE_eval hport (y' - y)]
  simpa only [TauCeti.strongDualPairing_apply, portPrimalDissip_apply, hpair]
    using hsubX.2.2 (P y')

/-- Infimal characterization of the dual port dissipation potential $\mathsf{R}_Y^*(\eta) =
\inf_{\mathbb{P}^* \xi = \eta} \mathcal{R}_0^*(\xi)$ on reflexive Banach spaces under
continuity qualification. -/
theorem dissipConj_portPrimalDissip_eq_sInf {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R₀ : X → EReal} (hR : IsDissipPotential (fun _ : X ↦ R₀))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) (P : Y →L[ℝ] X)
    (hqual : ∃ (y₀ : Y) (U : Set X) (M : ℝ), U ∈ 𝓝 (P y₀) ∧ ∀ x ∈ U, R₀ x ≤ (M : EReal))
    (η : StrongDual ℝ Y) :
    dissipConj (fun _ : Y ↦ portPrimalDissip R₀ P) 0 η =
      ⨅ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
        dissipConj (fun _ : X ↦ R₀) 0 ξ := by
  have hBstar_eq (y : Y) : precompAdjoint hX (ContinuousLinearMap.precomp ℝ P)
      (NormedSpace.inclusionInDoubleDual ℝ Y y) = P y :=
    eq_of_forall_dual_eq fun ξ ↦ by rw [apply_precompAdjoint]; rfl
  obtain ⟨y₀, U, M, hU, hUM⟩ := hqual
  have hdual := maasMielke_duality hX (hR.convex_epigraph 0) (hR.ne_bot 0)
    (ContinuousLinearMap.precomp ℝ P)
    ⟨NormedSpace.inclusionInDoubleDual ℝ Y y₀, U, M, by rwa [hBstar_eq y₀], hUM⟩ η
  simp only [dissipConj_apply] at hdual ⊢; rw [hdual, TauCeti.fenchelConjugate_apply]
  refine (le_antisymm (iSup_le fun Λ ↦ ?_) (iSup_le fun y ↦ ?_)).symm
  · obtain ⟨y, rfl⟩ := hY Λ; rw [hBstar_eq y, show (NormedSpace.inclusionInDoubleDual ℝ Y y) η =
      TauCeti.strongDualPairing y η by rw [NormedSpace.dual_def, TauCeti.strongDualPairing_apply]]
    exact le_iSup (fun v : Y ↦
      ((TauCeti.strongDualPairing v η : ℝ) : EReal) - portPrimalDissip R₀ P v) y
  · exact le_trans (by simp only [hBstar_eq y, NormedSpace.dual_def,
      TauCeti.strongDualPairing_apply, portPrimalDissip_apply, le_refl])
      (le_iSup (fun Λ : StrongDual ℝ (StrongDual ℝ Y) ↦ ((Λ η : ℝ) : EReal) -
        R₀ (precompAdjoint hX (ContinuousLinearMap.precomp ℝ P) Λ))
        (NormedSpace.inclusionInDoubleDual ℝ Y y))

end PortRelation

/-! ### Null-saddles, Euler–Lagrange equations, and existence -/

section NullSaddlesAndExistence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A constrained saddle point of the form $(\bar u, -\mathrm{D}\mathcal{E}(\bar u))$
is a null-saddle whenever $\mathcal{R}^*(\bar u, -\mathrm{D}\mathcal{E}(\bar u)) < \infty$. -/
theorem isNullConstrainedSaddle_of_eq_neg_deriv {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y} {uBar : X}
    (hfin : dissipConj R uBar (-DE uBar) ≠ ⊤)
    (hs : IsConstrainedSaddle R DE P η uBar (-DE uBar)) :
    IsNullConstrainedSaddle R DE P η uBar (-DE uBar) := ⟨hs, bFun_neg_deriv hR DE uBar hfin⟩

private lemma eq_neg_deriv_of_isNullConstrainedSaddle_on {R : X → X → EReal}
    (hR : IsDissipPotential R) {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {ξBar : StrongDual ℝ X} {S : Set (StrongDual ℝ X)}
    (hξBar_mem : ξBar ∈ S) (hDE_mem : -DE uBar ∈ S)
    (hS_sub : S ⊆ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η})
    (hfin : dissipConj R uBar (-DE uBar) ≠ ⊤)
    (hsconv : StrictConvexOn ℝ (S ∩ {ξ | dissipConj R uBar ξ ≠ ⊤})
      (fun ξ ↦ (dissipConj R uBar ξ).toReal))
    (hs : IsNullConstrainedSaddle R DE P η uBar ξBar) : ξBar = -DE uBar := by
  obtain ⟨hsad, hb0⟩ := hs
  obtain ⟨rBar, hrBar⟩ : ∃ r : ℝ, dissipConj R uBar (-DE uBar) = r :=
    ⟨_, (EReal.coe_toReal hfin (dissipConj_ne_bot hR uBar (-DE uBar))).symm⟩
  have hξ_eq : dissipConj R uBar ξBar = (rBar : EReal) := by
    rw [bFun_apply, hrBar] at hb0
    rcases eq_or_ne (dissipConj R uBar ξBar) ⊤ with ht | ht
    · rw [ht, EReal.top_sub_coe] at hb0; exact False.elim (by simp at hb0)
    · lift dissipConj R uBar ξBar to ℝ using ⟨ht, dissipConj_ne_bot hR uBar ξBar⟩ with s
      rw [← EReal.coe_sub, EReal.coe_eq_zero] at hb0; rw [EReal.coe_eq_coe_iff]; linarith
  have hξ_fin : dissipConj R uBar ξBar ≠ ⊤ := by rw [hξ_eq]; exact EReal.coe_ne_top rBar
  by_contra hne; let ξMid : StrongDual ℝ X := (1 / 2 : ℝ) • ξBar + (1 / 2 : ℝ) • (-DE uBar)
  have hmid := hsconv.1 ⟨hξBar_mem, hξ_fin⟩ ⟨hDE_mem, hfin⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hstrict := hsconv.2 ⟨hξBar_mem, hξ_fin⟩ ⟨hDE_mem, hfin⟩ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [hξ_eq, hrBar, EReal.toReal_coe, smul_eq_mul] at hstrict
  have hmid_lt : bFun R DE uBar ξMid < 0 := by
    rw [bFun_apply, hrBar, ← EReal.coe_toReal hmid.2 (dissipConj_ne_bot hR uBar ξMid),
      ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
  exact not_lt_of_ge (hb0 ▸ (hsad.2.2 uBar hsad.1 ξMid (hS_sub hmid.1)).2) hmid_lt

/-- Under strict convexity of $\mathcal{R}^*(\bar u, \cdot)$ on its effective domain, every
null-saddle satisfies $\bar\xi = -\mathrm{D}\mathcal{E}(\bar u)$. -/
theorem eq_neg_deriv_of_isNullConstrainedSaddle {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    {uBar : X} {ξBar : StrongDual ℝ X} (hfin : dissipConj R uBar (-DE uBar) ≠ ⊤)
    (hsconv : StrictConvexOn ℝ {ξ | dissipConj R uBar ξ ≠ ⊤}
      (fun ξ ↦ (dissipConj R uBar ξ).toReal))
    (hs : IsNullConstrainedSaddle R DE P η uBar ξBar) : ξBar = -DE uBar :=
  eq_neg_deriv_of_isNullConstrainedSaddle_on hR hs.1.2.1
    (by change ContinuousLinearMap.precomp ℝ P (-DE uBar) = η; rw [map_neg, hs.1.1, neg_neg])
    (Subset.refl _) hfin ⟨Convex.inter (fun ξ₁ h₁ ξ₂ h₂ a b _ _ hab ↦ by
      change ContinuousLinearMap.precomp ℝ P (a • ξ₁ + b • ξ₂) = η
      rw [map_add, map_smul, map_smul, h₁, h₂, ← add_smul, hab, one_smul]) hsconv.1,
      fun _ h₁ _ h₂ hne a b ha hb hab ↦ hsconv.2 h₁.2 h₂.2 hne ha hb hab⟩ hs

/-- Closed-range Hahn–Banach criterion: if `P` has closed range and `v` annihilates
`ker (precomp ℝ P)`, then `v ∈ P.range`. -/
theorem mem_range_of_ker_precomp_le {P : Y →L[ℝ] X} (hP : IsClosed (P.range : Set X)) {v : X}
    (hker : ∀ ξ : StrongDual ℝ X, ContinuousLinearMap.precomp ℝ P ξ = 0 → ξ v = 0) :
    v ∈ P.range := by
  by_contra hv; obtain ⟨f, u, hfP, hfv⟩ := geometric_hahn_banach_closed_point P.range.convex hP hv
  have hf0 : ∀ y : Y, f (P y) = 0 := fun y ↦ by_contra fun hne ↦ by
    have hlt := hfP (P ((u / f (P y)) • y)) ⟨(u / f (P y)) • y, rfl⟩
    rw [P.map_smul, f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; exact lt_irrefl u hlt
  have hf0_pos : 0 < u := by simpa only [map_zero] using hfP 0 P.range.zero_mem
  linarith [hker f (ContinuousLinearMap.ext fun y ↦ hf0 y)]

/-- Euler–Lagrange characterization for constrained saddles of the form
$(\bar u, -\mathrm{D}\mathcal{E}(\bar u))$: when `P` has closed range and
$\mathcal{R}^*(\bar u, \cdot)$ is Fréchet differentiable at $-\mathrm{D}\mathcal{E}(\bar u)$
with gradient $v \in X$, there exists $y \in Y$ with $P y = v$ solving `IsNESSEqn`. -/
theorem isNESSEqn_of_isConstrainedSaddle_neg_deriv {R : X → X → EReal}
    (hR : IsDissipPotential R) {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    (hP : IsClosed (P.range : Set X)) {η : StrongDual ℝ Y} {uBar v : X}
    (hs : IsConstrainedSaddle R DE P η uBar (-DE uBar))
    (hdom : ∀ᶠ ξ in 𝓝 (-DE uBar), dissipConj R uBar ξ ≠ ⊤)
    (hderiv : HasFDerivAt (fun ξ ↦ (dissipConj R uBar ξ).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X v) (-DE uBar)) :
    ∃ y : Y, P y = v ∧ IsNESSEqn R DE P uBar y η := by
  have hDE_mem : -DE uBar ∈ {ξ | dissipConj R uBar ξ ≠ ⊤} := mem_of_mem_nhds hdom
  have hsub_toReal := ConvexOn.add_le_of_isLocalMinOn_sub
    (TauCeti.convexOn_toReal (dissipConj_convex_epigraph R uBar) (dissipConj_ne_bot hR uBar))
    hDE_mem (g := fun ξ ↦ (dissipConj R uBar ξ).toReal) hderiv.hasFDerivWithinAt
    (Eventually.of_forall fun _ ↦ by simp)
  have hv_sub : v ∈ TauCeti.subdifferential TauCeti.strongDualPairing.flip
      (dissipConj R uBar) (-DE uBar) := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (dissipConj_ne_bot hR uBar) hDE_mem]
    intro ξ hξ; have h1 := hsub_toReal ξ hξ
    rwa [NormedSpace.dual_def, ← TauCeti.strongDualPairing_apply, ← LinearMap.flip_apply] at h1
  have hv_ker : ∀ ψ : StrongDual ℝ X, ContinuousLinearMap.precomp ℝ P ψ = 0 → ψ v = 0 := by
    intro ψ hψ
    have hc : ContinuousAt (fun t : ℝ ↦ -DE uBar + t • ψ) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have hmin_g : IsLocalMin (fun t : ℝ ↦ (dissipConj R uBar (-DE uBar + t • ψ)).toReal) 0 := by
      have hc0 : Tendsto (fun t : ℝ ↦ -DE uBar + t • ψ) (𝓝 0) (𝓝 (-DE uBar)) := by
        simpa using hc.tendsto
      filter_upwards [hc0 hdom] with t ht
      have hfeas : ContinuousLinearMap.precomp ℝ P (-DE uBar + t • ψ) = η := by
        rw [map_add, map_smul, hψ, smul_zero, add_zero, map_neg, hs.1, neg_neg]
      have hle := (hs.2.2 uBar hs.1 (-DE uBar + t • ψ) hfeas).2
      rw [bFun_neg_deriv hR DE uBar hDE_mem, bFun_apply] at hle
      have hle' : dissipConj R uBar (-DE uBar) ≤ dissipConj R uBar (-DE uBar + t • ψ) := by
        lift dissipConj R uBar (-DE uBar) to ℝ using
          ⟨hDE_mem, dissipConj_ne_bot hR uBar (-DE uBar)⟩ with r
        lift dissipConj R uBar (-DE uBar + t • ψ) to ℝ using
          ⟨ht, dissipConj_ne_bot hR uBar (-DE uBar + t • ψ)⟩ with s
        rw [← EReal.coe_sub, EReal.coe_nonneg] at hle; exact EReal.coe_le_coe_iff.mpr (by linarith)
      rw [zero_smul, add_zero]
      exact EReal.toReal_le_toReal hle' (dissipConj_ne_bot hR uBar (-DE uBar)) ht
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ -DE uBar + t • ψ) ψ 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ψ).const_add (-DE uBar)
    have hderiv0 : HasFDerivAt (fun ξ ↦ (dissipConj R uBar ξ).toReal)
        (NormedSpace.inclusionInDoubleDual ℝ X v) (-DE uBar + (0 : ℝ) • ψ) := by
      simpa only [zero_smul, add_zero] using hderiv
    change (NormedSpace.inclusionInDoubleDual ℝ X v) ψ = 0
    rw [← (hderiv0.comp_hasDerivAt 0 hline_deriv).deriv]; exact hmin_g.deriv_eq_zero
  obtain ⟨y, hy⟩ := mem_range_of_ker_precomp_le hP hv_ker; exact ⟨y, hy, ⟨hy ▸ hv_sub, hs.1⟩⟩

/-- When $\langle -\mathrm{D}\mathcal{E}(\bar u), v \rangle \neq 0$, the Euler–Lagrange
characterization produces a genuine NESS with nonzero power dissipation. -/
theorem isNESS_of_isConstrainedSaddle_neg_deriv {R : X → X → EReal}
    (hR : IsDissipPotential R) {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X}
    (hP : IsClosed (P.range : Set X)) {η : StrongDual ℝ Y} {uBar v : X}
    (hs : IsConstrainedSaddle R DE P η uBar (-DE uBar))
    (hdom : ∀ᶠ ξ in 𝓝 (-DE uBar), dissipConj R uBar ξ ≠ ⊤)
    (hderiv : HasFDerivAt (fun ξ ↦ (dissipConj R uBar ξ).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X v) (-DE uBar))
    (hne : (-DE uBar) v ≠ 0) : IsNESS R DE P uBar := by
  obtain ⟨y, hy, heqn⟩ := isNESSEqn_of_isConstrainedSaddle_neg_deriv hR hP hs hdom hderiv
  exact ⟨y, η, heqn, by rw [(isNESSEqn_dissip_nonneg hR heqn).1, hy]; exact hne⟩

/-- Existence and uniqueness of constrained saddle points on a reflexive real Banach space under
strict convexity/concavity and coercivity of the B-function slices. -/
theorem existsUnique_isConstrainedSaddle {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤)
    (hU₀_ne : ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}).Nonempty)
    (hU₀_closed : IsClosed {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hlsc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      LowerSemicontinuousOn (fun u ↦ -(bFun R DE u ξ).toReal)
        {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hsconv_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      StrictConvexOn ℝ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
        (fun u ↦ -(bFun R DE u ξ).toReal))
    (hcoerc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      Tendsto (fun u ↦ -(bFun R DE u ξ).toReal) (Bornology.cobounded X ⊓
        principal {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}) atTop)
    (hlsc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      LowerSemicontinuousOn (fun ξ ↦ (bFun R DE u ξ).toReal)
        {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η})
    (hsconv_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      StrictConvexOn ℝ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
        (fun ξ ↦ (bFun R DE u ξ).toReal))
    (hcoerc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      Tendsto (fun ξ ↦ (bFun R DE u ξ).toReal) (Bornology.cobounded (StrongDual ℝ X) ⊓
        principal {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}) atTop) :
    ∃! p : X × StrongDual ℝ X, IsConstrainedSaddle R DE P η p.1 p.2 := by
  let U₀ : Set X := {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
  let V₀ : Set (StrongDual ℝ X) := {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
  let L : X → StrongDual ℝ X → ℝ := fun u ξ ↦ -(bFun R DE u ξ).toReal
  obtain ⟨u₀, hu₀⟩ := hU₀_ne
  have hξ₀ : -DE u₀ ∈ V₀ := by
    change ContinuousLinearMap.precomp ℝ P (-DE u₀) = η; rw [map_neg, hu₀, neg_neg]
  have hL_eq (u : X) (ξ : StrongDual ℝ X) : (L u ξ : EReal) = -bFun R DE u ξ := by
    dsimp only [L]; rw [bFun_apply]
    lift dissipConj R u ξ to ℝ using ⟨hfin u ξ, dissipConj_ne_bot hR u ξ⟩ with s
    lift dissipConj R u (-DE u) to ℝ using ⟨hfin u (-DE u), dissipConj_ne_bot hR u (-DE u)⟩ with t
    rw [← EReal.coe_sub, EReal.toReal_coe, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
  obtain ⟨p, hp, huniq⟩ := existsUnique_saddleOn_reflexive_banach hX
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hX) hU₀_closed
    (isClosed_singleton.preimage (ContinuousLinearMap.precomp ℝ P).continuous) hlsc_u hsconv_u
    (fun u hu ↦ upperSemicontinuousOn_neg_iff.mpr (hlsc_ξ u hu)) (fun u hu ↦ (hsconv_ξ u hu).neg)
    hu₀ hξ₀ (hcoerc_u (-DE u₀) hξ₀) (by
      change Tendsto (fun ξ ↦ -L u₀ ξ) (Bornology.cobounded (StrongDual ℝ X) ⊓ principal V₀) atTop
      simpa only [L, neg_neg] using hcoerc_ξ u₀ hu₀)
  have hiff (q : X × StrongDual ℝ X) : IsConstrainedSaddle R DE P η q.1 q.2 ↔
      q.1 ∈ U₀ ∧ q.2 ∈ V₀ ∧ IsSaddlePointOn U₀ V₀ L q.1 q.2 := by
    rw [isConstrainedSaddle_iff_isSaddlePointOn]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h u hu ξ hξ ↦
      EReal.coe_le_coe_iff.mp (by simpa only [hL_eq] using h u hu ξ hξ),
      fun h u hu ξ hξ ↦ by simpa only [← hL_eq] using EReal.coe_le_coe_iff.mpr (h u hu ξ hξ)⟩
  exact ⟨p, (hiff p).mpr hp, fun q hq ↦ huniq q ((hiff q).mp hq)⟩

/-- When $\mathrm{D}\mathcal{E} : X \to X^*$ is surjective, any constrained saddle point
is a null-saddle. -/
theorem isNullConstrainedSaddle_of_surjective_deriv_of_isConstrainedSaddle
    {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    (hfin : ∀ u, dissipConj R u (-DE u) ≠ ⊤) (hDE_surj : Function.Surjective DE)
    {uBar : X} {ξBar : StrongDual ℝ X} (hs : IsConstrainedSaddle R DE P η uBar ξBar) :
    IsNullConstrainedSaddle R DE P η uBar ξBar := by
  refine ⟨hs, le_antisymm ?_ ?_⟩
  · exact (hs.2.2 uBar hs.1 (-DE uBar) (by
      change ContinuousLinearMap.precomp ℝ P (-DE uBar) = η
      rw [map_neg, hs.1, neg_neg])).2.trans_eq (bFun_neg_deriv hR DE uBar (hfin uBar))
  · obtain ⟨uξ, huξ⟩ := hDE_surj (-ξBar)
    have huξ_feas : ContinuousLinearMap.precomp ℝ P (DE uξ) = -η := by rw [huξ, map_neg, hs.2.1]
    calc (0 : EReal) = bFun R DE uξ (-DE uξ) := (bFun_neg_deriv hR DE uξ (hfin uξ)).symm
      _ = bFun R DE uξ ξBar := by rw [huξ, neg_neg]
      _ ≤ bFun R DE uBar ξBar := (hs.2.2 uξ huξ_feas ξBar hs.2.1).1

/-- Adding surjectivity of $\mathrm{D}\mathcal{E}$ to `existsUnique_isConstrainedSaddle` yields
a unique constrained saddle point which is null and satisfies
$\bar\xi = -\mathrm{D}\mathcal{E}(\bar u)$. -/
theorem isNullConstrainedSaddle_of_surjective_deriv {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} {η : StrongDual ℝ Y}
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤) (hDE_surj : Function.Surjective DE)
    (hU₀_ne : ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}).Nonempty)
    (hU₀_closed : IsClosed {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hlsc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      LowerSemicontinuousOn (fun u ↦ -(bFun R DE u ξ).toReal)
        {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hsconv_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      StrictConvexOn ℝ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
        (fun u ↦ -(bFun R DE u ξ).toReal))
    (hcoerc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      Tendsto (fun u ↦ -(bFun R DE u ξ).toReal) (Bornology.cobounded X ⊓
        principal {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}) atTop)
    (hlsc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      LowerSemicontinuousOn (fun ξ ↦ (bFun R DE u ξ).toReal)
        {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η})
    (hsconv_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      StrictConvexOn ℝ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
        (fun ξ ↦ (bFun R DE u ξ).toReal))
    (hcoerc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      Tendsto (fun ξ ↦ (bFun R DE u ξ).toReal) (Bornology.cobounded (StrongDual ℝ X) ⊓
        principal {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}) atTop) :
    ∃ uBar : X, IsNullConstrainedSaddle R DE P η uBar (-DE uBar) ∧
      ∀ u ξ, IsConstrainedSaddle R DE P η u ξ → u = uBar ∧ ξ = -DE uBar := by
  obtain ⟨⟨uBar, ξBar⟩, hs, huniq⟩ := existsUnique_isConstrainedSaddle hR hX hfin hU₀_ne
    hU₀_closed hlsc_u hsconv_u hcoerc_u hlsc_ξ hsconv_ξ hcoerc_ξ
  have hnull := isNullConstrainedSaddle_of_surjective_deriv_of_isConstrainedSaddle hR
    (fun u ↦ hfin u (-DE u)) hDE_surj hs
  have hsconv_dissip : StrictConvexOn ℝ ({ξ : StrongDual ℝ X |
      ContinuousLinearMap.precomp ℝ P ξ = η} ∩ {ξ | dissipConj R uBar ξ ≠ ⊤})
      (fun ξ ↦ (dissipConj R uBar ξ).toReal) := by
    rw [inter_eq_left.mpr fun ξ _ ↦ hfin uBar ξ]
    obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, dissipConj R uBar (-DE uBar) = r :=
      ⟨_, (EReal.coe_toReal (hfin uBar (-DE uBar)) (dissipConj_ne_bot hR uBar (-DE uBar))).symm⟩
    refine ⟨(hsconv_ξ uBar hs.1).1, fun ξ₁ h₁ ξ₂ h₂ hne a b ha hb hab ↦ ?_⟩
    have hstrict := (hsconv_ξ uBar hs.1).2 h₁ h₂ hne ha hb hab
    have heq (ξ : StrongDual ℝ X) :
        (bFun R DE uBar ξ).toReal = (dissipConj R uBar ξ).toReal - r₀ := by
      rw [bFun_apply, hr₀]
      lift dissipConj R uBar ξ to ℝ using ⟨hfin uBar ξ, dissipConj_ne_bot hR uBar ξ⟩ with s
      rw [← EReal.coe_sub, EReal.toReal_coe, EReal.toReal_coe]
    dsimp only at hstrict ⊢; rw [heq, heq, heq] at hstrict; simp only [smul_eq_mul] at hstrict ⊢
    linarith [show a * r₀ + b * r₀ = r₀ by rw [← add_mul, hab, one_mul]]
  have hξ_eq : ξBar = -DE uBar := eq_neg_deriv_of_isNullConstrainedSaddle_on hR hs.2.1
    (by change ContinuousLinearMap.precomp ℝ P (-DE uBar) = η; rw [map_neg, hs.1, neg_neg])
    (Subset.refl _) (hfin uBar (-DE uBar)) hsconv_dissip hnull
  subst hξ_eq
  exact ⟨uBar, hnull, fun u ξ hq ↦
    ⟨congrArg Prod.fst (huniq (u, ξ) hq), congrArg Prod.snd (huniq (u, ξ) hq)⟩⟩

/-- Obtaining an explicit NESS equation solution under surjectivity of $\mathrm{D}\mathcal{E}$,
closed range of `P`, and Fréchet differentiability of $\mathcal{R}^*(\bar u, \cdot)$. -/
theorem isNESSEqn_of_surjective_deriv {R : X → X → EReal} (hR : IsDissipPotential R)
    {DE : X → StrongDual ℝ X} {P : Y →L[ℝ] X} (hP : IsClosed (P.range : Set X))
    {η : StrongDual ℝ Y} (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hfin : ∀ u ξ, dissipConj R u ξ ≠ ⊤) (hDE_surj : Function.Surjective DE)
    (hU₀_ne : ({u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}).Nonempty)
    (hU₀_closed : IsClosed {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hlsc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      LowerSemicontinuousOn (fun u ↦ -(bFun R DE u ξ).toReal)
        {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η})
    (hsconv_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      StrictConvexOn ℝ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}
        (fun u ↦ -(bFun R DE u ξ).toReal))
    (hcoerc_u : ∀ ξ ∈ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η},
      Tendsto (fun u ↦ -(bFun R DE u ξ).toReal) (Bornology.cobounded X ⊓
        principal {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η}) atTop)
    (hlsc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      LowerSemicontinuousOn (fun ξ ↦ (bFun R DE u ξ).toReal)
        {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η})
    (hsconv_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      StrictConvexOn ℝ {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}
        (fun ξ ↦ (bFun R DE u ξ).toReal))
    (hcoerc_ξ : ∀ u ∈ {u : X | ContinuousLinearMap.precomp ℝ P (DE u) = -η},
      Tendsto (fun ξ ↦ (bFun R DE u ξ).toReal) (Bornology.cobounded (StrongDual ℝ X) ⊓
        principal {ξ : StrongDual ℝ X | ContinuousLinearMap.precomp ℝ P ξ = η}) atTop)
    (hdiff : ∀ u : X, ∃ v : X, HasFDerivAt (fun ξ ↦ (dissipConj R u ξ).toReal)
      (NormedSpace.inclusionInDoubleDual ℝ X v) (-DE u)) :
    ∃ (uBar v : X) (y : Y), P y = v ∧ IsNESSEqn R DE P uBar y η ∧
      IsNullConstrainedSaddle R DE P η uBar (-DE uBar) := by
  obtain ⟨uBar, hnull, -⟩ := isNullConstrainedSaddle_of_surjective_deriv hR hX hfin hDE_surj
    hU₀_ne hU₀_closed hlsc_u hsconv_u hcoerc_u hlsc_ξ hsconv_ξ hcoerc_ξ
  obtain ⟨v, hv⟩ := hdiff uBar
  obtain ⟨y, hy, heqn⟩ := isNESSEqn_of_isConstrainedSaddle_neg_deriv hR hP hnull.1
    (Eventually.of_forall fun ξ ↦ hfin uBar ξ) hv
  exact ⟨uBar, v, y, hy, heqn, hnull⟩

end NullSaddlesAndExistence

end Papers.arxiv_2303_07175

end

end
