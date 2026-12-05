module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.CanonicalKoenigs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# General Properties of Centralizers and Holomorphic Submodels (`arXiv:2311.04134`)

Formalizes Section 3 (`\label{S_first-results}`, lines 571–671) of
`main.tex`:

- `discCentralizer`, `isClosed_discCentralizer`, `isClosed_discCentralizer_toHolMap`, and bridges to
  `HolSelfMap` and `riemannCentralizer`.
- `koenigsShiftSemigroup` (`A_φ`), `tMapFun`, `tMap` (`Tmap_φ`), and `koenigsFun_tMap`.
- Theorem `\label{PropA_varphi}` (`isClosed_koenigsShiftSemigroup`,
  `neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism`, `tMap_injective`, `tMap_zero`,
  `tMap_one`, `tMap_add`, `continuous_tMap`, `isClosed_image_toHolMap_tMap`, `isClosed_image_tMap`).
- Remark `\label{RM_A_varphi}` (`shift_interval_of_mem_koenigsShiftSemigroup` and hyperbolic /
  parabolic PHS restrictions) and Remark `\label{RM_relation-to-uniqueness_of-the-model}` +
  Theorem `\label{Thm:general}` (`submodelOpens`,
  `isHolomorphicModel_submodel_of_mem_discCentralizer`, `mem_discCentralizer_of_submodel`,
  `mem_discCentralizer_iff_exists_riemannCentralizer`, `discCentralizer_eq_conj`,
  `mem_discCentralizer_iff_exists_riemannCentralizer_koenigs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Centralizer on `unitDisc` -/

section DiscCentralizer

/-- The centralizer $\mathcal{Z}(\varphi) := \{\psi \in \mathcal{U}(\mathbb{D}) :
\varphi \circ \psi = \psi \circ \varphi\}$. -/
@[expose] def discCentralizer (φ : UnivalentSelfMap unitDisc) :
    Submonoid (UnivalentSelfMap unitDisc) where
  carrier := {ψ : UnivalentSelfMap unitDisc | φ * ψ = ψ * φ}
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    change φ * (ψ₁ * ψ₂) = (ψ₁ * ψ₂) * φ
    rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
  one_mem' := by simp

lemma discCentralizer_def (φ : UnivalentSelfMap unitDisc) :
    (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) = {ψ | φ * ψ = ψ * φ} := rfl

@[simp, grind =] lemma mem_discCentralizer_iff {φ ψ : UnivalentSelfMap unitDisc} :
    ψ ∈ discCentralizer φ ↔ φ * ψ = ψ * φ := Iff.rfl

lemma mem_discCentralizer_iff_forall {φ ψ : UnivalentSelfMap unitDisc} :
    ψ ∈ discCentralizer φ ↔ ∀ z : unitDisc, φ (ψ z) = ψ (φ z) := by
  simp only [mem_discCentralizer_iff, UnivalentMap.ext_iff, UnivalentSelfMap.mul_apply]

lemma self_mem_discCentralizer (φ : UnivalentSelfMap unitDisc) : φ ∈ discCentralizer φ := rfl

/-- The centralizer $\mathcal{Z}(\varphi)$ is closed in $\mathcal{U}(\mathbb{D})$. -/
theorem isClosed_discCentralizer (φ : UnivalentSelfMap unitDisc) :
    IsClosed (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) := by
  have : ContinuousMul (UnivalentSelfMap unitDisc) := UnivalentSelfMap.continuousMul isOpen_unitDisc
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

/-- The holomorphic centralizer $\{\,f \in \mathrm{Hol}(\mathbb{D}) : \varphi \circ f = f \circ
\varphi\,\}$ is closed in $\mathrm{Hol}(\mathbb{D})$. -/
theorem isClosed_discCentralizer_toHolMap (φ : UnivalentSelfMap unitDisc) :
    IsClosed {f : HolSelfMap unitDisc | φ.toHolMap * f = f * φ.toHolMap} := by
  have : ContinuousMul (HolSelfMap unitDisc) := HolSelfMap.continuousMul isOpen_unitDisc
  exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

lemma mem_discCentralizer_iff_toHolMap {φ ψ : UnivalentSelfMap unitDisc} :
    ψ ∈ discCentralizer φ ↔ φ.toHolMap * ψ.toHolMap = ψ.toHolMap * φ.toHolMap := by
  simp only [mem_discCentralizer_iff, UnivalentMap.ext_iff, HolMap.ext_iff,
    UnivalentSelfMap.mul_apply, HolSelfMap.mul_apply, UnivalentMap.coe_toHolMap]

lemma mem_discCentralizer_iff_mem_riemannCentralizer {φ ψ : UnivalentSelfMap unitDisc} :
    ψ ∈ discCentralizer φ ↔
      RiemannUnivalentSelfMap.ofUnitDisc ψ ∈
        riemannCentralizer (RiemannUnivalentSelfMap.ofUnitDisc φ) := by
  simp only [mem_discCentralizer_iff_forall, mem_riemannCentralizer_iff_forall,
    RiemannUnivalentSelfMap.coe_ofUnitDisc]

end DiscCentralizer

/-! ### Translation Semigroup `A_φ` and Homomorphism `Tmap_φ` -/

section TranslationSemigroup

/-- The additive shift semigroup $\mathcal{A}_\varphi := \{b \in \mathbb{C} :
\Omega + b \subseteq \Omega\}$ associated with $\Omega := h(\mathbb{D})$. -/
@[expose] def koenigsShiftSemigroup (φ : UnivalentSelfMap unitDisc) : Set ℂ :=
  {b : ℂ | (fun w : ℂ ↦ w + b) '' koenigsDom φ ⊆ koenigsDom φ}

lemma koenigsShiftSemigroup_def (φ : UnivalentSelfMap unitDisc) :
    koenigsShiftSemigroup φ =
      {b : ℂ | (fun w : ℂ ↦ w + b) '' koenigsDom φ ⊆ koenigsDom φ} := rfl

@[simp, grind =] lemma mem_koenigsShiftSemigroup_iff {φ : UnivalentSelfMap unitDisc} {b : ℂ} :
    b ∈ koenigsShiftSemigroup φ ↔ ∀ w ∈ koenigsDom φ, w + b ∈ koenigsDom φ :=
  Set.image_subset_iff

lemma zero_mem_koenigsShiftSemigroup (φ : UnivalentSelfMap unitDisc) :
    (0 : ℂ) ∈ koenigsShiftSemigroup φ :=
  mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ by simpa using hw

lemma one_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) : (1 : ℂ) ∈ koenigsShiftSemigroup φ :=
  mem_koenigsShiftSemigroup_iff.mpr fun _ ⟨z, hz⟩ ↦
    ⟨φ z, hz ▸ koenigsFun_intertwine_of_isNonElliptic hφ z⟩

lemma add_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc} {b c : ℂ}
    (hb : b ∈ koenigsShiftSemigroup φ) (hc : c ∈ koenigsShiftSemigroup φ) :
    b + c ∈ koenigsShiftSemigroup φ :=
  mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ add_assoc w b c ▸
    mem_koenigsShiftSemigroup_iff.mp hc _ (mem_koenigsShiftSemigroup_iff.mp hb w hw)

lemma natCast_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (n : ℕ) : (n : ℂ) ∈ koenigsShiftSemigroup φ := by
  induction n with
  | zero => simp [zero_mem_koenigsShiftSemigroup φ]
  | succ n ih =>
    simpa only [Nat.cast_succ] using
      add_mem_koenigsShiftSemigroup ih (one_mem_koenigsShiftSemigroup hφ)

lemma nsmul_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc} {b : ℂ}
    (hb : b ∈ koenigsShiftSemigroup φ) (n : ℕ) : (n : ℂ) * b ∈ koenigsShiftSemigroup φ := by
  induction n with
  | zero => simp [zero_mem_koenigsShiftSemigroup φ]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add_mem_koenigsShiftSemigroup ih hb

lemma intCast_mem_koenigsShiftSemigroup_of_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (haut : φ.IsAutomorphism) (k : ℤ) :
    (k : ℂ) ∈ koenigsShiftSemigroup φ := by
  rw [mem_koenigsShiftSemigroup_iff, koenigsDom_eq_horizStrip_of_isAutomorphism hφ haut]
  intro w hw; change (w + (k : ℂ)).im ∈ canonicalModelInterval φ; simpa using hw

lemma koenigsDom_eq_image_discToComplexFun (φ : UnivalentSelfMap unitDisc) :
    koenigsDom φ = discToComplexFun (koenigsFun φ) '' unitDisc := by
  ext w; rw [koenigsDom_def]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz ▸ discToComplexFun_apply (koenigsFun φ) z⟩,
    fun ⟨z, hz, hw⟩ ↦ ⟨⟨z, hz⟩, (discToComplexFun_apply_of_mem (koenigsFun φ) hz).symm.trans hw⟩⟩

lemma differentiableOn_invFunOn_koenigsFun (φ : UnivalentSelfMap unitDisc) :
    DifferentiableOn ℂ (Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc)
      (koenigsDom φ) := by
  rw [koenigsDom_eq_image_discToComplexFun]
  exact (differentiableOn_discToComplexFun_koenigsFun φ).invFunOn isOpen_unitDisc
    (injOn_discToComplexFun_koenigsFun φ)

/-- The disc self-map $\psi_b(z) := h^{-1}(h(z) + b)$ for $b \in \mathcal{A}_\varphi$. -/
@[expose] def tMapFun (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (b : ℂ)
    (hb : b ∈ koenigsShiftSemigroup φ) : UnivalentSelfMap unitDisc :=
  let hM := isHolomorphicModel_koenigs_of_isNonElliptic hφ
  let hC : ℂ → ℂ := discToComplexFun (koenigsFun φ)
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (koenigsFun φ) :=
    (mdifferentiable_subtype_val_opens _).comp hM.mdifferentiable_h
  have hinj_disc : Function.Injective (koenigsFun φ) := fun _ _ h ↦ hM.injective_h (Subtype.ext h)
  have hC_inj : Set.InjOn hC unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    change discToComplexFun (koenigsFun φ) z₁ = discToComplexFun (koenigsFun φ) z₂ at hEq
    rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
    exact congrArg Subtype.val (hinj_disc hEq)
  have hshift : Set.MapsTo (fun z : ℂ ↦ hC z + b) unitDisc (koenigsDom φ) := fun z hz ↦
    (mem_koenigsShiftSemigroup_iff.mp hb) (hC z)
      ((koenigsDom_eq_image_discToComplexFun φ) ▸ ⟨z, hz, rfl⟩)
  have himg : ∀ z ∈ unitDisc, hC z + b ∈ hC '' unitDisc := fun z hz ↦ by
    rw [← koenigsDom_eq_image_discToComplexFun]; exact hshift hz
  UnivalentMap.mkOfMapsTo
    ((differentiableOn_invFunOn_koenigsFun φ).comp
      ((differentiableOn_discToComplexFun_of_mdifferentiable hmd).add_const b) hshift)
    (fun z hz ↦ Function.invFunOn_mem (himg z hz))
    (fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      dsimp only [Function.comp_apply] at hEq
      have h1 := Function.invFunOn_eq (himg z₁ hz₁)
      have h2 := Function.invFunOn_eq (himg z₂ hz₂)
      rw [hEq] at h1; exact hC_inj hz₁ hz₂ (add_right_cancel (h1.symm.trans h2)))

lemma coe_tMapFun (φ : UnivalentSelfMap unitDisc) (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (b : ℂ) (hb : b ∈ koenigsShiftSemigroup φ) (z : unitDisc) :
    (tMapFun φ hφ b hb z : ℂ) =
      Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc (koenigsFun φ z + b) := by
  change Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc
    (discToComplexFun (koenigsFun φ) z + b) = _
  rw [discToComplexFun_apply]

@[simp, grind =] lemma koenigsFun_tMapFun (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (b : ℂ) (hb : b ∈ koenigsShiftSemigroup φ)
    (z : unitDisc) : koenigsFun φ (tMapFun φ hφ b hb z) = koenigsFun φ z + b := by
  rw [← discToComplexFun_apply (koenigsFun φ), coe_tMapFun]
  have hmem : koenigsFun φ z + b ∈ discToComplexFun (koenigsFun φ) '' unitDisc := by
    rw [← koenigsDom_eq_image_discToComplexFun]
    exact mem_koenigsShiftSemigroup_iff.mp hb _ ⟨z, rfl⟩
  exact Function.invFunOn_eq hmem

lemma tMapFun_mem_discCentralizer (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (b : ℂ) (hb : b ∈ koenigsShiftSemigroup φ) :
    tMapFun φ hφ b hb ∈ discCentralizer φ := by
  rw [mem_discCentralizer_iff_forall]; intro z; apply koenigsFun_injective φ
  rw [koenigsFun_intertwine_of_isNonElliptic hφ, koenigsFun_tMapFun,
    koenigsFun_tMapFun, koenigsFun_intertwine_of_isNonElliptic hφ]; ring

/-- The canonical map $T_\varphi : \mathcal{A}_\varphi \to \mathcal{Z}(\varphi)$,
$b \mapsto h^{-1}(h(z) + b)$. -/
@[expose] def tMap (φ : UnivalentSelfMap unitDisc) (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (b : koenigsShiftSemigroup φ) : discCentralizer φ :=
  ⟨tMapFun φ hφ b.1 b.2, tMapFun_mem_discCentralizer φ hφ b.1 b.2⟩

@[simp, grind =] lemma coe_tMap (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (b : koenigsShiftSemigroup φ) :
    (tMap φ hφ b : UnivalentSelfMap unitDisc) = tMapFun φ hφ b.1 b.2 := rfl

lemma koenigsFun_tMap (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (b : koenigsShiftSemigroup φ) (z : unitDisc) :
    koenigsFun φ ((tMap φ hφ b : UnivalentSelfMap unitDisc) z) = koenigsFun φ z + b.1 :=
  koenigsFun_tMapFun φ hφ b.1 b.2 z

end TranslationSemigroup

/-! ### Theorem `\label{PropA_varphi}` -/

section PropAPhi

/-- Part (A) of Theorem `\label{PropA_varphi}`: $\mathcal{A}_\varphi$ is closed in $\mathbb{C}$. -/
theorem isClosed_koenigsShiftSemigroup (φ : UnivalentSelfMap unitDisc) :
    IsClosed (koenigsShiftSemigroup φ) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro b₀ hb₀
  have hnot : ¬ ∀ w ∈ koenigsDom φ, w + b₀ ∈ koenigsDom φ :=
    fun h ↦ hb₀ (mem_koenigsShiftSemigroup_iff.mpr h)
  push Not at hnot; obtain ⟨w₀, hw₀, hw₀b⟩ := hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_koenigsDom φ) w₀ hw₀
  refine ⟨ε, hε, fun b hb_ball hb_mem ↦ ?_⟩
  have hζ : w₀ + (b₀ - b) ∈ koenigsDom φ :=
    hball <| by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hb_ball
  have hbad := mem_koenigsShiftSemigroup_iff.mp hb_mem _ hζ
  rw [show w₀ + (b₀ - b) + b = w₀ + b₀ by ring] at hbad; exact hw₀b hbad

private lemma horizStrip_Icc_subset_koenigsDom_of_neg {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {r : ℝ} (hr : r < 0)
    (hr_mem : (r : ℂ) ∈ koenigsShiftSemigroup φ)
    {a₁ a₂ : ℝ} (hsub : Icc a₁ a₂ ⊆ canonicalModelInterval φ) :
    {w : ℂ | a₁ ≤ w.im ∧ w.im ≤ a₂} ⊆ koenigsDom φ := by
  let U : Set ℂ := {w : ℂ | a₁ ≤ w.im ∧ w.im ≤ a₂}
  let K : Set ℂ := {w ∈ U | 0 ≤ w.re ∧ w.re ≤ 2}
  have hK_eq : K = (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Icc 0 2 ×ˢ Icc a₁ a₂) := by
    ext w; refine ⟨fun ⟨hwU, hw0, hw2⟩ ↦ ⟨(w.re, w.im), ⟨⟨hw0, hw2⟩, hwU⟩, by simp⟩, ?_⟩
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨by simpa using hy.1, by simpa using hy.2⟩, by simpa using hx.1, by simpa using hx.2⟩
  have hKc : IsCompact K := hK_eq ▸ (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  obtain ⟨m, hm⟩ := exists_nat_add_mem_range_of_isCompact_horizStrip
    (isHolomorphicModel_koenigs_of_isNonElliptic hφ) hKc (fun w hw ↦ hsub hw.1)
  have hhalf : ∀ w ∈ U, (m : ℝ) ≤ w.re → w ∈ koenigsDom φ := fun w hwU hmw ↦ by
    let n : ℕ := Nat.floor w.re
    have hwK : w - (n : ℂ) ∈ K :=
      ⟨⟨by simpa using hwU.1, by simpa using hwU.2⟩,
        by simpa using sub_nonneg.mpr (Nat.floor_le ((Nat.cast_nonneg m).trans hmw)),
        by simp; linarith [Nat.lt_floor_add_one w.re]⟩
    have hdom : (w - (n : ℂ)) + (n : ℂ) ∈ koenigsDom φ := by
      rw [koenigsDom_def]; simpa using hm n (Nat.le_floor hmw) (w - (n : ℂ)) hwK
    simpa [sub_add_cancel] using hdom
  intro w hwU; obtain ⟨k, hk⟩ := exists_nat_ge (((m : ℝ) - w.re) / (-r))
  have hkre : (m : ℝ) ≤ (w - (k : ℂ) * (r : ℂ)).re := by
    have hmul := (div_le_iff₀ (neg_pos.mpr hr)).mp hk
    simp only [sub_re, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
    linarith
  simpa [sub_add_cancel] using mem_koenigsShiftSemigroup_iff.mp
    (nsmul_mem_koenigsShiftSemigroup hr_mem k) _ (hhalf _ (by simpa [U] using hwU) hkre)

/-- Part (B) of Theorem `\label{PropA_varphi}`: if $\varphi$ is not an automorphism, then
$\mathcal{A}_\varphi \cap (-\infty, 0) = \emptyset$. -/
theorem neg_real_notMem_koenigsShiftSemigroup_of_not_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (hnot : ¬ φ.IsAutomorphism) {r : ℝ} (hr : r < 0) :
    (r : ℂ) ∉ koenigsShiftSemigroup φ := by
  intro hr_mem
  have hsub : horizStrip (canonicalModelInterval φ) ⊆ koenigsDom φ := fun w hw ↦
    horizStrip_Icc_subset_koenigsDom_of_neg hφ hr hr_mem
      (fun y ⟨h1, h2⟩ ↦ (le_antisymm h2 h1) ▸ hw) ⟨le_rfl, le_rfl⟩
  apply hnot; intro w
  obtain ⟨z, hz⟩ := hsub (show (koenigsFun φ w - 1).im ∈ canonicalModelInterval φ by
    simpa using koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ w)
  refine ⟨z, koenigsFun_injective φ ?_⟩
  rw [koenigsFun_intertwine_of_isNonElliptic hφ z, hz, sub_add_cancel]

/-- Part (C) of Theorem `\label{PropA_varphi}`: $T_\varphi$ is injective. -/
theorem tMap_injective (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) : Function.Injective (tMap φ hφ) := by
  intro b₁ b₂ hEq; let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have h1 := congrArg (fun x : discCentralizer φ ↦ (x : UnivalentSelfMap unitDisc) z₀) hEq
  have h2 := koenigsFun_tMap φ hφ b₁ z₀; rw [h1] at h2
  exact Subtype.ext (add_left_cancel (h2.symm.trans (koenigsFun_tMap φ hφ b₂ z₀)))

/-- Part (C) of Theorem `\label{PropA_varphi}`: $T_\varphi(0) = \mathrm{id}_{\mathbb{D}}$. -/
@[simp] theorem tMap_zero (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    tMap φ hφ ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ = 1 := by
  apply Subtype.ext; apply UnivalentMap.ext; intro z; apply koenigsFun_injective φ; simp

/-- Part (C) of Theorem `\label{PropA_varphi}`: $T_\varphi(1) = \varphi$. -/
theorem tMap_one (φ : UnivalentSelfMap unitDisc) (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    (tMap φ hφ ⟨1, one_mem_koenigsShiftSemigroup hφ⟩ : UnivalentSelfMap unitDisc) = φ := by
  apply UnivalentMap.ext; intro z; apply koenigsFun_injective φ
  rw [koenigsFun_tMap, koenigsFun_intertwine_of_isNonElliptic hφ z]

/-- Part (C) of Theorem `\label{PropA_varphi}`: $T_\varphi(b + c) = T_\varphi(b) \circ
T_\varphi(c)$. -/
theorem tMap_add (φ : UnivalentSelfMap unitDisc) (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (b c : koenigsShiftSemigroup φ) :
    tMap φ hφ ⟨b.1 + c.1, add_mem_koenigsShiftSemigroup b.2 c.2⟩ = tMap φ hφ b * tMap φ hφ c := by
  apply Subtype.ext; apply UnivalentMap.ext; intro z; apply koenigsFun_injective φ
  change koenigsFun φ ((tMap φ hφ ⟨b.1 + c.1, _⟩ : UnivalentSelfMap unitDisc) z) =
    koenigsFun φ ((tMap φ hφ b : UnivalentSelfMap unitDisc)
      ((tMap φ hφ c : UnivalentSelfMap unitDisc) z))
  rw [koenigsFun_tMap, koenigsFun_tMap, koenigsFun_tMap]; ring

/-- Part (C) of Theorem `\label{PropA_varphi}`: $T_\varphi : \mathcal{A}_\varphi \to
\mathcal{Z}(\varphi)$ is continuous. -/
theorem continuous_tMap (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) : Continuous (tMap φ hφ) := by
  rw [continuous_iff_continuousAt]; intro b₀
  rw [ContinuousAt, IsInducing.subtypeVal.tendsto_nhds_iff,
    UnivalentMap.isInducing_toHolMap.tendsto_nhds_iff,
    HolMap.tendsto_holMap_iff_forall_isCompact_tendstoUniformlyOn isOpen_unitDisc]
  intro K hKD hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let hC : ℂ → ℂ := discToComplexFun (koenigsFun φ)
  let hInv : ℂ → ℂ := Function.invFunOn hC unitDisc
  let L₀ : Set ℂ := (fun w : ℂ ↦ w + b₀.1) '' (hC '' K)
  have hL₀_cpt : IsCompact L₀ := (hK.image_of_continuousOn
    ((differentiableOn_discToComplexFun_koenigsFun φ).continuousOn.mono hKD)).image
    (continuous_id.add continuous_const)
  have hL₀_sub : L₀ ⊆ koenigsDom φ := by
    rintro _ ⟨_, ⟨z, hzK, rfl⟩, rfl⟩
    exact mem_koenigsShiftSemigroup_iff.mp b₀.2 (hC z)
      ((koenigsDom_eq_image_discToComplexFun φ) ▸ ⟨z, hKD hzK, rfl⟩)
  obtain ⟨δ, hδ, hLD⟩ := hL₀_cpt.exists_cthickening_subset_open (isOpen_koenigsDom φ) hL₀_sub
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hL₀_cpt.cthickening.uniformContinuousOn_of_continuous
      ((differentiableOn_invFunOn_koenigsFun φ).continuousOn.mono hLD)) ε hε
  filter_upwards [(continuous_subtype_val.tendsto b₀).eventually
    (Metric.ball_mem_nhds b₀.1 (lt_min hδ hη))] with b hb z hzK
  have hw₀_mem : hC z + b₀.1 ∈ L₀ := ⟨hC z, ⟨z, hzK, rfl⟩, rfl⟩
  have hw_dist : dist (hC z + b₀.1) (hC z + b.1) < min δ η := by
    simpa [dist_eq_norm, norm_sub_rev] using hb
  have hw_memL : hC z + b.1 ∈ Metric.cthickening δ L₀ :=
    Metric.closedBall_subset_cthickening hw₀_mem δ <| by
      rw [Metric.mem_closedBall, dist_comm]; exact (lt_of_lt_of_le hw_dist (min_le_left _ _)).le
  have hEval : ∀ c : koenigsShiftSemigroup φ,
      (tMap φ hφ c : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z =
        hInv (hC z + c.1) := fun c ↦ by
    rw [HolMap.toComplexFun_apply_of_mem _ (hKD hzK), UnivalentMap.coe_toHolMap, coe_tMap,
      coe_tMapFun, ← discToComplexFun_apply_of_mem (koenigsFun φ) (hKD hzK)]
  dsimp only [Function.comp_apply]; rw [hEval b₀, hEval b]
  exact hη_unif _ (Metric.self_subset_cthickening _ hw₀_mem) _ hw_memL
    (lt_of_lt_of_le hw_dist (min_le_right _ _))

/-- Part (D) of Theorem `\label{PropA_varphi}`: $T_\varphi$ is a closed map into
$\mathrm{Hol}(\mathbb{D})$. -/
theorem isClosed_image_toHolMap_tMap (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {X : Set (koenigsShiftSemigroup φ)}
    (hX : IsClosed X) :
    IsClosed ((fun b : koenigsShiftSemigroup φ ↦
      (tMap φ hφ b : UnivalentSelfMap unitDisc).toHolMap) '' X) := by
  have : FirstCountableTopology (HolSelfMap unitDisc) :=
    HolMap.firstCountableTopology isOpen_unitDisc
  refine IsSeqClosed.isClosed fun fₙ f hfₙ hlim ↦ ?_
  choose bₙ hbₙ_mem hbₙ_eq using hfₙ; let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have h_koen : Tendsto (fun n ↦ koenigsFun φ (fₙ n z₀)) atTop (𝓝 (koenigsFun φ (f z₀))) :=
    (koenigsFun_mdifferentiable φ).continuous.tendsto (f z₀) |>.comp
      ((HolMap.continuous_eval z₀).tendsto f |>.comp hlim)
  have hb_lim : Tendsto (fun n ↦ (bₙ n).1) atTop
      (𝓝 (koenigsFun φ (f z₀) - koenigsFun φ z₀)) :=
    (h_koen.sub_const (koenigsFun φ z₀)).congr fun n ↦ by
      rw [← hbₙ_eq n, UnivalentMap.coe_toHolMap, koenigsFun_tMap, add_sub_cancel_left]
  have hX_ℂ : IsClosed (Subtype.val '' X) :=
    (isClosed_koenigsShiftSemigroup φ).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      hX
  obtain ⟨b, hbX, hb_eq⟩ := hX_ℂ.mem_of_tendsto hb_lim
    (Eventually.of_forall fun n ↦ ⟨bₙ n, hbₙ_mem n, rfl⟩)
  have ht_cont : Continuous (fun c : koenigsShiftSemigroup φ ↦
      (tMap φ hφ c : UnivalentSelfMap unitDisc).toHolMap) :=
    UnivalentMap.isInducing_toHolMap.continuous.comp
      (continuous_subtype_val.comp (continuous_tMap φ hφ))
  have hfₙ_lim := (ht_cont.tendsto b |>.comp
    (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (hb_eq ▸ hb_lim))).congr fun n ↦ hbₙ_eq n
  exact ⟨b, hbX, tendsto_nhds_unique hlim hfₙ_lim |>.symm⟩

/-- Corollary of Part (D) of Theorem `\label{PropA_varphi}`: $T_\varphi$ is a closed map into
$\mathcal{U}(\mathbb{D})$. -/
theorem isClosed_image_tMap (φ : UnivalentSelfMap unitDisc)
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {X : Set (koenigsShiftSemigroup φ)}
    (hX : IsClosed X) :
    IsClosed ((fun b : koenigsShiftSemigroup φ ↦
      (tMap φ hφ b : UnivalentSelfMap unitDisc)) '' X) := by
  have heq : ((fun b : koenigsShiftSemigroup φ ↦
      (tMap φ hφ b : UnivalentSelfMap unitDisc)) '' X) =
      UnivalentMap.toHolMap ⁻¹' ((fun b : koenigsShiftSemigroup φ ↦
        (tMap φ hφ b : UnivalentSelfMap unitDisc).toHolMap) '' X) := by
    ext ψ; exact ⟨fun ⟨b, hbX, h⟩ ↦ ⟨b, hbX, h ▸ rfl⟩,
      fun ⟨b, hbX, hψ⟩ ↦ ⟨b, hbX, UnivalentMap.toHolMap_injective hψ⟩⟩
  rw [heq]; exact (isClosed_image_toHolMap_tMap φ hφ hX).preimage
    UnivalentMap.isInducing_toHolMap.continuous

end PropAPhi

/-! ### Remark `\label{RM_A_varphi}` -/

section RemarkAPhi

/-- **Remark `\label{RM_A_varphi}`**: if $b \in \mathcal{A}_\varphi$, translating by
$\mathrm{Im}\, b$ preserves `canonicalModelInterval φ`. -/
theorem shift_interval_of_mem_koenigsShiftSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {b : ℂ} (hb : b ∈ koenigsShiftSemigroup φ)
    {y : ℝ} (hy : y ∈ canonicalModelInterval φ) : y + b.im ∈ canonicalModelInterval φ := by
  obtain ⟨N, hN⟩ := exists_real_add_mem_koenigsDom hφ
    (show ((y : ℂ) * Complex.I).im ∈ canonicalModelInterval φ by simpa using hy)
  have him := koenigsDom_subset_horizStrip hφ (mem_koenigsShiftSemigroup_iff.mp hb _ (hN N le_rfl))
  change ((y : ℂ) * Complex.I + (N : ℂ) + b).im ∈ canonicalModelInterval φ at him
  simpa using him

/-- **Remark `\label{RM_A_varphi}`**: for hyperbolic $\varphi$, $\mathcal{A}_\varphi \subseteq
\mathbb{R}$. -/
theorem koenigsShiftSemigroup_subset_real_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) {b : ℂ} (hb : b ∈ koenigsShiftSemigroup φ) :
    b.im = 0 := by
  have hspec := canonicalStripBounds_spec_of_isHyperbolic hφ
  have hI := canonicalModelInterval_eq_Ioo_of_isHyperbolic hφ
  have hmul : ∀ n : ℕ, (n : ℝ) * b.im ∈ canonicalModelInterval φ := fun n ↦ by
    have h0 : (0 : ℝ) ∈ canonicalModelInterval φ := by rw [hI]; exact ⟨hspec.1, hspec.2.1⟩
    simpa using shift_interval_of_mem_koenigsShiftSemigroup hφ.1
      (nsmul_mem_koenigsShiftSemigroup hb n) h0
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn⟩ := exists_nat_gt ((canonicalStripBounds φ).1 / b.im)
    have hmem := hmul n; rw [hI] at hmem
    exact not_lt_of_ge hmem.1.le ((div_lt_iff_of_neg hlt).mp hn)
  · obtain ⟨n, hn⟩ := exists_nat_gt ((canonicalStripBounds φ).2 / b.im)
    have hmem := hmul n; rw [hI] at hmem
    exact not_lt_of_ge hmem.2.le ((div_lt_iff₀ hgt).mp hn)

/-- **Remark `\label{RM_A_varphi}`** ($\mathbb{H}$ case): $\mathrm{Im}\, b \ge 0$ for all
$b \in \mathcal{A}_\varphi$ when $\varphi$ is parabolic PHS on $\mathbb{H}$. -/
theorem koenigsShiftSemigroup_im_nonneg_of_upper {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {b : ℂ} (hb : b ∈ koenigsShiftSemigroup φ) :
    0 ≤ b.im := by
  have hI : canonicalModelInterval φ = Ioi 0 := canonicalModelInterval_eq_Ioi_of_upper hpar hphs
    ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)
  by_contra hlt; push Not at hlt
  have hsh := shift_interval_of_mem_koenigsShiftSemigroup hpar.1 hb
    (show -b.im / 2 ∈ canonicalModelInterval φ by rw [hI]; change 0 < -b.im / 2; linarith)
  rw [hI] at hsh; change 0 < -b.im / 2 + b.im at hsh; linarith

/-- **Remark `\label{RM_A_varphi}`** ($-\mathbb{H}$ case): $\mathrm{Im}\, b \le 0$ for all
$b \in \mathcal{A}_\varphi$ when $\varphi$ is parabolic PHS on $-\mathbb{H}$. -/
theorem koenigsShiftSemigroup_im_nonpos_of_lower {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) {b : ℂ} (hb : b ∈ koenigsShiftSemigroup φ) :
    b.im ≤ 0 := by
  have hI : canonicalModelInterval φ = Iio 0 := canonicalModelInterval_eq_Iio_of_lower hpar hphs
    ((canonicalHalfPlaneSign_eq_false_iff φ).mp hsign)
  by_contra hgt; push Not at hgt
  have hsh := shift_interval_of_mem_koenigsShiftSemigroup hpar.1 hb
    (show -b.im / 2 ∈ canonicalModelInterval φ by rw [hI]; change -b.im / 2 < 0; linarith)
  rw [hI] at hsh; change -b.im / 2 + b.im < 0 at hsh; linarith

end RemarkAPhi

/-! ### Submodel Correspondence (`RM_relation-to-uniqueness_of-the-model`) & `Thm:general` -/

section GeneralTheorem

section ModelContext

variable {φ : UnivalentSelfMap unitDisc}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S}

/-- The invariant open subdomain
$S_\psi := \bigcup_{n \ge 0} \alpha^{\circ -n}(h(\psi(\mathbb{D})))$ associated with
$(S, h, \alpha)$ and $\psi \in \mathcal{Z}(\varphi)$. -/
@[expose] def submodelOpens (hM : IsHolomorphicModel φ S h α) (ψ : UnivalentSelfMap unitDisc) :
    TopologicalSpace.Opens S :=
  ⟨⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range (h ∘ ψ),
    isOpen_iUnion fun n ↦ by
      have hopen : IsOpen (Set.range (h ∘ ψ)) := (isOpenMap_of_injective_mdifferentiable
        (hM.mdifferentiable_h.comp ψ.mdifferentiable_unitDisc)
        (hM.injective_h.comp ψ.injective)).isOpen_range
      have heq : (⇑α.symm)^[n] '' Set.range (h ∘ ψ) = (⇑α)^[n] ⁻¹' Set.range (h ∘ ψ) := by
        ext x; exact IsHolomorphicModel.mem_symm_iterate_image_range_iff n x
      rw [heq]; exact hopen.preimage (α.continuous.iterate n)⟩

lemma mem_submodelOpens_iff (hM : IsHolomorphicModel φ S h α) (ψ : UnivalentSelfMap unitDisc)
    (x : S) :
    x ∈ submodelOpens hM ψ ↔ ∃ n : ℕ, ∃ z : unitDisc, (⇑α.symm)^[n] (h (ψ z)) = x := by
  change x ∈ ⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range (h ∘ ψ) ↔ _
  simp only [mem_iUnion, mem_image, mem_range, Function.comp_apply, exists_exists_eq_and]

/-- The intertwining map $h_\psi := h \circ \psi : \mathbb{D} \to S_\psi$ of $\mathcal{M}_\psi$. -/
@[expose] def submodelMap (hM : IsHolomorphicModel φ S h α) (ψ : UnivalentSelfMap unitDisc)
    (z : unitDisc) : submodelOpens hM ψ :=
  ⟨h (ψ z), (mem_submodelOpens_iff hM ψ _).mpr ⟨0, z, rfl⟩⟩

@[simp, grind =] lemma coe_submodelMap (hM : IsHolomorphicModel φ S h α)
    (ψ : UnivalentSelfMap unitDisc) (z : unitDisc) : (submodelMap hM ψ z : S) = h (ψ z) := rfl

lemma alpha_mem_submodelOpens (hM : IsHolomorphicModel φ S h α)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ)
    {x : S} (hx : x ∈ submodelOpens hM ψ) : α x ∈ submodelOpens hM ψ := by
  obtain ⟨n, z, rfl⟩ := (mem_submodelOpens_iff hM ψ x).mp hx
  cases n with
  | zero =>
    refine (mem_submodelOpens_iff hM ψ _).mpr ⟨0, φ z, ?_⟩
    change h (ψ (φ z)) = α (h (ψ z))
    rw [← mem_discCentralizer_iff_forall.mp hψ z, hM.intertwine (ψ z)]
  | succ k =>
    refine (mem_submodelOpens_iff hM ψ _).mpr ⟨k, z, ?_⟩
    rw [Function.iterate_succ_apply', α.apply_symm_apply]

lemma alpha_symm_mem_submodelOpens (hM : IsHolomorphicModel φ S h α)
    {ψ : UnivalentSelfMap unitDisc} {x : S} (hx : x ∈ submodelOpens hM ψ) :
    α.symm x ∈ submodelOpens hM ψ := by
  obtain ⟨n, z, rfl⟩ := (mem_submodelOpens_iff hM ψ x).mp hx
  refine (mem_submodelOpens_iff hM ψ _).mpr ⟨n + 1, z, ?_⟩; rw [Function.iterate_succ_apply']

/-- The restricted biholomorphic automorphism $\alpha|_{S_\psi} : S_\psi \simeq_m^\omega S_\psi$. -/
@[expose] def submodelAut (hM : IsHolomorphicModel φ S h α) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) : submodelOpens hM ψ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ submodelOpens hM ψ where
  toFun x := ⟨α x.1, alpha_mem_submodelOpens hM hψ x.2⟩
  invFun x := ⟨α.symm x.1, alpha_symm_mem_submodelOpens hM x.2⟩
  left_inv x := Subtype.ext (α.symm_apply_apply x.1)
  right_inv x := Subtype.ext (α.apply_symm_apply x.1)
  contMDiff_toFun := (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp <|
    α.contMDiff.comp (contMDiff_subtype_val (n := ω) (U := submodelOpens hM ψ))
  contMDiff_invFun := (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp <|
    α.symm.contMDiff.comp (contMDiff_subtype_val (n := ω) (U := submodelOpens hM ψ))

@[simp, grind =] lemma coe_submodelAut (hM : IsHolomorphicModel φ S h α)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ) (x : submodelOpens hM ψ) :
    (submodelAut hM hψ x : S) = α x.1 := rfl

@[simp, grind =] lemma coe_submodelAut_symm (hM : IsHolomorphicModel φ S h α)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ) (x : submodelOpens hM ψ) :
    ((submodelAut hM hψ).symm x : S) = α.symm x.1 := rfl

/-- **Remark `\label{RM_relation-to-uniqueness_of-the-model}`** (forward construction): for any
$\psi \in \mathcal{Z}(\varphi)$, $\mathcal{M}_\psi := (S_\psi, h_\psi, \alpha|_{S_\psi})$ is a
holomorphic model of $\varphi$. -/
theorem isHolomorphicModel_submodel_of_mem_discCentralizer
    (hM : IsHolomorphicModel φ S h α) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) :
    IsHolomorphicModel φ (submodelOpens hM ψ) (submodelMap hM ψ) (submodelAut hM hψ) where
  mdifferentiable_h := by
    have : IsManifold 𝓘(ℂ) 1 (submodelOpens hM ψ) :=
      IsManifold.of_ne_zero (m := ω) 1 (by simp) inferInstance
    exact ((contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp
      (hM.mdifferentiable_h.comp ψ.mdifferentiable_unitDisc).contMDiff).mdifferentiable (by simp)
  injective_h _ _ hEq := ψ.injective (hM.injective_h (congrArg Subtype.val hEq))
  intertwine z := Subtype.ext <| by
    change h (ψ (φ z)) = α (h (ψ z))
    rw [← mem_discCentralizer_iff_forall.mp hψ z, hM.intertwine (ψ z)]
  absorb := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, z, hzx⟩ := (mem_submodelOpens_iff hM ψ x.1).mp x.2
    refine mem_iUnion.mpr ⟨n, submodelMap hM ψ z, ⟨z, rfl⟩, Subtype.ext ?_⟩
    have hsymm_it : ∀ k : ℕ, ∀ y : submodelOpens hM ψ,
        (((⇑(submodelAut hM hψ).symm)^[k] y : submodelOpens hM ψ) : S) =
          (⇑α.symm)^[k] y.1 := fun k y ↦ by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coe_submodelAut_symm]
    rw [hsymm_it n, coe_submodelMap, hzx]

/-- **Remark `\label{RM_relation-to-uniqueness_of-the-model}`** (converse recovery): any
submodel $(U, h_1, \alpha|_U)$ of $(S, h, \alpha)$ with $h_1(\mathbb{D}) \subseteq h(\mathbb{D})$
arises from a unique $\psi \in \mathcal{Z}(\varphi)$. -/
theorem mem_discCentralizer_of_submodel
    (hM : IsHolomorphicModel φ S h α)
    {U : TopologicalSpace.Opens S} {h₁ : unitDisc → U} {α₁ : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U}
    (hM₁ : IsHolomorphicModel φ U h₁ α₁)
    (hsub : ∀ z : unitDisc, (h₁ z : S) ∈ Set.range h)
    (hα : ∀ x : U, (α₁ x : S) = α x.1) :
    ∃! ψ : UnivalentSelfMap unitDisc,
      ψ ∈ discCentralizer φ ∧ (∀ z : unitDisc, h (ψ z) = (h₁ z : S)) ∧
      (submodelOpens hM ψ : Set S) = (U : Set S) := by
  have hmd_val : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h₁ z : S)) := fun z ↦
    ((contMDiff_subtype_val (n := ω) (U := U) (h₁ z)).mdifferentiableAt (by simp)).comp z
      (hM₁.mdifferentiable_h z)
  obtain ⟨g₀, hg₀_diff, hg₀_spec⟩ := pullback_holomorphicModel hM hmd_val hsub
  let ψ := UnivalentSelfMap.ofMDifferentiable_unitDisc hg₀_diff fun z₁ z₂ hEq ↦
    hM₁.injective_h (Subtype.ext (by rw [← hg₀_spec z₁, ← hg₀_spec z₂, hEq]))
  have hψ_eq : ∀ z : unitDisc, h (ψ z) = (h₁ z : S) := fun z ↦
    (congrArg h (UnivalentSelfMap.ofMDifferentiable_unitDisc_apply _ _ z)).trans (hg₀_spec z)
  have hψ_mem : ψ ∈ discCentralizer φ := by
    rw [mem_discCentralizer_iff_forall]; intro z; apply hM.injective_h
    rw [hM.intertwine (ψ z), hψ_eq (φ z), hψ_eq z, ← hα (h₁ z), ← hM₁.intertwine z]
  have hα_symm : ∀ y : U, (α₁.symm y : S) = α.symm y.1 := fun y ↦ α.injective <| by
    change α (α₁.symm y : S) = α (α.symm y.1)
    rw [α.apply_symm_apply, ← hα (α₁.symm y), α₁.apply_symm_apply]
  have hα_symm_it : ∀ k : ℕ, ∀ y : U, ((⇑α₁.symm)^[k] y : S) = (⇑α.symm)^[k] y.1 := fun k y ↦ by
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hα_symm]
  have hS_eq : (submodelOpens hM ψ : Set S) = (U : Set S) := by
    ext x; rw [SetLike.mem_coe, mem_submodelOpens_iff]; constructor
    · rintro ⟨n, z, rfl⟩; rw [hψ_eq z, ← hα_symm_it n (h₁ z)]; exact ((⇑α₁.symm)^[n] (h₁ z)).2
    · intro hxU
      have hmem : (⟨x, hxU⟩ : U) ∈ ⋃ n : ℕ, (⇑α₁.symm)^[n] '' Set.range h₁ := by
        rw [hM₁.absorb]; trivial
      obtain ⟨n, _, ⟨z, rfl⟩, hzn⟩ := mem_iUnion.mp hmem; refine ⟨n, z, ?_⟩
      have h1 := congrArg Subtype.val hzn; rwa [hα_symm_it n (h₁ z), ← hψ_eq z] at h1
  refine ⟨ψ, ⟨hψ_mem, hψ_eq, hS_eq⟩, fun ψ' ⟨_, hψ'₁, _⟩ ↦ UnivalentMap.ext fun z ↦ ?_⟩
  exact hM.injective_h ((hψ'₁ z).trans (hψ_eq z).symm)

lemma conjOfRiemannCentralizer_aux (hM : IsHolomorphicModel φ S h α)
    {g : RiemannUnivalentSelfMap S} (hg_img : g '' Set.range h ⊆ Set.range h) :
    ∃ ψ : UnivalentSelfMap unitDisc, ∀ z : unitDisc, h (ψ z) = g (h z) := by
  obtain ⟨g₀, hg₀_diff, hg₀_spec⟩ := pullback_holomorphicModel hM
    (g.mdifferentiable.comp hM.mdifferentiable_h) (fun z ↦ hg_img ⟨h z, ⟨z, rfl⟩, rfl⟩)
  have hg₀_inj : Function.Injective g₀ := fun z₁ z₂ hEq ↦ by
    dsimp only [Function.comp_apply] at hg₀_spec
    exact hM.injective_h (g.injective (by rw [← hg₀_spec z₁, ← hg₀_spec z₂, hEq]))
  exact ⟨UnivalentSelfMap.ofMDifferentiable_unitDisc hg₀_diff hg₀_inj, fun z ↦
    (congrArg h (UnivalentSelfMap.ofMDifferentiable_unitDisc_apply hg₀_diff hg₀_inj z)).trans
      (hg₀_spec z)⟩

/-- Construct $h^{-1} \circ g \circ h \in \mathcal{Z}(\varphi)$ from $g \in \mathcal{Z}_S(\alpha)$
satisfying $g(h(\mathbb{D})) \subseteq h(\mathbb{D})$. -/
@[expose] def conjOfRiemannCentralizer (hM : IsHolomorphicModel φ S h α)
    (g : RiemannUnivalentSelfMap S)
    (hg_cent : g ∈ riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph α))
    (hg_img : g '' Set.range h ⊆ Set.range h) : discCentralizer φ :=
  ⟨Classical.choose (conjOfRiemannCentralizer_aux hM hg_img), by
    have hsp := Classical.choose_spec (conjOfRiemannCentralizer_aux hM hg_img)
    rw [mem_discCentralizer_iff_forall]; intro z; apply hM.injective_h
    have hcomm := mem_riemannCentralizer_iff_forall.mp hg_cent (h z)
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph] at hcomm
    rw [hM.intertwine, hsp (φ z), hsp z, hcomm, hM.intertwine z]⟩

lemma apply_conjOfRiemannCentralizer (hM : IsHolomorphicModel φ S h α)
    (g : RiemannUnivalentSelfMap S)
    (hg_cent : g ∈ riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph α))
    (hg_img : g '' Set.range h ⊆ Set.range h) (z : unitDisc) :
    h ((conjOfRiemannCentralizer hM g hg_cent hg_img : UnivalentSelfMap unitDisc) z) =
      g (h z) :=
  Classical.choose_spec (conjOfRiemannCentralizer_aux hM hg_img) z

/-- **Theorem `\label{Thm:general}`**: for any holomorphic model $(S, h, \alpha)$ of $\varphi$,
$\psi \in \mathcal{Z}(\varphi)$ iff $\exists g \in \mathcal{Z}_S(\alpha)$ preserving
$h(\mathbb{D})$ with $h \circ \psi = g \circ h$. -/
theorem mem_discCentralizer_iff_exists_riemannCentralizer
    (hM : IsHolomorphicModel φ S h α) (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ g ∈ riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph α),
        (g '' Set.range h ⊆ Set.range h) ∧ ∀ z : unitDisc, h (ψ z) = g (h z) := by
  constructor
  · intro hψ
    obtain ⟨η, ⟨hη_h, hη_α, _⟩, _⟩ :=
      hM.holomorphicModel_unique (isHolomorphicModel_submodel_of_mem_discCentralizer hM hψ)
    refine ⟨⟨fun x ↦ (η x : S),
      fun x ↦ ((contMDiff_subtype_val (n := ω) (U := submodelOpens hM ψ) (η x)).mdifferentiableAt
        (by simp)).comp x (mdifferentiable_biholomorph η x),
      Subtype.val_injective.comp η.injective⟩, ?_, ?_,
      fun z ↦ (congrArg Subtype.val (hη_h z)).symm⟩
    · rw [mem_riemannCentralizer_iff_forall]; intro x
      simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph]
      change α (η x : S) = (η (α x) : S)
      rw [← coe_submodelAut hM hψ (η x)]; exact congrArg Subtype.val (hη_α x)
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨ψ z, (congrArg Subtype.val (hη_h z)).symm⟩
  · rintro ⟨g, hg_cent, _, hg_eq⟩
    rw [mem_discCentralizer_iff_forall]; intro z; apply hM.injective_h
    have hcomm := mem_riemannCentralizer_iff_forall.mp hg_cent (h z)
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph] at hcomm
    rw [hM.intertwine (ψ z), hg_eq (φ z), hg_eq z, hcomm, hM.intertwine z]

/-- Uniqueness of $g \in \mathcal{Z}_S(\alpha)$ associated with $\psi \in \mathcal{Z}(\varphi)$. -/
lemma eq_of_forall_apply_eq_on_model (hM : IsHolomorphicModel φ S h α)
    {g₁ g₂ : RiemannUnivalentSelfMap S} (heq : ∀ z : unitDisc, g₁ (h z) = g₂ (h z)) :
    g₁ = g₂ := by
  have : ConnectedSpace S := hM.connectedSpace_of_isHolomorphicModel; ext x
  exact congrFun (eq_of_eqOn_nonempty_isOpen g₁.mdifferentiable g₂.mdifferentiable
    hM.isOpen_range_h ⟨h ⟨0, zero_mem_unitDisc⟩, ⟨0, zero_mem_unitDisc⟩, rfl⟩
    (fun _ ⟨z, hz⟩ ↦ hz ▸ heq z)) x

/-- Explicit bijection between $\mathcal{Z}(\varphi)$ and
$\{g \in \mathcal{Z}_S(\alpha) : g(h(\mathbb{D})) \subseteq h(\mathbb{D})\}$. -/
@[expose] def discCentralizerEquivRiemannCentralizer (hM : IsHolomorphicModel φ S h α) :
    discCentralizer φ ≃
      {g : riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph α) //
        g.1 '' Set.range h ⊆ Set.range h} where
  toFun ψ :=
    let hex := (mem_discCentralizer_iff_exists_riemannCentralizer hM ψ.1).mp ψ.2
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, (Classical.choose_spec hex).2.1⟩
  invFun p := conjOfRiemannCentralizer hM p.1.1 p.1.2 p.2
  left_inv ψ := by
    apply Subtype.ext; apply UnivalentMap.ext; intro z; apply hM.injective_h
    rw [apply_conjOfRiemannCentralizer hM, (Classical.choose_spec
      ((mem_discCentralizer_iff_exists_riemannCentralizer hM ψ.1).mp ψ.2)).2.2 z]
  right_inv p := by
    apply Subtype.ext; apply Subtype.ext; apply eq_of_forall_apply_eq_on_model hM; intro z
    let ψ := conjOfRiemannCentralizer hM p.1.1 p.1.2 p.2
    have h1 := (Classical.choose_spec
      ((mem_discCentralizer_iff_exists_riemannCentralizer hM ψ.1).mp ψ.2)).2.2 z
    rw [apply_conjOfRiemannCentralizer hM] at h1; exact h1.symm

/-- Explicit set-level formula from Theorem `\label{Thm:general}`:
$\mathcal{Z}(\varphi) = \{h^{-1} \circ g \circ h : g \in \mathcal{Z}_S(\alpha),\,
g(h(\mathbb{D})) \subseteq h(\mathbb{D})\}$. -/
theorem discCentralizer_eq_conj (hM : IsHolomorphicModel φ S h α) :
    (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) =
      Set.range (fun p :
        {g : riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph α) //
          g.1 '' Set.range h ⊆ Set.range h} ↦
        (conjOfRiemannCentralizer hM p.1.1 p.1.2 p.2 : UnivalentSelfMap unitDisc)) := by
  ext ψ
  refine ⟨fun hψ ↦ ⟨discCentralizerEquivRiemannCentralizer hM ⟨ψ, hψ⟩,
    congrArg Subtype.val ((discCentralizerEquivRiemannCentralizer hM).left_inv ⟨ψ, hψ⟩)⟩, ?_⟩
  rintro ⟨p, rfl⟩; exact (conjOfRiemannCentralizer hM p.1.1 p.1.2 p.2).2

end ModelContext

/-- Specialization of Theorem `\label{Thm:general}` to the canonical Koenigs model of
non-elliptic $\varphi$. -/
theorem mem_discCentralizer_iff_exists_riemannCentralizer_koenigs
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ g ∈ riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph
          (horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1)),
        (∀ w : horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ),
          (w : ℂ) ∈ koenigsDom φ → (g w : ℂ) ∈ koenigsDom φ) ∧
        ∀ z : unitDisc, koenigsFun φ (ψ z) = (g ⟨koenigsFun φ z,
          koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩ : ℂ) := by
  let hM := isHolomorphicModel_koenigs_of_isNonElliptic hφ
  let hk : unitDisc → horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ) :=
    fun z ↦ ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩
  have hrange : ∀ x : horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ),
      x ∈ Set.range hk ↔ (x : ℂ) ∈ koenigsDom φ := fun x ↦
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩
  rw [mem_discCentralizer_iff_exists_riemannCentralizer hM ψ]; constructor
  · rintro ⟨g, hg_cent, hg_img, hg_eq⟩
    refine ⟨g, hg_cent, fun w hw ↦ (hrange (g w)).mp (hg_img ⟨w, (hrange w).mpr hw, rfl⟩),
      fun z ↦ congrArg Subtype.val (hg_eq z)⟩
  · rintro ⟨g, hg_cent, hg_dom, hg_eq⟩
    refine ⟨g, hg_cent, ?_, fun z ↦ Subtype.ext (hg_eq z)⟩
    rintro _ ⟨w, hw, rfl⟩; exact (hrange (g w)).mpr (hg_dom w ((hrange w).mp hw))

end GeneralTheorem

end Papers.arxiv_2311_04134

end
