module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_13974.BernoulliBranch
public import Papers.arxiv_2306_13974.CharacteristicDecomp
public import Papers.arxiv_2306_13974.CharacteristicFrame
public import Papers.arxiv_2306_13974.InversionMap
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Global `C¹` Inverse and Physical-Plane Verification

Establishes openness of the physical image `Ω_phys = invMap '' ((0, δ₁) × (0, δ₁))`, existence of
the global `C¹` inverse `Ψ` extending continuously to the closed image `invMap '' ([0, δ₁]²)`,
exact physical-plane partial derivatives `(5.2)`, and Section 5.2 verification of the
characteristic system `(2.27)`, characteristic variables `(5.8)`, Bernoulli's law, irrotationality,
and the quasilinear velocity equation `(2.16)` on `Ω_phys`, following Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`).

## Main declarations

* `exists_c1_inverse_on_physDomain`: open physical image `Ω_phys`, global `C¹` inverse `Ψ` with
  continuous boundary extension, and physical-plane partial derivatives `(5.2)`.
* `physSol_satisfies_charSystem`: verification of `(2.27)` (`IsCharSystemSol`) and exact recovery
  of `charVarW = W̃⁻¹` and `charVarZ = -Z̃⁻¹` on `Ω_phys`.
* `physSol_velocity_satisfies_216`: recovery of physical velocity `(u, v)` via `(5.8)`, supersonic
  subluminal bounds, Bernoulli's law, irrotationality `∂_y u = ∂_x v`, and the quasilinear PDE
  `(2.16)` on `Ω_phys`.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`): Section 5.1 (`\eqref{eq: 5.2}`,
  lines 965–1032) and Section 5.2 (`\eqref{eq: 5.8}`, lines 1034–1056).

## Formalization Notes

None for the inverse map and physical-plane verification formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Global `C¹` Inverse `Ψ` on `Ω_phys` and Partial Derivatives `(5.2)` -/

private lemma hasDerivAt_sqrt_one_sub_sq' {t : ℝ} (ht2 : t ^ 2 < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) (-(t / Real.sqrt (1 - t ^ 2))) t := by
  refine (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).sqrt
    (by linarith)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht2)).ne'
  field_simp [hs_ne]; ring

private def prodCLE' (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let det := a * d - b * c
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((d / det) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-b / det) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c / det) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / det) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;> simp only [L, Linv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)
    (fun v ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;> simp only [L, Linv, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)

/-- Openness of `Ω_phys = invMap '' ((0, δ₁) × (0, δ₁))`, existence of the global `C¹` inverse
`Ψ` extending continuously to the closed image `invMap '' ([0, δ₁] × [0, δ₁])`, and exact
physical-plane partial derivatives `(5.2)` for `θ = barR ∘ t - χ` and `ϖ = √(1 - t²)`. -/
theorem exists_c1_inverse_on_physDomain {xB yB δ : ℝ} {F barR a₁ : ℝ → ℝ} {W Z : ℝ × ℝ → ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hF_c : ContinuousOn F (Icc 0 δ))
    (hF_pos : ∀ t ∈ Icc 0 δ, 0 < F t) (hbarR_c : ContinuousOn barR (Icc 0 δ))
    (ha₁_c : ContinuousOn a₁ (Icc 0 δ)) (hW_c : ContinuousOn W (Icc 0 δ ×ˢ Icc 0 δ))
    (hZ_c : ContinuousOn Z (Icc 0 δ ×ˢ Icc 0 δ))
    (hdiff : ∃ C ≥ 0, ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, |W p - Z p + 2 * a₁ p.2 * p.1| ≤ C * p.1 ^ 2)
    (hbarR_d : ∀ t ∈ Ioo 0 δ, HasDerivAt barR (t ^ 2 * Real.sqrt (1 - t ^ 2) / F t) t)
    (hpathX : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invX xB F barR W Z a₁ p =
      invX xB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPx F barR W s p.2)
    (hpathY : ∀ p ∈ Icc 0 δ ×ˢ Icc 0 δ, invY yB F barR W Z a₁ p =
      invY yB F barR W Z a₁ (0, p.2) + ∫ s in (0 : ℝ)..p.1, invPy F barR W s p.2)
    {δ₁ : ℝ} (hδ₁ : δ₁ ∈ Ioc 0 δ)
    (hinj : InjOn (invMap xB yB F barR W Z a₁) (Icc 0 δ₁ ×ˢ Icc 0 δ₁))
    (hW_pos : ∀ p ∈ Ioo 0 δ₁ ×ˢ Ioo 0 δ₁, 0 < W p)
    (hZ_pos : ∀ p ∈ Ioo 0 δ₁ ×ˢ Ioo 0 δ₁, 0 < Z p) :
    let Φ := invMap xB yB F barR W Z a₁
    let S_open := Ioo 0 δ₁ ×ˢ Ioo 0 δ₁; let S_closed := Icc 0 δ₁ ×ˢ Icc 0 δ₁
    let Ω_phys := Φ '' S_open; let Ω_closed := Φ '' S_closed
    IsOpen Ω_phys ∧ ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ 1 Ψ Ω_phys ∧ ContinuousOn Ψ Ω_closed ∧
      (∀ p ∈ S_closed, Ψ (Φ p) = p) ∧
      (∀ q ∈ Ω_closed, Φ (Ψ q) = q ∧ Ψ q ∈ S_closed) ∧
      (∀ q ∈ Ω_phys, Ψ q ∈ S_open) ∧
      (∀ q ∈ Ω_phys,
        let t := fun z ↦ (Ψ z).1; let χ := fun z ↦ (Ψ z).2
        let θ := fun z ↦ barR (t z) - χ z; let ϖ := fun z ↦ Real.sqrt (1 - t z ^ 2)
        let Wv := (W (Ψ q))⁻¹; let Zv := -(Z (Ψ q))⁻¹
        partialFst θ q = t q * Real.sin (θ q) * (Wv + Zv) - ϖ q * Real.cos (θ q) * (Wv - Zv) ∧
        partialSnd θ q = -t q * Real.cos (θ q) * (Wv + Zv) - ϖ q * Real.sin (θ q) * (Wv - Zv) ∧
        partialFst ϖ q = -(F (t q) / (t q * (1 - t q ^ 2))) *
          (t q * Real.sin (θ q) * (Wv - Zv) - ϖ q * Real.cos (θ q) * (Wv + Zv)) ∧
        partialSnd ϖ q = (F (t q) / (t q * (1 - t q ^ 2))) *
          (t q * Real.cos (θ q) * (Wv - Zv) + ϖ q * Real.sin (θ q) * (Wv + Zv))) := by
  classical
  intro Φ S_open S_closed Ω_phys Ω_closed
  have hS_sub : S_closed ⊆ Icc 0 δ ×ˢ Icc 0 δ :=
    Set.prod_mono (Icc_subset_Icc_right hδ₁.2) (Icc_subset_Icc_right hδ₁.2)
  have hSo_c : S_open ⊆ S_closed := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hSo_o : S_open ⊆ Ioo 0 δ ×ˢ Ioo 0 δ :=
    Set.prod_mono (Ioo_subset_Ioo_right hδ₁.2) (Ioo_subset_Ioo_right hδ₁.2)
  obtain ⟨hΦ_cd, hΦ_part⟩ := contDiffOn_invMap hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff
    hpathX hpathY
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ if h : ∃ p ∈ S_closed, Φ p = q then h.choose else (0, 0)
  have hΨ_left : ∀ p ∈ S_closed, Ψ (Φ p) = p := fun p hp ↦ by
    have hex : ∃ p' ∈ S_closed, Φ p' = Φ p := ⟨p, hp, rfl⟩
    simp only [Ψ, hex, ↓reduceDIte]; exact hinj hex.choose_spec.1 hp hex.choose_spec.2
  have hΨ_right : ∀ q ∈ Ω_closed, Φ (Ψ q) = q ∧ Ψ q ∈ S_closed := by
    rintro _ ⟨p, hp, rfl⟩; rw [hΨ_left p hp]; exact ⟨rfl, hp⟩
  have hΨ_open : ∀ q ∈ Ω_phys, Ψ q ∈ S_open := by
    rintro _ ⟨p, hp, rfl⟩; rwa [hΨ_left p (hSo_c hp)]
  have hΨ_cont : ContinuousOn Ψ Ω_closed := by
    let e : S_closed ≃ Ω_closed :=
      { toFun := fun p ↦ ⟨Φ p.1, ⟨p.1, p.2, rfl⟩⟩
        invFun := fun q ↦ ⟨Ψ q.1, (hΨ_right q.1 q.2).2⟩
        left_inv := fun p ↦ Subtype.ext (hΨ_left p.1 p.2)
        right_inv := fun q ↦ Subtype.ext (hΨ_right q.1 q.2).1 }
    have : CompactSpace S_closed := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have he_c : Continuous e := (continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_invMap hδ hF_c hF_pos hbarR_c ha₁_c hW_c hZ_c hdiff).mono hS_sub)).subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_subtype_val.comp (he_c.homeoOfEquivCompactToT2 (f := e)).continuous_symm)
  have hloc : ∀ p ∈ S_open, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (∀ v : ℝ × ℝ, L v = (invPx F barR W p.1 p.2 * v.1 + invQx barR W Z a₁ p.1 p.2 * v.2,
        invPy F barR W p.1 p.2 * v.1 + invQy barR W Z a₁ p.1 p.2 * v.2)) ∧
      HasStrictFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p ∧ ContDiffAt ℝ 1 Ψ (Φ p) ∧
      HasFDerivAt Ψ (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (Φ p) := fun p hp ↦ by
    have hpI := hSo_o hp
    have hcd_at := hΦ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpI)
    have hdet_pos : 0 < invPx F barR W p.1 p.2 * invQy barR W Z a₁ p.1 p.2 -
        invQx barR W Z a₁ p.1 p.2 * invPy F barR W p.1 p.2 := by
      rw [invMap_jacobian (by nlinarith [hpI.1.1, hpI.1.2, hδ.2])
        (hF_pos p.1 (Ioo_subset_Icc_self hpI.1)).ne']
      exact div_pos (mul_pos (mul_pos hp.1.1 (hW_pos p hp)) (hZ_pos p hp))
        (mul_pos (by norm_num) (hF_pos p.1 (Ioo_subset_Icc_self hpI.1)))
    let L := prodCLE' (invPx F barR W p.1 p.2) (invQx barR W Z a₁ p.1 p.2)
      (invPy F barR W p.1 p.2) (invQy barR W Z a₁ p.1 p.2) hdet_pos.ne'
    have hΦ_fd : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
      have hX_cd : ContDiffOn ℝ 1 (invX xB F barR W Z a₁) (Ioo 0 δ ×ˢ Ioo 0 δ) :=
        (contDiffOn_fst.comp hΦ_cd (mapsTo_univ _ _)).congr fun z _ ↦
          congrArg Prod.fst (invMap_def _ _ _ _ _ _ _ z).symm
      have hY_cd : ContDiffOn ℝ 1 (invY yB F barR W Z a₁) (Ioo 0 δ ×ˢ Ioo 0 δ) :=
        (contDiffOn_snd.comp hΦ_cd (mapsTo_univ _ _)).congr fun z _ ↦
          congrArg Prod.snd (invMap_def _ _ _ _ _ _ _ z).symm
      have hX_fd := hX_cd.hasFDerivAt_of_partial_real (isOpen_Ioo.prod isOpen_Ioo) hpI
      have hY_fd := hY_cd.hasFDerivAt_of_partial_real (isOpen_Ioo.prod isOpen_Ioo) hpI
      obtain ⟨h1, h2, h3, h4⟩ := hΦ_part p hpI; rw [h1, h2] at hX_fd; rw [h3, h4] at hY_fd
      exact (hX_fd.prodMk hY_fd).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ invMap_def _ _ _ _ _ _ _ z)
    have hstrict := hcd_at.hasStrictFDerivAt hΦ_fd one_ne_zero
    have hev : ∀ᶠ z in 𝓝 p, Ψ (Φ z) = z := Filter.Eventually.mono
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp) fun z hz ↦ hΨ_left z (hSo_c hz)
    exact ⟨L, fun v ↦ by ext <;> simp [L, prodCLE'], hstrict,
      (hcd_at.to_localInverse hΦ_fd one_ne_zero).congr_of_eventuallyEq
        (hstrict.localInverse_unique hev),
      (hstrict.to_local_left_inverse hev).hasFDerivAt⟩
  have hΩ_open : IsOpen Ω_phys := isOpen_iff_mem_nhds.mpr fun _ ⟨p, hp, hq⟩ ↦ by
    subst hq; obtain ⟨_, _, hstrict, _, _⟩ := hloc p hp
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  refine ⟨hΩ_open, Ψ, fun _ ⟨p, hp, hq⟩ ↦ hq ▸ (hloc p hp).choose_spec.2.2.1.contDiffWithinAt,
    hΨ_cont, hΨ_left, hΨ_right, hΨ_open, fun q hq ↦ ?_⟩
  intro t χ θ ϖ Wv Zv
  set p := Ψ q with hp_eq; have hp := hΨ_open q hq; have hpI := hSo_o hp
  have hΦp : Φ p = q := (hΨ_right q (Set.image_mono hSo_c hq)).1
  obtain ⟨L, hL_eq, _, _, hΨ_fd⟩ := hloc p hp; rw [hΦp] at hΨ_fd
  set Px := invPx F barR W p.1 p.2; set Qx := invQx barR W Z a₁ p.1 p.2
  set Py := invPy F barR W p.1 p.2; set Qy := invQy barR W Z a₁ p.1 p.2
  set det := Px * Qy - Qx * Py
  have ht2 : p.1 ^ 2 < 1 := by nlinarith [hpI.1.1, hpI.1.2, hδ.2]
  have hFne := (hF_pos p.1 (Ioo_subset_Icc_self hpI.1)).ne'
  have hdet_eq : det = p.1 * W p * Z p / (4 * F p.1) := invMap_jacobian ht2 hFne
  have hWne := (hW_pos p hp).ne'; have hZne := (hZ_pos p hp).ne'
  have hp1_ne : p.1 ≠ 0 := hp.1.1.ne'
  have hdet_ne : det ≠ 0 := by
    rw [hdet_eq]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hp1_ne hWne) hZne)
      (mul_ne_zero (by norm_num) hFne)
  have hLinv : ∀ u : ℝ × ℝ,
      L.symm u = ((Qy * u.1 - Qx * u.2) / det, (-Py * u.1 + Px * u.2) / det) := fun u ↦
    L.injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, hL_eq]
      ext <;> field_simp [hdet_ne] <;> dsimp only [det] <;> ring)
  have ht_fd : HasFDerivAt t
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)) q :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp q hΨ_fd
  have hχ_fd : HasFDerivAt χ
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ)) q :=
    (hasFDerivAt_snd (𝕜 := ℝ)).comp q hΨ_fd
  have hbar_d := hbarR_d p.1 hpI.1; have hϖ_d := hasDerivAt_sqrt_one_sub_sq' ht2
  have hθ_x : partialFst θ q =
      (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * (Qy / det) + Py / det := by
    have hd : HasDerivAt (fun x ↦ θ (x, q.2)) _ q.1 :=
      (hbar_d.comp q.1 ht_fd.hasDerivAt_fst).sub hχ_fd.hasDerivAt_fst
    rw [partialFst_def, hd.deriv]; simp [hLinv, sub_eq_add_neg, neg_div]
  have hθ_y : partialSnd θ q =
      (p.1 ^ 2 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * (-Qx / det) - Px / det := by
    have hd : HasDerivAt (fun y ↦ θ (q.1, y)) _ q.2 :=
      (hbar_d.comp q.2 ht_fd.hasDerivAt_snd).sub hχ_fd.hasDerivAt_snd
    rw [partialSnd_def, hd.deriv]; simp [hLinv]
  have hϖ_x : partialFst ϖ q = -(p.1 / Real.sqrt (1 - p.1 ^ 2)) * (Qy / det) := by
    have hd := hϖ_d.comp q.1 ht_fd.hasDerivAt_fst
    rw [partialFst_def, show (fun x ↦ ϖ (x, q.2)) = (fun u ↦ Real.sqrt (1 - u ^ 2)) ∘
      fun x ↦ t (x, q.2) from rfl, hd.deriv]; simp [hLinv]
  have hϖ_y : partialSnd ϖ q = -(p.1 / Real.sqrt (1 - p.1 ^ 2)) * (-Qx / det) := by
    have hd := hϖ_d.comp q.2 ht_fd.hasDerivAt_snd
    rw [partialSnd_def, show (fun y ↦ ϖ (q.1, y)) = (fun u ↦ Real.sqrt (1 - u ^ 2)) ∘
      fun y ↦ t (q.1, y) from rfl, hd.deriv]; simp [hLinv]
  have hs_ne : Real.sqrt (1 - p.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hQx_eq : Qx = _ := invQx_of_ne_zero barR W Z a₁ hp1_ne p.2
  have hQy_eq : Qy = _ := invQy_of_ne_zero barR W Z a₁ hp1_ne p.2
  have hsq : Real.sqrt (1 - p.1 ^ 2) ^ 2 = 1 - p.1 ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hθ_x, hdet_eq, hQy_eq, show Py = p.1 * invPyHat F barR W p.1 p.2 from invPy_def _ _ _ _ _,
      invPyHat_def]; dsimp only [t, χ, θ, ϖ, Wv, Zv]; rw [← hp_eq]
    field_simp [hp1_ne, hs_ne, hWne, hZne, hFne]; ring
  · rw [hθ_y, hdet_eq, hQx_eq, show Px = p.1 * invPxHat F barR W p.1 p.2 from invPx_def _ _ _ _ _,
      invPxHat_def]; dsimp only [t, χ, θ, ϖ, Wv, Zv]; rw [← hp_eq]
    field_simp [hp1_ne, hs_ne, hWne, hZne, hFne]; ring
  · rw [hϖ_x, hdet_eq, hQy_eq]; dsimp only [t, χ, θ, ϖ, Wv, Zv]; rw [← hp_eq]
    set s := Real.sqrt (1 - p.1 ^ 2)
    rw [show 1 - p.1 ^ 2 = s ^ 2 from hsq.symm]
    field_simp [hp1_ne, hs_ne, hWne, hZne, hFne]; ring
  · rw [hϖ_y, hdet_eq, hQx_eq]; dsimp only [t, χ, θ, ϖ, Wv, Zv]; rw [← hp_eq]
    set s := Real.sqrt (1 - p.1 ^ 2)
    rw [show 1 - p.1 ^ 2 = s ^ 2 from hsq.symm]
    field_simp [hp1_ne, hs_ne, hWne, hZne, hFne]; ring

/-! ### 2. Section 5.2: Verification of `(2.27)` and `(2.16)` on `Ω_phys` -/

/-- Section 5.2 verification of the characteristic system `(2.27)` and exact recovery of
`charVarW = W̃⁻¹` and `charVarZ = -Z̃⁻¹` on the open physical domain `Ω_phys`. -/
theorem physSol_satisfies_charSystem {eos : EquationOfState} {ρOfVarpi ρOfT barR : ℝ → ℝ}
    {Ω_phys : Set (ℝ × ℝ)} {J : Set ℝ} {δ₁ ϖ₀ : ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {W Z : ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω_phys) (hJ : IsOpen J) (hJc : Convex ℝ J) (hJ_pos : ∀ s ∈ J, 0 < s)
    (hϖ₀ : ϖ₀ ∈ J) (hρ_cont : ContinuousOn ρOfVarpi J)
    (hρ_mem : ∀ s ∈ J, ρOfVarpi s ∈ Ioo 0 eos.ρMax) (hδ₁ : δ₁ ≤ 1)
    (hΨ_cd : ContDiffOn ℝ 1 Ψ Ω_phys) (hbarR_cd : ContDiffOn ℝ 1 barR (Ioo 0 δ₁))
    (hΨ_mem : ∀ q ∈ Ω_phys, (Ψ q).1 ∈ Ioo 0 δ₁ ∧ Real.sqrt (1 - (Ψ q).1 ^ 2) ∈ J ∧
      ρOfT (Ψ q).1 = ρOfVarpi (Real.sqrt (1 - (Ψ q).1 ^ 2)))
    (h52 : ∀ q ∈ Ω_phys,
      let t := fun z ↦ (Ψ z).1; let χ := fun z ↦ (Ψ z).2
      let θ := fun z ↦ barR (t z) - χ z; let ϖ := fun z ↦ Real.sqrt (1 - t z ^ 2)
      let F := eosHodographF eos (ρOfT (t q)) (t q)
      let Wv := (W (Ψ q))⁻¹; let Zv := -(Z (Ψ q))⁻¹
      partialFst θ q = t q * Real.sin (θ q) * (Wv + Zv) - ϖ q * Real.cos (θ q) * (Wv - Zv) ∧
      partialSnd θ q = -t q * Real.cos (θ q) * (Wv + Zv) - ϖ q * Real.sin (θ q) * (Wv - Zv) ∧
      partialFst ϖ q = -(F / (t q * (1 - t q ^ 2))) *
        (t q * Real.sin (θ q) * (Wv - Zv) - ϖ q * Real.cos (θ q) * (Wv + Zv)) ∧
      partialSnd ϖ q = (F / (t q * (1 - t q ^ 2))) *
        (t q * Real.cos (θ q) * (Wv - Zv) + ϖ q * Real.sin (θ q) * (Wv + Zv))) :
    let t := fun z ↦ (Ψ z).1; let χ := fun z ↦ (Ψ z).2
    let θ := fun z ↦ barR (t z) - χ z; let ϖ := fun z ↦ Real.sqrt (1 - t z ^ 2)
    IsCharSystemSol eos ρOfVarpi Ω_phys θ ϖ ∧
      (∀ q ∈ Ω_phys, charVarW eos ρOfVarpi ϖ₀ θ ϖ q = (W (Ψ q))⁻¹) ∧
      (∀ q ∈ Ω_phys, charVarZ eos ρOfVarpi ϖ₀ θ ϖ q = -(Z (Ψ q))⁻¹) := by
  intro t χ θ ϖ
  have ht_cd : ContDiffOn ℝ 1 t Ω_phys := contDiffOn_fst.comp hΨ_cd (mapsTo_univ _ _)
  have hθ_cd : ContDiffOn ℝ 1 θ Ω_phys := (hbarR_cd.comp ht_cd fun q hq ↦ (hΨ_mem q hq).1).sub
    (contDiffOn_snd.comp hΨ_cd (mapsTo_univ _ _))
  have hϖ_cd : ContDiffOn ℝ 1 ϖ Ω_phys := (contDiffOn_const.sub (ht_cd.pow 2)).sqrt fun q hq ↦ by
    have ht := (hΨ_mem q hq).1; dsimp [t]; nlinarith [ht.1, ht.2, hδ₁]
  have hϖ_Ioo : ∀ q ∈ Ω_phys, ϖ q ∈ Ioo 0 1 := fun q hq ↦ by
    have ht := (hΨ_mem q hq).1
    exact ⟨Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2, hδ₁]),
      by rw [show (1 : ℝ) = Real.sqrt 1 by simp]
         exact Real.sqrt_lt_sqrt (by nlinarith [ht.1, ht.2, hδ₁]) (by nlinarith [ht.1])⟩
  have hdir : ∀ q ∈ Ω_phys,
      let ω := fun z ↦ Real.arcsin (ϖ z); let F := eosHodographF eos (ρOfT (t q)) (t q)
      dirDerivPlus θ ω θ q = -2 * t q * ϖ q * (W (Ψ q))⁻¹ ∧
      dirDerivMinus θ ω θ q = 2 * t q * ϖ q * (-(Z (Ψ q))⁻¹) ∧
      dirDerivPlus θ ω ϖ q = (2 * F / ϖ q) * (W (Ψ q))⁻¹ ∧
      dirDerivMinus θ ω ϖ q = (2 * F / ϖ q) * (-(Z (Ψ q))⁻¹) := fun q hq ↦ by
    intro ω F; have ht := (hΨ_mem q hq).1; have hϖ := hϖ_Ioo q hq
    have h1mt : 0 < 1 - t q ^ 2 := by nlinarith [ht.1, ht.2, hδ₁]
    have hsq : ϖ q ^ 2 = 1 - t q ^ 2 := Real.sq_sqrt h1mt.le
    have hsinω : Real.sin (ω q) = ϖ q := Real.sin_arcsin (by linarith [hϖ.1]) hϖ.2.le
    have hcosω : Real.cos (ω q) = t q := by
      rw [Real.cos_arcsin, hsq, sub_sub_cancel, Real.sqrt_sq ht.1.le]
    obtain ⟨hθx, hθy, hϖx, hϖy⟩ := h52 q hq
    change partialFst ϖ q = -(F / (t q * (1 - t q ^ 2))) *
      (t q * Real.sin (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) -
        ϖ q * Real.cos (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹)) at hϖx
    change partialSnd ϖ q = (F / (t q * (1 - t q ^ 2))) *
      (t q * Real.cos (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) +
        ϖ q * Real.sin (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹)) at hϖy
    have hca : Real.cos (θ q + ω q) = t q * Real.cos (θ q) - ϖ q * Real.sin (θ q) := by
      rw [Real.cos_add, hcosω, hsinω]; ring
    have hsa : Real.sin (θ q + ω q) = t q * Real.sin (θ q) + ϖ q * Real.cos (θ q) := by
      rw [Real.sin_add, hcosω, hsinω]; ring
    have hcb : Real.cos (θ q - ω q) = t q * Real.cos (θ q) + ϖ q * Real.sin (θ q) := by
      rw [Real.cos_sub, hcosω, hsinω]; ring
    have hsb : Real.sin (θ q - ω q) = t q * Real.sin (θ q) - ϖ q * Real.cos (θ q) := by
      rw [Real.sin_sub, hcosω, hsinω]; ring
    have ht_ne : t q ≠ 0 := ht.1.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dirDerivPlus_def, dirDeriv_def, hca, hsa, hθx, hθy]
      linear_combination -2 * t q * ϖ q * (W (Ψ q))⁻¹ * Real.sin_sq_add_cos_sq (θ q)
    · rw [dirDerivMinus_def, dirDeriv_def, hcb, hsb, hθx, hθy]
      linear_combination 2 * t q * ϖ q * (-(Z (Ψ q))⁻¹) * Real.sin_sq_add_cos_sq (θ q)
    · rw [dirDerivPlus_def, dirDeriv_def, hca, hsa, hϖx, hϖy,
        show 1 - t q ^ 2 = ϖ q ^ 2 from hsq.symm]
      have hnum : (t q * Real.cos (θ q) - ϖ q * Real.sin (θ q)) *
            (-(t q * Real.sin (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) -
              ϖ q * Real.cos (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) +
          (t q * Real.sin (θ q) + ϖ q * Real.cos (θ q)) *
            (t q * Real.cos (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) +
              ϖ q * Real.sin (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹)) =
          2 * t q * ϖ q * (W (Ψ q))⁻¹ := by
        linear_combination 2 * t q * ϖ q * (W (Ψ q))⁻¹ * Real.sin_sq_add_cos_sq (θ q)
      calc _ = F / (t q * ϖ q ^ 2) * ((t q * Real.cos (θ q) - ϖ q * Real.sin (θ q)) *
            (-(t q * Real.sin (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) -
              ϖ q * Real.cos (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) +
            (t q * Real.sin (θ q) + ϖ q * Real.cos (θ q)) *
              (t q * Real.cos (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) +
                ϖ q * Real.sin (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) := by ring
        _ = F / (t q * ϖ q ^ 2) * (2 * t q * ϖ q * (W (Ψ q))⁻¹) := by rw [hnum]
        _ = 2 * F / ϖ q * (W (Ψ q))⁻¹ := by field_simp [ht_ne, hϖ.1.ne']
    · rw [dirDerivMinus_def, dirDeriv_def, hcb, hsb, hϖx, hϖy,
        show 1 - t q ^ 2 = ϖ q ^ 2 from hsq.symm]
      have hnum : (t q * Real.cos (θ q) + ϖ q * Real.sin (θ q)) *
            (-(t q * Real.sin (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) -
              ϖ q * Real.cos (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) +
          (t q * Real.sin (θ q) - ϖ q * Real.cos (θ q)) *
            (t q * Real.cos (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) +
              ϖ q * Real.sin (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹)) =
          2 * t q * ϖ q * (-(Z (Ψ q))⁻¹) := by
        linear_combination 2 * t q * ϖ q * (-(Z (Ψ q))⁻¹) * Real.sin_sq_add_cos_sq (θ q)
      calc _ = F / (t q * ϖ q ^ 2) * ((t q * Real.cos (θ q) + ϖ q * Real.sin (θ q)) *
            (-(t q * Real.sin (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) -
              ϖ q * Real.cos (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) +
            (t q * Real.sin (θ q) - ϖ q * Real.cos (θ q)) *
              (t q * Real.cos (θ q) * ((W (Ψ q))⁻¹ - -(Z (Ψ q))⁻¹) +
                ϖ q * Real.sin (θ q) * ((W (Ψ q))⁻¹ + -(Z (Ψ q))⁻¹))) := by ring
        _ = F / (t q * ϖ q ^ 2) * (2 * t q * ϖ q * (-(Z (Ψ q))⁻¹)) := by rw [hnum]
        _ = 2 * F / ϖ q * (-(Z (Ψ q))⁻¹) := by field_simp [ht_ne, hϖ.1.ne']
  have hF_rel : ∀ q ∈ Ω_phys, eosHodographF eos (ρOfT (t q)) (t q) =
      (1 - t q ^ 2) * eosF1 eos (ρOfVarpi (ϖ q)) (ϖ q) /
        (4 * enthalpy eos (ρOfVarpi (ϖ q)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ q))) :=
    fun q hq ↦ by
      have ht := (hΨ_mem q hq).1; rw [(hΨ_mem q hq).2.2]
      exact eosHodographF_eq_div eos (hρ_mem _ (hΨ_mem q hq).2.1) (by nlinarith [ht.1, ht.2, hδ₁])
  have hsol : IsCharSystemSol eos ρOfVarpi Ω_phys θ ϖ := by
    rw [isCharSystemSol_iff]
    refine ⟨hθ_cd, hϖ_cd, fun q hq ↦ ⟨hϖ_Ioo q hq, hρ_mem _ (hΨ_mem q hq).2.1⟩, fun q hq ↦ ?_,
      fun q hq ↦ ?_⟩
    · obtain ⟨h1, -, h3, -⟩ := hdir q hq
      have ht := (hΨ_mem q hq).1; have hϖ := hϖ_Ioo q hq
      have hρ : ρOfVarpi (ϖ q) ∈ Ioo 0 eos.ρMax := hρ_mem _ (hΨ_mem q hq).2.1
      have hsq : ϖ q ^ 2 = 1 - t q ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2, hδ₁])
      rw [h1, h3, charCoeff_def, hF_rel q hq, ← hsq,
        show Real.sqrt (1 - ϖ q ^ 2) = t q by rw [hsq, sub_sub_cancel, Real.sqrt_sq ht.1.le]]
      field_simp [hϖ.1.ne', (eosF1_pos eos hρ _).ne', (enthalpy_pos eos hρ).ne',
        (magnetoAcousticSpeedSq_pos eos hρ).ne']; ring
    · obtain ⟨-, h2, -, h4⟩ := hdir q hq
      have ht := (hΨ_mem q hq).1; have hϖ := hϖ_Ioo q hq
      have hρ : ρOfVarpi (ϖ q) ∈ Ioo 0 eos.ρMax := hρ_mem _ (hΨ_mem q hq).2.1
      have hsq : ϖ q ^ 2 = 1 - t q ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2, hδ₁])
      rw [h2, h4, charCoeff_def, hF_rel q hq, ← hsq,
        show Real.sqrt (1 - ϖ q ^ 2) = t q by rw [hsq, sub_sub_cancel, Real.sqrt_sq ht.1.le]]
      field_simp [hϖ.1.ne', (eosF1_pos eos hρ _).ne', (enthalpy_pos eos hρ).ne',
        (magnetoAcousticSpeedSq_pos eos hρ).ne']; ring
  have hWZ : ∀ q ∈ Ω_phys, charVarW eos ρOfVarpi ϖ₀ θ ϖ q = (W (Ψ q))⁻¹ ∧
      charVarZ eos ρOfVarpi ϖ₀ θ ϖ q = -(Z (Ψ q))⁻¹ := fun q hq ↦ by
    obtain ⟨-, -, h3, h4⟩ := hdir q hq
    have ht := (hΨ_mem q hq).1; have hϖ := hϖ_Ioo q hq
    have hρ : ρOfVarpi (ϖ q) ∈ Ioo 0 eos.ρMax := hρ_mem _ (hΨ_mem q hq).2.1
    have hsq : ϖ q ^ 2 = 1 - t q ^ 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2, hδ₁])
    have hcoeff : 2 * eosHodographF eos (ρOfT (t q)) (t q) / ϖ q =
        ϖ q * eosF1 eos (ρOfVarpi (ϖ q)) (ϖ q) /
          (2 * enthalpy eos (ρOfVarpi (ϖ q)) ^ 2 *
            magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ q))) := by
      rw [hF_rel q hq, ← hsq]
      field_simp [hϖ.1.ne', (enthalpy_pos eos hρ).ne', (magnetoAcousticSpeedSq_pos eos hρ).ne']
      ring
    have hc_ne : ϖ q * eosF1 eos (ρOfVarpi (ϖ q)) (ϖ q) /
        (2 * enthalpy eos (ρOfVarpi (ϖ q)) ^ 2 * magnetoAcousticSpeedSq eos (ρOfVarpi (ϖ q))) ≠ 0 :=
      div_ne_zero (mul_ne_zero hϖ.1.ne' (eosF1_pos eos hρ _).ne')
        (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (enthalpy_pos eos hρ).ne'))
          (magnetoAcousticSpeedSq_pos eos hρ).ne')
    have hdp := dirDeriv_varpi_eq_mul_dirDeriv_I hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hϖ_cd
      (φ := fun z ↦ θ z + Real.arcsin (ϖ z)) hq (hΨ_mem q hq).2.1
    have hdm := dirDeriv_varpi_eq_mul_dirDeriv_I hΩ hJ hJc hJ_pos hρ_cont hρ_mem hϖ₀ hϖ_cd
      (φ := fun z ↦ θ z - Real.arcsin (ϖ z)) hq (hΨ_mem q hq).2.1
    rw [← dirDerivPlus_def, h3, hcoeff, ← dirDerivPlus_def, ← charVarW_def] at hdp
    rw [← dirDerivMinus_def, h4, hcoeff, ← dirDerivMinus_def, ← charVarZ_def] at hdm
    exact ⟨(mul_left_cancel₀ hc_ne hdp).symm, (mul_left_cancel₀ hc_ne hdm).symm⟩
  exact ⟨hsol, fun q hq ↦ (hWZ q hq).1, fun q hq ↦ (hWZ q hq).2⟩

/-- Section 5.2 physical velocity recovery: eq. `(5.8)`, supersonic subluminal bounds, Bernoulli's
law, irrotationality `∂_y u = ∂_x v`, and the quasilinear velocity equation `(2.16)` on `Ω_phys`. -/
theorem physSol_velocity_satisfies_216 {eos : EquationOfState} {Cs : ℝ} {ρOfVarpi : ℝ → ℝ}
    {Ω_phys : Set (ℝ × ℝ)} {θ ϖ : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω_phys)
    (hsol : IsCharSystemSol eos ρOfVarpi Ω_phys θ ϖ)
    (hρ_cd : ContDiffOn ℝ 1 (fun q ↦ ρOfVarpi (ϖ q)) Ω_phys)
    (hC_mem : ∀ q ∈ Ω_phys,
      totalEnthalpy eos (ρOfVarpi (ϖ q)) < Cs * baryonDensity eos (ρOfVarpi (ϖ q)))
    (hϖ_branch : ∀ q ∈ Ω_phys, bernoulliVarpi eos Cs (ρOfVarpi (ϖ q)) = ϖ q) :
    let ρ := fun q ↦ ρOfVarpi (ϖ q); let w := fun q ↦ magnetoAcousticSpeed eos (ρ q)
    let qSpeed := fun q ↦ bernoulliSpeed eos Cs (ρ q)
    let u := fun q ↦ qSpeed q * Real.cos (θ q); let v := fun q ↦ qSpeed q * Real.sin (θ q)
    ∀ p ∈ Ω_phys,
      (u p = w p * lorentzFactor (w p) * Real.cos (θ p) / (lorentzFactor (qSpeed p) * ϖ p) ∧
        v p = w p * lorentzFactor (w p) * Real.sin (θ p) / (lorentzFactor (qSpeed p) * ϖ p)) ∧
      (0 < qSpeed p ∧ qSpeed p < 1 ∧ 1 < properMach (qSpeed p) (w p) ∧
        properMach (qSpeed p) (w p) = (ϖ p)⁻¹) ∧
      bernoulliQuantity eos (ρ p) (qSpeed p) = Cs ∧ partialSnd u p = partialFst v p ∧
      (let M₁ := machComp (qSpeed p) (w p) (u p); let M₂ := machComp (qSpeed p) (w p) (v p)
       (M₁ ^ 2 - 1) * partialFst u p + M₁ * M₂ * (partialFst v p + partialSnd u p) +
         (M₂ ^ 2 - 1) * partialSnd v p = 0) := by
  intro ρ w qSpeed u v p hp
  obtain ⟨hθ_cd, hϖ_cd, hmem, hchP, hchM⟩ := (isCharSystemSol_iff _ _ _ _ _).mp hsol
  set ω : ℝ × ℝ → ℝ := fun q ↦ Real.arcsin (ϖ q)
  have hω_cd : ContDiffOn ℝ 1 ω Ω_phys := (Real.contDiffOn_arcsin (n := 1)).comp hϖ_cd fun q hq ↦ by
    have h := (hmem q hq).1; simp [ne_of_gt (show (-1 : ℝ) < ϖ q by linarith [h.1]), h.2.ne]
  have hsin_eq : ∀ q ∈ Ω_phys, Real.sin (ω q) = bernoulliVarpi eos Cs (ρ q) := fun q hq ↦ by
    have h := (hmem q hq).1; rw [Real.sin_arcsin (by linarith [h.1]) h.2.le, hϖ_branch q hq]
  have hρp : ρ p ∈ Ioo 0 eos.ρMax := (hmem p hp).2
  have hϖp := (hmem p hp).1
  have hqp := bernoulliSpeed_mem_Ioo eos hρp (hC_mem p hp)
  have hM_eq : properMach (qSpeed p) (w p) = (ϖ p)⁻¹ := by
    simpa [bernoulliVarpi_def, bernoulliMach_def] using congrArg Inv.inv (hϖ_branch p hp)
  have hM_gt : 1 < properMach (qSpeed p) (w p) := by
    rw [hM_eq]; exact one_lt_inv_iff₀.mpr ⟨hϖp.1, hϖp.2⟩
  have h58 : u p = w p * lorentzFactor (w p) * Real.cos (θ p) / (lorentzFactor (qSpeed p) * ϖ p) ∧
      v p = w p * lorentzFactor (w p) * Real.sin (θ p) / (lorentzFactor (qSpeed p) * ϖ p) := by
    obtain ⟨hu, hv⟩ := vel_eq_mach_polar eos (θ := θ p) hρp (hC_mem p hp) (hsin_eq p hp)
    rw [Real.sin_arcsin (by linarith [hϖp.1]) hϖp.2.le] at hu hv
    dsimp only [u, v, qSpeed, w]
    exact ⟨by rw [hu]; ring, by rw [hv]; ring⟩
  have hsign : ∀ s : ℝ, s ^ 2 = 1 →
      dirDeriv (fun q ↦ θ q + s * ω q) θ p +
        s * charCoeff eos ρOfVarpi (ϖ p) * dirDeriv (fun q ↦ θ q + s * ω q) ϖ p = 0 →
      Real.cos (θ p - s * ω p) * dirDeriv (fun q ↦ θ q + s * ω q) u p +
        Real.sin (θ p - s * ω p) * dirDeriv (fun q ↦ θ q + s * ω q) v p = 0 := by
    intro s hs hch; set φ : ℝ × ℝ → ℝ := fun q ↦ θ q + s * ω q
    obtain ⟨hdu, hdv⟩ := dirDeriv_vel_eq_224 hΩ hρ_cd hθ_cd hω_cd
      (fun q hq ↦ (hmem q hq).2) hC_mem hsin_eq (φ := φ) hp
    have hsinp : Real.sin (ω p) = ϖ p := Real.sin_arcsin (by linarith [hϖp.1]) hϖp.2.le
    have hcosp : Real.cos (ω p) = Real.sqrt (1 - ϖ p ^ 2) := Real.cos_arcsin (ϖ p)
    have hcos_pos : 0 < Real.cos (ω p) :=
      hcosp.symm ▸ Real.sqrt_pos.mpr (by nlinarith [hϖp.1, hϖp.2])
    have htrig1 : Real.cos (θ p - s * ω p) * Real.cos (θ p) +
        Real.sin (θ p - s * ω p) * Real.sin (θ p) = Real.cos (ω p) := by
      rw [← Real.cos_sub, show θ p - s * ω p - θ p = -(s * ω p) by ring, Real.cos_neg]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    have htrig2 : Real.sin (θ p - s * ω p) * Real.cos (θ p) -
        Real.cos (θ p - s * ω p) * Real.sin (θ p) = -(s * Real.sin (ω p)) := by
      rw [← Real.sin_sub, show θ p - s * ω p - θ p = -(s * ω p) by ring, Real.sin_neg]
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp
    have hdϖ : dirDeriv φ ϖ p = deriv (bernoulliVarpi eos Cs) (ρ p) * dirDeriv φ ρ p := by
      rw [dirDeriv_congrOn hΩ hp fun q hq ↦ (hϖ_branch q hq).symm]
      exact dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
        ((hasDerivAt_bernoulliVarpi eos hρp (hC_mem p hp)).deriv ▸
          hasDerivAt_bernoulliVarpi eos hρp (hC_mem p hp))
    have hdw0 : dirDeriv φ w p = deriv (magnetoAcousticSpeed eos) (ρ p) * dirDeriv φ ρ p :=
      dirDeriv_comp_hasDerivAt hΩ hρ_cd hp
        ((hasDerivAt_magnetoAcousticSpeed eos hρp).deriv ▸ hasDerivAt_magnetoAcousticSpeed eos hρp)
    have hF1_ne : eosF1 eos (ρ p) (ϖ p) ≠ 0 := (eosF1_pos eos hρp (ϖ p)).ne'
    have hdw : dirDeriv φ w p = 2 * totalEnthalpy eos (ρ p) * eosWeightD eos (ρ p) *
        lorentzFactor (w p) ^ 2 * w p / (ϖ p * eosF1 eos (ρ p) (ϖ p)) * dirDeriv φ ϖ p := by
      have hrat := deriv_varpi_wrt_w eos hρp (hC_mem p hp); rw [hϖ_branch p hp] at hrat
      rw [hdw0, hdϖ, (div_eq_iff (deriv_magnetoAcousticSpeed_pos eos hρp).ne').mp hrat]
      dsimp only [w]
      field_simp [hϖp.1.ne', hF1_ne, (totalEnthalpy_pos eos hρp).ne', (eosWeightD_pos eos hρp).ne',
        (magnetoAcousticSpeed_pos eos hρp).ne',
        (lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρp)).ne']
    have hdω : dirDeriv φ ω p = dirDeriv φ ϖ p / Real.cos (ω p) := by
      have h := dirDeriv_comp_hasDerivAt hΩ hω_cd (φ := φ) hp (Real.hasDerivAt_sin (ω p))
      rw [dirDeriv_congrOn hΩ hp fun q hq ↦ Real.sin_arcsin
        (by linarith [(hmem q hq).1.1]) (hmem q hq).1.2.le] at h
      field_simp [hcos_pos.ne']; linarith
    have hF1_sub : 2 * totalEnthalpy eos (ρ p) * eosWeightD eos (ρ p) * lorentzFactor (w p) ^ 2 *
          eosFactorF eos (ρ p) - eosF1 eos (ρ p) (ϖ p) =
        -(4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * ϖ p ^ 2) := by
      rw [eosF1_def]; ring
    have hinner : eosFactorF eos (ρ p) * Real.sin (ω p) * Real.cos (ω p) * dirDeriv φ w p -
        s * w p * Real.sin (ω p) ^ 2 * dirDeriv φ θ p -
        w p * Real.cos (ω p) ^ 2 * dirDeriv φ ω p = 0 := by
      rw [charCoeff_def, ← hcosp, show ρOfVarpi (ϖ p) = ρ p from rfl] at hch
      rw [hdw, hdω, hsinp]
      field_simp [hcos_pos.ne', hϖp.1.ne', hF1_ne] at hch ⊢
      linear_combination -(s * w p * ϖ p ^ 2) * hch +
        (w p * Real.cos (ω p) * dirDeriv φ ϖ p) * hF1_sub +
        (4 * enthalpy eos (ρ p) ^ 2 * magnetoAcousticSpeedSq eos (ρ p) * ϖ p ^ 2 *
          w p * Real.cos (ω p) * dirDeriv φ ϖ p) * hs
    rw [hdu, hdv]
    linear_combination (lorentzFactor (w p) / (lorentzFactor (qSpeed p) * Real.sin (ω p) ^ 2)) *
      ((eosFactorF eos (ρ p) * Real.sin (ω p) * dirDeriv φ w p -
          w p * Real.cos (ω p) * dirDeriv φ ω p) * htrig1 +
        (w p * Real.sin (ω p) * dirDeriv φ θ p) * htrig2 + hinner)
  have hmach : machAngle (properMach (qSpeed p) (w p)) = ω p := by
    rw [machAngle_def, hM_eq, inv_inv]
  obtain ⟨hquasi, hirr⟩ := (quasilinear_iff_normalized_char_eqs (θ := θ p) (ux := partialFst u p)
    (uy := partialSnd u p) (vx := partialFst v p) (vy := partialSnd v p) hM_gt).mpr
    ⟨by simpa only [hmach, one_mul, dirDerivPlus_def, dirDeriv_def] using
          hsign 1 (by norm_num) (by simpa only [one_mul, dirDerivPlus_def] using hchP p hp),
     by simpa only [hmach, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add, dirDerivMinus_def,
          dirDeriv_def] using hsign (-1) (by norm_num)
          (by simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, dirDerivMinus_def]
            using hchM p hp)⟩
  refine ⟨h58, ⟨hqp.1, hqp.2, hM_gt, hM_eq⟩, bernoulliQuantity_bernoulliSpeed eos hρp (hC_mem p hp),
    sub_eq_zero.mp hirr, ?_⟩
  dsimp only; rw [machComp_cos, machComp_sin]; exact hquasi

end Papers.arxiv_2306_13974
