module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v2),
   https://arxiv.org/abs/2310.02899v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Papers.arxiv_2310_02899.FreeEnergyBasic
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Data.EReal.Operations

/-!
# Legendre Properties, Explicit Inverse, and Fenchel Conjugate of the Free Energy

Convex analytic and Legendre-type properties of `grandCanonicalFreeEnergy` (`InGamma0`,
`IsRockafellarEssentiallySmooth`, `IsEssentiallySmooth`, `IsEssentiallyStrictlyConvex`,
`IsLegendre`), exact gradient bijection `(-∇f) '' domainAE2 = domainAE2`, singularity-free explicit
inverse parameter map `(betaOpt, muOpt)`, grand canonical parameter matching, and the exact Fenchel
conjugate and variational infimum representation of the limiting microcanonical entropy for
`arXiv:2310.02899v2`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v2`):

- `sec:Heuristics` (`main.tex:207`): `grandCanonical_param_matching`.
- `sec:Main results` (`main.tex:372-385`) & `sec:Infinite volume entropies and states`
  (`main.tex:1192-1268`, `1358-1367`): `inGamma0_grandCanonicalFreeEnergy`,
  `hasGradientAt_grandCanonicalFreeEnergy`, `isLegendre_grandCanonicalFreeEnergy`, `betaOpt`,
  `muOpt`, `neg_gradient_freeEnergy_betaOpt_muOpt`, `betaOpt_muOpt_left_inv`,
  `image_neg_gradient_grandCanonicalFreeEnergy`,
  `fenchelConjugate_grandCanonicalFreeEnergy_eq`, `sInf_freeEnergy_add_linear_eq`,
  `fenchelConjugate_grandCanonicalFreeEnergy_boundary`,
  `fenchelConjugate_grandCanonicalFreeEnergy_outside`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_02899

/-! ### Convexity, Smoothness, Legendre Property, and Explicit Inverse -/

section LegendreAndInverse

private lemma add_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) : 0 < μ + β := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2; linarith

private lemma sub_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) : 0 < μ - β := by
  have habs := abs_lt.mp (mem_domainA_iff.mp h).2; linarith

private lemma sq_sub_sq_pos_of_mem_domainA {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    0 < μ ^ 2 - β ^ 2 := by
  rw [show μ ^ 2 - β ^ 2 = (μ + β) * (μ - β) by ring]
  exact mul_pos (add_pos_of_mem_domainA h) (sub_pos_of_mem_domainA h)

private lemma mem_domainA_iff_add_sub {β μ : ℝ} :
    (β, μ) ∈ domainA ↔ 0 < μ + β ∧ 0 < μ - β := by
  rw [mem_domainA_iff, abs_lt]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma hasDerivAt_affine_seg (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * a + s * b) (b - a) t := by
  have heq : (fun s : ℝ ↦ (1 - s) * a + s * b) = fun s ↦ a + s * (b - a) :=
    funext fun s ↦ by ring
  rw [heq]
  have h0 : HasDerivAt (fun s : ℝ ↦ a + s * (b - a)) (0 + 1 * (b - a)) t :=
    (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const (b - a))
  simpa only [zero_add, one_mul] using h0

private lemma hasDerivAt_const_div_sq {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (hne : f t ≠ 0) :
    HasDerivAt (fun s ↦ d / f s ^ 2) (-2 * d ^ 2 / f t ^ 3) t := by
  have hp2 := ((hf.pow 2).inv (pow_ne_zero 2 hne)).const_mul d
  have hfun : (fun s ↦ d / f s ^ 2) = fun s ↦ d * (f s ^ 2)⁻¹ :=
    funext fun s ↦ div_eq_mul_inv d (f s ^ 2)
  rw [hfun]
  convert hp2 using 1
  simp only [Pi.pow_apply]
  field_simp [hne]
  ring

private lemma strictConvexOn_log_inv_add_inv :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ Real.log (q.1⁻¹ + q.2⁻¹)) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  let α : ℝ → ℝ := fun t ↦ (1 - t) * p.1 + t * q.1
  let β' : ℝ → ℝ := fun t ↦ (1 - t) * p.2 + t * q.2
  let du : ℝ := q.1 - p.1
  let dv : ℝ := q.2 - p.2
  let S : ℝ → ℝ := fun t ↦ (α t)⁻¹ + (β' t)⁻¹
  let S' : ℝ → ℝ := fun t ↦ -(du / (α t) ^ 2 + dv / (β' t) ^ 2)
  let S'' : ℝ → ℝ := fun t ↦ 2 * (du ^ 2 / (α t) ^ 3 + dv ^ 2 / (β' t) ^ 3)
  let h : ℝ → ℝ := fun t ↦ Real.log (S t)
  let h' : ℝ → ℝ := fun t ↦ S' t / S t
  let h'' : ℝ → ℝ := fun t ↦ (S'' t * S t - S' t ^ 2) / S t ^ 2
  let U : Set ℝ := {t : ℝ | 0 < α t ∧ 0 < β' t}
  have hα_deriv : ∀ t, HasDerivAt α du t := fun t ↦ hasDerivAt_affine_seg p.1 q.1 t
  have hβ_deriv : ∀ t, HasDerivAt β' dv t := fun t ↦ hasDerivAt_affine_seg p.2 q.2 t
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun t ↦
      (hα_deriv t).continuousAt)).inter
      (isOpen_lt continuous_const (continuous_iff_continuousAt.mpr fun t ↦
        (hβ_deriv t).continuousAt))
  have hseg_pos : ∀ {x y t : ℝ}, 0 < x → 0 < y → t ∈ Icc (0 : ℝ) 1 →
      0 < (1 - t) * x + t * y := fun hx hy ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos ht0 hy)
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ U := fun _ ht ↦
    ⟨hseg_pos hp.1 hq.1 ht, hseg_pos hp.2 hq.2 ht⟩
  have hS_pos : ∀ {t}, t ∈ U → 0 < S t := fun ht ↦
    add_pos (inv_pos.mpr ht.1) (inv_pos.mpr ht.2)
  have hS_deriv : ∀ t ∈ U, HasDerivAt S (S' t) t := fun t ht ↦ by
    convert ((hα_deriv t).inv ht.1.ne').add ((hβ_deriv t).inv ht.2.ne') using 1
    dsimp [S']; ring
  have hh_deriv : ∀ t ∈ U, HasDerivAt h (h' t) t := fun t ht ↦
    (hS_deriv t ht).log (hS_pos ht).ne'
  have hh'_deriv : ∀ t ∈ U, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have hα2 := hasDerivAt_const_div_sq (hα_deriv t) ht.1.ne'
    have hβ2 := hasDerivAt_const_div_sq (hβ_deriv t) ht.2.ne'
    have hS' : HasDerivAt S' (S'' t) t := by
      convert (hα2.add hβ2).neg using 1
      dsimp [S'']; ring
    convert hS'.div (hS_deriv t ht) (hS_pos ht).ne' using 1
    dsimp [h'']; ring
  have hh_cont : ContinuousOn h (Icc 0 1) := fun t ht ↦
    (hh_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
  have hh_d2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (deriv^[2] h) t := fun t ht ↦ by
    have htU := hIcc_sub ht
    have hev : deriv h =ᶠ[𝓝 t] h' :=
      Filter.eventually_of_mem (hU_open.mem_nhds htU) fun s hs ↦ (hh_deriv s hs).deriv
    change 0 < deriv (deriv h) t
    rw [((hh'_deriv t htU).congr_of_eventuallyEq hev).deriv]
    have hne : du ≠ 0 ∨ dv ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hpq (by ext <;> linarith [hall.1, hall.2])
    have hnum_pos : 0 < S'' t * S t - S' t ^ 2 := by
      have ha_pos := htU.1
      have hb_pos := htU.2
      have hdecomp : S'' t * S t - S' t ^ 2 =
          (du / α t ^ 2) ^ 2 + (dv / β' t ^ 2) ^ 2 +
            ((du / α t) ^ 2 + (dv / β' t) ^ 2 + (du / α t - dv / β' t) ^ 2) /
              (α t * β' t) := by
        dsimp [S, S', S'']
        field_simp [ha_pos.ne', hb_pos.ne']
        ring
      rw [hdecomp]
      have hsq_pos : 0 < (du / α t ^ 2) ^ 2 + (dv / β' t ^ 2) ^ 2 := by
        rcases hne with hdu | hdv
        · exact add_pos_of_pos_of_nonneg
            (sq_pos_of_ne_zero (div_ne_zero hdu (pow_ne_zero 2 ha_pos.ne'))) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_ne_zero (div_ne_zero hdv (pow_ne_zero 2 hb_pos.ne')))
      have hrem_nn : 0 ≤ ((du / α t) ^ 2 + (dv / β' t) ^ 2 + (du / α t - dv / β' t) ^ 2) /
          (α t * β' t) := by positivity
      linarith
    exact div_pos hnum_pos (sq_pos_of_pos (hS_pos htU))
  have hsc := strictConvexOn_of_deriv2_pos' (convex_Icc (0 : ℝ) 1) hh_cont hh_d2
  have hlt := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hlt
  have h_eq : h b = Real.log ((a • p + b • q).1⁻¹ + (a • p + b • q).2⁻¹) := by
    have ha1 : a = 1 - b := by linarith
    simp only [h, S, α, β', Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, ha1]
  have h0 : h 0 = Real.log (p.1⁻¹ + p.2⁻¹) := by simp [h, S, α, β']
  have h1 : h 1 = Real.log (q.1⁻¹ + q.2⁻¹) := by simp [h, S, α, β']
  rw [h_eq, h0, h1] at hlt
  simpa only [smul_eq_mul] using hlt

/-- Strict convexity of `(β, μ) ↦ Real.log (grandCanonicalZ β μ)` on `domainA` (`main.tex:1196`). -/
theorem strictConvexOn_grandCanonicalFreeEnergyPair :
    StrictConvexOn ℝ domainA (fun p : ℝ × ℝ ↦ Real.log (grandCanonicalZ p.1 p.2)) := by
  refine ⟨convex_domainA, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  let g : (ℝ × ℝ) → (ℝ × ℝ) := fun r ↦ (r.2 + r.1, r.2 - r.1)
  have hgp : g p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    ⟨add_pos_of_mem_domainA hp, sub_pos_of_mem_domainA hp⟩
  have hgq : g q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
    ⟨add_pos_of_mem_domainA hq, sub_pos_of_mem_domainA hq⟩
  have hgpq : g p ≠ g q := fun heq ↦ hpq (by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    ext <;> dsimp [g] at h1 h2 <;> linarith)
  have hlin : g (a • p + b • q) = a • g p + b • g q := by ext <;> simp [g] <;> ring
  have hlt := strictConvexOn_log_inv_add_inv.2 hgp hgq hgpq ha hb hab
  rw [← hlin] at hlt
  simpa only [g, grandCanonicalZ_apply, smul_eq_mul] using hlt

/-- Convexity of `(β, μ) ↦ Real.log (grandCanonicalZ β μ)` on `domainA`. -/
theorem convexOn_grandCanonicalFreeEnergyPair :
    ConvexOn ℝ domainA (fun p : ℝ × ℝ ↦ Real.log (grandCanonicalZ p.1 p.2)) :=
  strictConvexOn_grandCanonicalFreeEnergyPair.convexOn

/-- Strict convexity of `(grandCanonicalFreeEnergy ·).toReal` on `domainAE2`. -/
theorem strictConvexOn_grandCanonicalFreeEnergy :
    StrictConvexOn ℝ domainAE2 (fun z ↦ (grandCanonicalFreeEnergy z).toReal) := by
  refine ⟨convex_domainAE2, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hpq : (x 0, x 1) ≠ (y 0, y 1) := fun heq ↦ hxy (by
    ext i; fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq)
  have hz : a • x + b • y ∈ domainAE2 := convex_domainAE2 hx hy ha.le hb.le hab
  have hlt := strictConvexOn_grandCanonicalFreeEnergyPair.2
    (mem_domainAE2_iff.mp hx) (mem_domainAE2_iff.mp hy) hpq ha hb hab
  dsimp only
  rw [grandCanonicalFreeEnergy_of_mem hx, grandCanonicalFreeEnergy_of_mem hy,
    grandCanonicalFreeEnergy_of_mem hz, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe]
  simpa [smul_eq_mul] using hlt

/-- Convexity of `(grandCanonicalFreeEnergy ·).toReal` on `domainAE2`. -/
theorem convexOn_grandCanonicalFreeEnergy :
    ConvexOn ℝ domainAE2 (fun z ↦ (grandCanonicalFreeEnergy z).toReal) :=
  strictConvexOn_grandCanonicalFreeEnergy.convexOn

/-- `grandCanonicalFreeEnergy` belongs to `Γ₀(ℝ²)`, i.e., is proper, convex, and lower
semicontinuous (`thm:free energy properties`, `main.tex:372, 1192-1198`). -/
theorem inGamma0_grandCanonicalFreeEnergy :
    VariationalAnalysis.InGamma0 grandCanonicalFreeEnergy := by
  rw [VariationalAnalysis.inGamma0_iff, VariationalAnalysis.isProperPotential_iff]
  have hne_bot : ∀ z : EuclideanSpace ℝ (Fin 2), grandCanonicalFreeEnergy z ≠ ⊥ := fun z ↦ by
    classical
    rw [grandCanonicalFreeEnergy_apply]
    split_ifs <;> [exact EReal.coe_ne_bot _; exact top_ne_bot]
  have hne_top : ∃ z₀ : EuclideanSpace ℝ (Fin 2), grandCanonicalFreeEnergy z₀ ≠ ⊤ :=
    ⟨prodToE2 (0, 1), by
      rw [grandCanonicalFreeEnergy_prodToE2 (mem_domainA_iff.mpr ⟨zero_lt_one, by norm_num⟩)]
      exact EReal.coe_ne_top _⟩
  have hite_eq : grandCanonicalFreeEnergy = fun z ↦
      (by classical exact if z ∈ domainAE2 then
        (Real.log (grandCanonicalZ (z 0) (z 1)) : EReal) else ⊤) := by
    funext z; classical
    by_cases hz : z ∈ domainAE2
    · rw [grandCanonicalFreeEnergy_of_mem hz, ite_eq_left hz]
    · rw [grandCanonicalFreeEnergy_of_notMem hz, ite_eq_right hz]
  have hconv_toReal : ConvexOn ℝ domainAE2
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (grandCanonicalZ (z 0) (z 1))) :=
    convexOn_grandCanonicalFreeEnergy.congr fun z hz ↦ by
      dsimp only; rw [grandCanonicalFreeEnergy_of_mem hz, EReal.toReal_coe]
  have hconv_epi : Convex ℝ
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | grandCanonicalFreeEnergy p.1 ≤ (p.2 : EReal)} := by
    classical
    rw [hite_eq]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_toReal
  have hlsc : LowerSemicontinuous grandCanonicalFreeEnergy := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    induction r with
    | bot =>
      rw [show grandCanonicalFreeEnergy ⁻¹' Ioi ⊥ = Set.univ from by
        ext z; simp [bot_lt_iff_ne_bot, hne_bot z]]
      exact isOpen_univ
    | top =>
      rw [show grandCanonicalFreeEnergy ⁻¹' Ioi ⊤ = ∅ from by ext z; simp]
      exact isOpen_empty
    | coe c =>
      rw [isOpen_iff_mem_nhds]
      intro z hz
      rw [mem_preimage, mem_Ioi] at hz
      by_cases hz_mem : z ∈ domainAE2
      · have hZpos := grandCanonicalZ_pos (mem_domainAE2_iff.mp hz_mem)
        have hz_lt : c < Real.log (grandCanonicalZ (z 0) (z 1)) := by
          rwa [grandCanonicalFreeEnergy_of_mem hz_mem, EReal.coe_lt_coe_iff] at hz
        have hcont : ContinuousAt
            (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (grandCanonicalZ (w 0) (w 1))) z := by
          have hc0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt (x := z)
          have hc1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt (x := z)
          have hZ_cont : ContinuousAt
              (fun w : EuclideanSpace ℝ (Fin 2) ↦ grandCanonicalZ (w 0) (w 1)) z := by
            simp_rw [grandCanonicalZ_apply]
            exact ((hc1.add hc0).inv₀
                (add_pos_of_mem_domainA (mem_domainAE2_iff.mp hz_mem)).ne').add
              ((hc1.sub hc0).inv₀ (sub_pos_of_mem_domainA (mem_domainAE2_iff.mp hz_mem)).ne')
          exact hZ_cont.log hZpos.ne'
        refine Filter.mem_of_superset (Filter.inter_mem (isOpen_domainAE2.mem_nhds hz_mem)
          (hcont.eventually (Ioi_mem_nhds hz_lt))) fun w ⟨hw_dom, hw_lt⟩ ↦ ?_
        rw [mem_preimage, mem_Ioi, grandCanonicalFreeEnergy_of_mem hw_dom, EReal.coe_lt_coe_iff]
        exact hw_lt
      · let M : ℝ := Real.exp c
        have hM_pos : 0 < M := Real.exp_pos c
        let U : Set (EuclideanSpace ℝ (Fin 2)) :=
          {w | w 1 + w 0 < M⁻¹ ∨ w 1 - w 0 < M⁻¹}
        have hU_open : IsOpen U :=
          (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).add
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)) continuous_const).union
            (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub
              (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)) continuous_const)
        have hzU : z ∈ U := by
          rw [mem_domainAE2_iff, mem_domainA_iff_add_sub, not_and_or, not_lt, not_lt] at hz_mem
          rcases hz_mem with hle | hle
          · exact Or.inl (lt_of_le_of_lt hle (inv_pos.mpr hM_pos))
          · exact Or.inr (lt_of_le_of_lt hle (inv_pos.mpr hM_pos))
        refine Filter.mem_of_superset (hU_open.mem_nhds hzU) fun w hwU ↦ ?_
        rw [mem_preimage, mem_Ioi]
        by_cases hw_dom : w ∈ domainAE2
        · have hwA := mem_domainAE2_iff.mp hw_dom
          have hw1 : 0 < w 1 + w 0 := add_pos_of_mem_domainA hwA
          have hw2 : 0 < w 1 - w 0 := sub_pos_of_mem_domainA hwA
          have hZ_gt : M < grandCanonicalZ (w 0) (w 1) := by
            rw [grandCanonicalZ_apply]
            rcases hwU with hlt | hlt
            · exact lt_add_of_lt_of_pos ((lt_inv_comm₀ hM_pos hw1).mpr hlt) (inv_pos.mpr hw2)
            · exact lt_add_of_pos_of_lt (inv_pos.mpr hw1) ((lt_inv_comm₀ hM_pos hw2).mpr hlt)
          rw [grandCanonicalFreeEnergy_of_mem hw_dom, EReal.coe_lt_coe_iff]
          calc c = Real.log M := (Real.log_exp c).symm
            _ < Real.log (grandCanonicalZ (w 0) (w 1)) := Real.log_lt_log hM_pos hZ_gt
        · rw [grandCanonicalFreeEnergy_of_notMem hw_dom]
          exact EReal.coe_lt_top c
  exact ⟨⟨hne_bot, hne_top⟩, hlsc, hconv_epi⟩

private lemma inner_prodToE2 (a b : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    ⟪prodToE2 (a, b), h⟫_ℝ = a * h 0 + b * h 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, prodToE2_apply_zero, prodToE2_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Exact gradient of `(grandCanonicalFreeEnergy ·).toReal` on `domainAE2` (`main.tex:1252`). -/
theorem hasGradientAt_grandCanonicalFreeEnergy {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    HasGradientAt (fun z ↦ (grandCanonicalFreeEnergy z).toReal)
      (prodToE2 (2 * β / (μ ^ 2 - β ^ 2), -(μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))))
      (prodToE2 (β, μ)) := by
  have hz_mem : prodToE2 (β, μ) ∈ domainAE2 := mem_domainAE2_iff.mpr (by simpa using h)
  let z₀ := prodToE2 (β, μ)
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (prodToE2 (1, 0))
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (prodToE2 (0, 1))
  have hL0v : ∀ v : EuclideanSpace ℝ (Fin 2), L0 v = v 0 := fun v ↦ by
    change ⟪prodToE2 (1, 0), v⟫_ℝ = v 0; rw [inner_prodToE2]; ring
  have hL1v : ∀ v : EuclideanSpace ℝ (Fin 2), L1 v = v 1 := fun v ↦ by
    change ⟪prodToE2 (0, 1), v⟫_ℝ = v 1; rw [inner_prodToE2]; ring
  have hL0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) L0 z₀ := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) = L0 from funext fun w ↦ (hL0v w).symm]
    exact L0.hasFDerivAt
  have hL1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) L1 z₀ := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) = L1 from funext fun w ↦ (hL1v w).symm]
    exact L1.hasFDerivAt
  have hadd_pos := add_pos_of_mem_domainA h
  have hsub_pos := sub_pos_of_mem_domainA h
  have hinv1 := (hasDerivAt_inv (by simpa [z₀] using hadd_pos.ne')).comp_hasFDerivAt z₀
    (hL1.add hL0)
  have hinv2 := (hasDerivAt_inv (by simpa [z₀] using hsub_pos.ne')).comp_hasFDerivAt z₀
    (hL1.sub hL0)
  have hZ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ grandCanonicalZ (w 0) (w 1))
      ((-((z₀ 1 + z₀ 0) ^ 2)⁻¹ • (L1 + L0)) + (-((z₀ 1 - z₀ 0) ^ 2)⁻¹ • (L1 - L0))) z₀ := by
    have hZ_eq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ grandCanonicalZ (w 0) (w 1)) =
        ((fun y : ℝ ↦ y⁻¹) ∘ ((fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) + fun w ↦ w 0)) +
          ((fun y : ℝ ↦ y⁻¹) ∘ ((fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) - fun w ↦ w 0)) :=
      funext fun w ↦ by simp [grandCanonicalZ_apply]
    rw [hZ_eq]; exact hinv1.add hinv2
  have hlog := hZ.log (by simpa [z₀] using (grandCanonicalZ_pos h).ne')
  let g := prodToE2 (2 * β / (μ ^ 2 - β ^ 2), -(μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)))
  have hgrad_raw : HasGradientAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.log (grandCanonicalZ (w 0) (w 1))) g z₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hlog using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_prodToE2]
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hL0v, hL1v, z₀,
      prodToE2_apply_zero, prodToE2_apply_one]
    rw [grandCanonicalZ_eq_two_mul_div h]
    have hμ := pos_snd_of_mem_domainA h
    have hsq := sq_sub_sq_pos_of_mem_domainA h
    field_simp [hadd_pos.ne', hsub_pos.ne', hμ.ne', hsq.ne']
    ring
  refine hgrad_raw.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_domainAE2.mem_nhds hz_mem] with w hw
  rw [grandCanonicalFreeEnergy_of_mem hw, EReal.toReal_coe]

theorem differentiableAt_grandCanonicalFreeEnergy {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ domainAE2) :
    DifferentiableAt ℝ (fun w ↦ (grandCanonicalFreeEnergy w).toReal) z := by
  have hz_eq : z = prodToE2 (z 0, z 1) := by ext i; fin_cases i <;> simp
  rw [hz_eq]
  exact (hasGradientAt_grandCanonicalFreeEnergy (mem_domainAE2_iff.mp hz)).differentiableAt

theorem gradient_grandCanonicalFreeEnergy {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) (prodToE2 (β, μ)) =
      prodToE2 (2 * β / (μ ^ 2 - β ^ 2), -(μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))) :=
  (hasGradientAt_grandCanonicalFreeEnergy h).gradient

private lemma effDom_grandCanonicalFreeEnergy :
    {z : EuclideanSpace ℝ (Fin 2) | grandCanonicalFreeEnergy z ≠ ⊤} = domainAE2 := by
  ext z; by_cases hz : z ∈ domainAE2 <;> simp [hz]

private lemma tendsto_half_inv_add_atTop {a b : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) (hle : l ≤ 0) (ha_pos : ∀ k, 0 < a k) (hb_pos : ∀ k, 0 < b k) :
    Tendsto (fun k ↦ (1 / 2 : ℝ) * ((a k)⁻¹ + (b k)⁻¹)) atTop atTop := by
  have h0 : l = 0 := le_antisymm hle (ge_of_tendsto ha (Eventually.of_forall fun k ↦ (ha_pos k).le))
  rw [h0] at ha
  have h_nhds : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha (Eventually.of_forall ha_pos)
  refine tendsto_atTop_mono (fun k ↦ ?_)
    ((tendsto_inv_nhdsGT_zero.comp h_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  dsimp only [Function.comp_def]
  linarith [inv_pos.mpr (hb_pos k)]

/-- Classical Rockafellar essential smoothness of `grandCanonicalFreeEnergy`
(`main.tex:1199-1211`). -/
theorem isRockafellarEssentiallySmooth_grandCanonicalFreeEnergy :
    VariationalAnalysis.IsRockafellarEssentiallySmooth grandCanonicalFreeEnergy := by
  rw [VariationalAnalysis.isRockafellarEssentiallySmooth_iff, effDom_grandCanonicalFreeEnergy,
    isOpen_domainAE2.interior_eq]
  refine ⟨⟨prodToE2 (0, 1), by simp [mem_domainAE2_iff, mem_domainA_iff]⟩,
    fun z hz ↦ differentiableAt_grandCanonicalFreeEnergy hz, fun x hx u hu hlim ↦ ?_⟩
  have hnorm_ge : ∀ w ∈ domainAE2,
      (1 / 2 : ℝ) * ((w 1 + w 0)⁻¹ + (w 1 - w 0)⁻¹) ≤
        ‖gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w‖ := fun w hw ↦ by
    have hw_eq : w = prodToE2 (w 0, w 1) := by ext i; fin_cases i <;> simp
    have hwA := mem_domainAE2_iff.mp hw
    have ha := add_pos_of_mem_domainA hwA
    have hb := sub_pos_of_mem_domainA hwA
    have hμ := pos_snd_of_mem_domainA hwA
    have hsq := sq_sub_sq_pos_of_mem_domainA hwA
    have hgrad : gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w =
        prodToE2 (2 * w 0 / (w 1 ^ 2 - w 0 ^ 2),
          -(w 1 ^ 2 + w 0 ^ 2) / (w 1 * (w 1 ^ 2 - w 0 ^ 2))) := by
      conv_lhs => rw [hw_eq]
      exact gradient_grandCanonicalFreeEnergy hwA
    have hcomp1 : |gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w 1| =
        (w 1 ^ 2 + w 0 ^ 2) / (w 1 * (w 1 ^ 2 - w 0 ^ 2)) := by
      rw [hgrad, prodToE2_apply_one, abs_div, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (mul_pos hμ hsq)]
    have hle_norm : |gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w 1| ≤
        ‖gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w‖ :=
      PiLp.norm_apply_le (gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) w) (1 : Fin 2)
    refine le_trans ?_ (hcomp1 ▸ hle_norm)
    have hdiff_sq : (w 1 ^ 2 + w 0 ^ 2) / (w 1 * (w 1 ^ 2 - w 0 ^ 2)) -
        (1 / 2 : ℝ) * ((w 1 + w 0)⁻¹ + (w 1 - w 0)⁻¹) =
        w 0 ^ 2 / (w 1 * (w 1 ^ 2 - w 0 ^ 2)) := by
      field_simp [ha.ne', hb.ne', hμ.ne', hsq.ne']
      ring
    linarith [show 0 ≤ w 0 ^ 2 / (w 1 * (w 1 ^ 2 - w 0 ^ 2)) by positivity, hdiff_sq]
  have hx_not : x ∉ domainAE2 := by
    have hfr := hx.2
    rwa [isOpen_domainAE2.interior_eq] at hfr
  rw [mem_domainAE2_iff, mem_domainA_iff_add_sub, not_and_or, not_lt, not_lt] at hx_not
  have h1_cont : Tendsto (fun k ↦ u k 1 + u k 0) atTop (𝓝 (x 1 + x 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hlim).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hlim)
  have h2_cont : Tendsto (fun k ↦ u k 1 - u k 0) atTop (𝓝 (x 1 - x 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hlim).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hlim)
  have h1_pos : ∀ k, 0 < u k 1 + u k 0 := fun k ↦
    add_pos_of_mem_domainA (mem_domainAE2_iff.mp (hu k))
  have h2_pos : ∀ k, 0 < u k 1 - u k 0 := fun k ↦
    sub_pos_of_mem_domainA (mem_domainAE2_iff.mp (hu k))
  have hinv_top : Tendsto (fun k ↦ (1 / 2 : ℝ) * ((u k 1 + u k 0)⁻¹ + (u k 1 - u k 0)⁻¹))
      atTop atTop := by
    rcases hx_not with hle1 | hle2
    · exact tendsto_half_inv_add_atTop h1_cont hle1 h1_pos h2_pos
    · simpa only [add_comm] using tendsto_half_inv_add_atTop h2_cont hle2 h2_pos h1_pos
  exact tendsto_atTop_mono (fun k ↦ hnorm_ge (u k) (hu k)) hinv_top

/-- Essential smoothness of `grandCanonicalFreeEnergy`. -/
theorem isEssentiallySmooth_grandCanonicalFreeEnergy :
    VariationalAnalysis.IsEssentiallySmooth grandCanonicalFreeEnergy :=
  isRockafellarEssentiallySmooth_grandCanonicalFreeEnergy.isEssentiallySmooth
    inGamma0_grandCanonicalFreeEnergy

/-- Essential strict convexity of `grandCanonicalFreeEnergy`. -/
theorem isEssentiallyStrictlyConvex_grandCanonicalFreeEnergy :
    VariationalAnalysis.IsEssentiallyStrictlyConvex grandCanonicalFreeEnergy := by
  have hG0 := inGamma0_grandCanonicalFreeEnergy
  rw [hG0.isEssentiallyStrictlyConvex_iff_isSetStrictlyMonotone_subdifferential,
    hG0.isSetStrictlyMonotone_subdifferential_iff_forall_strictConvexOn]
  intro s hs hsub
  have hs_dom : s ⊆ domainAE2 := fun z hz ↦ by
    by_contra hnot
    obtain ⟨w, hw⟩ := hsub hz
    have hnot_int :
        z ∉ interior {u : EuclideanSpace ℝ (Fin 2) | grandCanonicalFreeEnergy u ≠ ⊤} := by
      rwa [effDom_grandCanonicalFreeEnergy, isOpen_domainAE2.interior_eq]
    have hRS := isRockafellarEssentiallySmooth_grandCanonicalFreeEnergy
    rw [hRS.subdifferential_eq_empty_of_notMem_interior hG0 hnot_int] at hw
    exact hw
  exact ⟨hs, fun x hx y hy hxy a b ha hb hab ↦
    strictConvexOn_grandCanonicalFreeEnergy.2 (hs_dom hx) (hs_dom hy) hxy ha hb hab⟩

/-- `grandCanonicalFreeEnergy` is a Legendre function
(`thm:free energy properties`, `main.tex:372`). -/
theorem isLegendre_grandCanonicalFreeEnergy :
    VariationalAnalysis.IsLegendre grandCanonicalFreeEnergy :=
  ⟨isEssentiallySmooth_grandCanonicalFreeEnergy,
    isEssentiallyStrictlyConvex_grandCanonicalFreeEnergy⟩

/-- Singularity-free inverse parameter `β(m, ρ)` (`main.tex:382`, smoothly extended to `m = 0`). -/
noncomputable def betaOpt (m ρ : ℝ) : ℝ :=
  -m / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2)))

theorem betaOpt_def :
    betaOpt = fun m ρ ↦ -m / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2))) :=
  by rfl

@[simp]
theorem betaOpt_apply (m ρ : ℝ) :
    betaOpt m ρ = -m / (Real.sqrt (ρ ^ 2 - m ^ 2) * (ρ + Real.sqrt (ρ ^ 2 - m ^ 2))) := by rfl

/-- Inverse parameter `μ(m, ρ) = 1 / √(ρ^2 - m^2)` (`main.tex:382`). -/
noncomputable def muOpt (m ρ : ℝ) : ℝ :=
  1 / Real.sqrt (ρ ^ 2 - m ^ 2)

theorem muOpt_def :
    muOpt = fun m ρ ↦ 1 / Real.sqrt (ρ ^ 2 - m ^ 2) := by rfl

@[simp]
theorem muOpt_apply (m ρ : ℝ) :
    muOpt m ρ = (Real.sqrt (ρ ^ 2 - m ^ 2))⁻¹ := by
  rw [muOpt_def]; dsimp only; rw [one_div]

/-- For `m ≠ 0`, `betaOpt m ρ` matches `-ρ / (m * √(ρ^2 - m^2)) + 1 / m` (`main.tex:382`). -/
theorem betaOpt_eq_of_ne_zero {m ρ : ℝ} (h : (m, ρ) ∈ domainA) (hm : m ≠ 0) :
    betaOpt m ρ = -ρ / (m * Real.sqrt (ρ ^ 2 - m ^ 2)) + 1 / m := by
  have hsq_pos := sq_sub_sq_pos_of_mem_domainA h
  have hs_pos : 0 < Real.sqrt (ρ ^ 2 - m ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hsum_pos : 0 < ρ + Real.sqrt (ρ ^ 2 - m ^ 2) :=
    add_pos (pos_snd_of_mem_domainA h) hs_pos
  have hs2 : Real.sqrt (ρ ^ 2 - m ^ 2) ^ 2 = ρ ^ 2 - m ^ 2 := Real.sq_sqrt hsq_pos.le
  rw [betaOpt_apply]
  field_simp [hm, hs_pos.ne', hsum_pos.ne']
  nlinarith [hs2]

private lemma betaOpt_muOpt_uv {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    let u := Real.sqrt ((ρ + m) / 2)
    let v := Real.sqrt ((ρ - m) / 2)
    0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = ρ ∧ u ^ 2 - v ^ 2 = m ∧
      Real.sqrt (ρ ^ 2 - m ^ 2) = 2 * u * v ∧
      betaOpt m ρ = (v - u) / (2 * u * v * (u + v)) ∧
      muOpt m ρ = 1 / (2 * u * v) ∧
      muOpt m ρ + betaOpt m ρ = 1 / (u * (u + v)) ∧
      muOpt m ρ - betaOpt m ρ = 1 / (v * (u + v)) := by
  intro u v
  have ha : 0 < (ρ + m) / 2 := pos_add_div_two_of_mem_domainA h
  have hb : 0 < (ρ - m) / 2 := pos_sub_div_two_of_mem_domainA h
  have hu : 0 < u := Real.sqrt_pos.mpr ha
  have hv : 0 < v := Real.sqrt_pos.mpr hb
  have hu2 : u ^ 2 = (ρ + m) / 2 := Real.sq_sqrt ha.le
  have hv2 : v ^ 2 = (ρ - m) / 2 := Real.sq_sqrt hb.le
  have hρ : u ^ 2 + v ^ 2 = ρ := by linarith
  have hm : u ^ 2 - v ^ 2 = m := by linarith
  have hs : Real.sqrt (ρ ^ 2 - m ^ 2) = 2 * u * v := by
    rw [show ρ ^ 2 - m ^ 2 = (2 * u * v) ^ 2 by rw [← hρ, ← hm]; ring]
    exact Real.sqrt_sq (by positivity)
  have hβ : betaOpt m ρ = (v - u) / (2 * u * v * (u + v)) := by
    rw [betaOpt_apply, hs, ← hρ, ← hm,
      show u ^ 2 + v ^ 2 + 2 * u * v = (u + v) ^ 2 by ring,
      show -(u ^ 2 - v ^ 2) = (v - u) * (u + v) by ring]
    field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']
  have hμ : muOpt m ρ = 1 / (2 * u * v) := by rw [muOpt_apply, hs, one_div]
  have hadd : muOpt m ρ + betaOpt m ρ = 1 / (u * (u + v)) := by
    rw [hμ, hβ]; field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring
  have hsub : muOpt m ρ - betaOpt m ρ = 1 / (v * (u + v)) := by
    rw [hμ, hβ]; field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring
  exact ⟨hu, hv, hρ, hm, hs, hβ, hμ, hadd, hsub⟩

/-- `(betaOpt m ρ, muOpt m ρ)` maps `domainA` into `domainA`. -/
theorem mem_domainA_betaOpt_muOpt {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    (betaOpt m ρ, muOpt m ρ) ∈ domainA := by
  obtain ⟨hu, hv, _, _, _, _, _, hadd, hsub⟩ := betaOpt_muOpt_uv h
  rw [mem_domainA_iff_add_sub, hadd, hsub]
  exact ⟨one_div_pos.mpr (mul_pos hu (add_pos hu hv)), one_div_pos.mpr (mul_pos hv (add_pos hu hv))⟩

/-- `-∇f(betaOpt m ρ, muOpt m ρ) = (m, ρ)` on `domainA` (`main.tex:375, 1256`). -/
theorem neg_gradient_freeEnergy_betaOpt_muOpt {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    -gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal)
        (prodToE2 (betaOpt m ρ, muOpt m ρ)) = prodToE2 (m, ρ) := by
  obtain ⟨hu, hv, hρ, hm, _, hβ, hμ, _, _⟩ := betaOpt_muOpt_uv h
  have hmem := mem_domainA_betaOpt_muOpt h
  generalize Real.sqrt ((ρ + m) / 2) = u at hu hρ hm hβ hμ
  generalize Real.sqrt ((ρ - m) / 2) = v at hv hρ hm hβ hμ
  rw [gradient_grandCanonicalFreeEnergy hmem, ← map_neg]
  congr 1
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg]
  · rw [hβ, hμ, ← hm]
    have hsq : (1 / (2 * u * v)) ^ 2 - ((v - u) / (2 * u * v * (u + v))) ^ 2 =
        1 / (u * v * (u + v) ^ 2) := by
      field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring
    rw [hsq]; field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring
  · rw [hβ, hμ, ← hρ]
    have hsq : 1 / (2 * u * v) *
        ((1 / (2 * u * v)) ^ 2 - ((v - u) / (2 * u * v * (u + v))) ^ 2) =
        1 / (2 * u ^ 2 * v ^ 2 * (u + v) ^ 2) := by
      field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring
    rw [hsq]; field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']; ring

/-- The negative gradient `-∇f` maps `domainAE2` into `domainAE2`. -/
theorem mem_domainA_neg_gradient_freeEnergy {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    (-(2 * β) / (μ ^ 2 - β ^ 2), (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))) ∈ domainA := by
  have h1 := add_pos_of_mem_domainA h
  have h2 := sub_pos_of_mem_domainA h
  have hμ := pos_snd_of_mem_domainA h
  have hsq := sq_sub_sq_pos_of_mem_domainA h
  rw [mem_domainA_iff_add_sub]
  have ha : (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) + -(2 * β) / (μ ^ 2 - β ^ 2) =
      (μ - β) / (μ * (μ + β)) := by
    field_simp [h1.ne', h2.ne', hμ.ne', hsq.ne']; ring
  have hb : (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) - -(2 * β) / (μ ^ 2 - β ^ 2) =
      (μ + β) / (μ * (μ - β)) := by
    field_simp [h1.ne', h2.ne', hμ.ne', hsq.ne']; ring
  rw [ha, hb]
  exact ⟨div_pos h2 (mul_pos hμ h1), div_pos h1 (mul_pos hμ h2)⟩

/-- Left-inverse identity: for `(β, μ) ∈ domainA`, `(betaOpt, muOpt)` inverts `-∇f(β, μ)`. -/
theorem betaOpt_muOpt_left_inv {β μ : ℝ} (h : (β, μ) ∈ domainA) :
    let m := -(2 * β) / (μ ^ 2 - β ^ 2)
    let ρ := (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))
    betaOpt m ρ = β ∧ muOpt m ρ = μ := by
  intro m ρ
  have hμ := pos_snd_of_mem_domainA h
  have hsq := sq_sub_sq_pos_of_mem_domainA h
  have hdiff_sq : ρ ^ 2 - m ^ 2 = (μ⁻¹) ^ 2 := by
    dsimp [m, ρ]; field_simp [hμ.ne', hsq.ne']; ring
  have hs : Real.sqrt (ρ ^ 2 - m ^ 2) = μ⁻¹ := by
    rw [hdiff_sq, Real.sqrt_sq (inv_pos.mpr hμ).le]
  refine ⟨?_, by rw [muOpt_apply, hs, inv_inv]⟩
  rw [betaOpt_apply, hs]
  dsimp [m, ρ]
  have hsum_ne : (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) + μ⁻¹ ≠ 0 := by
    rw [show (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2)) + μ⁻¹ = 2 * μ / (μ ^ 2 - β ^ 2) by
      field_simp [hμ.ne', hsq.ne']; ring]
    exact div_ne_zero (by linarith) hsq.ne'
  field_simp [hμ.ne', hsq.ne', hsum_ne]; ring

private lemma neg_prodToE2_grad (β μ : ℝ) :
    -prodToE2 (2 * β / (μ ^ 2 - β ^ 2), -(μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))) =
      prodToE2 (-(2 * β) / (μ ^ 2 - β ^ 2), (μ ^ 2 + β ^ 2) / (μ * (μ ^ 2 - β ^ 2))) := by
  rw [← map_neg]; congr 1
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> ring

/-- `-∇f` maps `domainAE2` bijectively onto `domainAE2` (`main.tex:375, 1240`). -/
theorem image_neg_gradient_grandCanonicalFreeEnergy :
    (fun z ↦ -gradient (fun w ↦ (grandCanonicalFreeEnergy w).toReal) z) '' domainAE2 =
      domainAE2 := by
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzA := mem_domainAE2_iff.mp hz
    have hz_eq : z = prodToE2 (z 0, z 1) := by ext i; fin_cases i <;> simp
    rw [hz_eq, gradient_grandCanonicalFreeEnergy hzA, neg_prodToE2_grad, mem_domainAE2_iff,
      prodToE2_apply_zero, prodToE2_apply_one]
    exact mem_domainA_neg_gradient_freeEnergy hzA
  · intro hy
    have hyA := mem_domainAE2_iff.mp hy
    have hy_eq : y = prodToE2 (y 0, y 1) := by ext i; fin_cases i <;> simp
    refine ⟨prodToE2 (betaOpt (y 0) (y 1), muOpt (y 0) (y 1)),
      mem_domainAE2_iff.mpr (by rw [prodToE2_apply_zero, prodToE2_apply_one]
                                exact mem_domainA_betaOpt_muOpt hyA), ?_⟩
    rw [neg_gradient_freeEnergy_betaOpt_muOpt hyA, ← hy_eq]

/-- Grand canonical parameter matching (`main.tex:207`): under `grandCanonicalSingle`,
the expectations of `φ` and `|φ|` equal `m` and `ρ`. -/
theorem grandCanonical_param_matching {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    (∫ φ : ℝ, φ ∂(grandCanonicalSingle (betaOpt m ρ) (muOpt m ρ)) = m) ∧
      (∫ φ : ℝ, |φ| ∂(grandCanonicalSingle (betaOpt m ρ) (muOpt m ρ)) = ρ) := by
  have hmem := mem_domainA_betaOpt_muOpt h
  have hgrad := neg_gradient_freeEnergy_betaOpt_muOpt h
  rw [gradient_grandCanonicalFreeEnergy hmem, neg_prodToE2_grad] at hgrad
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad
  simp only [prodToE2_apply_zero, prodToE2_apply_one] at h0 h1
  exact ⟨by rw [integral_id_grandCanonicalSingle hmem]; exact h0,
    by rw [integral_abs_grandCanonicalSingle hmem]; exact h1⟩

private lemma grandCanonicalZ_betaOpt_muOpt {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    grandCanonicalZ (betaOpt m ρ) (muOpt m ρ) =
      (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, hadd, hsub⟩ := betaOpt_muOpt_uv h
  rw [grandCanonicalZ_apply, hadd, hsub, one_div, inv_inv, one_div, inv_inv]
  ring

private lemma linear_pair_betaOpt_muOpt {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    betaOpt m ρ * m + muOpt m ρ * ρ = 1 := by
  obtain ⟨hu, hv, hρ, hm, _, hβ, hμ, _, _⟩ := betaOpt_muOpt_uv h
  generalize Real.sqrt ((ρ + m) / 2) = u at hu hρ hm hβ hμ
  generalize Real.sqrt ((ρ - m) / 2) = v at hv hρ hm hβ hμ
  rw [hβ, hμ, ← hρ, ← hm]
  field_simp [hu.ne', hv.ne', (add_pos hu hv).ne']
  ring

/-- Fenchel conjugate of `grandCanonicalFreeEnergy` on `domainA` (`main.tex:377-379`). -/
theorem fenchelConjugate_grandCanonicalFreeEnergy_eq {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) =
      -((1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2)) : EReal) := by
  let x₀ := prodToE2 (betaOpt m ρ, muOpt m ρ)
  have hmem := mem_domainA_betaOpt_muOpt h
  have hx₀ : x₀ ∈ domainAE2 :=
    mem_domainAE2_iff.mpr (by rw [prodToE2_apply_zero, prodToE2_apply_one]; exact hmem)
  have hgrad := neg_gradient_freeEnergy_betaOpt_muOpt h
  have hgrad' :
      HasGradientAt (fun z ↦ (grandCanonicalFreeEnergy z).toReal) (-prodToE2 (m, ρ)) x₀ := by
    rw [show -prodToE2 (m, ρ) = gradient (fun z ↦ (grandCanonicalFreeEnergy z).toReal) x₀ by
      rw [← hgrad, neg_neg]]
    exact (differentiableAt_grandCanonicalFreeEnergy hx₀).hasGradientAt
  have hsub : -prodToE2 (m, ρ) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) grandCanonicalFreeEnergy x₀ := by
    refine TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ (EuclideanSpace ℝ (Fin 2)))
      inGamma0_grandCanonicalFreeEnergy.convex_epigraph
      inGamma0_grandCanonicalFreeEnergy.ne_bot
      (by rw [grandCanonicalFreeEnergy_prodToE2 hmem]; exact EReal.coe_ne_top _)
      hgrad'.hasFDerivAt fun v ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply]
    exact real_inner_comm _ _
  rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) hsub,
    innerₗ_apply_apply, inner_neg_right, inner_prodToE2, prodToE2_apply_zero, prodToE2_apply_one,
    grandCanonicalFreeEnergy_prodToE2 hmem,
    grandCanonicalZ_betaOpt_muOpt h, linear_pair_betaOpt_muOpt h, ← EReal.coe_sub,
    show -(1 : ℝ) - Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2) =
      -(1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2)) by ring,
    EReal.coe_neg, EReal.coe_add, EReal.coe_one]

/-- Exact variational infimum representation of `limitEntropy` (`main.tex:377-379`). -/
theorem sInf_freeEnergy_add_linear_eq {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    sInf {r : ℝ | ∃ β μ, (β, μ) ∈ domainA ∧
        r = β * m + μ * ρ + Real.log (grandCanonicalZ β μ)} =
      1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2) := by
  let S : Set ℝ := {r : ℝ | ∃ β μ, (β, μ) ∈ domainA ∧
    r = β * m + μ * ρ + Real.log (grandCanonicalZ β μ)}
  let val : ℝ := 1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2)
  have hmem_val : val ∈ S :=
    ⟨betaOpt m ρ, muOpt m ρ, mem_domainA_betaOpt_muOpt h,
      by rw [grandCanonicalZ_betaOpt_muOpt h, linear_pair_betaOpt_muOpt h]⟩
  have hlb : ∀ r ∈ S, val ≤ r := by
    rintro r ⟨β, μ, hA, rfl⟩
    have hconj := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (prodToE2 (β, μ)) (-prodToE2 (m, ρ))
    rw [fenchelConjugate_grandCanonicalFreeEnergy_eq h, innerₗ_apply_apply, inner_neg_right,
      inner_prodToE2, prodToE2_apply_zero, prodToE2_apply_one,
      grandCanonicalFreeEnergy_prodToE2 hA, ← EReal.coe_sub, ← EReal.coe_one, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_le_coe_iff] at hconj
    linarith
  exact le_antisymm (csInf_le ⟨val, hlb⟩ hmem_val) (le_csInf ⟨val, hmem_val⟩ hlb)

private lemma one_add_log_le_mul_add_log_inv_add {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) :
    1 + Real.log ρ ≤ a * ρ + Real.log (a⁻¹ + b⁻¹) := by
  have hlogZ : -Real.log a ≤ Real.log (a⁻¹ + b⁻¹) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr ha) (le_add_of_nonneg_right (inv_pos.mpr hb).le)
  have hlog1 := Real.log_le_sub_one_of_pos (mul_pos ha hρ)
  rw [Real.log_mul ha.ne' hρ.ne'] at hlog1
  linarith

private lemma fenchelConjugate_lower_of_mem {m ρ β μ : ℝ} (hA : (β, μ) ∈ domainA) :
    ((-(β * m + μ * ρ) - Real.log (grandCanonicalZ β μ) : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) := by
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
    grandCanonicalFreeEnergy (prodToE2 (β, μ)) (-prodToE2 (m, ρ))
  rw [innerₗ_apply_apply, inner_neg_right, inner_prodToE2, prodToE2_apply_zero,
    prodToE2_apply_one, grandCanonicalFreeEnergy_prodToE2 hA, ← EReal.coe_sub] at hsub
  exact hsub

/-- Boundary extension of `fenchelConjugate grandCanonicalFreeEnergy` on `domainABoundary`
(`|m| = ρ`, `0 < ρ`). -/
theorem fenchelConjugate_grandCanonicalFreeEnergy_boundary {m ρ : ℝ}
    (h : (m, ρ) ∈ domainABoundary) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) =
      -((1 + Real.log ρ : ℝ) : EReal) := by
  have hρ : 0 < ρ := (mem_domainABoundary_iff.mp h).1
  have hm : |m| = ρ := (mem_domainABoundary_iff.mp h).2
  have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) ≤ -((1 + Real.log ρ : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2))) fun z ↦ ?_
    by_cases hz : z ∈ domainAE2
    · have hzA := mem_domainAE2_iff.mp hz
      have hu : 0 < z 1 + z 0 := add_pos_of_mem_domainA hzA
      have hv : 0 < z 1 - z 0 := sub_pos_of_mem_domainA hzA
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, inner_prodToE2,
        grandCanonicalFreeEnergy_of_mem hz, ← EReal.coe_sub, ← EReal.coe_neg,
        EReal.coe_le_coe_iff, grandCanonicalZ_apply]
      rcases eq_or_eq_neg_of_abs_eq hm with hm_eq | hm_eq
      · rw [hm_eq]
        linarith [one_add_log_le_mul_add_log_inv_add hu hv hρ,
          show ρ * z 0 + ρ * z 1 = (z 1 + z 0) * ρ by ring]
      · rw [hm_eq, add_comm (z 1 + z 0)⁻¹ (z 1 - z 0)⁻¹]
        linarith [one_add_log_le_mul_add_log_inv_add hv hu hρ,
          show (-ρ) * z 0 + ρ * z 1 = (z 1 - z 0) * ρ by ring]
    · rw [grandCanonicalFreeEnergy_of_notMem hz, EReal.sub_top]
      exact bot_le
  refine le_antisymm hle ?_
  have hge_seq : ∀ k : ℕ, -((1 + Real.log (ρ + ((k : ℝ) + 1)⁻¹) : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
    rcases eq_or_eq_neg_of_abs_eq hm with rfl | rfl
    · let βk := (m⁻¹ - ((k : ℝ) + 1)) / 2
      let μk := (m⁻¹ + ((k : ℝ) + 1)) / 2
      have hA : (βk, μk) ∈ domainA := mem_domainA_iff_add_sub.mpr
        ⟨by dsimp [βk, μk]; linarith [inv_pos.mpr hρ], by dsimp [βk, μk]; linarith⟩
      have hsub := fenchelConjugate_lower_of_mem (m := m) (ρ := m) hA
      have heq : -(βk * m + μk * m) - Real.log (grandCanonicalZ βk μk) =
          -(1 + Real.log (m + ((k : ℝ) + 1)⁻¹)) := by
        rw [grandCanonicalZ_apply, show μk + βk = m⁻¹ by dsimp [βk, μk]; ring,
          show μk - βk = (k : ℝ) + 1 by dsimp [βk, μk]; ring, inv_inv,
          show βk * m + μk * m = m⁻¹ * m by dsimp [βk, μk]; ring, inv_mul_cancel₀ hρ.ne']
        ring
      rwa [heq, EReal.coe_neg] at hsub
    · let βk := (((k : ℝ) + 1) - ρ⁻¹) / 2
      let μk := (((k : ℝ) + 1) + ρ⁻¹) / 2
      have hA : (βk, μk) ∈ domainA := mem_domainA_iff_add_sub.mpr
        ⟨by dsimp [βk, μk]; linarith, by dsimp [βk, μk]; linarith [inv_pos.mpr hρ]⟩
      have hsub := fenchelConjugate_lower_of_mem (m := -ρ) (ρ := ρ) hA
      have heq : -(βk * (-ρ) + μk * ρ) - Real.log (grandCanonicalZ βk μk) =
          -(1 + Real.log (ρ + ((k : ℝ) + 1)⁻¹)) := by
        rw [grandCanonicalZ_apply, show μk + βk = (k : ℝ) + 1 by dsimp [βk, μk]; ring,
          show μk - βk = ρ⁻¹ by dsimp [βk, μk]; ring, inv_inv, add_comm (((k : ℝ) + 1)⁻¹) ρ,
          show βk * (-ρ) + μk * ρ = ρ⁻¹ * ρ by dsimp [βk, μk]; ring, inv_mul_cancel₀ hρ.ne']
        ring
      rwa [heq, EReal.coe_neg] at hsub
  have htend : Tendsto (fun k : ℕ ↦ -((1 + Real.log (ρ + ((k : ℝ) + 1)⁻¹) : ℝ) : EReal))
      atTop (𝓝 (-((1 + Real.log ρ : ℝ) : EReal))) := by
    have hinv1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlog_t : Tendsto (fun k : ℕ ↦ -(1 + Real.log (ρ + ((k : ℝ) + 1)⁻¹))) atTop
        (𝓝 (-(1 + Real.log ρ))) :=
      (tendsto_const_nhds.add ((Real.continuousAt_log hρ.ne').tendsto.comp
        (by simpa using tendsto_const_nhds.add hinv1))).neg
    simpa only [Function.comp_def, EReal.coe_neg] using
      continuous_coe_real_ereal.continuousAt.tendsto.comp hlog_t
  exact le_of_tendsto htend (Eventually.of_forall hge_seq)

private lemma exists_large_of_neg_lin {a b C : ℝ} (ha : a < 0) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ C < -(u * a + v * b) / 2 - Real.log (u⁻¹ + v⁻¹) := by
  let δ : ℝ := -a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let u : ℝ := max 1 ((2 * (C + Real.log 2 + 1) + b) / δ)
  have hu1 : 1 ≤ u := le_max_left _ _
  refine ⟨u, 1, lt_of_lt_of_le zero_lt_one hu1, zero_lt_one, ?_⟩
  have hlog : Real.log (u⁻¹ + (1 : ℝ)⁻¹) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by rw [inv_one]; linarith [inv_le_one_of_one_le₀ hu1])
  have huδ : 2 * (C + Real.log 2 + 1) + b ≤ u * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  rw [show -(u * a + 1 * b) / 2 = (u * δ - b) / 2 by dsimp [δ]; ring]
  linarith

private lemma fenchelConjugate_gt_of_uv {m ρ u v C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlt : C < -(u * (ρ + m) + v * (ρ - m)) / 2 - Real.log (u⁻¹ + v⁻¹)) :
    (C : EReal) < TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) := by
  let β := (u - v) / 2
  let μ := (u + v) / 2
  have hA : (β, μ) ∈ domainA := mem_domainA_iff_add_sub.mpr
    ⟨by dsimp [β, μ]; linarith, by dsimp [β, μ]; linarith⟩
  have hlt' : C < -(β * m + μ * ρ) - Real.log (grandCanonicalZ β μ) := by
    rw [grandCanonicalZ_apply, show μ + β = u by dsimp [β, μ]; ring,
      show μ - β = v by dsimp [β, μ]; ring,
      show -(β * m + μ * ρ) = -(u * (ρ + m) + v * (ρ - m)) / 2 by dsimp [β, μ]; ring]
    exact hlt
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt') (fenchelConjugate_lower_of_mem hA)

/-- Outside `domainAClosureNZ`,
`fenchelConjugate grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) = ⊤`. -/
theorem fenchelConjugate_grandCanonicalFreeEnergy_outside {m ρ : ℝ}
    (h : (m, ρ) ∉ domainAClosureNZ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) = ⊤ := by
  rw [mem_domainAClosureNZ_iff, not_and_or, not_lt, not_le] at h
  have hall : ∀ C : ℝ, (C : EReal) <
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) := fun C ↦ by
    by_cases h1 : ρ + m < 0
    · obtain ⟨u, v, hu, hv, hlt⟩ := exists_large_of_neg_lin (b := ρ - m) (C := C) h1
      exact fenchelConjugate_gt_of_uv hu hv hlt
    · by_cases h2 : ρ - m < 0
      · obtain ⟨v, u, hv, hu, hlt⟩ := exists_large_of_neg_lin (b := ρ + m) (C := C) h2
        exact fenchelConjugate_gt_of_uv hu hv (by
          rwa [add_comm u⁻¹ v⁻¹, add_comm (u * (ρ + m)) (v * (ρ - m))])
      · push Not at h1 h2
        have hρ0 : ρ = 0 ∧ m = 0 := by
          rcases h with hρ | hm
          · exact ⟨by linarith, by linarith⟩
          · exfalso; rcases lt_abs.mp hm with hlt1 | hlt2 <;> linarith
        rcases hρ0 with ⟨rfl, rfl⟩
        let t : ℝ := 2 * Real.exp (C + 1)
        have ht : 0 < t := by positivity
        have hA : (0, t) ∈ domainA := mem_domainA_iff_add_sub.mpr ⟨by linarith, by linarith⟩
        have hZeq : grandCanonicalZ 0 t = (Real.exp (C + 1))⁻¹ := by
          rw [grandCanonicalZ_apply, add_zero, sub_zero]; dsimp [t]
          field_simp [(Real.exp_pos (C + 1)).ne']; ring
        have hlt : C < -(0 * (0 : ℝ) + t * 0) - Real.log (grandCanonicalZ 0 t) := by
          rw [hZeq, Real.log_inv, Real.log_exp]; linarith
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) (fenchelConjugate_lower_of_mem hA)
  generalize hF : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
      grandCanonicalFreeEnergy (-prodToE2 (m, ρ)) = F at hall ⊢
  induction F with
  | bot => exact absurd (hall 0) not_lt_bot
  | coe r => exact absurd (hall r) (lt_irrefl _)
  | top => rfl

end LegendreAndInverse

end Papers.arxiv_2310_02899
