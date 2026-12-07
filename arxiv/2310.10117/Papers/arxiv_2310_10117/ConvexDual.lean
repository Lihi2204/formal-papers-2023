module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2310_10117.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Duality, Extended Lagrangian Calculus, and Maximal Monotonicity

Composite subdifferential calculus, partial subdifferentials of `extLagrangian`, KKT and strong
duality equivalences, merit and proximal augmented Lagrangian gradients and strong convexity, and
maximal monotonicity plus exact/inexact resolvent identities for `kktOperator` (`main.tex:189-206`,
`258-266`, `336`, `625-657`, `805-808`). Source discrepancies: none in this module.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ENNReal NNReal InnerProductSpace

section SubdiffCalculusBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma coe_add_ne_bot (r : ℝ) {x : EReal} (hx : x ≠ ⊥) : (r : EReal) + x ≠ ⊥ := by
  rcases eq_or_ne x ⊤ with rfl | htop; · simp
  rw [← EReal.coe_toReal htop hx, ← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma coe_add_ne_top (r : ℝ) {x : EReal} (hx : x ≠ ⊤) : (r : EReal) + x ≠ ⊤ := by
  rcases eq_or_ne x ⊥ with rfl | hbot; · simp
  rw [← EReal.coe_toReal hx hbot, ← EReal.coe_add]; exact EReal.coe_ne_top _

/-- Epigraphical convexity of `(u · : EReal)` from `ConvexOn ℝ Set.univ u`. -/
theorem convex_epigraph_coe {u : H → ℝ} (hu : ConvexOn ℝ Set.univ u) :
    Convex ℝ {p : H × ℝ | (u p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab; rw [Set.mem_ofPred, EReal.coe_le_coe_iff] at hp hq ⊢
  have hconv := hu.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hconv ⊢
  nlinarith

private lemma convex_epigraph_coe_add {h : H → EReal} {u : H → ℝ}
    (hh : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}) (hu : ConvexOn ℝ Set.univ u)
    (hh_bot : ∀ z : H, h z ≠ ⊥) :
    Convex ℝ {p : H × ℝ | (u p.1 : EReal) + h p.1 ≤ (p.2 : EReal)} := by
  have hne_top : ∀ {z : H} {r : ℝ}, (u z : EReal) + h z ≤ r → h z ≠ ⊤ := fun {z r} hle htop ↦
    EReal.coe_ne_top r (top_le_iff.1 (by rwa [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      at hle))
  intro p hp q hq a b ha hb hab; rw [Set.mem_ofPred] at hp hq ⊢
  have hp_top := hne_top hp; have hq_top := hne_top hq
  rw [← EReal.coe_toReal hp_top (hh_bot p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  rw [← EReal.coe_toReal hq_top (hh_bot q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
  have hcomb_h := hh (show (p.1, (h p.1).toReal) ∈ _ by
      rw [Set.mem_ofPred, EReal.coe_toReal hp_top (hh_bot p.1)])
    (show (q.1, (h q.1).toReal) ∈ _ by
      rw [Set.mem_ofPred, EReal.coe_toReal hq_top (hh_bot q.1)]) ha hb hab
  rw [Set.mem_ofPred] at hcomb_h; have hcomb_u := hu.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    at hcomb_h hcomb_u ⊢
  refine (add_le_add (EReal.coe_le_coe_iff.mpr hcomb_u) hcomb_h).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

/-- Global `0`-subgradient optimality characterization for `(u · : EReal) + h`. -/
theorem isMinOn_add_coe_iff_zero_mem_subdifferential {u : H → ℝ} {h : H → EReal}
    (hh_prop : VariationalAnalysis.IsProperPotential h) (x : H) :
    IsMinOn (fun z ↦ (u z : EReal) + h z) Set.univ x ↔
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal) + h z) x := by
  obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  exact (VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H)
    ⟨fun z ↦ coe_add_ne_bot (u z) (hh_prop.ne_bot z), ⟨x₀, coe_add_ne_top (u x₀) hx₀⟩⟩).symm

/-- Adding a convex function preserves strong convexity on the whole space. -/
theorem strongConvexOn_add_convexOn {σ : ℝ} {f g : H → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (hg : ConvexOn ℝ Set.univ g) :
    StrongConvexOn Set.univ σ (f + g) := by
  rw [strongConvexOn_iff_convex] at hf ⊢
  exact (hf.add hg).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Strong convexity of the quadratic term `(σ / 2) * ‖z - w₀‖ ^ 2` with modulus `σ`. -/
theorem strongConvexOn_half_mul_norm_sub_sq {σ : ℝ} (w₀ : H) :
    StrongConvexOn Set.univ σ (fun z : H ↦ (σ / 2) * ‖z - w₀‖ ^ 2) := by
  simpa only [zero_add, sub_zero, show 2 * (σ / 2) = σ by ring] using
    (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
      PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : H ↦ (0 : ℝ))
        Set.univ).strongConvexOn_add_mul_norm_sub_sq (μ := σ / 2) w₀

private lemma convexOn_of_strongConvexOn {σ : ℝ} {u : H → ℝ} (hσ : 0 ≤ σ)
    (hu : StrongConvexOn Set.univ σ u) : ConvexOn ℝ Set.univ u := by
  have hq : ConvexOn ℝ Set.univ (fun z : H ↦ (σ / 2) * ‖z‖ ^ 2) := by
    simpa only [zero_add, sub_zero] using
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
        PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : H ↦ (0 : ℝ))
          Set.univ).convexOn_add_mul_norm_sub_sq (μ := σ / 2) (by linarith) (0 : H)
  exact ((strongConvexOn_iff_convex.mp hu).add hq).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

end SubdiffCalculusBasic

section SubdiffCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_add_fun {f g : H → ℝ} {gf gg x : H}
    (hf : HasGradientAt f gf x) (hg : HasGradientAt g gg x) :
    HasGradientAt (fun z ↦ f z + g z) (gf + gg) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hf hg ⊢; convert hf.add hg using 1; ext v; simp

private lemma hasGradientAt_sub_fun {f g : H → ℝ} {gf gg x : H}
    (hf : HasGradientAt f gf x) (hg : HasGradientAt g gg x) :
    HasGradientAt (fun z ↦ f z - g z) (gf - gg) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hf hg ⊢; convert hf.sub hg using 1; ext v; simp

/-- Every `C^1` real-valued function on a Hilbert space admits its gradient everywhere. -/
theorem hasGradientAt_of_contDiff_one {u : H → ℝ} (hu : ContDiff ℝ 1 u) (x : H) :
    HasGradientAt u (gradient u x) x := (hu.differentiable one_ne_zero x).hasGradientAt

private lemma continuous_real_of_hasGradientAt {f : H → ℝ} {g : H → H}
    (hg : ∀ z : H, HasGradientAt f (g z) z) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)).continuousAt

/-- For convex differentiable `u : H → ℝ` with gradient `gu`, `∂u(x) = {gu x}`. -/
theorem subdifferential_coe_eq_singleton {u : H → ℝ} {gu : H → H}
    (hu : ConvexOn ℝ Set.univ u) (hgu : ∀ z : H, HasGradientAt u (gu z) z) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal)) x = {gu x} := by
  ext v; rw [mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
  have hlin_conv : ConvexOn ℝ Set.univ (fun z : H ↦ -⟪z, v⟫_ℝ) := ⟨convex_univ,
    fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]; linarith⟩
  have hconv_sub : ConvexOn ℝ Set.univ (fun z ↦ u z - ⟪z, v⟫_ℝ) :=
    (hu.add hlin_conv).congr fun _ _ ↦ by simp [sub_eq_add_neg]
  have hgrad_sub : ∀ z : H, HasGradientAt (fun y ↦ u y - ⟪y, v⟫_ℝ) (gu z - v) z := fun z ↦
    hasGradientAt_sub_fun (hgu z) (hasGradientAt_iff_hasFDerivAt_innerSL.mpr <| by
      rw [show (fun y : H ↦ ⟪y, v⟫_ℝ) = ⇑(innerSL ℝ v) from funext fun y ↦ real_inner_comm v y]
      exact (innerSL ℝ v).hasFDerivAt)
  rw [show (fun z ↦ u z - (innerₗ H z) v) = fun z ↦ u z - ⟪z, v⟫_ℝ from funext fun _ ↦ by simp,
    isMinOn_iff_gradient_eq_zero_of_convexOn hconv_sub hgrad_sub x, sub_eq_zero, eq_comm]

/-- Subdifferential sum rule `∂(u + h)(x) = {gu x + g | g ∈ ∂h(x)}` for convex smooth `u`. -/
theorem subdifferential_add_coe_eq {u : H → ℝ} {gu : H → H} {h : H → EReal}
    (hu : ConvexOn ℝ Set.univ u) (hgu : ∀ z : H, HasGradientAt u (gu z) z)
    (hh_bot : ∀ z : H, h z ≠ ⊥) (hh_dom : ∃ x₀ : H, h x₀ ≠ ⊤)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal) + h z) x =
      (fun v ↦ gu x + v) '' TauCeti.subdifferential (innerₗ H) h x := by
  obtain ⟨x₀, hx₀⟩ := hh_dom
  have hsum := TauCeti.subdifferential_innerₗ_add_eq hh_conv (convex_epigraph_coe hu) hh_bot
    (fun _ ↦ EReal.coe_ne_bot _) ⟨x₀, hx₀, EReal.coe_ne_top _, u x₀ + 1, by
      filter_upwards [(continuous_real_of_hasGradientAt hgu).continuousAt.eventually
        (gt_mem_nhds (by linarith : u x₀ < u x₀ + 1))] with w hw
        using EReal.coe_le_coe_iff.mpr hw.le⟩ x
  rw [show h + (fun z ↦ (u z : EReal)) = fun z ↦ (u z : EReal) + h z from
    funext fun _ ↦ add_comm _ _, subdifferential_coe_eq_singleton hu hgu x] at hsum
  rw [hsum]; ext v; simp [add_comm]

/-- Membership characterization for `∂((u · : EReal) + h)(x)` with convex differentiable `u`. -/
theorem mem_subdifferential_add_coe_iff {u : H → ℝ} {gu : H → H} {h : H → EReal}
    (hu : ConvexOn ℝ Set.univ u) (hgu : ∀ z : H, HasGradientAt u (gu z) z)
    (hh_bot : ∀ z : H, h z ≠ ⊥) (hh_dom : ∃ x₀ : H, h x₀ ≠ ⊤)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}) {x v : H} :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal) + h z) x ↔
      v - gu x ∈ TauCeti.subdifferential (innerₗ H) h x := by
  rw [subdifferential_add_coe_eq hu hgu hh_bot hh_dom hh_conv x]
  exact ⟨fun ⟨g, hg, heq⟩ ↦ by simpa [← heq] using hg,
    fun hv ↦ ⟨v - gu x, hv, add_sub_cancel _ _⟩⟩

/-- Strong monotonicity of subgradients of `(u · : EReal) + h` for `σ`-strongly convex `u`. -/
theorem strongConvexOn_inner_sub_add_mem_subdifferential {σ : ℝ} {u : H → ℝ} {gu : H → H}
    {h : H → EReal} (hσ : 0 ≤ σ) (hu : StrongConvexOn Set.univ σ u)
    (hgu : ∀ z : H, HasGradientAt u (gu z) z) (hh_bot : ∀ z : H, h z ≠ ⊥)
    (hh_dom : ∃ x₀ : H, h x₀ ≠ ⊤) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    {w₁ w₂ v₁ v₂ : H}
    (hv₁ : v₁ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal) + h z) w₁)
    (hv₂ : v₂ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (u z : EReal) + h z) w₂) :
    σ * ‖w₁ - w₂‖ ^ 2 ≤ ⟪v₁ - v₂, w₁ - w₂⟫_ℝ := by
  have hu_conv := convexOn_of_strongConvexOn hσ hu
  rw [mem_subdifferential_add_coe_iff hu_conv hgu hh_bot hh_dom hh_conv] at hv₁ hv₂
  have hmono := MonotoneOperator.isSetMonotone_subdifferential h hv₁ hv₂
  have hsc := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hgu z)).mp hu w₂ (mem_univ _) w₁ (mem_univ _)
  rw [real_inner_comm, show ⟪(v₁ - gu w₁) - (v₂ - gu w₂), w₁ - w₂⟫_ℝ =
    ⟪v₁ - v₂, w₁ - w₂⟫_ℝ - ⟪gu w₁ - gu w₂, w₁ - w₂⟫_ℝ by simp only [inner_sub_left]; ring] at hmono
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma lowerSemicontinuous_coe_add {h : H → EReal} {u : H → ℝ}
    (hlsc : LowerSemicontinuous h) (hu : Continuous u) (hh_bot : ∀ z : H, h z ≠ ⊥) :
    LowerSemicontinuous (fun z ↦ (u z : EReal) + h z) := by
  intro x r hr; change r < (u x : EReal) + h x at hr
  rcases eq_or_ne r ⊤ with rfl | hr_top; · exact absurd hr (not_lt_of_ge le_top)
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Filter.Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.mpr (coe_add_ne_bot _ (hh_bot y))
  have hr_eq : r = (r.toReal : EReal) := (EReal.coe_toReal hr_top hr_bot).symm
  obtain ⟨a, ha_gt, ha_lt_h⟩ : ∃ a : ℝ, r.toReal - u x < a ∧ (a : EReal) < h x := by
    rcases eq_or_ne (h x) ⊤ with hx_top | hx_top
    · exact ⟨r.toReal - u x + 1, by linarith, hx_top ▸ EReal.coe_lt_top _⟩
    · have hreal : r.toReal < u x + (h x).toReal := by
        rwa [hr_eq, ← EReal.coe_toReal hx_top (hh_bot x), ← EReal.coe_add, EReal.coe_lt_coe_iff]
          at hr
      refine ⟨((r.toReal - u x) + (h x).toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← EReal.coe_toReal hx_top (hh_bot x)]
      rw [EReal.coe_lt_coe_iff]; linarith
  filter_upwards [hlsc x a ha_lt_h,
      hu.continuousAt.eventually (lt_mem_nhds (by linarith : r.toReal - a < u x))] with y hy_h hy_u
  change r < (u y : EReal) + h y; rw [hr_eq]; rcases eq_or_ne (h y) ⊤ with hy_top | hy_top
  · rw [hy_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact EReal.coe_lt_top _
  · change (a : EReal) < h y at hy_h
    rw [← EReal.coe_toReal hy_top (hh_bot y), EReal.coe_lt_coe_iff] at hy_h
    rw [← EReal.coe_toReal hy_top (hh_bot y), ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

/-- Unique global minimizer of `(u · : EReal) + h` for `σ`-strongly convex (`0 < σ`) smooth `u`. -/
theorem existsUnique_isMinOn_add_strongConvexOn {σ : ℝ} {u : H → ℝ} {gu : H → H} {h : H → EReal}
    (hσ : 0 < σ) (hu : StrongConvexOn Set.univ σ u) (hgu : ∀ z : H, HasGradientAt u (gu z) z)
    (hh_prop : VariationalAnalysis.IsProperPotential h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)}) :
    ∃! wStar : H, IsMinOn (fun z ↦ (u z : EReal) + h z) Set.univ wStar := by
  let u₀ : H → ℝ := fun z ↦ u z - (σ / 2) * ‖z‖ ^ 2
  have hu₀_conv : ConvexOn ℝ Set.univ u₀ := strongConvexOn_iff_convex.mp hu
  have hgu₀ : ∀ z : H, HasGradientAt u₀ (gu z - σ • z) z := fun z ↦
    hasGradientAt_sub_fun (hgu z) (hasGradientAt_iff_hasFDerivAt_innerSL.mpr <| by
      have hd := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := H) z).const_mul σ
      dsimp only [id_eq] at hd; have hlin : σ • innerSL ℝ z = innerSL ℝ (σ • z) := by ext v; simp
      rwa [show (fun x : H ↦ σ * (‖x‖ ^ 2 / 2)) = fun x : H ↦ (σ / 2) * ‖x‖ ^ 2 from
        funext fun _ ↦ by ring, hlin] at hd)
  let φ : H → EReal := fun z ↦ (u₀ z : EReal) + h z
  obtain ⟨x₀, hx₀⟩ := hh_prop.exists_ne_top
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun z ↦ coe_add_ne_bot (u₀ z) (hh_prop.ne_bot z), ⟨x₀, coe_add_ne_top (u₀ x₀) hx₀⟩⟩
  have hφ_conv := convex_epigraph_coe_add hh_conv hu₀_conv hh_prop.ne_bot
  let τ : ℝ≥0 := ⟨1 / σ, by positivity⟩
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / σ; positivity
  have hequiv : ∀ w : H, IsMinOn (fun z ↦ (u z : EReal) + h z) Set.univ w ↔
      w ∈ TauCeti.moreauYosidaResolvent φ τ 0 := fun w ↦ by
    rw [isMinOn_add_coe_iff_zero_mem_subdifferential hh_prop w,
      mem_subdifferential_add_coe_iff (convexOn_of_strongConvexOn hσ.le hu) hgu hh_prop.ne_bot
        hh_prop.exists_ne_top hh_conv,
      VariationalAnalysis.mem_moreauYosidaResolvent_iff_mem_subdifferential hτ hφ_prop.ne_bot
        hφ_conv hφ_prop.exists_ne_top,
      mem_subdifferential_add_coe_iff hu₀_conv hgu₀ hh_prop.ne_bot hh_prop.exists_ne_top hh_conv,
      show (τ : ℝ)⁻¹ • ((0 : H) - w) - (gu w - σ • w) = 0 - gu w by
        change (1 / σ)⁻¹ • ((0 : H) - w) - (gu w - σ • w) = 0 - gu w
        rw [zero_sub, one_div, inv_inv, smul_neg]; abel]
  obtain ⟨wStar, hwStar, huniq⟩ := VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    (hφ := hφ_prop) (hconv := hφ_conv)
    (hlsc := lowerSemicontinuous_coe_add hh_lsc (continuous_real_of_hasGradientAt hgu₀)
      hh_prop.ne_bot) (hτ := hτ) 0
  exact ⟨wStar, (hequiv wStar).mpr hwStar, fun w hw ↦ huniq w ((hequiv w).mp hw)⟩

end SubdiffCalculus

namespace ConstrainedFLProblem

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Differentiability of each constraint mapping `P.c i` under standing convexity and regularity. -/
theorem differentiable_c (hP : P.SatisfiesStandingConvex) (i : Fin (n + 1)) :
    Differentiable ℝ (P.c i) := by
  obtain ⟨_, hc, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have hcoord : Differentiable ℝ (fun w (j : Fin (m i)) ↦ (P.c i w).ofLp j) := fun w ↦
    differentiableAt_pi.2 fun j ↦ (hc i j).2.differentiable one_ne_zero w
  rw [show P.c i = fun w ↦ (EuclideanSpace.equiv (Fin (m i)) ℝ).symm (fun j ↦ (P.c i w).ofLp j)
    by ext w j; rfl]
  exact (EuclideanSpace.equiv (Fin (m i)) ℝ).symm.toContinuousLinearMap.differentiable.comp hcoord

/-- Differentiability of the aggregate smooth objective `P.totalObj`. -/
theorem differentiable_totalObj (hP : P.SatisfiesStandingConvex) : Differentiable ℝ P.totalObj := by
  obtain ⟨hf, _, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [show P.totalObj = fun z ↦ ∑ i : Fin n, P.f i z from funext P.totalObj_def]
  exact fun w ↦ DifferentiableAt.fun_sum fun i _ ↦ (hf i).2.differentiable one_ne_zero w

/-- `HasGradientAt` for the aggregate smooth objective `P.totalObj`. -/
theorem hasGradientAt_totalObj (hP : P.SatisfiesStandingConvex) (w : PrimalSpace d) :
    HasGradientAt P.totalObj (gradient P.totalObj w) w :=
  (P.differentiable_totalObj hP w).hasGradientAt

/-- Gradient sum identity `gradient P.totalObj w = ∑ i : Fin n, gradient (P.f i) w`. -/
theorem gradient_totalObj (hP : P.SatisfiesStandingConvex) (w : PrimalSpace d) :
    gradient P.totalObj w = ∑ i : Fin n, gradient (P.f i) w := by
  obtain ⟨hf, _, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  refine (hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_).gradient
  rw [show P.totalObj = fun z ↦ ∑ i : Fin n, P.f i z from funext P.totalObj_def]
  convert HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((hf i).2.differentiable one_ne_zero w).hasGradientAt using 1; ext v; simp

/-- Global convexity of the aggregate smooth objective `P.totalObj`. -/
theorem convexOn_totalObj (hP : P.SatisfiesStandingConvex) : ConvexOn ℝ Set.univ P.totalObj := by
  obtain ⟨hf, _, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [P.totalObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [smul_eq_mul] using (hf i).1.2 (mem_univ x) (mem_univ y) ha hb hab

/-- Coordinatewise representation of `fderiv ℝ (P.c i) w` via component gradients. -/
theorem fderiv_c_coord_eq {i : Fin (n + 1)} (hP : P.SatisfiesStandingConvex)
    (w x : PrimalSpace d) (j : Fin (m i)) :
    (fderiv ℝ (P.c i) w x).ofLp j = ⟪gradient (fun z ↦ (P.c i z).ofLp j) w, x⟫_ℝ := by
  obtain ⟨_, hc, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  exact (DFunLike.congr_fun ((hasGradientAt_iff_hasFDerivAt_innerSL.mp
    ((hc i j).2.differentiable one_ne_zero w).hasGradientAt).unique
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp w
      (P.differentiable_c hP i w).hasFDerivAt)) x).symm

/-- Coordinatewise expansion of the adjoint Jacobian action `P.constraintAdjointMul w μ`. -/
theorem constraintAdjointMul_eq_sum (hP : P.SatisfiesStandingConvex)
    (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.constraintAdjointMul w μ = ∑ i : Fin (n + 1), ∑ j : Fin (m i),
      (μ i).ofLp j • gradient (fun z ↦ (P.c i z).ofLp j) w := by
  rw [constraintAdjointMul_def]; refine Finset.sum_congr rfl fun i _ ↦ ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, P.fderiv_c_coord_eq hP w x j]; simp [RCLike.inner_apply, mul_comm]

private lemma inner_totalConstraint_eq_sum (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    ⟪μ, P.totalConstraint w⟫_ℝ =
      ∑ i : Fin (n + 1), ∑ j : Fin (m i), (μ i).ofLp j * (P.c i w).ofLp j := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
    simp [RCLike.inner_apply, mul_comm, totalConstraint_apply]

/-- `HasGradientAt` for the primal smooth Lagrangian `z ↦ P.lagrangian z μ`. -/
theorem hasGradientAt_lagrangian (hP : P.SatisfiesStandingConvex)
    (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    HasGradientAt (fun z ↦ P.lagrangian z μ)
      (gradient P.totalObj w + P.constraintAdjointMul w μ) w := by
  obtain ⟨_, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have hc : HasGradientAt (fun z ↦ ⟪μ, P.totalConstraint z⟫_ℝ) (P.constraintAdjointMul w μ) w := by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL,
      show (fun z ↦ ⟪μ, P.totalConstraint z⟫_ℝ) = _ from funext fun z ↦
        P.inner_totalConstraint_eq_sum z μ, P.constraintAdjointMul_eq_sum hP w μ]
    convert (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hasGradientAt_iff_hasFDerivAt_innerSL.mp
          ((hc_reg i j).2.differentiable one_ne_zero w).hasGradientAt).const_mul
          ((μ i).ofLp j)) using 1; ext v; simp
  simpa only [← P.lagrangian_def] using hasGradientAt_add_fun (P.hasGradientAt_totalObj hP w) hc

/-- Primal convexity of `z ↦ P.lagrangian z μ` whenever `μ ∈ dualNonnegCone n m`. -/
theorem convexOn_lagrangian (hP : P.SatisfiesStandingConvex)
    {μ : DualBlockSpace n m} (hμ : μ ∈ dualNonnegCone n m) :
    ConvexOn ℝ Set.univ (fun z ↦ P.lagrangian z μ) := by
  obtain ⟨_, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  refine ((P.convexOn_totalObj hP).add ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩).congr
    fun z _ ↦ by rw [Pi.add_apply, P.lagrangian_def, P.inner_totalConstraint_eq_sum]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hcij := (hc_reg i j).1.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hcij; nlinarith [mem_dualNonnegCone_iff.mp hμ i j]

/-- Primal partial subdifferential of `extLagrangian` for `μ ∈ dualNonnegCone n m`. -/
theorem subdifferential_extLagrangian_primal (hP : P.SatisfiesStandingConvex)
    (w : PrimalSpace d) {μ : DualBlockSpace n m} (hμ : μ ∈ dualNonnegCone n m) :
    TauCeti.subdifferential (innerₗ (PrimalSpace d)) (fun z ↦ P.extLagrangian z μ) w =
      (fun v ↦ gradient P.totalObj w + v + P.constraintAdjointMul w μ) ''
        TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w := by
  obtain ⟨_, _, hh_prop, _, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [show (fun z ↦ P.extLagrangian z μ) = fun z ↦ (P.lagrangian z μ : EReal) + P.h z by
    ext z; rw [P.extLagrangian_def]; split_ifs with hz
    · rw [hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    · rfl, subdifferential_add_coe_eq (P.convexOn_lagrangian hP hμ)
      (fun z ↦ P.hasGradientAt_lagrangian hP z μ) hh_prop.ne_bot hh_prop.exists_ne_top hh_conv w]
  exact Set.image_congr' fun _ ↦ by abel

/-- Outside `dom(h)`, the primal partial subdifferential of `extLagrangian` is empty. -/
theorem subdifferential_extLagrangian_primal_of_eq_top
    {w : PrimalSpace d} (hw : P.h w = ⊤) (μ : DualBlockSpace n m) :
    TauCeti.subdifferential (innerₗ (PrimalSpace d)) (fun z ↦ P.extLagrangian z μ) w = ∅ := by
  apply TauCeti.subdifferential_eq_empty_of_eq_top; rw [P.extLagrangian_def]; simp [hw]

/-- Dual subdifferential of `-extLagrangian w` at `μ ∈ dualNonnegCone n m` for `w ∈ dom(h)`. -/
theorem subdifferential_neg_extLagrangian_dual (hP : P.SatisfiesStandingConvex)
    {w : PrimalSpace d} (hw : P.h w ≠ ⊤) {μ : DualBlockSpace n m} (hμ : μ ∈ dualNonnegCone n m)
    (v : DualBlockSpace n m) :
    v ∈ TauCeti.subdifferential (innerₗ (DualBlockSpace n m)) (fun ν ↦ -P.extLagrangian w ν) μ ↔
      v + P.totalConstraint w ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ := by
  obtain ⟨_, _, hh_prop, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have heval : ∀ {ν : DualBlockSpace n m}, ν ∈ dualNonnegCone n m →
      -P.extLagrangian w ν = ((-(P.lagrangian w ν + (P.h w).toReal) : ℝ) : EReal) := fun hν ↦ by
    rw [P.extLagrangian_def]; simp only [hw, hν, ↓reduceIte]
    conv_lhs => rw [← EReal.coe_toReal hw (hh_prop.ne_bot w)]
    rw [← EReal.coe_add, ← EReal.coe_neg]
  have hstep : ∀ {ν : DualBlockSpace n m}, ν ∈ dualNonnegCone n m →
      (-P.extLagrangian w μ + ((innerₗ (DualBlockSpace n m) (ν - μ)) v : EReal) ≤
        -P.extLagrangian w ν ↔ ⟪v + P.totalConstraint w, ν - μ⟫_ℝ ≤ 0) := fun {ν} hν ↦ by
    rw [heval hμ, heval hν]
    change ((-(P.lagrangian w μ + (P.h w).toReal) : ℝ) : EReal) + (⟪ν - μ, v⟫_ℝ : EReal) ≤
        ((-(P.lagrangian w ν + (P.h w).toReal) : ℝ) : EReal) ↔ _
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, P.lagrangian_def, P.lagrangian_def,
      inner_add_left, real_inner_comm (ν - μ) v, inner_sub_right,
      real_inner_comm ν (P.totalConstraint w), real_inner_comm μ (P.totalConstraint w)]
    constructor <;> intro h <;> linarith
  rw [TauCeti.mem_subdifferential_iff, VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨_, _, hle⟩ ↦ ⟨hμ, fun ν hν ↦ (hstep hν).mp (hle ν)⟩, fun ⟨_, hcone⟩ ↦
    ⟨by rw [heval hμ]; exact EReal.coe_ne_bot _, by rw [heval hμ]; exact EReal.coe_ne_top _,
      fun ν ↦ ?_⟩⟩
  by_cases hν : ν ∈ dualNonnegCone n m
  · exact (hstep hν).mpr (hcone ν hν)
  · rw [show -P.extLagrangian w ν = ⊤ by rw [P.extLagrangian_def]; simp [hw, hν]]; exact le_top

/-- Equivalence between `y ∈ P.kktOperator z` and partial subdifferentials of `extLagrangian`. -/
theorem mem_kktOperator_iff_mem_subdifferential_extLagrangian
    (hP : P.SatisfiesStandingConvex) (z y : PrimalDualSpace d n m) :
    y ∈ P.kktOperator z ↔
      y.ofLp.1 ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d))
        (fun w ↦ P.extLagrangian w z.ofLp.2) z.ofLp.1 ∧
      y.ofLp.2 ∈ TauCeti.subdifferential (innerₗ (DualBlockSpace n m))
        (fun ν ↦ -P.extLagrangian z.ofLp.1 ν) z.ofLp.2 := by
  set w := z.ofLp.1; set μ := z.ofLp.2
  by_cases hw : P.h w = ⊤
  · rw [P.subdifferential_extLagrangian_primal_of_eq_top hw μ, P.mem_kktOperator_iff]
    simp only [Set.mem_empty_iff_false, false_and, iff_false]
    exact fun ⟨_, hg, _⟩ ↦ TauCeti.ne_top_of_mem_subdifferential (innerₗ (PrimalSpace d)) hg hw
  · by_cases hμ : μ ∈ dualNonnegCone n m
    · rw [P.subdifferential_extLagrangian_primal hP w hμ,
        P.subdifferential_neg_extLagrangian_dual hP hw hμ, P.mem_kktOperator_iff]
      refine ⟨fun ⟨g, hg, η, hη, hy1, hy2⟩ ↦ ⟨⟨g, hg, hy1.symm⟩, ?_⟩,
        fun ⟨⟨g, hg, hy1⟩, hcone⟩ ↦ ⟨g, hg, y.ofLp.2 + P.totalConstraint w, hcone, hy1.symm,
          by abel⟩⟩
      rwa [show y.ofLp.2 + P.totalConstraint w = η by rw [hy2]; abel]
    · rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ (DualBlockSpace n m))
        (f := fun ν ↦ -P.extLagrangian w ν) (by rw [P.extLagrangian_def]; simp [hw, hμ]),
        P.mem_kktOperator_iff]; simp only [Set.mem_empty_iff_false, and_false, iff_false]
      exact fun ⟨_, _, _, hη, _⟩ ↦ hμ (VariationalAnalysis.mem_convexNormalCone_iff.mp hη).1

private lemma inner_totalConstraint_nonpos {w : PrimalSpace d} {μ : DualBlockSpace n m}
    (hc_le : ∀ (i : Fin (n + 1)) (j : Fin (m i)), (P.c i w).ofLp j ≤ 0)
    (hμ : μ ∈ dualNonnegCone n m) : ⟪μ, P.totalConstraint w⟫_ℝ ≤ 0 := by
  rw [P.inner_totalConstraint_eq_sum]
  exact Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (mem_dualNonnegCone_iff.mp hμ i j) (hc_le i j)

private lemma lagrangian_add_h_le_totalCost {w : PrimalSpace d} {μ : DualBlockSpace n m}
    (hc_le : ∀ (i : Fin (n + 1)) (j : Fin (m i)), (P.c i w).ofLp j ≤ 0)
    (hμ : μ ∈ dualNonnegCone n m) : (P.lagrangian w μ : EReal) + P.h w ≤ P.totalCost w := by
  rw [show (P.lagrangian w μ : EReal) + P.h w = P.totalCost w + (⟪μ, P.totalConstraint w⟫_ℝ : EReal)
    by rw [lagrangian_def, totalCost_def, EReal.coe_add]; ac_rfl]
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
    (P.inner_totalConstraint_nonpos hc_le hμ))).trans_eq (by simp)

/-- Equivalence between exact KKT points and primal-dual strong duality pairs. -/
theorem isKKTPair_iff_isStrongDualPair (hP : P.SatisfiesStandingConvex)
    (w : PrimalSpace d) (μ : DualBlockSpace n m) : P.IsKKTPair w μ ↔ P.IsStrongDualPair w μ := by
  classical
  obtain ⟨_, _, hh_prop, _, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [P.isKKTPair_iff, P.isStrongDualPair_iff]; constructor
  · rintro ⟨hw_top, hμ_cone, hg_mem, hc_cone⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at hc_cone
    have hc_le : ∀ i j, (P.c i w).ofLp j ≤ 0 := fun i j ↦ by
      let δ : DualBlockSpace n m := WithLp.toLp 2 (Pi.single i (WithLp.toLp 2 (Pi.single j 1)))
      have hη : μ + δ ∈ dualNonnegCone n m := mem_dualNonnegCone_iff.mpr fun i' j' ↦ by
        have hδnn : 0 ≤ (δ i').ofLp j' := by
          dsimp [δ]; by_cases hi : i' = i; · subst hi; simp; split_ifs <;> norm_num
          · simp [Pi.single_eq_of_ne hi]
        linarith [mem_dualNonnegCone_iff.mp hμ_cone i' j',
          show ((μ + δ) i').ofLp j' = (μ i').ofLp j' + (δ i').ofLp j' from rfl]
      have hineq := hc_cone.2 (μ + δ) hη
      rw [add_sub_cancel_left, real_inner_comm, P.inner_totalConstraint_eq_sum,
        Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [δ, Pi.single_eq_of_ne hi'])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hineq
      simpa [δ, Pi.single_apply] using hineq
    have hinner_zero : ⟪P.totalConstraint w, μ⟫_ℝ = 0 := by
      have h0 := hc_cone.2 0 (zero_mem_dualNonnegCone n m)
      have h2 := hc_cone.2 ((2 : ℝ) • μ) (mem_dualNonnegCone_iff.mpr fun i j ↦
        mul_nonneg zero_le_two (mem_dualNonnegCone_iff.mp hμ_cone i j))
      rw [zero_sub, inner_neg_right] at h0; rw [show (2 : ℝ) • μ - μ = μ by module] at h2; linarith
    have hmin_lag : IsMinOn (fun z ↦ (P.lagrangian z μ : EReal) + P.h z) Set.univ w := by
      rw [isMinOn_add_coe_iff_zero_mem_subdifferential hh_prop w,
        mem_subdifferential_add_coe_iff (P.convexOn_lagrangian hP hμ_cone)
          (fun z ↦ P.hasGradientAt_lagrangian hP z μ) hh_prop.ne_bot hh_prop.exists_ne_top hh_conv]
      simpa using hg_mem
    have hcw : P.lagrangian w μ = P.totalObj w := by
      rw [lagrangian_def, real_inner_comm (P.totalConstraint w) μ, hinner_zero, add_zero]
    have hdual_eq : P.dualObjective μ = P.totalCost w := by
      rw [dualObjective_def]
      refine le_antisymm ((iInf_le _ w).trans_eq (by rw [hcw, totalCost_def])) (le_iInf fun z ↦ ?_)
      have hm : (P.lagrangian w μ : EReal) + P.h w ≤ (P.lagrangian z μ : EReal) + P.h z :=
        hmin_lag (mem_univ z)
      rwa [hcw, ← P.totalCost_def] at hm
    rw [P.isPrimalOptimal_iff, P.isDualOptimal_iff]
    exact ⟨⟨(P.isFeasible_iff _).mpr ⟨hw_top, hc_le⟩, fun w' hw' ↦
      hdual_eq.symm.trans_le ((P.dualObjective_def μ ▸ iInf_le _ w').trans
        (P.lagrangian_add_h_le_totalCost ((P.isFeasible_iff w').mp hw').2 hμ_cone))⟩,
      ⟨hμ_cone, fun μ' hμ' ↦ (P.dualObjective_def μ' ▸ iInf_le _ w).trans
        ((P.lagrangian_add_h_le_totalCost hc_le hμ').trans_eq hdual_eq.symm)⟩, hdual_eq.symm⟩
  · rintro ⟨hw_opt, hμ_opt, hgap⟩
    obtain ⟨hw_top, hc_le⟩ := (P.isFeasible_iff w).mp ((P.isPrimalOptimal_iff w).mp hw_opt).1
    have hμ_cone := ((P.isDualOptimal_iff μ).mp hμ_opt).1
    have hle_lag : P.totalCost w ≤ (P.lagrangian w μ : EReal) + P.h w :=
      hgap.trans_le (P.dualObjective_def μ ▸ iInf_le _ w)
    have hinner_nonneg : 0 ≤ ⟪μ, P.totalConstraint w⟫_ℝ := by
      rw [totalCost_def, lagrangian_def, EReal.coe_add, add_right_comm,
        ← EReal.coe_toReal hw_top (hh_prop.ne_bot w), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle_lag; linarith
    have hinner_zero := le_antisymm (P.inner_totalConstraint_nonpos hc_le hμ_cone) hinner_nonneg
    have hmin_lag : IsMinOn (fun z ↦ (P.lagrangian z μ : EReal) + P.h z) Set.univ w := fun z _ ↦ by
      change (P.lagrangian w μ : EReal) + P.h w ≤ (P.lagrangian z μ : EReal) + P.h z
      rw [show (P.lagrangian w μ : EReal) + P.h w = P.totalCost w by
        rw [lagrangian_def, hinner_zero, add_zero, totalCost_def], hgap, dualObjective_def]
      exact iInf_le _ z
    rw [isMinOn_add_coe_iff_zero_mem_subdifferential hh_prop w,
      mem_subdifferential_add_coe_iff (P.convexOn_lagrangian hP hμ_cone)
        (fun z ↦ P.hasGradientAt_lagrangian hP z μ) hh_prop.ne_bot hh_prop.exists_ne_top hh_conv]
      at hmin_lag
    exact ⟨hw_top, hμ_cone, by simpa using hmin_lag,
      VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hμ_cone, fun η hη ↦ by
        rw [inner_sub_right, real_inner_comm μ (P.totalConstraint w), hinner_zero, sub_zero,
          real_inner_comm]; exact P.inner_totalConstraint_nonpos hc_le hη⟩⟩

/-- Under strong duality attainment, `(w, μ)` is primal and dual optimal iff it is a KKT pair. -/
theorem isPrimalAndDualOptimal_iff_isKKTPair (hP : P.SatisfiesStandingConvex)
    (hSD : ∃ w₀ μ₀, P.IsStrongDualPair w₀ μ₀) (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    (P.IsPrimalOptimal w ∧ P.IsDualOptimal μ) ↔ P.IsKKTPair w μ := by
  rw [P.isKKTPair_iff_isStrongDualPair hP, P.isStrongDualPair_iff]
  refine ⟨fun ⟨hw, hμ⟩ ↦ ?_, fun ⟨hw, hμ, _⟩ ↦ ⟨hw, hμ⟩⟩
  obtain ⟨w₀, μ₀, hSD₀⟩ := hSD; obtain ⟨hw₀, hμ₀, hgap₀⟩ := (P.isStrongDualPair_iff w₀ μ₀).mp hSD₀
  have hw' := (P.isPrimalOptimal_iff w).mp hw; have hw₀' := (P.isPrimalOptimal_iff w₀).mp hw₀
  have hμ' := (P.isDualOptimal_iff μ).mp hμ; have hμ₀' := (P.isDualOptimal_iff μ₀).mp hμ₀
  exact ⟨hw, hμ, (le_antisymm (hw'.2 w₀ hw₀'.1) (hw₀'.2 w hw'.1)).trans
    (hgap₀.trans (le_antisymm (hμ₀'.2 μ hμ'.1) (hμ'.2 μ₀ hμ₀'.1)).symm)⟩

/-- Exact KKT optimality coincides with `(0, 0)`-approximate KKT optimality. -/
theorem isKKTPair_iff_isEpsOptimal_zero (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.IsKKTPair w μ ↔ P.IsEpsOptimal 0 0 w μ := by
  rw [P.isKKTPair_iff, P.isEpsOptimal_iff]
  let a := gradient P.totalObj w + P.constraintAdjointMul w μ
  let S : Set (PrimalSpace d) := (fun v ↦ gradient P.totalObj w + v + P.constraintAdjointMul w μ) ''
    TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w
  have hS_pre : S = (fun u ↦ u - a) ⁻¹' TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w := by
    ext u; simp only [S, a, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨v, hv, heq⟩ ↦ by rwa [← heq, show gradient P.totalObj w + v +
      P.constraintAdjointMul w μ - (gradient P.totalObj w + P.constraintAdjointMul w μ) = v
        by abel], fun hu ↦ ⟨_, hu, by abel⟩⟩
  have hS_cl : IsClosed S := hS_pre ▸ (TauCeti.isClosed_subdifferential
    (B := innerₗ (PrimalSpace d)) (fun x ↦ by
      rw [show ⇑(innerₗ (PrimalSpace d) x) = ⇑(innerSL ℝ x) by ext y; simp]
      exact (innerSL ℝ x).continuous) P.h w).preimage (continuous_id.sub continuous_const)
  rw [linfEDist_le_iff_exists_of_isClosed hS_cl le_rfl, linfEDistM_le_iff_exists_of_isClosed
    (VariationalAnalysis.isClosed_convexNormalCone (dualNonnegCone n m) μ) le_rfl]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun hg ↦ ⟨0, ⟨-a, hg, by dsimp [a]; abel⟩, by simp⟩, fun ⟨_, ⟨v, hv, rfl⟩, hle⟩ ↦ ?_⟩
    have hu0 : a + v = 0 := by
      have hz := le_antisymm hle (linfNorm_nonneg _)
      rw [zero_sub, linfNorm_neg, linfNorm_eq_zero] at hz
      exact (add_right_comm (gradient P.totalObj w) (P.constraintAdjointMul w μ) v).trans hz
    rwa [show -a = v by calc -a = (a + v) - a := by rw [hu0, zero_sub]
      _ = v := by abel]
  · refine ⟨fun hc ↦ ⟨P.totalConstraint w, hc, by simp⟩, fun ⟨ν, hν, hle⟩ ↦ ?_⟩
    rwa [show P.totalConstraint w = ν by
      rw [linfNormM_le_iff] at hle; ext i j
      exact sub_eq_zero.mp (congr_fun (norm_le_zero_iff.mp (hle i)) j)]

/-- Monotone-inclusion characterization of KKT pairs: `P.IsKKTPair w μ` iff `0 ∈ P.kktOperator`. -/
theorem isKKTPair_iff_zero_mem_kktOperator (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.IsKKTPair w μ ↔ (0 : PrimalDualSpace d n m) ∈ P.kktOperator (WithLp.toLp 2 (w, μ)) := by
  rw [P.isKKTPair_iff, P.mem_kktOperator_iff]
  refine ⟨fun ⟨_, _, hg, hη⟩ ↦ ⟨-(gradient P.totalObj w + P.constraintAdjointMul w μ), hg,
    P.totalConstraint w, hη, by change (0 : PrimalSpace d) = _; abel,
    by change (0 : DualBlockSpace n m) = _; abel⟩, fun ⟨g, hg, η, hη, h1, h2⟩ ↦ ?_⟩
  have h1' : (0 : PrimalSpace d) = gradient P.totalObj w + g + P.constraintAdjointMul w μ := h1
  exact ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ (PrimalSpace d)) hg,
    (VariationalAnalysis.mem_convexNormalCone_iff.mp hη).1,
    (calc g = (gradient P.totalObj w + g + P.constraintAdjointMul w μ) -
          (gradient P.totalObj w + P.constraintAdjointMul w μ) := by abel
      _ = _ := by rw [← h1', zero_sub]) ▸ hg,
    (sub_eq_zero.mp (h2 : (0 : DualBlockSpace n m) = _).symm) ▸ hη⟩

/-- Gradient formula for the Moreau inequality penalty term associated with `P.c i` at `w`. -/
theorem hasGradientAt_moreauIneqPenalty_c (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (i : Fin (n + 1)) (μi : EuclideanSpace ℝ (Fin (m i))) (w : PrimalSpace d) :
    HasGradientAt (PaperLib.Optimization.moreauIneqPenalty (m i)
        (fun j z ↦ (P.c i z).ofLp j) β μi.ofLp)
      ((fderiv ℝ (P.c i) w).adjoint (posPart (μi + β • P.c i w))) w := by
  obtain ⟨_, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, ← show PaperLib.Optimization.moreauIneqPenaltyGrad
      (m i) (fun j z ↦ (P.c i z).ofLp j) (fun j z ↦ gradient (fun y ↦ (P.c i y).ofLp j) z)
      β μi.ofLp w =
      (fderiv ℝ (P.c i) w).adjoint (posPart (μi + β • P.c i w)) by
    rw [PaperLib.Optimization.moreauIneqPenaltyGrad_def]; refine ext_inner_right ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, sum_inner,
      PiLp.inner_apply (posPart (μi + β • P.c i w))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, P.fderiv_c_coord_eq hP w x j]
    simp only [RCLike.inner_apply, conj_trivial, posPart_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, max_comm, mul_comm]]
  exact PaperLib.Optimization.hasFDerivAt_moreauIneqPenalty
    (m := m i) (f := fun j z ↦ (P.c i z).ofLp j)
    (gf := fun j z ↦ gradient (fun y ↦ (P.c i y).ofLp j) z) (β := β) (z := μi.ofLp) (x := w) hβ
    fun j ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((hc_reg i j).2.differentiable one_ne_zero w).hasGradientAt

private lemma hasGradientAt_prox_term {β : ℝ} (hβ : 0 < β) (wPrev w : PrimalSpace d) :
    HasGradientAt (fun z : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖z - wPrev‖ ^ 2)
      ((1 / ((n + 1 : ℝ) * β)) • (w - wPrev)) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, show
    (fun z : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖z - wPrev‖ ^ 2) =
      fun z ↦ (1 / ((n + 1 : ℝ) * β)) * (‖z - wPrev‖ ^ 2 / 2) from funext fun _ ↦ by
        field_simp [hβ.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]]
  convert ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := PrimalSpace d)
    (w - wPrev)).comp w ((hasFDerivAt_id w).sub_const wPrev)).const_mul
    (1 / ((n + 1 : ℝ) * β)) using 1 <;> [rfl; (ext v; simp)]

/-- `HasGradientAt` for the server local merit function `P.meritServer β wPrev μPrev0`. -/
theorem hasGradientAt_meritServer (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev0 : EuclideanSpace ℝ (Fin (m 0))) (w : PrimalSpace d) :
    HasGradientAt (P.meritServer β wPrev μPrev0) ((fderiv ℝ (P.c 0) w).adjoint
      (posPart (μPrev0 + β • P.c 0 w)) + (1 / ((n + 1 : ℝ) * β)) • (w - wPrev)) w := by
  rw [show P.meritServer β wPrev μPrev0 = _ from funext (P.meritServer_def β wPrev μPrev0)]
  exact hasGradientAt_add_fun (P.hasGradientAt_moreauIneqPenalty_c hP hβ 0 μPrev0 w)
    (hasGradientAt_prox_term (n := n) hβ wPrev w)

/-- `HasGradientAt` for each client local merit function `P.meritClient β wPrev i μPrevI`. -/
theorem hasGradientAt_meritClient (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (i : Fin n) (μPrevI : EuclideanSpace ℝ (Fin (m i.succ)))
    (w : PrimalSpace d) :
    HasGradientAt (P.meritClient β wPrev i μPrevI) (gradient (P.f i) w +
      (fderiv ℝ (P.c i.succ) w).adjoint (posPart (μPrevI + β • P.c i.succ w)) +
      (1 / ((n + 1 : ℝ) * β)) • (w - wPrev)) w := by
  obtain ⟨hf_reg, _, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [show P.meritClient β wPrev i μPrevI = _ from funext (P.meritClient_def β wPrev i μPrevI)]
  exact hasGradientAt_add_fun (hasGradientAt_add_fun
    (((hf_reg i).2.differentiable one_ne_zero w).hasGradientAt)
    (P.hasGradientAt_moreauIneqPenalty_c hP hβ i.succ μPrevI w))
    (hasGradientAt_prox_term (n := n) hβ wPrev w)

/-- `HasGradientAt` for the indexed local merit family `P.merit β wPrev μPrev i`. -/
theorem hasGradientAt_merit (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (i : Fin (n + 1)) (w : PrimalSpace d) :
    HasGradientAt (P.merit β wPrev μPrev i) (gradient (P.merit β wPrev μPrev i) w) w := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [show P.merit β wPrev μPrev 0 = _ from funext (P.merit_zero β wPrev μPrev)]
    exact (P.hasGradientAt_meritServer hP hβ wPrev (μPrev 0) w).differentiableAt.hasGradientAt
  · rw [show P.merit β wPrev μPrev j.succ = _ from funext (P.merit_succ β wPrev μPrev j)]
    exact (P.hasGradientAt_meritClient hP hβ wPrev j (μPrev j.succ)
      w).differentiableAt.hasGradientAt

/-- Explicit gradient formula for the server merit function `P.merit β wPrev μPrev 0`. -/
theorem gradient_merit_zero (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (w : PrimalSpace d) :
    gradient (P.merit β wPrev μPrev 0) w =
      (fderiv ℝ (P.c 0) w).adjoint (posPart (μPrev 0 + β • P.c 0 w)) +
        (1 / ((n + 1 : ℝ) * β)) • (w - wPrev) := by
  rw [show P.merit β wPrev μPrev 0 = _ from funext (P.merit_zero β wPrev μPrev)]
  exact (P.hasGradientAt_meritServer hP hβ wPrev (μPrev 0) w).gradient

/-- Explicit gradient formula for each client merit function `P.merit β wPrev μPrev j.succ`. -/
theorem gradient_merit_succ (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (j : Fin n) (w : PrimalSpace d) :
    gradient (P.merit β wPrev μPrev j.succ) w = gradient (P.f j) w +
      (fderiv ℝ (P.c j.succ) w).adjoint (posPart (μPrev j.succ + β • P.c j.succ w)) +
      (1 / ((n + 1 : ℝ) * β)) • (w - wPrev) := by
  rw [show P.merit β wPrev μPrev j.succ = _ from funext (P.merit_succ β wPrev μPrev j)]
  exact (P.hasGradientAt_meritClient hP hβ wPrev j (μPrev j.succ) w).gradient

/-- `HasGradientAt` for the smooth proximal augmented Lagrangian `P.proxALSmooth β wPrev μPrev`. -/
theorem hasGradientAt_proxALSmooth (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (w : PrimalSpace d) :
    HasGradientAt (P.proxALSmooth β wPrev μPrev) (gradient P.totalObj w +
      P.constraintAdjointMul w (posPartM (μPrev + β • P.totalConstraint w)) +
      β⁻¹ • (w - wPrev)) w := by
  rw [show P.proxALSmooth β wPrev μPrev = fun z ↦ ∑ i : Fin (n + 1), P.merit β wPrev μPrev i z from
    funext fun z ↦ (P.sum_merit_eq_proxALSmooth β wPrev μPrev z).symm,
    hasGradientAt_iff_hasFDerivAt_innerSL]
  have hgrad_sum : ∑ i : Fin (n + 1), gradient (P.merit β wPrev μPrev i) w = gradient P.totalObj w +
      P.constraintAdjointMul w (posPartM (μPrev + β • P.totalConstraint w)) +
      β⁻¹ • (w - wPrev) := by
    rw [Fin.sum_univ_succ]; simp_rw [P.gradient_merit_zero hP hβ, P.gradient_merit_succ hP hβ]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, P.gradient_totalObj hP w,
      P.constraintAdjointMul_def, Fin.sum_univ_succ]
    have hprox : (1 / ((n + 1 : ℝ) * β)) • (w - wPrev) +
        ∑ _j : Fin n, (1 / ((n + 1 : ℝ) * β)) • (w - wPrev) = β⁻¹ • (w - wPrev) := by
      rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
      congr 1; field_simp [hβ.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
    simp only [posPartM_apply, PiLp.add_apply, PiLp.smul_apply, totalConstraint_apply]
    rw [← hprox]; abel
  rw [← hgrad_sum]
  convert HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (P.hasGradientAt_merit hP hβ wPrev μPrev i w)
    using 1; ext v; simp

/-- Explicit gradient formula for `P.proxALSmooth β wPrev μPrev`. -/
theorem gradient_proxALSmooth (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (w : PrimalSpace d) :
    gradient (P.proxALSmooth β wPrev μPrev) w = gradient P.totalObj w +
      P.constraintAdjointMul w (posPartM (μPrev + β • P.totalConstraint w)) +
      β⁻¹ • (w - wPrev) := (P.hasGradientAt_proxALSmooth hP hβ wPrev μPrev w).gradient

/-- Strong convexity of `P.merit β wPrev μPrev i` with modulus `1 / ((n + 1) * β)`. -/
theorem strongConvexOn_merit (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) (i : Fin (n + 1)) :
    StrongConvexOn Set.univ (1 / ((n + 1 : ℝ) * β)) (P.merit β wPrev μPrev i) := by
  obtain ⟨hf_reg, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have hsc_q : StrongConvexOn Set.univ (1 / ((n + 1 : ℝ) * β))
      (fun w : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2) := by
    rw [show (fun w : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2) =
      fun z ↦ (1 / ((n + 1 : ℝ) * β) / 2) * ‖z - wPrev‖ ^ 2 from funext fun _ ↦ by
        field_simp [hβ.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]]
    exact strongConvexOn_half_mul_norm_sub_sq wPrev
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [show P.merit β wPrev μPrev 0 =
      (fun w : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2) +
        PaperLib.Optimization.moreauIneqPenalty (m 0)
          (fun j z ↦ (P.c 0 z).ofLp j) β (μPrev 0).ofLp by
      ext w; simp [merit_zero, meritServer_def, add_comm]]
    exact strongConvexOn_add_convexOn hsc_q
      (PaperLib.Optimization.convexOn_moreauIneqPenalty hβ convex_univ (fun j ↦ (hc_reg 0 j).1))
  · rw [show P.merit β wPrev μPrev j.succ =
      (fun w : PrimalSpace d ↦ (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2) +
        (P.f j + PaperLib.Optimization.moreauIneqPenalty (m j.succ)
          (fun k z ↦ (P.c j.succ z).ofLp k) β (μPrev j.succ).ofLp) by
      ext w; simp [merit_succ, meritClient_def]; ring]
    exact strongConvexOn_add_convexOn hsc_q ((hf_reg j).1.add
      (PaperLib.Optimization.convexOn_moreauIneqPenalty hβ convex_univ
        (fun k ↦ (hc_reg j.succ k).1)))

/-- Strong convexity of `P.proxALSmooth β wPrev μPrev` with modulus `1 / β`. -/
theorem strongConvexOn_proxALSmooth (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    StrongConvexOn Set.univ (1 / β) (P.proxALSmooth β wPrev μPrev) := by
  obtain ⟨_, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have hsc_q : StrongConvexOn Set.univ (1 / β)
      (fun w : PrimalSpace d ↦ (1 / (2 * β)) * ‖w - wPrev‖ ^ 2) := by
    rw [show (fun w : PrimalSpace d ↦ (1 / (2 * β)) * ‖w - wPrev‖ ^ 2) =
      fun z ↦ (1 / β / 2) * ‖z - wPrev‖ ^ 2 from funext fun _ ↦ by field_simp [hβ.ne']]
    exact strongConvexOn_half_mul_norm_sub_sq wPrev
  have hpen : ConvexOn ℝ Set.univ (fun w : PrimalSpace d ↦ ∑ i : Fin (n + 1),
      PaperLib.Optimization.moreauIneqPenalty (m i)
        (fun j z ↦ (P.c i z).ofLp j) β (μPrev i).ofLp w) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul] using
          (PaperLib.Optimization.convexOn_moreauIneqPenalty hβ convex_univ
            (z := (μPrev i).ofLp) (fun j ↦ (hc_reg i j).1)).2 (mem_univ x) (mem_univ y) ha hb hab⟩
  rw [show P.proxALSmooth β wPrev μPrev = (fun w : PrimalSpace d ↦ (1 / (2 * β)) * ‖w - wPrev‖ ^ 2)
    + (P.totalObj + fun w : PrimalSpace d ↦ ∑ i : Fin (n + 1),
        PaperLib.Optimization.moreauIneqPenalty (m i)
          (fun j z ↦ (P.c i z).ofLp j) β (μPrev i).ofLp w) by
    ext w; simp [proxALSmooth_def]; ring]
  exact strongConvexOn_add_convexOn hsc_q ((P.convexOn_totalObj hP).add hpen)

/-- Existence and uniqueness of the exact minimizer of `P.proxALSub β wPrev μPrev`. -/
theorem existsUnique_isMinOn_proxALSub (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    ∃! wStar : PrimalSpace d, IsMinOn (P.proxALSub β wPrev μPrev) Set.univ wStar := by
  obtain ⟨_, _, hh_prop, hh_lsc, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  rw [show P.proxALSub β wPrev μPrev = fun z ↦ (P.proxALSmooth β wPrev μPrev z : EReal) + P.h z from
    funext (P.proxALSub_def β wPrev μPrev)]
  exact existsUnique_isMinOn_add_strongConvexOn (div_pos one_pos hβ)
    (P.strongConvexOn_proxALSmooth hP hβ wPrev μPrev)
    (fun z ↦ (P.hasGradientAt_proxALSmooth hP hβ wPrev μPrev z).differentiableAt.hasGradientAt)
    hh_prop hh_lsc hh_conv

/-- Monotonicity of the KKT saddle-point operator `P.kktOperator`. -/
theorem isSetMonotone_kktOperator (hP : P.SatisfiesStandingConvex) :
    MonotoneOperator.IsSetMonotone P.kktOperator := by
  obtain ⟨_, hc_reg, _, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  intro z₁ z₂ y₁ y₂ hy₁ hy₂; rw [P.mem_kktOperator_iff] at hy₁ hy₂
  rcases hy₁ with ⟨g₁, hg₁, η₁, hη₁, hy₁_1, hy₁_2⟩; rcases hy₂ with ⟨g₂, hg₂, η₂, hη₂, hy₂_1, hy₂_2⟩
  set w₁ := z₁.ofLp.1; set μ₁ := z₁.ofLp.2; set w₂ := z₂.ofLp.1; set μ₂ := z₂.ofLp.2
  have hf_mono := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun z _ ↦ P.hasGradientAt_totalObj hP z)).mp (P.convexOn_totalObj hP) w₂ (mem_univ _)
    w₁ (mem_univ _)
  have hg_mono := MonotoneOperator.isSetMonotone_subdifferential P.h hg₁ hg₂
  have hη_mono := MonotoneOperator.isSetMonotone_convexNormalCone (dualNonnegCone n m) hη₁ hη₂
  have hc_term : ∀ (wA wB : PrimalSpace d) {μA : DualBlockSpace n m}, μA ∈ dualNonnegCone n m →
      0 ≤ ⟪μA, P.totalConstraint wB - P.totalConstraint wA⟫_ℝ -
        ⟪P.constraintAdjointMul wA μA, wB - wA⟫_ℝ := fun wA wB {μA} hμA ↦ by
    rw [inner_sub_right, P.inner_totalConstraint_eq_sum wB μA, P.inner_totalConstraint_eq_sum wA μA,
      P.constraintAdjointMul_eq_sum hP wA μA]
    simp only [sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mem_dualNonnegCone_iff.mp hμA i j) ?_
    have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun z _ ↦ ((hc_reg i j).2.differentiable one_ne_zero z).hasGradientAt)).mp
      (hc_reg i j).1 wA (mem_univ _) wB (mem_univ _)
    linarith
  have hcross : 0 ≤ ⟪w₁ - w₂, P.constraintAdjointMul w₁ μ₁ - P.constraintAdjointMul w₂ μ₂⟫_ℝ -
      ⟪μ₁ - μ₂, P.totalConstraint w₁ - P.totalConstraint w₂⟫_ℝ := by
    have hid : ⟪w₁ - w₂, P.constraintAdjointMul w₁ μ₁ - P.constraintAdjointMul w₂ μ₂⟫_ℝ -
        ⟪μ₁ - μ₂, P.totalConstraint w₁ - P.totalConstraint w₂⟫_ℝ =
        (⟪μ₁, P.totalConstraint w₂ - P.totalConstraint w₁⟫_ℝ -
          ⟪P.constraintAdjointMul w₁ μ₁, w₂ - w₁⟫_ℝ) +
        (⟪μ₂, P.totalConstraint w₁ - P.totalConstraint w₂⟫_ℝ -
          ⟪P.constraintAdjointMul w₂ μ₂, w₁ - w₂⟫_ℝ) := by
      rw [inner_sub_right (w₁ - w₂), inner_sub_left μ₁ μ₂,
        real_inner_comm (P.constraintAdjointMul w₁ μ₁) (w₁ - w₂),
        real_inner_comm (P.constraintAdjointMul w₂ μ₂) (w₁ - w₂),
        show w₂ - w₁ = -(w₁ - w₂) by abel, show P.totalConstraint w₂ - P.totalConstraint w₁ =
          -(P.totalConstraint w₁ - P.totalConstraint w₂) by abel,
        inner_neg_right, inner_neg_right]; ring
    exact hid ▸ add_nonneg (hc_term w₁ w₂ (VariationalAnalysis.mem_convexNormalCone_iff.mp hη₁).1)
      (hc_term w₂ w₁ (VariationalAnalysis.mem_convexNormalCone_iff.mp hη₂).1)
  rw [WithLp.prod_inner_apply]
  change 0 ≤ ⟪w₁ - w₂, y₁.ofLp.1 - y₂.ofLp.1⟫_ℝ + ⟪μ₁ - μ₂, y₁.ofLp.2 - y₂.ofLp.2⟫_ℝ
  rw [hy₁_1, hy₂_1, hy₁_2, hy₂_2]
  have hexp : ⟪w₁ - w₂, (gradient P.totalObj w₁ + g₁ + P.constraintAdjointMul w₁ μ₁) -
        (gradient P.totalObj w₂ + g₂ + P.constraintAdjointMul w₂ μ₂)⟫_ℝ +
      ⟪μ₁ - μ₂, (η₁ - P.totalConstraint w₁) - (η₂ - P.totalConstraint w₂)⟫_ℝ =
      ⟪w₁ - w₂, gradient P.totalObj w₁ - gradient P.totalObj w₂⟫_ℝ + ⟪w₁ - w₂, g₁ - g₂⟫_ℝ +
      (⟪w₁ - w₂, P.constraintAdjointMul w₁ μ₁ - P.constraintAdjointMul w₂ μ₂⟫_ℝ -
        ⟪μ₁ - μ₂, P.totalConstraint w₁ - P.totalConstraint w₂⟫_ℝ) +
      ⟪μ₁ - μ₂, η₁ - η₂⟫_ℝ := by simp only [inner_sub_right, inner_add_right]; ring
  rw [hexp, real_inner_comm (gradient P.totalObj w₁ - gradient P.totalObj w₂) (w₁ - w₂)]; linarith

private lemma smul_sub_mem_kktOperator_of_mem_subdifferential (hP : P.SatisfiesStandingConvex)
    {β : ℝ} (hβ : 0 < β) {wPrev wNext v : PrimalSpace d} {μPrev : DualBlockSpace n m}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (P.proxALSub β wPrev μPrev) wNext) :
    β⁻¹ • (WithLp.toLp 2 (wPrev + β • v, μPrev) -
        WithLp.toLp 2 (wNext, posPartM (μPrev + β • P.totalConstraint wNext))) ∈
      P.kktOperator (WithLp.toLp 2 (wNext, posPartM (μPrev + β • P.totalConstraint wNext))) := by
  obtain ⟨_, _, hh_prop, _, hh_conv⟩ := P.satisfiesStandingConvex_iff.mp hP
  set μNext := posPartM (μPrev + β • P.totalConstraint wNext)
  rw [show P.proxALSub β wPrev μPrev = fun z ↦ (P.proxALSmooth β wPrev μPrev z : EReal) + P.h z from
      funext (P.proxALSub_def β wPrev μPrev),
    mem_subdifferential_add_coe_iff (convexOn_of_strongConvexOn (div_nonneg zero_le_one hβ.le)
      (P.strongConvexOn_proxALSmooth hP hβ wPrev μPrev))
      (fun z ↦ (P.hasGradientAt_proxALSmooth hP hβ wPrev μPrev z).differentiableAt.hasGradientAt)
      hh_prop.ne_bot hh_prop.exists_ne_top hh_conv,
    P.gradient_proxALSmooth hP hβ wPrev μPrev wNext] at hv
  have hη : β⁻¹ • (μPrev - μNext) + P.totalConstraint wNext ∈
      VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μNext := by
    have hcone := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hβ.le)
      (sub_posPartM_mem_convexNormalCone (μPrev + β • P.totalConstraint wNext))
    rwa [show μPrev + β • P.totalConstraint wNext - μNext =
        (μPrev - μNext) + β • P.totalConstraint wNext by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul] at hcone
  rw [P.mem_kktOperator_iff]
  refine ⟨_, hv, β⁻¹ • (μPrev - μNext) + P.totalConstraint wNext, hη, ?_, ?_⟩
  · change β⁻¹ • (wPrev + β • v - wNext) = _
    rw [show wPrev + β • v - wNext = β • v - (wNext - wPrev) by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  · change β⁻¹ • (μPrev - μNext) =
      (β⁻¹ • (μPrev - μNext) + P.totalConstraint wNext) - P.totalConstraint wNext; abel

/-- Exact minimization of `proxALSub` plus multiplier projection yields a KKT operator inclusion. -/
theorem smul_sub_mem_kktOperator_of_isMinOn (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev wStar : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (hwStar : IsMinOn (P.proxALSub β wPrev μPrev) Set.univ wStar) :
    β⁻¹ • (WithLp.toLp 2 (wPrev, μPrev) -
        WithLp.toLp 2 (wStar, posPartM (μPrev + β • P.totalConstraint wStar))) ∈
      P.kktOperator (WithLp.toLp 2 (wStar, posPartM (μPrev + β • P.totalConstraint wStar))) := by
  obtain ⟨_, _, hh_prop, _, _⟩ := P.satisfiesStandingConvex_iff.mp hP
  have h0 : (0 : PrimalSpace d) ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (P.proxALSub β wPrev μPrev) wStar := by
    rw [show P.proxALSub β wPrev μPrev = _ from funext (P.proxALSub_def β wPrev μPrev)] at hwStar ⊢
    exact (isMinOn_add_coe_iff_zero_mem_subdifferential hh_prop wStar).mp hwStar
  simpa using P.smul_sub_mem_kktOperator_of_mem_subdifferential hP hβ h0

/-- Maximal monotonicity of `P.kktOperator` via Minty's surjectivity criterion. -/
theorem isMaximalMonotone_kktOperator (hP : P.SatisfiesStandingConvex) :
    MonotoneOperator.IsMaximalMonotone P.kktOperator := by
  refine (P.isSetMonotone_kktOperator hP).isMaximalMonotone_of_surjective_id_add fun zPrev ↦ ?_
  obtain ⟨wStar, hwStar, -⟩ :=
    P.existsUnique_isMinOn_proxALSub hP one_pos zPrev.ofLp.1 zPrev.ofLp.2
  have hmem := P.smul_sub_mem_kktOperator_of_isMinOn hP one_pos zPrev.ofLp.1 wStar zPrev.ofLp.2
    hwStar
  simp only [inv_one, one_smul, Prod.mk.eta, WithLp.toLp_ofLp] at hmem
  exact ⟨WithLp.toLp 2 (wStar, posPartM (zPrev.ofLp.2 + P.totalConstraint wStar)), hmem⟩

/-- Equivalence between exact proximal AL updates and evaluation of `P.resolventOp β`. -/
theorem proxALSub_isMinOn_iff_eq_resolventOp (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (wPrev wStar : PrimalSpace d) (μPrev μStar : DualBlockSpace n m) :
    (IsMinOn (P.proxALSub β wPrev μPrev) Set.univ wStar ∧
        μStar = posPartM (μPrev + β • P.totalConstraint wStar)) ↔
      WithLp.toLp 2 (wStar, μStar) = P.resolventOp β (WithLp.toLp 2 (wPrev, μPrev)) := by
  have hmax := P.isMaximalMonotone_kktOperator hP
  rw [P.resolventOp_def, hmax.eq_resolvent_iff_mem hβ]
  refine ⟨fun ⟨hwStar, hμ⟩ ↦ hμ ▸ P.smul_sub_mem_kktOperator_of_isMinOn hP hβ wPrev wStar μPrev
    hwStar, fun hmem ↦ ?_⟩
  obtain ⟨w', hw', -⟩ := P.existsUnique_isMinOn_proxALSub hP hβ wPrev μPrev
  have heq := ((hmax.eq_resolvent_iff_mem hβ).mpr hmem).trans ((hmax.eq_resolvent_iff_mem hβ).mpr
    (P.smul_sub_mem_kktOperator_of_isMinOn hP hβ wPrev w' μPrev hw')).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa using heq); exact ⟨hw', rfl⟩

/-- Fixed points of `P.resolventOp β` (`0 < β`) are precisely the exact KKT pairs. -/
theorem isFixedPt_resolventOp_iff_isKKTPair (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    (z : PrimalDualSpace d n m) : P.resolventOp β z = z ↔ P.IsKKTPair z.ofLp.1 z.ofLp.2 := by
  rw [P.resolventOp_def, (P.isMaximalMonotone_kktOperator hP).isFixedPt_resolvent_iff hβ,
    MonotoneOperator.mem_zeroSet_iff, ← P.isKKTPair_iff_zero_mem_kktOperator]

/-- Inexact proximal AL subgradient perturbation identity: any `v ∈ ∂(proxALSub)(wNext)` paired with
`μNext = [μPrev + β c(wNext)]_+` realizes `P.resolventOp β` at `(wPrev + β • v, μPrev)`. -/
theorem resolventOp_add_smul_eq (hP : P.SatisfiesStandingConvex) {β : ℝ} (hβ : 0 < β)
    {wPrev wNext v : PrimalSpace d} {μPrev μNext : DualBlockSpace n m}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) (P.proxALSub β wPrev μPrev) wNext)
    (hμNext : μNext = posPartM (μPrev + β • P.totalConstraint wNext)) :
    WithLp.toLp 2 (wNext, μNext) = P.resolventOp β (WithLp.toLp 2 (wPrev + β • v, μPrev)) := by
  subst hμNext; rw [P.resolventOp_def, (P.isMaximalMonotone_kktOperator hP).eq_resolvent_iff_mem hβ]
  exact P.smul_sub_mem_kktOperator_of_mem_subdifferential hP hβ hv

end ConstrainedFLProblem

end Papers.arxiv_2310_10117
