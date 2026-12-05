module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Datta, "Horizon fluxes of binary
   black holes in eccentric orbits", arXiv:2305.03771 (v1), https://arxiv.org/abs/2305.03771v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03771.LeadingOrderFluxes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Eccentricity (`e_t`) Flux Expansions and 1.5PN Intermediate Coefficients

Formalizes the intermediate `e_t` Taylor expansions (`O(e_t^6)` at fixed `ξ_ϕ`) of
`ξ^6 ℳ`, `ξ^5 ℳ_χ`, and `ξ^4 𝒥_χ` from Section 6 (`main.tex:430`) of Sayak Datta,
*Horizon fluxes of binary black holes in eccentric orbits* (`arXiv:2305.03771v1`), together
with their 1.5PN intermediate polynomials `Q₀, Q₂, Q₄` and Newtonian/circular-orbit limits.
-/

public section

namespace Papers.arxiv_2305_03771

open Filter Set
open scoped Asymptotics Topology

/-! ## Private Taylor, 1.5PN, and Real-Power Helpers -/

private lemma tendsto_rpow_pos_of_pos {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ξ : ℝ ↦ ξ ^ p) (𝓝[>] 0) (𝓝 0) := by simpa [Real.zero_rpow hp.ne'] using
  (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds
private lemma isBigO_rpow_le_rpow {p q : ℝ} (hpq : q ≤ p) :
    (fun ξ : ℝ ↦ ξ ^ p) =O[𝓝[>] 0] fun ξ ↦ ξ ^ q := Asymptotics.isBigO_iff.mpr ⟨1,
  Eventually.mono (Ioo_mem_nhdsGT one_pos) fun ξ h ↦ by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)] using
      Real.rpow_le_rpow_of_exponent_ge h.1 h.2.le hpq⟩
private noncomputable def pn15Poly (c₀ c₂ c₃ ξϕ : ℝ) : ℝ := c₀ + c₂ * ξϕ ^ (2 / 3 : ℝ) + c₃ * ξϕ
private abbrev IsPN15 (f : ℝ → ℝ) (c₀ c₂ c₃ : ℝ) : Prop :=
  (fun ξϕ ↦ f ξϕ - pn15Poly c₀ c₂ c₃ ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ)
private lemma tendsto_pn15Poly (c₀ c₂ c₃ : ℝ) : Tendsto (pn15Poly c₀ c₂ c₃) (𝓝[>] 0) (𝓝 c₀) := by
  change Tendsto (fun x ↦ pn15Poly c₀ c₂ c₃ x) (𝓝[>] 0) (𝓝 c₀)
  simpa [pn15Poly] using ((tendsto_const_nhds.add ((tendsto_rpow_pos_of_pos (p := 2 / 3)
    (by norm_num)).const_mul c₂)).add (((continuous_id.tendsto 0).const_mul c₃).mono_left
    nhdsWithin_le_nhds))
private lemma isBigO_pn15_of_eq {f : ℝ → ℝ} {c₀ c₂ c₃ : ℝ}
    (hf : ∀ ξϕ, f ξϕ = pn15Poly c₀ c₂ c₃ ξϕ) : IsPN15 f c₀ c₂ c₃ :=
  (Asymptotics.isBigO_zero _ _).congr_left fun ξϕ ↦ by simp only [hf ξϕ, sub_self]
private lemma isPN15_Q {q r : ℝ} {Q : ℝ → ℝ} (hQ : ∀ ξϕ, Q ξϕ = q * (1 - r * ξϕ ^ (2 / 3 : ℝ))) :
    IsPN15 Q q (-(q * r)) 0 := isBigO_pn15_of_eq fun _ ↦ by rw [hQ]; simp only [pn15Poly]; ring
private lemma isPN15_of_sub (f : ℝ → ℝ) (a₀ a₂ c : ℝ) (h : ∀ ξϕ, f ξϕ - pn15Poly a₀ a₂ 0 ξϕ =
    c * ξϕ ^ (4 / 3 : ℝ)) : IsPN15 f a₀ a₂ 0 := ((Asymptotics.isBigO_refl _ _).const_mul_left
  c).congr_left fun ξϕ ↦ by simpa [pn15Poly] using (h ξϕ).symm
private lemma isBigO_pn15_const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃) :
    IsPN15 (fun ξϕ ↦ c * f ξϕ) (c * a₀) (c * a₂) (c * a₃) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private lemma tendsto_pn15 {f : ℝ → ℝ} {a₀ a₂ a₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃) :
    Tendsto f (𝓝[>] 0) (𝓝 a₀) := by simpa using
  (hf.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add (tendsto_pn15Poly a₀ a₂ a₃)
private lemma isBigO_pn15_mul {f g : ℝ → ℝ} {a₀ a₂ a₃ b₀ b₂ b₃ : ℝ} (hf : IsPN15 f a₀ a₂ a₃)
    (hg : IsPN15 g b₀ b₂ b₃) : IsPN15 (fun ξϕ ↦ f ξϕ * g ξϕ) (a₀ * b₀) (a₀ * b₂ + a₂ * b₀)
      (a₀ * b₃ + a₃ * b₀) :=
  have ht (x y : ℝ) : (fun ξϕ ↦ x * ξϕ ^ (2 / 3 : ℝ) + y * ξϕ) =O[𝓝[>] 0] fun ξϕ ↦
      ξϕ ^ (2 / 3 : ℝ) := ((Asymptotics.isBigO_refl _ _).const_mul_left x).add
    (((isBigO_rpow_le_rpow (by norm_num : (2 / 3 : ℝ) ≤ 1)).congr_left
      fun _ ↦ Real.rpow_one _).const_mul_left y)
  ((((hf.mul ((tendsto_pn15 hg).isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add
    ((((tendsto_pn15Poly a₀ a₂ a₃).isBigO_one ℝ).mul hg).congr_right fun _ ↦ one_mul _)).add
    (((ht a₂ a₃).mul (ht b₂ b₃)).trans ((Asymptotics.isBigO_refl _ _).congr' (Eventually.mono
    self_mem_nhdsWithin fun _ hξ ↦ by dsimp only; rw [← Real.rpow_add hξ]; norm_num)
    EventuallyEq.rfl))).congr_left fun _ ↦ by simp only [pn15Poly]; ring
private noncomputable def taylor2Poly (c₀ c₁ c₂ t : ℝ) : ℝ := c₀ + c₁ * t + c₂ * t ^ 2
private abbrev IsT2 (f : ℝ → ℝ) (c₀ c₁ c₂ : ℝ) : Prop :=
  (fun t ↦ f t - taylor2Poly c₀ c₁ c₂ t) =O[𝓝 0] fun t ↦ t ^ 3
private lemma isT2_recast {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h : IsT2 f a₀ a₁ a₂)
    (he : ∀ t, f t - taylor2Poly a₀ a₁ a₂ t = g t - taylor2Poly b₀ b₁ b₂ t) : IsT2 g b₀ b₁ b₂ :=
  h.congr_left he
private lemma isBigO_taylor2_quartic (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    IsT2 (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) c₀ c₁ c₂ :=
  (((Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ 3) (𝓝 0)).const_mul_left c₃).add
    ((((Asymptotics.isBigO_refl _ _).mul ((continuous_id.tendsto 0).isBigO_one ℝ)).congr_right
      fun _ ↦ mul_one _).const_mul_left c₄)).congr_left fun _ ↦ by
    simp only [taylor2Poly, id_eq]; ring
private lemma isBigO_taylor2_poly (c₀ c₁ c₂ : ℝ) : IsT2 (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2)
    c₀ c₁ c₂ := (isBigO_taylor2_quartic c₀ c₁ c₂ 0 0).congr_left fun _ ↦ by ring
private lemma isBigO_taylor2_sub {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hf : IsT2 f a₀ a₁ a₂)
    (hg : IsT2 g b₀ b₁ b₂) : IsT2 (fun t ↦ f t - g t) (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) :=
  (hf.sub hg).congr_left fun _ ↦ by simp only [taylor2Poly]; ring
private lemma isBigO_taylor2_const_mul (c : ℝ) {f : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (hf : IsT2 f a₀ a₁ a₂) :
    IsT2 (fun t ↦ c * f t) (c * a₀) (c * a₁) (c * a₂) :=
  (hf.const_mul_left c).congr_left fun _ ↦ by simp only [taylor2Poly]; ring
private lemma isBigO_taylor2_mul {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (hf : IsT2 f a₀ a₁ a₂)
    (hg : IsT2 g b₀ b₁ b₂) : IsT2 (fun t ↦ f t * g t) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀)
      (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) :=
  have hc (x y z : ℝ) : Continuous (taylor2Poly x y z) :=
    show Continuous fun t : ℝ ↦ x + y * t + z * t ^ 2 from by fun_prop
  have htg : Tendsto g (𝓝 0) (𝓝 b₀) := by simpa [taylor2Poly] using (hg.trans_tendsto
    (by simpa using (continuous_pow 3).tendsto (0 : ℝ))).add ((hc b₀ b₁ b₂).tendsto 0)
  ((((hf.mul (htg.isBigO_one ℝ)).congr_right fun _ ↦ mul_one _).add ((((hc a₀ a₁ a₂).tendsto
    0).isBigO_one ℝ |>.mul hg).congr_right fun _ ↦ one_mul _)).add (isBigO_taylor2_quartic 0 0 0
    (a₁ * b₂ + a₂ * b₁) (a₂ * b₂))).congr_left fun _ ↦ by simp only [taylor2Poly]; ring
private lemma inv_one_sub_taylor2 : IsT2 (fun t : ℝ ↦ (1 - t)⁻¹) 1 1 1 := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, Eventually.mono
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ ?_⟩
  have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [(abs_le.mp (mem_ball_zero_iff.mp ht).le).2]
  rw [show (1 - t)⁻¹ - taylor2Poly 1 1 1 t = t ^ 3 / (1 - t) by
      simp only [taylor2Poly]; field_simp [(by linarith : 1 - t ≠ 0)]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - t), abs_pow]
  exact (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) 3) (by norm_num) h1t).trans_eq
    (by ring)
private lemma inv_one_sub_rpow_half_taylor2 :
    IsT2 (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) 1 (1 / 2) (3 / 8) := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, Eventually.mono
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)) fun t ht ↦ ?_⟩
  have habs := abs_lt.mp (mem_ball_zero_iff.mp ht)
  let p := taylor2Poly 1 (1 / 2) (3 / 8) t; let s := Real.sqrt (1 - t)
  have hs : (1 / 2 : ℝ) < s := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hp : (1 / 2 : ℝ) < p := by simp only [p, taylor2Poly]; nlinarith
  have hps : (1 / 4 : ℝ) < p * s := by nlinarith only [hs, hp]
  have hden : (1 / 2 : ℝ) ≤ s * (1 + p * s) := by nlinarith only [hs, hps]
  have hnum : |5 / 8 + 15 / 64 * t + 9 / 64 * t ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [habs.1, habs.2], by nlinarith [habs.1, habs.2]⟩
  rw [show (1 - t) ^ (-(1 / 2 : ℝ)) - p =
      t ^ 3 * (5 / 8 + 15 / 64 * t + 9 / 64 * t ^ 2) / (s * (1 + p * s)) by
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    refine eq_div_of_mul_eq (by linarith) ?_
    rw [show (s⁻¹ - p) * (s * (1 + p * s)) = 1 - p ^ 2 * s ^ 2 by field_simp [hs.ne']; ring,
      Real.sq_sqrt (by linarith)]; simp only [p, taylor2Poly]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_pos (by linarith : 0 < s * (1 + p * s))]
  exact ((div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq
    (mul_one _)) (by linarith : 0 ≤ s * (1 + p * s))).trans (div_le_div_of_nonneg_left
    (by positivity) (by norm_num) hden)).trans_eq (by ring)
private lemma inv_one_sub_pow_taylor2 : ∀ n : ℕ,
    IsT2 (fun t : ℝ ↦ ((1 - t)⁻¹) ^ n) 1 n ((n : ℝ) * (n + 1) / 2)
  | 0 => isT2_recast (isBigO_taylor2_poly 1 0 0) fun _ ↦ by simp only [taylor2Poly]; norm_num
  | n + 1 => isT2_recast (isBigO_taylor2_mul (inv_one_sub_pow_taylor2 n) inv_one_sub_taylor2)
      fun _ ↦ by simp only [taylor2Poly, pow_succ]; push_cast; ring
private lemma inv_one_sub_rpow_half_mul_taylor2 (n : ℕ) (q : ℝ) (hq : -((n : ℝ) + 1 / 2) = q) :
    IsT2 (fun t : ℝ ↦ (1 - t) ^ q) (1 * 1) (1 * (1 / 2) + n * 1)
      (1 * (3 / 8) + n * (1 / 2) + (n : ℝ) * (n + 1) / 2 * 1) :=
  (isBigO_taylor2_mul (inv_one_sub_pow_taylor2 n) inv_one_sub_rpow_half_taylor2).congr'
    (Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun t ht ↦ by
      have h1t : 0 < 1 - t := by linarith [(abs_lt.mp (mem_ball_zero_iff.mp ht)).2]
      have hid : (1 - t) ^ q = ((1 - t)⁻¹) ^ n * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        rw [← hq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h1t.le, ← Real.rpow_add h1t]
        ring_nf
      dsimp only; rw [hid]) EventuallyEq.rfl

/-! ## Section 6 (`L430`): `e_t` Expansions and 1.5PN Intermediate Polynomials `Q₀, Q₂, Q₄` -/

/-- 1.5PN circular coefficient `Q₀(ξ_ϕ) = 1 - 18 ξ_ϕ^{2/3}` for non-spinning mass flux. -/
noncomputable def nonSpinningQ0 (ξϕ : ℝ) : ℝ := 1 - 18 * ξϕ ^ (2 / 3 : ℝ)
theorem nonSpinningQ0_def : nonSpinningQ0 = fun ξϕ ↦ 1 - 18 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem nonSpinningQ0_apply (ξϕ : ℝ) :
    nonSpinningQ0 ξϕ = 1 - 18 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- 1.5PN `e_t^2` coefficient `Q₂(ξ_ϕ) = 23 (1 - (432/23) ξ_ϕ^{2/3})` for non-spinning mass. -/
noncomputable def nonSpinningQ2 (ξϕ : ℝ) : ℝ := 23 * (1 - (432 / 23 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem nonSpinningQ2_def :
    nonSpinningQ2 = fun ξϕ ↦ 23 * (1 - (432 / 23 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem nonSpinningQ2_apply (ξϕ : ℝ) :
    nonSpinningQ2 ξϕ = 23 * (1 - (432 / 23 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
/-- 1.5PN `e_t^4` coefficient `Q₄(ξ_ϕ) = 180 (1 - (102/5) ξ_ϕ^{2/3})` for non-spinning mass. -/
noncomputable def nonSpinningQ4 (ξϕ : ℝ) : ℝ := 180 * (1 - (102 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem nonSpinningQ4_def :
    nonSpinningQ4 = fun ξϕ ↦ 180 * (1 - (102 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem nonSpinningQ4_apply (ξϕ : ℝ) :
    nonSpinningQ4 ξϕ = 180 * (1 - (102 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
/-- 1.5PN circular coefficient `Q_{χ0}(ξ_ϕ) = 1 - 15 ξ_ϕ^{2/3}` for spinning mass flux. -/
noncomputable def spinningMassQ0 (ξϕ : ℝ) : ℝ := 1 - 15 * ξϕ ^ (2 / 3 : ℝ)
theorem spinningMassQ0_def : spinningMassQ0 = fun ξϕ ↦ 1 - 15 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem spinningMassQ0_apply (ξϕ : ℝ) :
    spinningMassQ0 ξϕ = 1 - 15 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- 1.5PN `e_t^2` coefficient `Q_{χ2}(ξ_ϕ) = (27/2) (1 - (145/9) ξ_ϕ^{2/3})`. -/
noncomputable def spinningMassQ2 (ξϕ : ℝ) : ℝ :=
  (27 / 2 : ℝ) * (1 - (145 / 9 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem spinningMassQ2_def :
    spinningMassQ2 = fun ξϕ ↦ (27 / 2 : ℝ) * (1 - (145 / 9 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem spinningMassQ2_apply (ξϕ : ℝ) :
    spinningMassQ2 ξϕ = (27 / 2 : ℝ) * (1 - (145 / 9 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
/-- 1.5PN `e_t^4` coefficient `Q_{χ4}(ξ_ϕ) = (573/8) (1 - (3445/191) ξ_ϕ^{2/3})`. -/
noncomputable def spinningMassQ4 (ξϕ : ℝ) : ℝ :=
  (573 / 8 : ℝ) * (1 - (3445 / 191 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem spinningMassQ4_def :
    spinningMassQ4 = fun ξϕ ↦ (573 / 8 : ℝ) * (1 - (3445 / 191 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem spinningMassQ4_apply (ξϕ : ℝ) :
    spinningMassQ4 ξϕ = (573 / 8 : ℝ) * (1 - (3445 / 191 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
/-- 1.5PN circular coefficient `J_{Q0}(ξ_ϕ) = 1 - 12 ξ_ϕ^{2/3}` for angular momentum flux. -/
noncomputable def spinningAngMomQ0 (ξϕ : ℝ) : ℝ := 1 - 12 * ξϕ ^ (2 / 3 : ℝ)
theorem spinningAngMomQ0_def : spinningAngMomQ0 = fun ξϕ ↦ 1 - 12 * ξϕ ^ (2 / 3 : ℝ) := by rfl
@[simp, grind =] theorem spinningAngMomQ0_apply (ξϕ : ℝ) :
    spinningAngMomQ0 ξϕ = 1 - 12 * ξϕ ^ (2 / 3 : ℝ) := by rfl
/-- 1.5PN `e_t^2` coefficient `J_{Q2}(ξ_ϕ) = (15/2) (1 - (68/5) ξ_ϕ^{2/3})`. -/
noncomputable def spinningAngMomQ2 (ξϕ : ℝ) : ℝ :=
  (15 / 2 : ℝ) * (1 - (68 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem spinningAngMomQ2_def :
    spinningAngMomQ2 = fun ξϕ ↦ (15 / 2 : ℝ) * (1 - (68 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem spinningAngMomQ2_apply (ξϕ : ℝ) :
    spinningAngMomQ2 ξϕ = (15 / 2 : ℝ) * (1 - (68 / 5 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
/-- 1.5PN `e_t^4` coefficient `J_{Q4}(ξ_ϕ) = (105/4) (1 - (556/35) ξ_ϕ^{2/3})`. -/
noncomputable def spinningAngMomQ4 (ξϕ : ℝ) : ℝ :=
  (105 / 4 : ℝ) * (1 - (556 / 35 : ℝ) * ξϕ ^ (2 / 3 : ℝ))
theorem spinningAngMomQ4_def :
    spinningAngMomQ4 = fun ξϕ ↦ (105 / 4 : ℝ) * (1 - (556 / 35 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem spinningAngMomQ4_apply (ξϕ : ℝ) :
    spinningAngMomQ4 ξϕ = (105 / 4 : ℝ) * (1 - (556 / 35 : ℝ) * ξϕ ^ (2 / 3 : ℝ)) := by rfl

/-- Zeroth-order `e_t^2` Taylor term of `(ξ/ξ_ϕ)`. -/
noncomputable def freqRatioT0 (η ξϕ : ℝ) : ℝ :=
  1 - 3 * ξϕ ^ (2 / 3 : ℝ) - (18 - 28 * η) * ξϕ ^ (4 / 3 : ℝ) / 4
theorem freqRatioT0_def : freqRatioT0 =
    fun η ξϕ ↦ 1 - 3 * ξϕ ^ (2 / 3 : ℝ) - (18 - 28 * η) * ξϕ ^ (4 / 3 : ℝ) / 4 := by rfl
@[simp, grind =] theorem freqRatioT0_apply (η ξϕ : ℝ) :
    freqRatioT0 η ξϕ = 1 - 3 * ξϕ ^ (2 / 3 : ℝ) - (18 - 28 * η) * ξϕ ^ (4 / 3 : ℝ) / 4 := by rfl
/-- First-order `e_t^2` Taylor term of `(ξ/ξ_ϕ)`. -/
noncomputable def freqRatioT1 (η ξϕ : ℝ) : ℝ :=
  -3 * ξϕ ^ (2 / 3 : ℝ) - (87 - 82 * η) * ξϕ ^ (4 / 3 : ℝ) / 4
theorem freqRatioT1_def : freqRatioT1 =
    fun η ξϕ ↦ -3 * ξϕ ^ (2 / 3 : ℝ) - (87 - 82 * η) * ξϕ ^ (4 / 3 : ℝ) / 4 := by rfl
@[simp, grind =] theorem freqRatioT1_apply (η ξϕ : ℝ) :
    freqRatioT1 η ξϕ = -3 * ξϕ ^ (2 / 3 : ℝ) - (87 - 82 * η) * ξϕ ^ (4 / 3 : ℝ) / 4 := by rfl
/-- Second-order `e_t^2` Taylor term of `(ξ/ξ_ϕ)`. -/
noncomputable def freqRatioT2 (η ξϕ : ℝ) : ℝ :=
  -3 * ξϕ ^ (2 / 3 : ℝ) - (39 - 34 * η) * ξϕ ^ (4 / 3 : ℝ)
theorem freqRatioT2_def : freqRatioT2 =
    fun η ξϕ ↦ -3 * ξϕ ^ (2 / 3 : ℝ) - (39 - 34 * η) * ξϕ ^ (4 / 3 : ℝ) := by rfl
@[simp, grind =] theorem freqRatioT2_apply (η ξϕ : ℝ) :
    freqRatioT2 η ξϕ = -3 * ξϕ ^ (2 / 3 : ℝ) - (39 - 34 * η) * ξϕ ^ (4 / 3 : ℝ) := by rfl

private noncomputable def freqRatioT (η ξϕ t : ℝ) : ℝ := 1 - 3 * ξϕ ^ (2 / 3 : ℝ) / (1 - t) -
  (18 - 28 * η + (51 - 26 * η) * t) * ξϕ ^ (4 / 3 : ℝ) / (4 * (1 - t) ^ 2)
private lemma freqRatio_pows_taylor2 (η ξϕ : ℝ) :
    let r₀ := freqRatioT0 η ξϕ; let r₁ := freqRatioT1 η ξϕ; let r₂ := freqRatioT2 η ξϕ
    IsT2 (fun t ↦ freqRatioT η ξϕ t ^ 4) (r₀ ^ 4) (4 * r₀ ^ 3 * r₁) (4 * r₀ ^ 3 * r₂ +
      6 * r₀ ^ 2 * r₁ ^ 2) ∧ IsT2 (fun t ↦ freqRatioT η ξϕ t ^ 5) (r₀ ^ 5) (5 * r₀ ^ 4 * r₁)
      (5 * r₀ ^ 4 * r₂ + 10 * r₀ ^ 3 * r₁ ^ 2) ∧ IsT2 (fun t ↦ freqRatioT η ξϕ t ^ 6) (r₀ ^ 6)
      (6 * r₀ ^ 5 * r₁) (6 * r₀ ^ 5 * r₂ + 15 * r₀ ^ 4 * r₁ ^ 2) := by
  have hf : IsT2 (freqRatioT η ξϕ) (freqRatioT0 η ξϕ) (freqRatioT1 η ξϕ) (freqRatioT2 η ξϕ) :=
    isT2_recast (isBigO_taylor2_sub (isBigO_taylor2_sub (isBigO_taylor2_poly 1 0 0)
      (isBigO_taylor2_const_mul (3 * ξϕ ^ (2 / 3 : ℝ)) inv_one_sub_taylor2))
      (isBigO_taylor2_const_mul (ξϕ ^ (4 / 3 : ℝ) / 4) (isBigO_taylor2_mul (isBigO_taylor2_poly
        (18 - 28 * η) (51 - 26 * η) 0) (inv_one_sub_pow_taylor2 2)))) fun _ ↦ by
      simp only [freqRatioT, taylor2Poly, freqRatioT0_apply, freqRatioT1_apply, freqRatioT2_apply,
        div_eq_mul_inv, mul_inv_rev, inv_pow]; push_cast; ring
  have h2 := isBigO_taylor2_mul hf hf; have h4 := isBigO_taylor2_mul h2 h2
  have h5 := isBigO_taylor2_mul h4 hf
  refine ⟨isT2_recast h4 ?_, isT2_recast h5 ?_, isT2_recast (isBigO_taylor2_mul h5 hf) ?_⟩ <;>
    exact fun _ ↦ by simp only [taylor2Poly]; ring

/-- Exact `e_t^0` coefficient of `(ξ/ξ_ϕ)^6 ℳ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def nonSpinningEtCoeff0 (η ξϕ : ℝ) : ℝ := (freqRatioT0 η ξϕ) ^ 6
theorem nonSpinningEtCoeff0_def :
    nonSpinningEtCoeff0 = fun η ξϕ ↦ (freqRatioT0 η ξϕ) ^ 6 := by rfl
@[simp, grind =] theorem nonSpinningEtCoeff0_apply (η ξϕ : ℝ) :
    nonSpinningEtCoeff0 η ξϕ = (freqRatioT0 η ξϕ) ^ 6 := by rfl
/-- Exact `e_t^2` coefficient of `(ξ/ξ_ϕ)^6 ℳ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def nonSpinningEtCoeff2 (η ξϕ : ℝ) : ℝ :=
  6 * (freqRatioT0 η ξϕ) ^ 5 * freqRatioT1 η ξϕ + 23 * (freqRatioT0 η ξϕ) ^ 6
theorem nonSpinningEtCoeff2_def : nonSpinningEtCoeff2 = fun η ξϕ ↦
    6 * (freqRatioT0 η ξϕ) ^ 5 * freqRatioT1 η ξϕ + 23 * (freqRatioT0 η ξϕ) ^ 6 := by rfl
@[simp, grind =] theorem nonSpinningEtCoeff2_apply (η ξϕ : ℝ) : nonSpinningEtCoeff2 η ξϕ =
    6 * (freqRatioT0 η ξϕ) ^ 5 * freqRatioT1 η ξϕ + 23 * (freqRatioT0 η ξϕ) ^ 6 := by rfl
/-- Exact `e_t^4` coefficient of `(ξ/ξ_ϕ)^6 ℳ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def nonSpinningEtCoeff4 (η ξϕ : ℝ) : ℝ := 6 * freqRatioT0 η ξϕ ^ 5 *
  freqRatioT2 η ξϕ + 15 * freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ ^ 2 + 23 * (6 * freqRatioT0 η ξϕ
  ^ 5 * freqRatioT1 η ξϕ) + 180 * freqRatioT0 η ξϕ ^ 6
theorem nonSpinningEtCoeff4_def : nonSpinningEtCoeff4 = fun η ξϕ ↦ 6 * freqRatioT0 η ξϕ ^ 5 *
    freqRatioT2 η ξϕ + 15 * freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ ^ 2 + 23 * (6 * freqRatioT0 η
    ξϕ ^ 5 * freqRatioT1 η ξϕ) + 180 * freqRatioT0 η ξϕ ^ 6 := by rfl
@[simp, grind =] theorem nonSpinningEtCoeff4_apply (η ξϕ : ℝ) : nonSpinningEtCoeff4 η ξϕ = 6 *
    freqRatioT0 η ξϕ ^ 5 * freqRatioT2 η ξϕ + 15 * freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ ^ 2 +
    23 * (6 * freqRatioT0 η ξϕ ^ 5 * freqRatioT1 η ξϕ) + 180 * freqRatioT0 η ξϕ ^ 6 := by rfl
/-- Exact `e_t^0` coefficient of `(ξ/ξ_ϕ)^5 ℳ_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningMassEtCoeff0 (η ξϕ : ℝ) : ℝ := (freqRatioT0 η ξϕ) ^ 5
theorem spinningMassEtCoeff0_def :
    spinningMassEtCoeff0 = fun η ξϕ ↦ (freqRatioT0 η ξϕ) ^ 5 := by rfl
@[simp, grind =] theorem spinningMassEtCoeff0_apply (η ξϕ : ℝ) :
    spinningMassEtCoeff0 η ξϕ = (freqRatioT0 η ξϕ) ^ 5 := by rfl
/-- Exact `e_t^2` coefficient of `(ξ/ξ_ϕ)^5 ℳ_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningMassEtCoeff2 (η ξϕ : ℝ) : ℝ :=
  5 * (freqRatioT0 η ξϕ) ^ 4 * freqRatioT1 η ξϕ + (27 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 5
theorem spinningMassEtCoeff2_def : spinningMassEtCoeff2 = fun η ξϕ ↦ 5 * (freqRatioT0 η ξϕ) ^ 4 *
    freqRatioT1 η ξϕ + (27 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 5 := by rfl
@[simp, grind =] theorem spinningMassEtCoeff2_apply (η ξϕ : ℝ) : spinningMassEtCoeff2 η ξϕ = 5 *
    (freqRatioT0 η ξϕ) ^ 4 * freqRatioT1 η ξϕ + (27 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 5 := by rfl
/-- Exact `e_t^4` coefficient of `(ξ/ξ_ϕ)^5 ℳ_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningMassEtCoeff4 (η ξϕ : ℝ) : ℝ := 5 * freqRatioT0 η ξϕ ^ 4 *
  freqRatioT2 η ξϕ + 10 * freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ ^ 2 + (27 / 2 : ℝ) * (5 *
  freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ) + (573 / 8 : ℝ) * freqRatioT0 η ξϕ ^ 5
theorem spinningMassEtCoeff4_def : spinningMassEtCoeff4 = fun η ξϕ ↦ 5 * freqRatioT0 η ξϕ ^ 4 *
    freqRatioT2 η ξϕ + 10 * freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ ^ 2 + (27 / 2 : ℝ) * (5 *
    freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ) + (573 / 8 : ℝ) * freqRatioT0 η ξϕ ^ 5 := by rfl
@[simp, grind =] theorem spinningMassEtCoeff4_apply (η ξϕ : ℝ) : spinningMassEtCoeff4 η ξϕ = 5 *
    freqRatioT0 η ξϕ ^ 4 * freqRatioT2 η ξϕ + 10 * freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ ^ 2 +
    (27 / 2 : ℝ) * (5 * freqRatioT0 η ξϕ ^ 4 * freqRatioT1 η ξϕ) + (573 / 8 : ℝ) *
    freqRatioT0 η ξϕ ^ 5 := by rfl
/-- Exact `e_t^0` coefficient of `(ξ/ξ_ϕ)^4 𝒥_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningAngMomEtCoeff0 (η ξϕ : ℝ) : ℝ := (freqRatioT0 η ξϕ) ^ 4
theorem spinningAngMomEtCoeff0_def :
    spinningAngMomEtCoeff0 = fun η ξϕ ↦ (freqRatioT0 η ξϕ) ^ 4 := by rfl
@[simp, grind =] theorem spinningAngMomEtCoeff0_apply (η ξϕ : ℝ) :
    spinningAngMomEtCoeff0 η ξϕ = (freqRatioT0 η ξϕ) ^ 4 := by rfl
/-- Exact `e_t^2` coefficient of `(ξ/ξ_ϕ)^4 𝒥_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningAngMomEtCoeff2 (η ξϕ : ℝ) : ℝ :=
  4 * (freqRatioT0 η ξϕ) ^ 3 * freqRatioT1 η ξϕ + (15 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 4
theorem spinningAngMomEtCoeff2_def : spinningAngMomEtCoeff2 = fun η ξϕ ↦ 4 *
    (freqRatioT0 η ξϕ) ^ 3 * freqRatioT1 η ξϕ + (15 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 4 := by rfl
@[simp, grind =] theorem spinningAngMomEtCoeff2_apply (η ξϕ : ℝ) :
    spinningAngMomEtCoeff2 η ξϕ = 4 * (freqRatioT0 η ξϕ) ^ 3 * freqRatioT1 η ξϕ +
      (15 / 2 : ℝ) * (freqRatioT0 η ξϕ) ^ 4 := by rfl
/-- Exact `e_t^4` coefficient of `(ξ/ξ_ϕ)^4 𝒥_χ(e_t)` at fixed `(η, ξ_ϕ)`. -/
noncomputable def spinningAngMomEtCoeff4 (η ξϕ : ℝ) : ℝ := 4 * freqRatioT0 η ξϕ ^ 3 *
  freqRatioT2 η ξϕ + 6 * freqRatioT0 η ξϕ ^ 2 * freqRatioT1 η ξϕ ^ 2 + (15 / 2 : ℝ) * (4 *
  freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ) + (105 / 4 : ℝ) * freqRatioT0 η ξϕ ^ 4
theorem spinningAngMomEtCoeff4_def : spinningAngMomEtCoeff4 = fun η ξϕ ↦ 4 * freqRatioT0 η ξϕ ^ 3
    * freqRatioT2 η ξϕ + 6 * freqRatioT0 η ξϕ ^ 2 * freqRatioT1 η ξϕ ^ 2 + (15 / 2 : ℝ) * (4 *
    freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ) + (105 / 4 : ℝ) * freqRatioT0 η ξϕ ^ 4 := by rfl
@[simp, grind =] theorem spinningAngMomEtCoeff4_apply (η ξϕ : ℝ) : spinningAngMomEtCoeff4 η ξϕ =
    4 * freqRatioT0 η ξϕ ^ 3 * freqRatioT2 η ξϕ + 6 * freqRatioT0 η ξϕ ^ 2 * freqRatioT1 η ξϕ ^ 2
    + (15 / 2 : ℝ) * (4 * freqRatioT0 η ξϕ ^ 3 * freqRatioT1 η ξϕ) + (105 / 4 : ℝ) *
    freqRatioT0 η ξϕ ^ 4 := by rfl

private abbrev EnhT2 (enh g : ℝ → ℝ) (b₀ b₁ b₂ : ℝ) : Prop :=
  IsT2 g b₀ b₁ b₂ ∧ ∀ eₜ : ℝ, 0 < 1 - eₜ ^ 2 → enh eₜ = g (eₜ ^ 2)
private lemma comp_sq_ball_taylor2 {f g : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (h : EnhT2 g f a₀ a₁ a₂) :
    (fun eₜ ↦ g eₜ - (a₀ + a₁ * eₜ ^ 2 + a₂ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  (h.1.comp_tendsto (by simpa using (continuous_pow 2 : Continuous fun e : ℝ ↦ e ^ 2).tendsto 0)
    ).congr' (Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun eₜ he ↦ by
      dsimp only [Function.comp_def]
      rw [h.2 eₜ (by nlinarith [abs_lt.mp (mem_ball_zero_iff.mp he)]), taylor2Poly]; ring)
    (Eventually.of_forall fun _ ↦ by dsimp only [Function.comp_def]; ring)
private lemma nonSpinningEnh_t2 : EnhT2 nonSpinningEnhancement (fun t ↦ (25 * t ^ 4 + 740 * t ^ 3
    + 2040 * t ^ 2 + 992 * t + 64) / 64 * (1 - t) ^ (-(15 / 2 : ℝ))) 1 23 180 :=
  ⟨isT2_recast (isBigO_taylor2_mul (isBigO_taylor2_quartic 1 (31 / 2) (255 / 8) (185 / 16)
    (25 / 64)) (inv_one_sub_rpow_half_mul_taylor2 7 (-(15 / 2)) (by norm_num)))
    fun _ ↦ by simp [taylor2Poly]; ring,
   fun eₜ h ↦ by rw [nonSpinningEnhancement_apply, div_eq_mul_inv _ (64 * _), mul_inv_rev,
     ← Real.rpow_neg h.le]; ring⟩
private lemma spinningMassEnh_t2 : EnhT2 spinningMassEnhancement (fun t ↦ (5 * t ^ 3 + 90 * t ^ 2
    + 120 * t + 16) / 16 * ((1 - t)⁻¹) ^ 6) 1 (27 / 2) (573 / 8) :=
  ⟨isT2_recast (isBigO_taylor2_mul (isBigO_taylor2_quartic 1 (15 / 2) (45 / 8) (5 / 16) 0)
    (inv_one_sub_pow_taylor2 6)) fun _ ↦ by simp only [taylor2Poly]; push_cast; ring,
   fun eₜ _ ↦ by rw [spinningMassEnhancement_apply, div_eq_mul_inv _ (16 * _), mul_inv_rev,
     ← inv_pow]; ring⟩
private lemma spinningAngMomEnh_t2 : EnhT2 spinningAngMomEnhancement (fun t ↦ (3 * t ^ 2 + 24 * t
    + 8) / 8 * (1 - t) ^ (-(9 / 2 : ℝ))) 1 (15 / 2) (105 / 4) :=
  ⟨isT2_recast (isBigO_taylor2_mul (isBigO_taylor2_poly 1 3 (3 / 8))
    (inv_one_sub_rpow_half_mul_taylor2 4 (-(9 / 2)) (by norm_num)))
    fun _ ↦ by simp [taylor2Poly]; ring,
   fun eₜ h ↦ by rw [spinningAngMomEnhancement_apply, div_eq_mul_inv _ (8 * _), mul_inv_rev,
     ← Real.rpow_neg h.le]; ring⟩

/-- `O(e_t^6)` Taylor expansion of `nonSpinningEnhancement` around `e_t = 0`. -/
theorem nonSpinningEnhancement_et_isBigO : (fun eₜ ↦ nonSpinningEnhancement eₜ - (1 + 23 * eₜ ^ 2
    + 180 * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 := comp_sq_ball_taylor2 nonSpinningEnh_t2
/-- `O(e_t^6)` Taylor expansion of `spinningMassEnhancement` around `e_t = 0`. -/
theorem spinningMassEnhancement_et_isBigO : (fun eₜ ↦ spinningMassEnhancement eₜ - (1 + (27 / 2 :
    ℝ) * eₜ ^ 2 + (573 / 8 : ℝ) * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  comp_sq_ball_taylor2 spinningMassEnh_t2
/-- `O(e_t^6)` Taylor expansion of `spinningAngMomEnhancement` around `e_t = 0`. -/
theorem spinningAngMomEnhancement_et_isBigO : (fun eₜ ↦ spinningAngMomEnhancement eₜ - (1 + (15 /
    2 : ℝ) * eₜ ^ 2 + (105 / 4 : ℝ) * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  comp_sq_ball_taylor2 spinningAngMomEnh_t2

private lemma prod_et_helper {η ξϕ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₂ c₄ : ℝ} {n : ℕ} {g enh : ℝ → ℝ}
    (hr : IsT2 (fun t ↦ freqRatioT η ξϕ t ^ n) a₀ a₁ a₂) (he : EnhT2 enh g b₀ b₁ b₂)
    (hc : a₀ * b₀ = c₀ ∧ a₀ * b₁ + a₁ * b₀ = c₂ ∧ a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = c₄) :
    (fun eₜ ↦ (radialToAzimuthalFreqRatio η eₜ ξϕ) ^ n * enh eₜ -
      (c₀ + c₂ * eₜ ^ 2 + c₄ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  (comp_sq_ball_taylor2 (g := fun eₜ ↦ (radialToAzimuthalFreqRatio η eₜ ξϕ) ^ n * enh eₜ)
    ⟨isBigO_taylor2_mul hr he.1, fun eₜ h1e ↦ by dsimp only; rw [radialToAzimuthalFreqRatio_apply,
      freqRatioT, he.2 eₜ h1e]⟩).congr_left fun _ ↦ by rw [hc.1, hc.2.1, hc.2.2]
/-- `O(e_t^6)` expansion of `(ξ / ξ_ϕ)^6 ℳ(e_t)` at fixed `ξ_ϕ`. -/
theorem nonSpinningProd_et_isBigO (η ξϕ : ℝ) : (fun eₜ ↦ (radialToAzimuthalFreqRatio η eₜ
    ξϕ) ^ 6 * nonSpinningEnhancement eₜ - (nonSpinningEtCoeff0 η ξϕ + nonSpinningEtCoeff2 η ξϕ *
    eₜ ^ 2 + nonSpinningEtCoeff4 η ξϕ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 := prod_et_helper
  (freqRatio_pows_taylor2 η ξϕ).2.2 nonSpinningEnh_t2 ⟨by simp, by simp; ring, by simp; ring⟩
/-- `O(e_t^6)` expansion of `(ξ / ξ_ϕ)^5 ℳ_χ(e_t)` at fixed `ξ_ϕ`. -/
theorem spinningMassProd_et_isBigO (η ξϕ : ℝ) : (fun eₜ ↦ (radialToAzimuthalFreqRatio η
    eₜ ξϕ) ^ 5 * spinningMassEnhancement eₜ - (spinningMassEtCoeff0 η ξϕ + spinningMassEtCoeff2 η
    ξϕ * eₜ ^ 2 + spinningMassEtCoeff4 η ξϕ * eₜ ^ 4)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 := prod_et_helper
  (freqRatio_pows_taylor2 η ξϕ).2.1 spinningMassEnh_t2 ⟨by simp, by simp; ring, by simp; ring⟩
/-- `O(e_t^6)` expansion of `(ξ / ξ_ϕ)^4 𝒥_χ(e_t)` at fixed `ξ_ϕ`. -/
theorem spinningAngMomProd_et_isBigO (η ξϕ : ℝ) : (fun eₜ ↦ (radialToAzimuthalFreqRatio η
    eₜ ξϕ) ^ 4 * spinningAngMomEnhancement eₜ - (spinningAngMomEtCoeff0 η ξϕ +
    spinningAngMomEtCoeff2 η ξϕ * eₜ ^ 2 + spinningAngMomEtCoeff4 η ξϕ * eₜ ^ 4)) =O[𝓝 0]
    fun eₜ ↦ eₜ ^ 6 := prod_et_helper (freqRatio_pows_taylor2 η ξϕ).1 spinningAngMomEnh_t2
  ⟨by simp, by simp; ring, by simp; ring⟩

/-- Exact `e_t` series expansion up to `O(e_t^6)` at fixed `ξ_ϕ` for
`loNonSpinningAvgMassRate`. -/
theorem loNonSpinningAvgMassRate_et_isBigO (m₁ m₂ M η ξϕ : ℝ) : (fun eₜ ↦
    loNonSpinningAvgMassRate m₁ m₂ M eₜ (radialFreqOfAzimuthal η eₜ ξϕ) - (32 * m₁ ^ 6 * m₂ ^ 2 *
    ξϕ ^ 6 / (5 * M ^ 8)) * (nonSpinningEtCoeff0 η ξϕ + eₜ ^ 2 * nonSpinningEtCoeff2 η ξϕ +
    eₜ ^ 4 * nonSpinningEtCoeff4 η ξϕ)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  ((nonSpinningProd_et_isBigO η ξϕ).const_mul_left
    (32 * m₁ ^ 6 * m₂ ^ 2 * ξϕ ^ 6 / (5 * M ^ 8))).congr_left fun _ ↦ by
    rw [loNonSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- Exact `e_t` series expansion up to `O(e_t^6)` at fixed `ξ_ϕ` for `loSpinningAvgMassRate`. -/
theorem loSpinningAvgMassRate_et_isBigO (eps m₁ m₂ M η ξϕ χ : ℝ) : (fun eₜ ↦
    loSpinningAvgMassRate eps m₁ m₂ M eₜ (radialFreqOfAzimuthal η eₜ ξϕ) χ - (-(8 * eps * m₁ ^ 5 *
    m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * M ^ 7))) * (spinningMassEtCoeff0 η ξϕ + eₜ ^ 2 *
    spinningMassEtCoeff2 η ξϕ + eₜ ^ 4 * spinningMassEtCoeff4 η ξϕ)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6 :=
  ((spinningMassProd_et_isBigO η ξϕ).const_mul_left
    (-(8 * eps * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 5 / (5 * M ^ 7)))).congr_left
    fun _ ↦ by rw [loSpinningAvgMassRate_apply, radialFreqOfAzimuthal_apply]; ring
/-- Exact `e_t` series expansion up to `O(e_t^6)` at fixed `ξ_ϕ` for `loSpinningAvgAngMomRate`. -/
theorem loSpinningAvgAngMomRate_et_isBigO (m₁ m₂ M η ξϕ χ : ℝ) : (fun eₜ ↦
    loSpinningAvgAngMomRate m₁ m₂ M eₜ (radialFreqOfAzimuthal η eₜ ξϕ) χ - (-(8 * m₁ ^ 5 *
    m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * M ^ 6))) * (spinningAngMomEtCoeff0 η ξϕ + eₜ ^ 2
    * spinningAngMomEtCoeff2 η ξϕ + eₜ ^ 4 * spinningAngMomEtCoeff4 η ξϕ)) =O[𝓝 0] fun eₜ ↦ eₜ ^ 6
    := ((spinningAngMomProd_et_isBigO η ξϕ).const_mul_left
      (-(8 * m₁ ^ 5 * m₂ ^ 2 * χ * (3 * χ ^ 2 + 1) * ξϕ ^ 4 / (5 * M ^ 6)))).congr_left
    fun _ ↦ by rw [loSpinningAvgAngMomRate_apply, radialFreqOfAzimuthal_apply]; ring

private lemma freqRatioT1_isPN15 (η : ℝ) : IsPN15 (freqRatioT1 η) 0 (-3) 0 :=
  isPN15_of_sub (freqRatioT1 η) 0 (-3) (-(87 - 82 * η) / 4) fun _ ↦ by
    simp only [freqRatioT1_apply, pn15Poly]; ring
private lemma freqRatioT0_pow_isBigO (η : ℝ) : ∀ n : ℕ,
    IsPN15 (fun ξϕ ↦ freqRatioT0 η ξϕ ^ n) 1 (-3 * (n : ℝ)) 0
  | 0 => isBigO_pn15_of_eq fun _ ↦ by simp only [pn15Poly]; push_cast; ring
  | n + 1 => (isBigO_pn15_mul (freqRatioT0_pow_isBigO η n) (isPN15_of_sub (freqRatioT0 η) 1 (-3)
      (-(18 - 28 * η) / 4) fun _ ↦ by simp only [freqRatioT0_apply, pn15Poly]; ring)).congr_left
      fun _ ↦ by simp only [pn15Poly, pow_succ]; push_cast; ring
private lemma etCoeff2_sub_Q2_helper (η c₂ q₂ : ℝ) (n : ℕ) {C2 Q2 : ℝ → ℝ}
    (hC2 : ∀ ξϕ, C2 ξϕ = (n : ℝ) * freqRatioT0 η ξϕ ^ (n - 1) * freqRatioT1 η ξϕ +
      c₂ * freqRatioT0 η ξϕ ^ n) (hQ2 : ∀ ξϕ, Q2 ξϕ = c₂ * (1 - q₂ * ξϕ ^ (2 / 3 : ℝ)))
    (hq : c₂ * q₂ = 3 * n * (c₂ + 1)) :
    (fun ξϕ ↦ C2 ξϕ - Q2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  ((isBigO_pn15_const_mul (n : ℝ) (isBigO_pn15_mul (freqRatioT0_pow_isBigO η (n - 1))
    (freqRatioT1_isPN15 η))).add (isBigO_pn15_const_mul c₂ (freqRatioT0_pow_isBigO η
    n))).congr_left fun ξϕ ↦ by
    rw [hC2, hQ2]; simp [pn15Poly]; linear_combination -hq * ξϕ ^ (2 / 3 : ℝ)
private lemma etCoeff4_sub_Q4_helper (η c₂ c₄ q₄ : ℝ) (n : ℕ) {C4 Q4 : ℝ → ℝ}
    (hC4 : ∀ ξϕ, C4 ξϕ = (n : ℝ) * freqRatioT0 η ξϕ ^ (n - 1) * freqRatioT2 η ξϕ +
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * freqRatioT0 η ξϕ ^ (n - 2) * freqRatioT1 η ξϕ ^ 2 +
      c₂ * ((n : ℝ) * freqRatioT0 η ξϕ ^ (n - 1) * freqRatioT1 η ξϕ) + c₄ * freqRatioT0 η ξϕ ^ n)
    (hQ4 : ∀ ξϕ, Q4 ξϕ = c₄ * (1 - q₄ * ξϕ ^ (2 / 3 : ℝ)))
    (hq : c₄ * q₄ = 3 * n * (c₄ + c₂ + 1)) :
    (fun ξϕ ↦ C4 ξϕ - Q4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (((((isBigO_pn15_mul (freqRatioT0_pow_isBigO η (n - 1)) (isPN15_of_sub (freqRatioT2 η) 0 (-3)
    (-(39 - 34 * η)) fun _ ↦ by simp [freqRatioT2_apply, pn15Poly]; ring)).const_mul_left n).add
    ((isBigO_pn15_mul (freqRatioT0_pow_isBigO η (n - 2)) (isBigO_pn15_mul (freqRatioT1_isPN15 η)
    (freqRatioT1_isPN15 η))).const_mul_left ((n : ℝ) * ((n : ℝ) - 1) / 2))).add ((isBigO_pn15_mul
    (freqRatioT0_pow_isBigO η (n - 1)) (freqRatioT1_isPN15 η)).const_mul_left (c₂ * n))).add
    ((freqRatioT0_pow_isBigO η n).const_mul_left c₄)).congr_left fun ξϕ ↦ by
    rw [hC4, hQ4]; simp only [pn15Poly]; linear_combination -hq * ξϕ ^ (2 / 3 : ℝ)

/-- 1.5PN agreement `nonSpinningEtCoeff0 - nonSpinningQ0 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem nonSpinningEtCoeff0_sub_Q0_isBigO (η : ℝ) : (fun ξϕ ↦ nonSpinningEtCoeff0 η ξϕ -
    nonSpinningQ0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (freqRatioT0_pow_isBigO η 6).congr_left fun _ ↦ by simp [pn15Poly]; norm_num; ring
/-- 1.5PN agreement `nonSpinningEtCoeff2 - nonSpinningQ2 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem nonSpinningEtCoeff2_sub_Q2_isBigO (η : ℝ) : (fun ξϕ ↦ nonSpinningEtCoeff2 η ξϕ -
    nonSpinningQ2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  etCoeff2_sub_Q2_helper η 23 (432 / 23) 6 (fun _ ↦ by simp) nonSpinningQ2_apply (by norm_num)
/-- 1.5PN agreement `nonSpinningEtCoeff4 - nonSpinningQ4 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem nonSpinningEtCoeff4_sub_Q4_isBigO (η : ℝ) : (fun ξϕ ↦ nonSpinningEtCoeff4 η ξϕ -
    nonSpinningQ4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := etCoeff4_sub_Q4_helper η 23 180
  (102 / 5) 6 (fun _ ↦ by simp; norm_num) nonSpinningQ4_apply (by norm_num)
/-- 1.5PN agreement `spinningMassEtCoeff0 - spinningMassQ0 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningMassEtCoeff0_sub_Q0_isBigO (η : ℝ) : (fun ξϕ ↦ spinningMassEtCoeff0 η ξϕ -
    spinningMassQ0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (freqRatioT0_pow_isBigO η 5).congr_left fun _ ↦ by simp [pn15Poly]; norm_num; ring
/-- 1.5PN agreement `spinningMassEtCoeff2 - spinningMassQ2 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningMassEtCoeff2_sub_Q2_isBigO (η : ℝ) : (fun ξϕ ↦ spinningMassEtCoeff2 η ξϕ -
    spinningMassQ2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := etCoeff2_sub_Q2_helper η
  (27 / 2) (145 / 9) 5 (fun _ ↦ by simp) spinningMassQ2_apply (by norm_num)
/-- 1.5PN agreement `spinningMassEtCoeff4 - spinningMassQ4 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningMassEtCoeff4_sub_Q4_isBigO (η : ℝ) : (fun ξϕ ↦ spinningMassEtCoeff4 η ξϕ -
    spinningMassQ4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := etCoeff4_sub_Q4_helper η
  (27 / 2) (573 / 8) (3445 / 191) 5 (fun _ ↦ by simp; norm_num) spinningMassQ4_apply (by norm_num)
/-- 1.5PN agreement `spinningAngMomEtCoeff0 - spinningAngMomQ0 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningAngMomEtCoeff0_sub_Q0_isBigO (η : ℝ) : (fun ξϕ ↦ spinningAngMomEtCoeff0 η ξϕ -
    spinningAngMomQ0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) :=
  (freqRatioT0_pow_isBigO η 4).congr_left fun _ ↦ by simp [pn15Poly]; norm_num; ring
/-- 1.5PN agreement `spinningAngMomEtCoeff2 - spinningAngMomQ2 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningAngMomEtCoeff2_sub_Q2_isBigO (η : ℝ) : (fun ξϕ ↦ spinningAngMomEtCoeff2 η ξϕ -
    spinningAngMomQ2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := etCoeff2_sub_Q2_helper η
  (15 / 2) (68 / 5) 4 (fun _ ↦ by simp) spinningAngMomQ2_apply (by norm_num)
/-- 1.5PN agreement `spinningAngMomEtCoeff4 - spinningAngMomQ4 = O(ξ_ϕ^{4/3})` as `ξ_ϕ → 0⁺`. -/
theorem spinningAngMomEtCoeff4_sub_Q4_isBigO (η : ℝ) : (fun ξϕ ↦ spinningAngMomEtCoeff4 η ξϕ -
    spinningAngMomQ4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ) := etCoeff4_sub_Q4_helper η
  (15 / 2) (105 / 4) (556 / 35) 4 (fun _ ↦ by simp; norm_num) spinningAngMomQ4_apply (by norm_num)

private lemma tendsto_of_sub_Q_isBigO {f g : ℝ → ℝ} (c₀ c₂ : ℝ)
    (hd : (fun ξϕ ↦ f ξϕ - g ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (hg : ∀ ξϕ, g ξϕ = c₀ * (1 - c₂ * ξϕ ^ (2 / 3 : ℝ))) : Tendsto f (𝓝[>] 0) (𝓝 c₀) := by
  simpa using (hd.trans_tendsto (tendsto_rpow_pos_of_pos (by norm_num))).add
    (tendsto_pn15 (isPN15_Q hg))
private lemma tendsto_et3 {C0 C2 C4 Q0 Q2 Q4 : ℝ → ℝ} (a0 a2 a4 q0 q2 q4 : ℝ)
    (h0 : (fun ξϕ ↦ C0 ξϕ - Q0 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (h2 : (fun ξϕ ↦ C2 ξϕ - Q2 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (h4 : (fun ξϕ ↦ C4 ξϕ - Q4 ξϕ) =O[𝓝[>] 0] fun ξϕ ↦ ξϕ ^ (4 / 3 : ℝ))
    (e0 : ∀ ξϕ, Q0 ξϕ = a0 * (1 - q0 * ξϕ ^ (2 / 3 : ℝ)))
    (e2 : ∀ ξϕ, Q2 ξϕ = a2 * (1 - q2 * ξϕ ^ (2 / 3 : ℝ)))
    (e4 : ∀ ξϕ, Q4 ξϕ = a4 * (1 - q4 * ξϕ ^ (2 / 3 : ℝ))) :
    Tendsto C0 (𝓝[>] 0) (𝓝 a0) ∧ Tendsto C2 (𝓝[>] 0) (𝓝 a2) ∧ Tendsto C4 (𝓝[>] 0) (𝓝 a4) :=
  ⟨tendsto_of_sub_Q_isBigO a0 q0 h0 e0, tendsto_of_sub_Q_isBigO a2 q2 h2 e2,
    tendsto_of_sub_Q_isBigO a4 q4 h4 e4⟩

/-- Newtonian / circular-orbit limits `(1, 23, 180)` for the non-spinning mass `e_t` series. -/
theorem tendsto_nonSpinningEtCoeffs (η : ℝ) : Tendsto (nonSpinningEtCoeff0 η) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (nonSpinningEtCoeff2 η) (𝓝[>] 0) (𝓝 23) ∧ Tendsto (nonSpinningEtCoeff4 η) (𝓝[>] 0)
    (𝓝 180) := tendsto_et3 1 23 180 18 (432 / 23) (102 / 5)
  (nonSpinningEtCoeff0_sub_Q0_isBigO η) (nonSpinningEtCoeff2_sub_Q2_isBigO η)
  (nonSpinningEtCoeff4_sub_Q4_isBigO η) (by simp) nonSpinningQ2_apply nonSpinningQ4_apply
/-- Newtonian / circular-orbit limits `(1, 27/2, 573/8)` for the spinning mass `e_t` series. -/
theorem tendsto_spinningMassEtCoeffs (η : ℝ) : Tendsto (spinningMassEtCoeff0 η) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (spinningMassEtCoeff2 η) (𝓝[>] 0) (𝓝 (27 / 2)) ∧ Tendsto (spinningMassEtCoeff4 η)
    (𝓝[>] 0) (𝓝 (573 / 8)) := tendsto_et3 1 (27 / 2) (573 / 8) 15 (145 / 9) (3445 / 191)
  (spinningMassEtCoeff0_sub_Q0_isBigO η) (spinningMassEtCoeff2_sub_Q2_isBigO η)
  (spinningMassEtCoeff4_sub_Q4_isBigO η) (by simp) spinningMassQ2_apply spinningMassQ4_apply
/-- Newtonian / circular-orbit limits `(1, 15/2, 105/4)` for the angular momentum `e_t` series. -/
theorem tendsto_spinningAngMomEtCoeffs (η : ℝ) : Tendsto (spinningAngMomEtCoeff0 η) (𝓝[>] 0)
    (𝓝 1) ∧ Tendsto (spinningAngMomEtCoeff2 η) (𝓝[>] 0) (𝓝 (15 / 2)) ∧ Tendsto
    (spinningAngMomEtCoeff4 η) (𝓝[>] 0) (𝓝 (105 / 4)) := tendsto_et3 1 (15 / 2) (105 / 4) 12
  (68 / 5) (556 / 35) (spinningAngMomEtCoeff0_sub_Q0_isBigO η)
  (spinningAngMomEtCoeff2_sub_Q2_isBigO η) (spinningAngMomEtCoeff4_sub_Q4_isBigO η)
  (by simp) spinningAngMomQ2_apply spinningAngMomQ4_apply


end Papers.arxiv_2305_03771

end
