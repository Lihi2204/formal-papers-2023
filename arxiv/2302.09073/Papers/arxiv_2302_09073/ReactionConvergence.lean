module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.VariationalCalculus

/-!
# Section 7 (Auxiliary): Reaction-Term Truncation Convergence at `δ^+ p^+ ≤ g^-_*`

Establishes strong convergence of the reaction pairing and modular difference along bounded weakly
convergent sequences in `\mathbb{E}` up to the critical endpoint `δ^+ p^+ ≤ g^-_*` via the
truncation `b = b_R + r_R` (`b_R = b · 1_{B_R(0) ∩ {|b| ≤ R}}`), the continuous embedding
`problemSubcriticalEmbeddingCLM`, and strong subcritical convergence of `weightedDiagEmbeddingCLM`
(`Theorem 1.2`).
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

private lemma simonenkoUpper_mono_app {p q x y : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    simonenkoUpper p q x ≤ simonenkoUpper p q y := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [simonenkoUpper_of_le_one hp hpq hx (hxy.trans hy1),
      simonenkoUpper_of_le_one hp hpq (hx.trans hxy) hy1]
    exact Real.rpow_le_rpow hx hxy hp.le
  · rw [simonenkoUpper_of_one_le hpq hy1.le]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [simonenkoUpper_of_le_one hp hpq hx hx1]
      exact (Real.rpow_le_one hx hx1 hp.le).trans
        (Real.one_le_rpow hy1.le (hp.trans_le hpq).le)
    · rw [simonenkoUpper_of_one_le hpq hx1.le]
      exact Real.rpow_le_rpow hx hxy (hp.trans_le hpq).le

private lemma abs_rpow_div_sub_rpow_div_le {p x y : ℝ} (hp : 1 < p) :
    |p⁻¹ * |x| ^ p - p⁻¹ * |y| ^ p| ≤ (|x| ^ (p - 1) + |y| ^ (p - 1)) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ p⁻¹ * s ^ p) (t ^ (p - 1)) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_rpow_const (p := p) (x := t) (Or.inr hp.le)).const_mul p⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul] at h1
  have hcont : Continuous (fun s : ℝ ↦ p⁻¹ * s ^ p) :=
    continuous_iff_continuousAt.2 fun s ↦ (hderiv s).continuousAt
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      p⁻¹ * b ^ p - p⁻¹ * a ^ p ≤ (a ^ (p - 1) + b ^ (p - 1)) * (b - a) := fun a b ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ p⁻¹ * s ^ p)
        (fun s ↦ s ^ (p - 1)) hlt hcont.continuousOn (fun t _ ↦ hderiv t)
      rw [eq_div_iff (sub_pos.2 hlt).ne'] at hsl
      have hcb : c ^ (p - 1) ≤ b ^ (p - 1) :=
        Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le (sub_pos.2 hp).le
      calc p⁻¹ * b ^ p - p⁻¹ * a ^ p = c ^ (p - 1) * (b - a) := hsl.symm
        _ ≤ b ^ (p - 1) * (b - a) := mul_le_mul_of_nonneg_right hcb (sub_nonneg.2 hab)
        _ ≤ (a ^ (p - 1) + b ^ (p - 1)) * (b - a) := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (Real.rpow_nonneg ha _)) (sub_nonneg.2 hab)
  have hdiff_le : |p⁻¹ * |x| ^ p - p⁻¹ * |y| ^ p| ≤
      (|x| ^ (p - 1) + |y| ^ (p - 1)) * abs (|x| - |y|) := by
    rcases le_total |x| |y| with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg x) hxy hp0.le) (inv_nonneg.2 hp0.le))),
        abs_sub_comm |x| |y|, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact hmono |x| |y| (abs_nonneg x) hxy
    · rw [abs_of_nonneg (sub_nonneg.2 (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg y) hyx hp0.le) (inv_nonneg.2 hp0.le))),
        abs_of_nonneg (sub_nonneg.2 hyx)]
      simpa only [add_comm] using hmono |y| |x| (abs_nonneg y) hyx
  exact hdiff_le.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y)
    (add_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (Real.rpow_nonneg (abs_nonneg y) _)))

private lemma rpow_sub_one_mul_le_weighted_young {p pPlus η a c : ℝ}
    (hp1 : 1 < p) (hp_le : p ≤ pPlus) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a ^ (p - 1) * c ≤ η * a ^ p + η ^ (-(pPlus - 1)) * c ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let α : ℝ := (p - 1) / p
  let β : ℝ := 1 / p
  have hα_nn : 0 ≤ α := div_nonneg (sub_pos.2 hp1).le hp0.le
  have hβ_nn : 0 ≤ β := div_nonneg zero_le_one hp0.le
  have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, sub_add_cancel, div_self hp0.ne']
  let X : ℝ := η * a ^ p
  let Y : ℝ := η ^ (-(p - 1)) * c ^ p
  have hX_nn : 0 ≤ X := mul_nonneg hη0.le (Real.rpow_nonneg ha _)
  have hY_nn : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hη0.le _) (Real.rpow_nonneg hc _)
  have hXα : X ^ α = η ^ ((p - 1) / p) * a ^ (p - 1) := by
    dsimp [X, α]
    rw [Real.mul_rpow hη0.le (Real.rpow_nonneg ha _), ← Real.rpow_mul ha,
      mul_comm p ((p - 1) / p), div_mul_cancel₀ _ hp0.ne']
  have hYβ : Y ^ β = η ^ (-((p - 1) / p)) * c := by
    dsimp [Y, β]
    rw [Real.mul_rpow (Real.rpow_nonneg hη0.le _) (Real.rpow_nonneg hc _),
      ← Real.rpow_mul hη0.le, ← Real.rpow_mul hc, mul_one_div_cancel hp0.ne', Real.rpow_one,
      neg_mul, one_div, div_eq_mul_inv]
  have ham := Real.geom_mean_le_arith_mean2_weighted hα_nn hβ_nn hX_nn hY_nn hαβ
  have hprod : X ^ α * Y ^ β = a ^ (p - 1) * c := by
    rw [hXα, hYβ]
    calc η ^ ((p - 1) / p) * a ^ (p - 1) * (η ^ (-((p - 1) / p)) * c)
        = (η ^ ((p - 1) / p) * η ^ (-((p - 1) / p))) * (a ^ (p - 1) * c) := by ring
      _ = 1 * (a ^ (p - 1) * c) := by rw [← Real.rpow_add hη0, add_neg_cancel, Real.rpow_zero]
      _ = a ^ (p - 1) * c := one_mul _
  rw [hprod] at ham
  have hα_le1 : α ≤ 1 := by dsimp [α]; rw [div_le_one hp0]; linarith
  have hβ_le1 : β ≤ 1 := by dsimp [β]; rw [div_le_one hp0]; exact hp1.le
  have hη_le : η ^ (-(p - 1)) ≤ η ^ (-(pPlus - 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (by linarith)
  calc a ^ (p - 1) * c ≤ α * X + β * Y := ham
    _ ≤ 1 * X + 1 * Y :=
        add_le_add (mul_le_mul_of_nonneg_right hα_le1 hX_nn)
          (mul_le_mul_of_nonneg_right hβ_le1 hY_nn)
    _ = η * a ^ p + η ^ (-(p - 1)) * c ^ p := by dsimp [X, Y]; ring
    _ ≤ η * a ^ p + η ^ (-(pPlus - 1)) * c ^ p :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le (Real.rpow_nonneg hc _))

private lemma rpow_le_sigma_add_diagTrace {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus)
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    |t| ^ p x ≤ σ ^ pMinus + σ ^ (pMinus - gPlus) * C₁⁻¹ *
      diagTrace (twoPointNFunctionOfDensity a) x |t| := by
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hbG : UniformUnitBoundsOn Set.univ (diagTrace (twoPointNFunctionOfDensity a)) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun y _ ↦ hbf_bd y (mem_univ y) y (mem_univ y)⟩
  have hGx_nn : 0 ≤ diagTrace (twoPointNFunctionOfDensity a) x |t| :=
    (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _
  have hpg_neg : pMinus - gPlus ≤ 0 := by linarith [hexp.hp_le, hexp.hp_lt_g, h.hg_le]
  have h1_le_sig : 1 ≤ σ ^ (pMinus - gPlus) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ0 hσ1 hpg_neg
  rcases le_or_gt |t| σ with hle_s | hgt_s
  · have hpow : |t| ^ p x ≤ σ ^ pMinus :=
      (Real.rpow_le_rpow (abs_nonneg t) hle_s (zero_lt_one.trans (hexp.hp_gt_one x)).le).trans
        (Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 (hexp.hp_bd x).1)
    exact hpow.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hGx_nn))
  · have hGlow := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
      h.isGenNFunction_univ.diagTrace hbG (mem_univ x) |t|).1
    rw [abs_abs] at hGlow
    rcases le_or_gt |t| 1 with hle1 | hgt1
    · rw [simonenkoLower_of_le_one h.hg_pos h.hg_le (abs_nonneg t) hle1] at hGlow
      have hpow1 : |t| ^ p x ≤ |t| ^ pMinus :=
        Real.rpow_le_rpow_of_exponent_ge (hσ0.trans hgt_s) hle1 (hexp.hp_bd x).1
      have hpow2 : |t| ^ (pMinus - gPlus) ≤ σ ^ (pMinus - gPlus) :=
        Real.rpow_le_rpow_of_nonpos hσ0 hgt_s.le hpg_neg
      have hsplit : |t| ^ pMinus = |t| ^ (pMinus - gPlus) * |t| ^ gPlus := by
        rw [← Real.rpow_add (hσ0.trans hgt_s)]; ring_nf
      calc |t| ^ p x ≤ |t| ^ (pMinus - gPlus) * |t| ^ gPlus := hpow1.trans_eq hsplit
        _ ≤ σ ^ (pMinus - gPlus) * |t| ^ gPlus :=
            mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (abs_nonneg t) _)
        _ = σ ^ (pMinus - gPlus) * C₁⁻¹ * (C₁ * |t| ^ gPlus) := by
            rw [mul_assoc, inv_mul_cancel_left₀ hC₁.ne']
        _ ≤ σ ^ (pMinus - gPlus) * C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x |t| :=
            mul_le_mul_of_nonneg_left hGlow (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hσ0.le _)
    · rw [simonenkoLower_of_one_le h.hg_le hgt1.le] at hGlow
      have hpow : |t| ^ p x ≤ |t| ^ gMinus :=
        Real.rpow_le_rpow_of_exponent_le hgt1.le ((hexp.hp_bd x).2.trans hexp.hp_lt_g.le)
      have hbd : |t| ^ p x ≤ C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x |t| :=
        hpow.trans (by rw [← inv_mul_cancel_left₀ hC₁.ne' (|t| ^ gMinus)]
                       exact mul_le_mul_of_nonneg_left hGlow (inv_nonneg.2 hC₁.le))
      have hbd2 : C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x |t| ≤
          σ ^ (pMinus - gPlus) * C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x |t| := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (inv_nonneg.2 hC₁.le) hGx_nn) h1_le_sig
      exact (hbd.trans hbd2).trans (le_add_of_nonneg_left (Real.rpow_nonneg hσ0.le _))

private lemma rpow_sub_one_add_mul_le_varPower {p pPlus x y z : ℝ}
    (hp1 : 1 < p) (hp_le : p ≤ pPlus) :
    (|x| ^ (p - 1) + |y| ^ (p - 1)) * |z| ≤
      pPlus * ((p⁻¹ * |x| ^ p) + (p⁻¹ * |y| ^ p) + 2 * (p⁻¹ * |z| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h1 := rpow_sub_one_mul_le_weighted_young hp1 hp_le zero_lt_one le_rfl
    (abs_nonneg x) (abs_nonneg z)
  have h2 := rpow_sub_one_mul_le_weighted_young hp1 hp_le zero_lt_one le_rfl
    (abs_nonneg y) (abs_nonneg z)
  rw [one_mul, neg_sub, Real.one_rpow, one_mul] at h1 h2
  have hpp : ∀ w : ℝ, |w| ^ p ≤ pPlus * (p⁻¹ * |w| ^ p) := fun w ↦ by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg w) _)
      (by rw [le_mul_inv_iff₀ hp0, one_mul]; exact hp_le)
  calc (|x| ^ (p - 1) + |y| ^ (p - 1)) * |z|
      = |x| ^ (p - 1) * |z| + |y| ^ (p - 1) * |z| := by ring
    _ ≤ (|x| ^ p + |z| ^ p) + (|y| ^ p + |z| ^ p) := add_le_add h1 h2
    _ = |x| ^ p + |y| ^ p + 2 * |z| ^ p := by ring
    _ ≤ pPlus * (p⁻¹ * |x| ^ p) + pPlus * (p⁻¹ * |y| ^ p) + 2 * (pPlus * (p⁻¹ * |z| ^ p)) :=
        add_le_add (add_le_add (hpp x) (hpp y)) (mul_le_mul_of_nonneg_left (hpp z) zero_le_two)
    _ = pPlus * ((p⁻¹ * |x| ^ p) + (p⁻¹ * |y| ^ p) + 2 * (p⁻¹ * |z| ^ p)) := by ring

private lemma abs_rpow_sub_two_mul {p t : ℝ} (hp1 : 1 < p) :
    abs (|t| ^ (p - 2) * t) = |t| ^ (p - 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [(sub_pos.2 hp1).ne']
  · have ht_pos : 0 < |t| := abs_pos.2 ht
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_add_one ht_pos.ne', show p - 2 + 1 = p - 1 by ring]

private lemma integrable_abs_b_mul_rpow_diff {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (v u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    Integrable (fun x ↦ |b x| * (|v x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v - u₀) x|)
      volume := by
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  have h1 := (energyFDeriv_apply h hs_hi hbf ha1 hV₁ hexp b v (v - u₀)).1.abs
  have h2 := (energyFDeriv_apply h hs_hi hbf ha1 hV₁ hexp b u₀ (v - u₀)).1.abs
  have heq : ∀ w : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
      (fun x ↦ |b x * |w x| ^ (p x - 2) * w x * (v - u₀) x|) =
        fun x ↦ |b x| * |w x| ^ (p x - 1) * |(v - u₀) x| := fun w ↦ by
    ext x
    rw [abs_mul, abs_mul, abs_mul, mul_assoc |b x|, ← abs_mul (|w x| ^ (p x - 2)) (w x),
      abs_rpow_sub_two_mul (hexp.hp_gt_one x)]
  rw [heq v] at h1
  rw [heq u₀] at h2
  exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

private lemma young_varPower_weight_le_rc {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ x, 0 ≤ w_wt x)
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    w_wt x * varPowerNFunction p x τ ≤
      varPowerNFunction (fun y ↦ δ y * p y) x τ +
        varPowerNFunction (conjExpVar δ) x (w_wt x) := by
  have hp1 : 1 < p x := hexp.hp_gt_one x
  have hp0 : 0 < p x := zero_lt_one.trans hp1
  have hd1 : 1 < δ x := hexp.hδ_gt_one x
  have hd0 : 0 < δ x := zero_lt_one.trans hd1
  have hq1 : 1 < δ x * p x := hexp.hq_gt_one x
  have hc1 : 1 < conjExpVar δ x := hexp.conjExpVar_gt_one x
  have hc0 : 0 < conjExpVar δ x := zero_lt_one.trans hc1
  rw [varPowerNFunction_apply p hp1, varPowerNFunction_apply (fun y ↦ δ y * p y) hq1,
    varPowerNFunction_apply (conjExpVar δ) hc1, abs_of_nonneg (hw_nn x)]
  let α : ℝ := (δ x)⁻¹
  let β : ℝ := (conjExpVar δ x)⁻¹
  have hα_nn : 0 ≤ α := inv_nonneg.2 hd0.le
  have hβ_nn : 0 ≤ β := inv_nonneg.2 hc0.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [conjExpVar_apply]
    have hsub : δ x - 1 ≠ 0 := (sub_pos.2 hd1).ne'
    field_simp [hd0.ne', hsub]
    ring
  let X : ℝ := |τ| ^ (δ x * p x)
  let Y : ℝ := w_wt x ^ conjExpVar δ x
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (abs_nonneg τ) _
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg (hw_nn x) _
  have hXα : X ^ α = |τ| ^ p x := by
    dsimp [X, α]
    rw [← Real.rpow_mul (abs_nonneg τ), mul_comm (δ x) (p x), mul_assoc,
      mul_inv_cancel₀ hd0.ne', mul_one]
  have hYβ : Y ^ β = w_wt x := by
    dsimp [Y, β]
    rw [← Real.rpow_mul (hw_nn x), mul_inv_cancel₀ hc0.ne', Real.rpow_one]
  have ham := Real.geom_mean_le_arith_mean2_weighted hα_nn hβ_nn hX_nn hY_nn hαβ
  rw [hXα, hYβ] at ham
  have hdiv := div_le_div_of_nonneg_right ham hp0.le
  have h1 : α * X / p x = |τ| ^ (δ x * p x) / (δ x * p x) := by
    dsimp [α, X]; rw [inv_mul_eq_div, div_div]
  have h2 : β * Y / p x ≤ w_wt x ^ conjExpVar δ x / conjExpVar δ x := by
    dsimp [β, Y]
    rw [inv_mul_eq_div]
    exact div_le_self (div_nonneg hY_nn hc0.le) hp1.le
  calc w_wt x * (|τ| ^ p x / p x)
      = |τ| ^ p x * w_wt x / p x := by ring
    _ ≤ (α * X + β * Y) / p x := hdiv
    _ = α * X / p x + β * Y / p x := add_div _ _ _
    _ ≤ |τ| ^ (δ x * p x) / (δ x * p x) + w_wt x ^ conjExpVar δ x / conjExpVar δ x :=
        add_le_add (le_of_eq h1) h2

private lemma tendsto_integral_abs_b_mul_rpow_diff_zero {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hq_fact : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [hc_fact : Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    {v : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M)
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (v k))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    Tendsto (fun k ↦ ∫ x, |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) *
        |(v k - u₀) x| ∂volume) atTop (𝓝 0) := by
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let q := fun x ↦ δ x * p x
  let G := twoPointNFunctionOfDensity a
  let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp
  let T_G := weightedDiagEmbeddingCLM (d := d) (s := s) (G := G) hV.1
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max 1 (max M ‖u₀‖ + ‖u₀‖)
  have hv_le : ∀ k, ‖v k‖ ≤ M' := fun k ↦
    (hM k).trans ((le_max_left M ‖u₀‖).trans
      ((le_add_of_nonneg_right (norm_nonneg u₀)).trans (le_max_right 1 _)))
  have hu0_le : ‖u₀‖ ≤ M' :=
    (le_add_of_nonneg_left (le_trans (norm_nonneg u₀) (le_max_right M ‖u₀‖))).trans
      (le_max_right _ _)
  have hdiff_le : ∀ k, ‖v k - u₀‖ ≤ M' := fun k ↦
    (norm_sub_le _ _).trans ((add_le_add ((hM k).trans (le_max_left _ _)) le_rfl).trans
      (le_max_right _ _))
  have hq_lo_pos : 0 < δMinus * pMinus := zero_lt_one.trans hexp.hq_lo
  have hsc_q := hexp.density_q.2.hasUniformScalingBoundsOn hexp.density_q.1 hq_lo_pos hexp.hq_le
  let M_q : ℝ := max 1 (simonenkoUpper (δMinus * pMinus) (δPlus * pPlus) (‖T_q‖ * M'))
  have hq_mod_le : ∀ w : WeightedFractionalMusielakSobolev d s G V, ‖w‖ ≤ M' →
      Integrable (fun x ↦ varPowerNFunction q x |w x|) volume ∧
      ∫ x, varPowerNFunction q x |w x| ∂volume ≤ M_q := fun w hw_le ↦ by
    have hi := integrable_of_memGenMusielakOrlicz hq_fact.out hsc_q
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_q w))
    have hcongr : (fun x ↦ varPowerNFunction q x ‖(T_q w) x‖) =ᵐ[volume]
        fun x ↦ varPowerNFunction q x |w x| :=
      (coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp w).mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs]
    refine ⟨hi.congr hcongr, ?_⟩
    rw [← integral_congr_ae hcongr, ← musielakIntegral_def]
    exact ((MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hq_lo_pos hexp.hq_le
      hsc_q (T_q w)).trans (simonenkoUpper_mono_app hq_lo_pos hexp.hq_le (norm_nonneg _)
      ((T_q.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))))).trans
      (le_max_right _ _)
  let M_G : ℝ := max 1 (simonenkoUpper gMinus gPlus (‖T_G‖ * M'))
  have hG_mod_le : ∀ w : WeightedFractionalMusielakSobolev d s G V, ‖w‖ ≤ M' →
      Integrable (fun x ↦ diagTrace G x |w x|) volume ∧
      ∫ x, diagTrace G x |w x| ∂volume ≤ M_G := fun w hw_le ↦ by
    have hi := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_G w))
    have hcongr : (fun x ↦ diagTrace G x ‖(T_G w) x‖) =ᵐ[volume]
        fun x ↦ diagTrace G x |w x| :=
      (coeFn_weightedDiagEmbeddingCLM hV.1 w).mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs]
    refine ⟨hi.congr hcongr, ?_⟩
    rw [← integral_congr_ae hcongr, ← musielakIntegral_def]
    exact ((MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ.diagTrace_univ (T_G w)).trans
      (simonenkoUpper_mono_app h.hg_pos h.hg_le (norm_nonneg _)
      ((T_G.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))))).trans
      (le_max_right _ _)
  have hG_mod0 : Tendsto (fun k ↦ ∫ x, diagTrace G x |(v k - u₀) x| ∂volume) atTop (𝓝 0) := by
    have h0 := (MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
      h.hg_pos h.hg_le h.hasUniformScalingBounds_univ.diagTrace_univ
      (fun k ↦ T_G (v k) - T_G u₀)).1 (tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_weightedDiagEmbeddingCLM_of_weak_tendsto_of_bdd h hs_hi hbf ha1 hV ⟨M, hM⟩ hw))
    refine h0.congr fun k ↦ ?_
    rw [← map_sub, musielakIntegral_def]
    exact integral_congr_ae ((coeFn_weightedDiagEmbeddingCLM hV.1 (v k - u₀)).mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs])
  have hc_lo_pos : 0 < δPlus / (δPlus - 1) := zero_lt_one.trans hexp.conjExpVar_lo
  have hsc_c := hexp.density_conj.2.hasUniformScalingBoundsOn hexp.density_conj.1 hc_lo_pos
    hexp.conjExpVar_le
  have hb_int_c : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖b x‖) volume :=
    integrable_of_memGenMusielakOrlicz hc_fact.out hsc_c
      (MusielakOrliczSpace.memGenMusielakOrlicz b)
  have hb_meas : Measurable (fun x ↦ |b x|) :=
    continuous_abs.measurable.comp (MusielakOrliczSpace.stronglyMeasurable b).measurable
  have hpPlus_pos : 0 < pPlus := hexp.hpPlus_pos
  have hM_q_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_G_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hC₁, _, _⟩ := assumesBf_iff.1 hbf
  rw [Metric.tendsto_atTop]
  intro ε hε
  classical
  let η : ℝ := ε / (4 * (pPlus * (4 * M_q) + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun R ↦
    {x ∈ Metric.ball 0 (R : ℝ) | |b x| ≤ (R : ℝ)}
  have hS_meas : ∀ R, MeasurableSet (S R) := fun R ↦
    measurableSet_ball.inter (measurableSet_le hb_meas measurable_const)
  let r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun R x ↦ if x ∈ S R then 0 else |b x|
  let F_maj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    simonenkoUpper (δPlus / (δPlus - 1)) (δMinus / (δMinus - 1)) η⁻¹ *
      varPowerNFunction (conjExpVar δ) x ‖b x‖
  have h_meas_R : ∀ R : ℕ, AEStronglyMeasurable
      (fun x ↦ varPowerNFunction (conjExpVar δ) x (r R x / η)) volume := fun R ↦
    hc_fact.out.aestronglyMeasurable_comp
      ((Measurable.ite (hS_meas R) measurable_const hb_meas).div_const η).aestronglyMeasurable
  have h_dom : ∀ R : ℕ, ∀ x,
      ‖varPowerNFunction (conjExpVar δ) x (r R x / η)‖ ≤ F_maj x := fun R x ↦ by
    rw [Real.norm_of_nonneg ((hc_fact.out.isNFunction x).nonneg _)]
    have hsc := (hasScalingBounds_iff.1 (hsc_c x (mem_univ x)) ‖b x‖ (norm_nonneg _)
      η⁻¹ (inv_pos.2 hη_pos).le).2
    have hr_nn : 0 ≤ r R x / η := by dsimp only [r]; split_ifs <;> positivity
    have hr_le : r R x / η ≤ ‖b x‖ * η⁻¹ := by
      dsimp only [r]; rw [Real.norm_eq_abs, div_eq_mul_inv]
      split_ifs
      · rw [zero_mul]
        exact mul_nonneg (abs_nonneg (b x)) (inv_nonneg.2 hη_pos.le)
      · exact le_rfl
    exact ((hc_fact.out.isNFunction x).strictMonoOn_Ici.monotoneOn hr_nn
      (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hη_pos.le)) hr_le).trans hsc
  have hr_int : ∀ R : ℕ,
      Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x (r R x / η)) volume := fun R ↦
    (hb_int_c.const_mul _).mono' (h_meas_R R) (Eventually.of_forall (h_dom R))
  have hr_lim : Tendsto (fun R : ℕ ↦
      ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℕ ↦
        ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume)
        atTop (𝓝 (∫ _, (0 : ℝ) ∂volume)) :=
      tendsto_integral_of_dominated_convergence F_maj h_meas_R (hb_int_c.const_mul _)
        (fun R ↦ Eventually.of_forall (h_dom R)) (Eventually.of_forall fun x ↦ by
          obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
          obtain ⟨N₂, hN₂⟩ := exists_nat_ge |b x|
          refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun R hR ↦ ?_
          have hxS : x ∈ S R := ⟨by
              rw [Metric.mem_ball, dist_zero_right]
              exact hN₁.trans_le (Nat.cast_le.2 ((le_max_left N₁ N₂).trans hR)),
            hN₂.trans (Nat.cast_le.2 ((le_max_right N₁ N₂).trans hR))⟩
          simp [r, hxS])
    simpa using h0
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hr_lim (ε / (16 * (pPlus * η + 1)))
    (by positivity)
  let R : ℕ := max 1 R₀
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hR_tail : ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume <
      ε / (16 * (pPlus * η + 1)) := by
    have h1 := hR₀ R (le_max_right 1 R₀)
    have hnn : 0 ≤ ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume :=
      integral_nonneg fun x ↦ (hc_fact.out.isNFunction x).nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  let V_R : ℝ := volume.real (S R)
  have hS_fin : volume (S R) ≠ ∞ :=
    ((measure_mono fun y (hy : y ∈ S R) ↦ hy.1).trans_lt measure_ball_lt_top).ne
  let η₂ : ℝ := min 1 (ε / (16 * (R : ℝ) * (V_R + C₁⁻¹ * M_G + 1)))
  have hη₂_pos : 0 < η₂ := lt_min zero_lt_one (by positivity)
  have hη₂_le1 : η₂ ≤ 1 := min_le_left _ _
  let A_σ : ℝ := 2 * (R : ℝ) * η₂ ^ (-(pPlus - 1))
  have hA_σ_pos : 0 < A_σ := by positivity
  let σ : ℝ := min 1 ((ε / (8 * (A_σ * V_R + 1))) ^ (1 / pMinus))
  have hσ_pos : 0 < σ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hσ_le1 : σ ≤ 1 := min_le_left _ _
  let B_G : ℝ := A_σ * (σ ^ (pMinus - gPlus) * C₁⁻¹)
  have hB_G_pos : 0 < B_G := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hG_mod0 (ε / (8 * B_G)) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hG_small : ∫ x, diagTrace G x |(v k - u₀) x| ∂volume < ε / (8 * B_G) := by
    have h1 := hK k hk
    have hnn : 0 ≤ ∫ x, diagTrace G x |(v k - u₀) x| ∂volume :=
      integral_nonneg fun x ↦ (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hmain_int := integrable_abs_b_mul_rpow_diff h hs_hi hbf ha1 hV.1 hexp b (v k) u₀
  have h_out : ∫ x in (S R)ᶜ,
      |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x| ∂volume < ε / 2 := by
    obtain ⟨hi_qv, hle_qv⟩ := hq_mod_le (v k) (hv_le k)
    obtain ⟨hi_qu, hle_qu⟩ := hq_mod_le u₀ hu0_le
    obtain ⟨hi_qd, hle_qd⟩ := hq_mod_le (v k - u₀) (hdiff_le k)
    have hi_qvu : Integrable (fun x ↦ varPowerNFunction q x |v k x| +
        varPowerNFunction q x |u₀ x|) volume := hi_qv.add hi_qu
    have hq_sub_int : Integrable (fun x ↦ varPowerNFunction q x |v k x| +
        varPowerNFunction q x |u₀ x| + 2 * varPowerNFunction q x |(v k - u₀) x|) volume :=
      hi_qvu.add (hi_qd.const_mul 2)
    have hmaj_int : Integrable (fun x ↦ pPlus * η * (varPowerNFunction q x |v k x| +
        varPowerNFunction q x |u₀ x| + 2 * varPowerNFunction q x |(v k - u₀) x| +
        4 * varPowerNFunction (conjExpVar δ) x (r R x / η))) volume :=
      (hq_sub_int.add ((hr_int R).const_mul 4)).const_mul (pPlus * η)
    have hpt_out : ∀ᵐ x ∂volume.restrict (S R)ᶜ,
        |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x| ≤
          pPlus * η * (varPowerNFunction q x |v k x| + varPowerNFunction q x |u₀ x| +
            2 * varPowerNFunction q x |(v k - u₀) x| +
            4 * varPowerNFunction (conjExpVar δ) x (r R x / η)) := by
      refine (ae_restrict_mem (hS_meas R).compl).mono fun x hx ↦ ?_
      have hx_not : x ∉ S R := by simpa using hx
      have hr_eq : r R x = |b x| := by simp [r, hx_not]
      have hp1 : 1 < p x := hexp.hp_gt_one x
      have hsum_p := rpow_sub_one_add_mul_le_varPower hp1 (hexp.hp_bd x).2
        (x := v k x) (y := u₀ x) (z := (v k - u₀) x)
      have hvp : ∀ w : WeightedFractionalMusielakSobolev d s G V,
          (p x)⁻¹ * |w x| ^ p x = varPowerNFunction p x |w x| := fun w ↦ by
        rw [varPowerNFunction_apply p hp1, abs_abs, div_eq_inv_mul]
      rw [hvp (v k), hvp u₀, hvp (v k - u₀)] at hsum_p
      have hy : ∀ w : WeightedFractionalMusielakSobolev d s G V,
          (r R x / η) * varPowerNFunction p x |w x| ≤
            varPowerNFunction q x |w x| + varPowerNFunction (conjExpVar δ) x (r R x / η) :=
        fun w ↦ young_varPower_weight_le_rc hexp
          (fun y ↦ div_nonneg (by dsimp only [r]; split_ifs <;> positivity) hη_pos.le) x |w x|
      calc |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x|
          = r R x * ((|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x|) := by
            rw [hr_eq]; ring
        _ ≤ r R x * (pPlus * (varPowerNFunction p x |v k x| + varPowerNFunction p x |u₀ x| +
              2 * varPowerNFunction p x |(v k - u₀) x|)) :=
            mul_le_mul_of_nonneg_left hsum_p (by rw [hr_eq]; exact abs_nonneg _)
        _ = pPlus * η * ((r R x / η) * varPowerNFunction p x |v k x| +
              (r R x / η) * varPowerNFunction p x |u₀ x| +
              2 * ((r R x / η) * varPowerNFunction p x |(v k - u₀) x|)) := by
            field_simp [hη_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
              linarith [hy (v k), hy u₀, hy (v k - u₀)]) (by positivity)
    have hle_c := integral_mono_ae hmain_int.integrableOn hmaj_int.integrableOn hpt_out
    have hle_tot : ∫ x in (S R)ᶜ, pPlus * η * (varPowerNFunction q x |v k x| +
          varPowerNFunction q x |u₀ x| + 2 * varPowerNFunction q x |(v k - u₀) x| +
          4 * varPowerNFunction (conjExpVar δ) x (r R x / η)) ∂volume ≤
        ∫ x, pPlus * η * (varPowerNFunction q x |v k x| + varPowerNFunction q x |u₀ x| +
          2 * varPowerNFunction q x |(v k - u₀) x| +
          4 * varPowerNFunction (conjExpVar δ) x (r R x / η)) ∂volume :=
      setIntegral_le_integral hmaj_int (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (add_nonneg ((hq_fact.out.isNFunction x).nonneg _)
          ((hq_fact.out.isNFunction x).nonneg _))
          (mul_nonneg zero_le_two ((hq_fact.out.isNFunction x).nonneg _)))
          (mul_nonneg (by norm_num) ((hc_fact.out.isNFunction x).nonneg _))))
    have hfull_eq : ∫ x, pPlus * η * (varPowerNFunction q x |v k x| +
          varPowerNFunction q x |u₀ x| + 2 * varPowerNFunction q x |(v k - u₀) x| +
          4 * varPowerNFunction (conjExpVar δ) x (r R x / η)) ∂volume =
        pPlus * η * (∫ x, varPowerNFunction q x |v k x| ∂volume +
          ∫ x, varPowerNFunction q x |u₀ x| ∂volume +
          2 * ∫ x, varPowerNFunction q x |(v k - u₀) x| ∂volume) +
        4 * (pPlus * η) * ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume := by
      rw [integral_const_mul, integral_add hq_sub_int ((hr_int R).const_mul 4),
        integral_add hi_qvu (hi_qd.const_mul 2), integral_add hi_qv hi_qu,
        integral_const_mul, integral_const_mul]
      ring
    have h1 : pPlus * η * (∫ x, varPowerNFunction q x |v k x| ∂volume +
          ∫ x, varPowerNFunction q x |u₀ x| ∂volume +
          2 * ∫ x, varPowerNFunction q x |(v k - u₀) x| ∂volume) ≤ ε / 4 := by
      have hsub : pPlus * η * (∫ x, varPowerNFunction q x |v k x| ∂volume +
            ∫ x, varPowerNFunction q x |u₀ x| ∂volume +
            2 * ∫ x, varPowerNFunction q x |(v k - u₀) x| ∂volume) ≤
          pPlus * η * (4 * M_q) :=
        mul_le_mul_of_nonneg_left (by linarith [hle_qv, hle_qu, hle_qd]) (by positivity)
      refine hsub.trans ?_
      dsimp only [η]
      have hden : pPlus * (4 * M_q) + 1 ≠ 0 := by positivity
      rw [show pPlus * (ε / (4 * (pPlus * (4 * M_q) + 1))) * (4 * M_q) =
          (ε / 4) * ((pPlus * (4 * M_q)) / (pPlus * (4 * M_q) + 1)) by field_simp [hden]]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    have h2 : 4 * (pPlus * η) *
        ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume < ε / 4 := by
      calc 4 * (pPlus * η) * ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume
          ≤ 4 * (pPlus * η + 1) *
              ∫ x, varPowerNFunction (conjExpVar δ) x (r R x / η) ∂volume :=
            mul_le_mul_of_nonneg_right (by linarith)
              (integral_nonneg fun x ↦ (hc_fact.out.isNFunction x).nonneg _)
        _ < 4 * (pPlus * η + 1) * (ε / (16 * (pPlus * η + 1))) :=
            mul_lt_mul_of_pos_left hR_tail (by positivity)
        _ = ε / 4 := by
            have hden : pPlus * η + 1 ≠ 0 := by positivity
            field_simp [hden]; norm_num
    linarith [hle_c.trans hle_tot]
  have h_in : ∫ x in S R,
      |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x| ∂volume < ε / 2 := by
    obtain ⟨hi_Gv, hle_Gv⟩ := hG_mod_le (v k) (hv_le k)
    obtain ⟨hi_Gu, hle_Gu⟩ := hG_mod_le u₀ hu0_le
    have hi_Gd := (hG_mod_le (v k - u₀) (hdiff_le k)).1
    have hi1 : IntegrableOn (fun _ ↦ (R : ℝ) * η₂ * 2 + A_σ * σ ^ pMinus) (S R) volume :=
      integrableOn_const hS_fin
    have hi2 : IntegrableOn (fun x ↦ (R : ℝ) * η₂ * C₁⁻¹ * (diagTrace G x |v k x| +
        diagTrace G x |u₀ x|)) (S R) volume :=
      ((hi_Gv.add hi_Gu).const_mul ((R : ℝ) * η₂ * C₁⁻¹)).integrableOn
    have hi12 : IntegrableOn (fun x ↦ ((R : ℝ) * η₂ * 2 + A_σ * σ ^ pMinus) +
        (R : ℝ) * η₂ * C₁⁻¹ * (diagTrace G x |v k x| + diagTrace G x |u₀ x|)) (S R) volume :=
      hi1.add hi2
    have hi3 : IntegrableOn (fun x ↦ B_G * diagTrace G x |(v k - u₀) x|) (S R) volume :=
      (hi_Gd.const_mul B_G).integrableOn
    have hpt_in : ∀ᵐ x ∂volume.restrict (S R),
        |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x| ≤
          ((R : ℝ) * η₂ * 2 + A_σ * σ ^ pMinus) +
            (R : ℝ) * η₂ * C₁⁻¹ * (diagTrace G x |v k x| + diagTrace G x |u₀ x|) +
            B_G * diagTrace G x |(v k - u₀) x| := by
      refine (ae_restrict_mem (hS_meas R)).mono fun x hx ↦ ?_
      have hp1 : 1 < p x := hexp.hp_gt_one x
      have hp_le : p x ≤ pPlus := (hexp.hp_bd x).2
      have hy1 := rpow_sub_one_mul_le_weighted_young hp1 hp_le hη₂_pos hη₂_le1
        (abs_nonneg (v k x)) (abs_nonneg ((v k - u₀) x))
      have hy2 := rpow_sub_one_mul_le_weighted_young hp1 hp_le hη₂_pos hη₂_le1
        (abs_nonneg (u₀ x)) (abs_nonneg ((v k - u₀) x))
      have h1v := rpow_le_sigma_add_diagTrace h hbf hexp zero_lt_one le_rfl x (v k x)
      have h1u := rpow_le_sigma_add_diagTrace h hbf hexp zero_lt_one le_rfl x (u₀ x)
      rw [Real.one_rpow, Real.one_rpow, one_mul] at h1v h1u
      have h1d := rpow_le_sigma_add_diagTrace h hbf hexp hσ_pos hσ_le1 x ((v k - u₀) x)
      calc |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x|
          = |b x| * ((|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x|) := by ring
        _ ≤ (R : ℝ) * ((|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) * |(v k - u₀) x|) :=
            mul_le_mul_of_nonneg_right hx.2 (by positivity)
        _ ≤ (R : ℝ) * ((η₂ * |v k x| ^ p x + η₂ ^ (-(pPlus - 1)) * |(v k - u₀) x| ^ p x) +
              (η₂ * |u₀ x| ^ p x + η₂ ^ (-(pPlus - 1)) * |(v k - u₀) x| ^ p x)) :=
            mul_le_mul_of_nonneg_left (by linarith [hy1, hy2]) hR_pos.le
        _ = (R : ℝ) * η₂ * (|v k x| ^ p x + |u₀ x| ^ p x) + A_σ * |(v k - u₀) x| ^ p x := by
            dsimp only [A_σ]; ring
        _ ≤ (R : ℝ) * η₂ * (2 + C₁⁻¹ * (diagTrace G x |v k x| + diagTrace G x |u₀ x|)) +
              A_σ * (σ ^ pMinus + σ ^ (pMinus - gPlus) * C₁⁻¹ * diagTrace G x |(v k - u₀) x|) :=
            add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (mul_le_mul_of_nonneg_left h1d hA_σ_pos.le)
        _ = _ := by dsimp only [B_G]; ring
    have hle_s := integral_mono_ae hmain_int.integrableOn (hi12.add hi3) hpt_in
    dsimp only [Pi.add_apply] at hle_s
    rw [integral_add hi12 hi3, integral_add hi1 hi2, setIntegral_const, smul_eq_mul,
      integral_const_mul, integral_const_mul] at hle_s
    have h_int_vu : ∫ x in S R, (diagTrace G x |v k x| + diagTrace G x |u₀ x|) ∂volume ≤
        2 * M_G := by
      have h1 := setIntegral_le_integral (s := S R) (hi_Gv.add hi_Gu) (Eventually.of_forall fun x ↦
        add_nonneg ((h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _)
          ((h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _))
      dsimp only [Pi.add_apply] at h1
      rw [integral_add hi_Gv hi_Gu] at h1
      linarith
    have h_int_d : ∫ x in S R, diagTrace G x |(v k - u₀) x| ∂volume ≤
        ∫ x, diagTrace G x |(v k - u₀) x| ∂volume :=
      setIntegral_le_integral hi_Gd (Eventually.of_forall fun x ↦
        (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg _)
    have h_term1 : (R : ℝ) * η₂ * (2 * V_R + C₁⁻¹ * (2 * M_G)) ≤ ε / 4 := by
      have h1 : (R : ℝ) * η₂ * (2 * V_R + C₁⁻¹ * (2 * M_G)) ≤
          (R : ℝ) * (ε / (16 * (R : ℝ) * (V_R + C₁⁻¹ * M_G + 1))) *
            (2 * (V_R + C₁⁻¹ * M_G + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) hR_pos.le) (by linarith)
          (by positivity) (by positivity)
      have h2 : (R : ℝ) * (ε / (16 * (R : ℝ) * (V_R + C₁⁻¹ * M_G + 1))) *
          (2 * (V_R + C₁⁻¹ * M_G + 1)) = ε / 8 := by
        have hV_ne' : V_R * C₁ + M_G + C₁ ≠ 0 := by positivity
        field_simp [hR_pos.ne', hV_ne', hC₁.ne']; norm_num
      linarith
    have h_term2 : A_σ * (V_R * σ ^ pMinus) ≤ ε / 8 := by
      have hσ_pow : σ ^ pMinus ≤ ε / (8 * (A_σ * V_R + 1)) := by
        have hr := Real.rpow_le_rpow hσ_pos.le (min_le_right _ _) hexp.hp_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.hp_pos.ne',
          Real.rpow_one] at hr
      calc A_σ * (V_R * σ ^ pMinus) = (A_σ * V_R) * σ ^ pMinus := by ring
        _ ≤ (A_σ * V_R + 1) * (ε / (8 * (A_σ * V_R + 1))) :=
            mul_le_mul (by linarith) hσ_pow (Real.rpow_nonneg hσ_pos.le _) (by positivity)
        _ = ε / 8 := by
            have hden : A_σ * V_R + 1 ≠ 0 := by positivity
            field_simp [hden]
    have h_term3 : B_G * ∫ x, diagTrace G x |(v k - u₀) x| ∂volume < ε / 8 :=
      (mul_lt_mul_of_pos_left hG_small hB_G_pos).trans_eq (by field_simp [hB_G_pos.ne'])
    have hm2 : (R : ℝ) * η₂ * C₁⁻¹ * ∫ x in S R, (diagTrace G x |v k x| +
        diagTrace G x |u₀ x|) ∂volume ≤ (R : ℝ) * η₂ * C₁⁻¹ * (2 * M_G) :=
      mul_le_mul_of_nonneg_left h_int_vu (by positivity)
    have hm3 : B_G * ∫ x in S R, diagTrace G x |(v k - u₀) x| ∂volume ≤
        B_G * ∫ x, diagTrace G x |(v k - u₀) x| ∂volume :=
      mul_le_mul_of_nonneg_left h_int_d hB_G_pos.le
    change _ ≤ _ at hle_s
    linarith [show V_R * ((R : ℝ) * η₂ * 2 + A_σ * σ ^ pMinus) +
        (R : ℝ) * η₂ * C₁⁻¹ * (2 * M_G) =
        (R : ℝ) * η₂ * (2 * V_R + C₁⁻¹ * (2 * M_G)) + A_σ * (V_R * σ ^ pMinus) by ring]
  have hsplit := integral_add_compl (hS_meas R) hmain_int
  have hnn : 0 ≤ ∫ x, |b x| * (|v k x| ^ (p x - 1) + |u₀ x| ^ (p x - 1)) *
      |(v k - u₀) x| ∂volume :=
    integral_nonneg fun x ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hsplit]
  linarith

/-- Strong convergence to `0` of the weighted reaction derivative pairing along any bounded weakly
convergent sequence in `\mathbb{E}`, valid up to the critical endpoint `δ^+ p^+ ≤ g^-_*`. -/
theorem tendsto_reaction_pairing_zero {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    {v : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M)
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (v k))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    let _hp : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
    let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp
    let T_pos := (weightPosCLM hexp b).comp T_q
    let T_neg := (weightNegCLM hexp b).comp T_q
    Tendsto (fun k ↦
      (musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_pos (v k)) -
        musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_pos u₀)) (T_pos (v k) - T_pos u₀) -
      (musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_neg (v k)) -
        musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_neg u₀)) (T_neg (v k) - T_neg u₀)) atTop (𝓝 0) := by
  intro _hp T_q T_pos T_neg
  refine squeeze_zero_norm (fun k ↦ ?_)
    (tendsto_integral_abs_b_mul_rpow_diff_zero h hs_hi hbf ha1 hV hexp b hbdd hw)
  have h1 := musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightPos b)
    (weightPos_nonneg b) (integrable_weightPos hexp b) (T_q (v k)) (T_q (v k - u₀))
  have h2 := musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightPos b)
    (weightPos_nonneg b) (integrable_weightPos hexp b) (T_q u₀) (T_q (v k - u₀))
  have h3 := musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightNeg b)
    (weightNeg_nonneg b) (integrable_weightNeg hexp b) (T_q (v k)) (T_q (v k - u₀))
  have h4 := musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightNeg b)
    (weightNeg_nonneg b) (integrable_weightNeg hexp b) (T_q u₀) (T_q (v k - u₀))
  have hae_eq : (fun x ↦
      (weightPos b x * |(T_q (v k)) x| ^ (p x - 2) * (T_q (v k)) x * (T_q (v k - u₀)) x -
       weightPos b x * |(T_q u₀) x| ^ (p x - 2) * (T_q u₀) x * (T_q (v k - u₀)) x) -
      (weightNeg b x * |(T_q (v k)) x| ^ (p x - 2) * (T_q (v k)) x * (T_q (v k - u₀)) x -
       weightNeg b x * |(T_q u₀) x| ^ (p x - 2) * (T_q u₀) x * (T_q (v k - u₀)) x)) =ᵐ[volume]
      fun x ↦ b x * (|v k x| ^ (p x - 2) * v k x - |u₀ x| ^ (p x - 2) * u₀ x) *
        (v k - u₀) x := by
    filter_upwards [coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp (v k),
      coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp u₀,
      coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp (v k - u₀)]
      with x hxv hxu hxd
    have hsplit : weightPos b x - weightNeg b x = b x := weightPos_sub_weightNeg b x
    rw [hxv, hxu, hxd]
    linear_combination (|v k x| ^ (p x - 2) * v k x - |u₀ x| ^ (p x - 2) * u₀ x) *
      (v k - u₀) x * hsplit
  have heq_val :
      (musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_pos (v k)) -
        musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_pos u₀)) (T_pos (v k) - T_pos u₀) -
      (musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_neg (v k)) -
        musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
          (T_neg u₀)) (T_neg (v k) - T_neg u₀) =
      ∫ x, b x * (|v k x| ^ (p x - 2) * v k x - |u₀ x| ^ (p x - 2) * u₀ x) *
        (v k - u₀) x ∂volume := by
    dsimp only [T_pos, T_neg, ContinuousLinearMap.comp_apply]
    simp only [sub_apply, ← map_sub]
    rw [weightPosCLM_eq, weightNegCLM_eq, h1.2, h2.2, h3.2, h4.2,
      ← integral_sub h1.1 h2.1, ← integral_sub h3.1 h4.1]
    exact (integral_sub (h1.1.sub h2.1) (h3.1.sub h4.1)).symm.trans (integral_congr_ae hae_eq)
  rw [heq_val, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (((h1.1.sub h2.1).sub (h3.1.sub h4.1)).congr hae_eq).abs
    (integrable_abs_b_mul_rpow_diff h hs_hi hbf ha1 hV.1 hexp b (v k) u₀) fun x ↦ ?_)
  dsimp only
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
  exact (abs_sub _ _).trans (by
    rw [abs_rpow_sub_two_mul (hexp.hp_gt_one x), abs_rpow_sub_two_mul (hexp.hp_gt_one x)])

/-- Convergence of the weighted reaction modular difference along any bounded weakly convergent
sequence in `\mathbb{E}`, valid up to the critical endpoint `δ^+ p^+ ≤ g^-_*`. -/
theorem tendsto_reaction_modular_diff {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    {v : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ k, ‖v k‖ ≤ M)
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (v k))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    let _hp : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
    let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp
    Tendsto (fun k ↦
      musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q (v k)))
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
      musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q (v k)))
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x)))
      atTop (𝓝 (
        musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q u₀))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q u₀))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x)))) := by
  intro _hp T_q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (tendsto_integral_abs_b_mul_rpow_diff_zero h hs_hi hbf ha1 hV hexp b hbdd hw)
  have hvk := integral_weight_varPower_eq_sub h hs_hi hbf ha1 hV.1 hexp b (v k)
  have hu0 := integral_weight_varPower_eq_sub h hs_hi hbf ha1 hV.1 hexp b u₀
  have hsub_eq :
      (musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q (v k)))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q (v k)))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x))) -
      (musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q u₀))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q u₀))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x))) =
      ∫ x, ((p x)⁻¹ * b x * |v k x| ^ p x - (p x)⁻¹ * b x * |u₀ x| ^ p x) ∂volume := by
    rw [← hvk.2, ← hu0.2, ← integral_sub hvk.1 hu0.1]
  rw [hsub_eq, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hvk.1.sub hu0.1).abs
    (integrable_abs_b_mul_rpow_diff h hs_hi hbf ha1 hV.1 hexp b (v k) u₀) ?_)
  have hae_sub : ⇑(v k - u₀) =ᵐ[volume] ⇑(v k) - ⇑u₀ := by
    simpa [Measure.restrict_univ] using WeightedFractionalMusielakSobolev.coeFn_sub (v k) u₀
  filter_upwards [hae_sub] with x hxd
  rw [hxd, Pi.sub_apply, show (p x)⁻¹ * b x * |v k x| ^ p x - (p x)⁻¹ * b x * |u₀ x| ^ p x =
      b x * ((p x)⁻¹ * |v k x| ^ p x - (p x)⁻¹ * |u₀ x| ^ p x) by ring, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_rpow_div_sub_rpow_div_le (hexp.hp_gt_one x)) (abs_nonneg _)

end
end
end Papers.arxiv_2302_09073
