module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Papers.arxiv_2302_02115.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Unregularized ($c = 0$) Convergence Rates and Weak Convergence Remarks

Formalization of the two compiled remarks (`\label{comACR1}` and the unregularized weak
convergence remark) from Szilárd Csaba László's preprint *On the convergence of an inertial
proximal algorithm with a Tikhonov regularization term* (`arXiv:2302.02115v1`): when $c = 0$ (no
Tikhonov regularization, so $c_k \equiv 0$ and the parameter $p$ drops out), all rates, weighted
summability estimates, and weak convergence to a global minimizer hold without any restriction on
$p$ (and in particular without requiring $c > q(1 - q)$ when $p = 2$). All results are proved under
standard Lean axioms.

## Main declarations

- `unregularized_convergence_rates_part_one`: $c = 0$ version of `\label{convergencealgorithm}`
  (i) without any assumption on $p$.
- `unregularized_convergence_rates_part_two`: $c = 0$ version of `\label{convergencealgorithm}`
  (ii) without any assumption on $p$.
- `unregularized_weak_convergence`: $c = 0$ weak convergence to a minimizer without any assumption
  on $p$ (unregularized weak-convergence remark).

## Source correspondence

- `\label{comACR1}`: `unregularized_convergence_rates_part_one`,
  `unregularized_convergence_rates_part_two`.
- Unregularized weak-convergence remark (`c = 0`): `unregularized_weak_convergence`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace NNReal

namespace Papers.arxiv_2302_02115

section Unregularized

private lemma iInf_eq_of_isMinOn {H : Type*} {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    (⨅ z : H, f z) = f xStar ∧ f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ⟨le_antisymm (iInf_le f xStar) (le_iInf (isMinOn_univ_iff.mp hxStar)),
    hf_prop.ne_bot xStar, ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar z₀)⟩

private lemma piatrSeq_zero_apply_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    f (piatrSeq f α q 0 p lam delta x₀ x₁ k) ≠ ⊤ ∧
      0 ≤ (f (piatrSeq f α q 0 p lam delta x₀ x₁ k)).toReal - (f xStar).toReal := by
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q 0 p hlam delta x₀ x₁ hk)
  have ⟨_, hbot, _⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  exact ⟨htop, sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hxStar _) hbot htop)⟩

private noncomputable def unregA (a r : ℝ) (k : ℕ) : ℝ := a * (k : ℝ) ^ (r - 1)
private noncomputable def unregB (r : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ r
private noncomputable def unregMu (lam delta r a : ℝ) (k : ℕ) : ℝ :=
  (2 * unregB r k ^ 2 - 2 * unregA a r k * unregB r k) * stepSeq lam delta k
private noncomputable def unregNu (α q r a : ℝ) (k : ℕ) : ℝ :=
  -alphaSeq α q (k + 1) * unregA a r (k + 1) * unregB r (k + 1) -
    unregA a r k ^ 2 + unregA a r k * unregB r k
private noncomputable def unregM (lam delta r a : ℝ) (k : ℕ) : ℝ :=
  2 * unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) -
    2 * unregB r k ^ 2 * stepSeq lam delta k + 2 * unregA a r k * unregB r k * stepSeq lam delta k
private noncomputable def unregN (α q r a : ℝ) (k : ℕ) : ℝ :=
  -(alphaSeq α q k * unregA a r k * unregB r k - unregA a r (k - 1) * unregB r (k - 1) -
    alphaSeq α q (k + 1) * unregA a r (k + 1) * unregB r (k + 1) + unregA a r k * unregB r k)
private noncomputable def unregEta (α q r a : ℝ) (k : ℕ) : ℝ :=
  -(alphaSeq α q k ^ 2 * unregB r k ^ 2 + alphaSeq α q k * unregA a r k * unregB r k -
    unregB r (k - 1) ^ 2 + unregA a r (k - 1) * unregB r (k - 1))

private noncomputable def unregV {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q p lam delta r a : ℝ) (x₀ x₁ xStar : H) (k : ℕ) : ℝ :=
  let x := piatrSeq f α q 0 p lam delta x₀ x₁
  ‖unregA a r (k - 1) • (x (k - 1) - xStar) + unregB r (k - 1) •
    (x k - x (k - 1) + stepSeq lam delta (k - 1) • sdiSubgrad f α q 0 p lam delta x k)‖ ^ 2

private noncomputable def unregE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (α q p lam delta r a : ℝ) (x₀ x₁ xStar : H) (k : ℕ) : ℝ :=
  let x := piatrSeq f α q 0 p lam delta x₀ x₁
  unregMu lam delta r a (k - 1) * ((f (x (k - 1))).toReal - (f xStar).toReal) +
    unregV f α q p lam delta r a x₀ x₁ xStar k +
    unregNu α q r a (k - 1) * ‖x (k - 1) - xStar‖ ^ 2

private lemma unregE_step_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar)
    {α q p lam delta r a : ℝ} (hlam : 0 < lam) (x₀ x₁ : H) {k : ℕ} (hk : 3 ≤ k)
    (ha_nonneg : 0 ≤ unregA a r (k - 1)) (ha_le : unregA a r (k - 1) ≤ unregB r (k - 1)) :
    let x := piatrSeq f α q 0 p lam delta x₀ x₁
    let u := sdiSubgrad f α q 0 p lam delta x
    unregE f α q p lam delta r a x₀ x₁ xStar (k + 1) -
        unregE f α q p lam delta r a x₀ x₁ xStar k +
      unregM lam delta r a k * ((f (x k)).toReal - (f xStar).toReal) +
      unregEta α q r a k * ‖x k - x (k - 1)‖ ^ 2 +
      unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 * ‖u k‖ ^ 2 +
      unregN α q r a k * ‖x k - xStar‖ ^ 2 ≤ 0 := by
  intro x u
  have hsdi_next : x (k + 1) - x k + stepSeq lam delta k • u (k + 1) =
      alphaSeq α q k • (x k - x (k - 1)) := by
    have hs := piatrSeq_eq_sdi f α q 0 p hlam delta x₀ x₁ (k := k + 1) (by omega)
    simp only [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega, tikhSeq_def, zero_div,
      sub_zero, one_smul] at hs
    change x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) - stepSeq lam delta k • u (k + 1) +
      x k at hs
    rw [hs]; module
  set X : H := x k - xStar; set Y : H := x k - x (k - 1); set U : H := u k
  have hv1 : unregA a r k • (x k - xStar) +
      unregB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1)) =
      unregA a r k • X + (unregB r k * alphaSeq α q k) • Y := by
    rw [hsdi_next]; dsimp only [X, Y]; module
  have hv0 : unregA a r (k - 1) • (x (k - 1) - xStar) +
      unregB r (k - 1) • (x k - x (k - 1) + stepSeq lam delta (k - 1) • u k) =
      unregA a r (k - 1) • X + (unregB r (k - 1) - unregA a r (k - 1)) • Y +
        (unregB r (k - 1) * stepSeq lam delta (k - 1)) • U := by dsimp only [X, Y, U]; module
  have hu_mem := sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q 0 p hlam delta x₀ x₁
    (by omega : 2 ≤ k)
  have hsub1 : ⟪u k, xStar - x k⟫_ℝ ≤ (f xStar).toReal - (f (x k)).toReal := by
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem
      (iInf_eq_of_isMinOn hf_prop hxStar).2.2
    rw [innerₗ_apply_apply, real_inner_comm] at hi; linarith
  have hsub2 : ⟪u k, x (k - 1) - x k⟫_ℝ ≤ (f (x (k - 1))).toReal - (f (x k)).toReal := by
    have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu_mem
      (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
        (by omega : 2 ≤ k - 1)).1
    rw [innerₗ_apply_apply, real_inner_comm] at hi; linarith
  have hlam_pos := stepSeq_pos hlam delta (by omega : 1 ≤ k - 1)
  have hmul1 := mul_le_mul_of_nonneg_left hsub1
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ha_nonneg) (ha_nonneg.trans ha_le)) hlam_pos.le)
  have hmul2 := mul_le_mul_of_nonneg_left hsub2 (by
    nlinarith [mul_le_mul_of_nonneg_right ha_le (ha_nonneg.trans ha_le), hlam_pos.le] :
      0 ≤ (2 * unregB r (k - 1) ^ 2 - 2 * unregA a r (k - 1) * unregB r (k - 1)) *
        stepSeq lam delta (k - 1))
  have hpol : unregV f α q p lam delta r a x₀ x₁ xStar (k + 1) -
      unregV f α q p lam delta r a x₀ x₁ xStar k =
      (unregA a r k ^ 2 + alphaSeq α q k * unregA a r k * unregB r k -
        unregA a r (k - 1) * unregB r (k - 1)) * ‖X‖ ^ 2 +
      (-alphaSeq α q k * unregA a r k * unregB r k - unregA a r (k - 1) ^ 2 +
        unregA a r (k - 1) * unregB r (k - 1)) * ‖x (k - 1) - xStar‖ ^ 2 +
      (alphaSeq α q k ^ 2 * unregB r k ^ 2 + alphaSeq α q k * unregA a r k * unregB r k -
        unregB r (k - 1) ^ 2 + unregA a r (k - 1) * unregB r (k - 1)) * ‖Y‖ ^ 2 -
      unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 * ‖U‖ ^ 2 +
      2 * unregA a r (k - 1) * unregB r (k - 1) * stepSeq lam delta (k - 1) *
        ⟪u k, xStar - x k⟫_ℝ +
      (2 * unregB r (k - 1) ^ 2 - 2 * unregA a r (k - 1) * unregB r (k - 1)) *
        stepSeq lam delta (k - 1) * ⟪u k, x (k - 1) - x k⟫_ℝ := by
    simp only [unregV, Nat.add_one_sub_one]
    rw [hv1, hv0, show x (k - 1) - xStar = X - Y by dsimp only [X, Y]; module]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      show xStar - x k = -X by dsimp only [X]; module,
      show x (k - 1) - x k = -Y by dsimp only [Y]; module, inner_neg_right,
      show u k = U from rfl]
    rw [real_inner_comm Y X, real_inner_comm U X, real_inner_comm U Y]; ring
  dsimp only [unregE, unregMu, unregNu, unregM, unregN, unregEta] at hpol ⊢
  simp only [Nat.add_one_sub_one, show k - 1 + 1 = k by omega] at hpol ⊢
  change _ ≤ 0
  have hX : ‖x k - xStar‖ ^ 2 = ‖X‖ ^ 2 := rfl
  have hY : ‖x k - x (k - 1)‖ ^ 2 = ‖Y‖ ^ 2 := rfl
  have hU : ‖u k‖ ^ 2 = ‖U‖ ^ 2 := rfl
  rw [hX, hY, hU]; linarith [hpol, hmul1, hmul2]

private lemma unreg_natCast_rpow_sq {k : ℕ} (hk : 1 ≤ k) (e : ℝ) :
    ((k : ℝ) ^ e) ^ 2 = (k : ℝ) ^ (2 * e) := by
  rw [sq, ← Real.rpow_add (Nat.cast_pos.mpr hk), two_mul]

private lemma unreg_tendsto_div_of_gt (d : ℝ) {a b : ℝ} (hab : a < b) :
    Tendsto (fun k : ℕ ↦ d * ((k : ℝ) ^ a / (k : ℝ) ^ b)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (isLittleO_natCast_rpow_of_lt hab).tendsto_div_nhds_zero.const_mul d

private lemma unreg_tendsto_succ_sub_div_of_gt (d : ℝ) {γ e : ℝ} (he : γ - 1 < e) :
    Tendsto (fun k : ℕ ↦ d * ((((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) / (k : ℝ) ^ e))
      atTop (𝓝 0) := by
  simpa only [mul_zero] using ((isBigO_natCast_succ_sub_rpow γ).trans_isLittleO
    (isLittleO_natCast_rpow_of_lt he)).tendsto_div_nhds_zero.const_mul d

private lemma unreg_tendsto_second_diff_div_of_gt (d : ℝ) {γ e : ℝ} (he : γ - 2 < e) :
    Tendsto (fun k : ℕ ↦ d * ((((k + 1 : ℕ) : ℝ) ^ γ +
      ((k - 1 : ℕ) : ℝ) ^ γ - 2 * (k : ℝ) ^ γ) / (k : ℝ) ^ e)) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((isBigO_natCast_second_diff_rpow γ).trans_isLittleO
    (isLittleO_natCast_rpow_of_lt he)).tendsto_div_nhds_zero.const_mul d

private lemma unreg_tendsto_shift_div_one (m : ℤ) (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + m : ℤ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + m : ℤ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h
    exact h.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      dsimp only; push_cast; field_simp [(Nat.cast_pos.mpr hk).ne'])
  have h2 : Tendsto (fun k : ℕ ↦ (((k + m : ℤ) : ℝ) / (k : ℝ)) ^ e) atTop (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) e (Or.inl one_ne_zero)).tendsto.comp h1
  exact h2.congr' ((eventually_ge_atTop (Int.natAbs m + 1)).mono fun k _ ↦
    Real.div_rpow (by exact_mod_cast (by omega : (0 : ℤ) ≤ k + m)) (Nat.cast_nonneg k) e)

private lemma unreg_tendsto_succ_div_one (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) :=
  (unreg_tendsto_shift_div_one 1 e).congr fun _ ↦ by push_cast; rfl

private lemma unreg_tendsto_pred_div_one (e : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ e / (k : ℝ) ^ e) atTop (𝓝 1) :=
  (unreg_tendsto_shift_div_one (-1) e).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
    dsimp only; rw [Nat.cast_sub hk, Nat.cast_one]; push_cast; rfl)

private lemma unreg_eventually_ge_and_isBigO {g : ℕ → ℝ} {γ L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun k : ℕ ↦ g k / (k : ℝ) ^ γ) atTop (𝓝 L)) :
    (∀ᶠ k : ℕ in atTop, (L / 2) * (k : ℝ) ^ γ ≤ g k) ∧
      g =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ := by
  have hev := hlim.eventually (Ioo_mem_nhds (half_lt_self hL) (lt_two_mul_self hL))
  refine ⟨(eventually_ge_atTop 1).and hev |>.mono fun k ⟨hk, hmem⟩ ↦
    (le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ)).mp hmem.1.le,
    Asymptotics.isBigO_iff.mpr ⟨2 * L, ((eventually_ge_atTop 1).and hev).mono fun k ⟨hk, hmem⟩ ↦ by
      have hkγ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ
      rw [Real.norm_of_nonneg ((mul_nonneg (half_pos hL).le hkγ.le).trans
        ((le_div_iff₀ hkγ).mp hmem.1.le)), Real.norm_of_nonneg hkγ.le]
      exact (div_le_iff₀ hkγ).mp hmem.2.le⟩⟩

private lemma unreg_mul_AB {a r : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    unregA a r k * unregB r k = a * (k : ℝ) ^ (2 * r - 1) := by
  rw [unregA, unregB, mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hk)]; congr 2; ring

private lemma unreg_alphaSeq_mul_AB {α q r a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq α q k * unregA a r k * unregB r k =
      a * (k : ℝ) ^ (2 * r - 1) - α * a * (k : ℝ) ^ (2 * r - 1 - q) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc alphaSeq α q k * unregA a r k * unregB r k
      = (1 - α / (k : ℝ) ^ q) * (unregA a r k * unregB r k) := by rw [alphaSeq_def]; ring
    _ = a * (k : ℝ) ^ (2 * r - 1) - α * a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ q) := by
        rw [unreg_mul_AB hk]; ring
    _ = _ := by rw [Real.rpow_sub hk_pos (2 * r - 1) q]

private lemma unreg_N_eq {α q r a : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    unregN α q r a k =
      a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) + ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) -
          2 * (k : ℝ) ^ (2 * r - 1)) +
        α * a * ((k : ℝ) ^ (2 * r - 1 - q) - ((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q)) := by
  rw [unregN, unreg_alphaSeq_mul_AB (by omega : 1 ≤ k),
    unreg_alphaSeq_mul_AB (by omega : 1 ≤ k + 1), unreg_mul_AB (by omega : 1 ≤ k - 1),
    unreg_mul_AB (by omega : 1 ≤ k)]; ring

private lemma unreg_common_setup {α q lam delta r : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ delta) (hlam : 0 < lam)
    (hr0 : 1 / 2 < r) (hr1 : r ≤ (q + 1) / 2)
    (hq_one : q = 1 → 3 < α ∧ 2 * r + delta < α - 1) :
    let a : ℝ := if q = 1 then ((2 * r + delta) + (α - 1)) / 2 else 2 * r + delta + 1
    ∃ c_nu c_eta : ℝ, 0 < a ∧ 2 * r + delta < a ∧ 0 < c_nu ∧ 0 < c_eta ∧
      (unregMu lam delta r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta)) ∧
      (unregNu α q r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q)) ∧
      ∀ᶠ k : ℕ in atTop,
        3 ≤ k ∧ 0 ≤ unregA a r (k - 1) ∧ unregA a r (k - 1) ≤ unregB r (k - 1) ∧
        0 ≤ unregMu lam delta r a (k - 1) ∧ 0 ≤ unregNu α q r a (k - 1) ∧
        2 * lam * (a - (2 * r + delta)) * (k : ℝ) ^ (2 * r + delta - 1) ≤ unregM lam delta r a k ∧
        c_eta * (k : ℝ) ^ (2 * r - q) ≤ unregEta α q r a k ∧
        (lam ^ 2 / 2) * (k : ℝ) ^ (2 * r + 2 * delta) ≤
          unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 ∧
        lam * (k : ℝ) ^ (2 * r + delta) ≤ unregMu lam delta r a k ∧
        c_nu * (k : ℝ) ^ (2 * r - 1 - q) ≤ unregNu α q r a k := by
  intro a
  have ha_gt : 2 * r + delta < a := by
    dsimp only [a]; split_ifs with hq_eq
    · linarith [(hq_one hq_eq).2]
    · linarith
  have ha0 : 0 < a := by linarith
  have hq_one_a : q = 1 → 3 < α ∧ a < α - 1 := fun hq_eq ↦ by
    refine ⟨(hq_one hq_eq).1, ?_⟩
    dsimp only [a]; simp only [hq_eq, ↓reduceIte]; linarith [(hq_one hq_eq).2]
  have hA_le : ∀ᶠ k : ℕ in atTop, 0 ≤ unregA a r k ∧ unregA a r k ≤ unregB r k := by
    filter_upwards [eventually_ge_atTop (Nat.ceil a + 1)] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hak : a ≤ (k : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast (by omega : Nat.ceil a ≤ k))
    refine ⟨mul_nonneg ha0.le (Real.rpow_nonneg hk_pos.le _), ?_⟩
    rw [unregA, unregB]
    calc a * (k : ℝ) ^ (r - 1) ≤ (k : ℝ) * (k : ℝ) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right hak (Real.rpow_nonneg hk_pos.le _)
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (r - 1) := by rw [Real.rpow_one]
      _ = (k : ℝ) ^ r := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have ⟨hμ_ge, hμ_bigO⟩ : (∀ᶠ k : ℕ in atTop, lam * (k : ℝ) ^ (2 * r + delta) ≤
        unregMu lam delta r a k) ∧
      unregMu lam delta r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta) := by
    have hlim : Tendsto (fun k : ℕ ↦ unregMu lam delta r a k / (k : ℝ) ^ (2 * r + delta))
        atTop (𝓝 (2 * lam)) := by
      have h0 := (tendsto_const_nhds (x := 2 * lam)).sub (unreg_tendsto_div_of_gt
        (2 * a * lam) (by linarith : 2 * r + delta - 1 < 2 * r + delta))
      rw [sub_zero] at h0
      refine h0.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hne : (k : ℝ) ^ (2 * r + delta) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      simp only [unregMu, unregB, unregA, stepSeq_def, unreg_natCast_rpow_sq hk, sub_mul, sub_div]
      have hp : (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * (k : ℝ) ^ delta =
          (k : ℝ) ^ (2 * r + delta - 1) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
      have ht1 : 2 * (k : ℝ) ^ (2 * r) * (lam * (k : ℝ) ^ delta) / (k : ℝ) ^ (2 * r + delta) =
          2 * lam := by
        rw [mul_assoc, mul_left_comm ((k : ℝ) ^ (2 * r)) lam, ← mul_assoc,
          ← Real.rpow_add hk_pos, mul_div_cancel_right₀ _ hne]
      rw [ht1, show 2 * (a * (k : ℝ) ^ (r - 1)) * (k : ℝ) ^ r * (lam * (k : ℝ) ^ delta) /
        (k : ℝ) ^ (2 * r + delta) = 2 * a * lam * ((k : ℝ) ^ (2 * r + delta - 1) /
          (k : ℝ) ^ (2 * r + delta)) by rw [← hp]; ring]
    have ⟨hge, hbig⟩ := unreg_eventually_ge_and_isBigO (by positivity : 0 < 2 * lam) hlim
    exact ⟨hge.mono fun _ h ↦ by linarith, hbig⟩
  obtain ⟨c_nu, hc_nu, hν_ge, hν_bigO⟩ : ∃ C > 0,
      (∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ (2 * r - 1 - q) ≤ unregNu α q r a k) ∧
        unregNu α q r a =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 * r - 1 - q) := by
    have hrew : ∀ᶠ k : ℕ in atTop, unregNu α q r a k / (k : ℝ) ^ (2 * r - 1 - q) =
        -a * ((((k + 1 : ℕ) : ℝ) ^ (2 * r - 1) - (k : ℝ) ^ (2 * r - 1)) /
            (k : ℝ) ^ (2 * r - 1 - q)) +
          α * a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - 1 - q)) -
          a ^ 2 * ((k : ℝ) ^ (2 * r - 2) / (k : ℝ) ^ (2 * r - 1 - q)) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hsq : unregA a r k ^ 2 = a ^ 2 * (k : ℝ) ^ (2 * r - 2) := by
        rw [unregA, mul_pow, unreg_natCast_rpow_sq hk]; congr 2; ring
      rw [unregNu, neg_mul, neg_mul, unreg_alphaSeq_mul_AB (by omega : 1 ≤ k + 1),
        unreg_mul_AB hk, hsq, sub_div, add_div]; ring
    have h2 : Tendsto (fun k : ℕ ↦ α * a * (((k + 1 : ℕ) : ℝ) ^ (2 * r - 1 - q) /
        (k : ℝ) ^ (2 * r - 1 - q))) atTop (𝓝 (α * a)) := by
      simpa only [mul_one] using (unreg_tendsto_succ_div_one _).const_mul (α * a)
    rcases hq1.eq_or_lt with rfl | hq_lt
    · have ⟨_, ha_lt⟩ := hq_one_a rfl
      have hL : 0 < a * (α + 1 - 2 * r - a) := mul_pos ha0 (by linarith)
      have h3 : Tendsto (fun k : ℕ ↦ a ^ 2 * ((k : ℝ) ^ (2 * r - 2) /
          (k : ℝ) ^ (2 * r - 1 - 1))) atTop (𝓝 (a ^ 2)) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
          dsimp only; rw [show (2 * r - 1 - 1 : ℝ) = 2 * r - 2 by ring,
            div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
      have hsum := (((tendsto_natCast_succ_sub_rpow_div (2 * r - 1)).congr fun _ ↦ by
        congr 2).const_mul (-a) |>.add h2).sub h3
      rw [show -a * (2 * r - 1) + α * a - a ^ 2 = a * (α + 1 - 2 * r - a) by ring] at hsum
      have ⟨hge, hbig⟩ := unreg_eventually_ge_and_isBigO hL
        (hsum.congr' (hrew.mono fun _ h ↦ h.symm))
      exact ⟨a * (α + 1 - 2 * r - a) / 2, half_pos hL, hge, hbig⟩
    · have hL : 0 < α * a := mul_pos hα ha0
      have hsum := ((unreg_tendsto_succ_sub_div_of_gt (-a)
        (by linarith : (2 * r - 1) - 1 < 2 * r - 1 - q)).add h2).sub
        (unreg_tendsto_div_of_gt (a ^ 2) (by linarith : 2 * r - 2 < 2 * r - 1 - q))
      rw [zero_add, sub_zero] at hsum
      have ⟨hge, hbig⟩ := unreg_eventually_ge_and_isBigO hL
        (hsum.congr' (hrew.mono fun _ h ↦ h.symm))
      exact ⟨α * a / 2, half_pos hL, hge, hbig⟩
  obtain ⟨c_eta, hc_eta, hη_ge⟩ : ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      C * (k : ℝ) ^ (2 * r - q) ≤ unregEta α q r a k := by
    have hrew : ∀ᶠ k : ℕ in atTop, unregEta α q r a k / (k : ℝ) ^ (2 * r - q) =
        ((((k - 1 : ℕ) : ℝ) ^ (2 * r) - (k : ℝ) ^ (2 * r)) / (k : ℝ) ^ (2 * r - q)) + 2 * α -
          a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q)) -
          a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
            ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q)) -
          α ^ 2 * ((k : ℝ) ^ (2 * r - 2 * q) / (k : ℝ) ^ (2 * r - q)) +
          α * a * ((k : ℝ) ^ (2 * r - 1 - q) / (k : ℝ) ^ (2 * r - q)) := by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hr_ne : (k : ℝ) ^ (2 * r - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have hdiv_q : (k : ℝ) ^ (2 * r - q) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
      have hasq : alphaSeq α q k ^ 2 * unregB r k ^ 2 = (k : ℝ) ^ (2 * r) -
          2 * α * (k : ℝ) ^ (2 * r - q) + α ^ 2 * (k : ℝ) ^ (2 * r - 2 * q) := by
        rw [alphaSeq_def, unregB, unreg_natCast_rpow_sq (by omega : 1 ≤ k), sub_sq, div_pow,
          unreg_natCast_rpow_sq (by omega : 1 ≤ k)]
        calc _ = (k : ℝ) ^ (2 * r) - 2 * α * ((k : ℝ) ^ (2 * r) / (k : ℝ) ^ q) +
                α ^ 2 * ((k : ℝ) ^ (2 * r) / (k : ℝ) ^ (2 * q)) := by ring
          _ = _ := by rw [Real.rpow_sub hk_pos (2 * r) q, Real.rpow_sub hk_pos (2 * r) (2 * q)]
      rw [unregEta, hasq, unreg_alphaSeq_mul_AB (by omega : 1 ≤ k),
        unreg_mul_AB (by omega : 1 ≤ k - 1), unregB, unreg_natCast_rpow_sq (by omega : 1 ≤ k - 1)]
      field_simp [hr_ne, hdiv_q]; ring
    have h5 := unreg_tendsto_div_of_gt (α ^ 2) (by linarith : 2 * r - 2 * q < 2 * r - q)
    have h6 := unreg_tendsto_div_of_gt (α * a) (by linarith : 2 * r - 1 - q < 2 * r - q)
    rcases hq1.eq_or_lt with rfl | hq_lt
    · have ⟨_, ha_lt⟩ := hq_one_a rfl; have hL : 0 < 2 * α - 2 * r - 2 * a := by linarith
      have h3 : Tendsto (fun k : ℕ ↦ a * ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)))
          atTop (𝓝 a) := tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
        dsimp only; rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
      have h4 : Tendsto (fun k : ℕ ↦ a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
          ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1))) atTop (𝓝 a) := by
        simpa only [mul_one] using
          ((unreg_tendsto_pred_div_one (2 * r - 1)).const_mul a).congr'
            ((eventually_ge_atTop 1).mono fun k hk ↦ by
              rw [div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).ne', mul_one])
      have htot := (((((tendsto_natCast_pred_sub_rpow_div (2 * r)).add
        (tendsto_const_nhds (x := 2 * α))).sub h3).sub h4).sub h5).add h6
      rw [show -(2 * r) + 2 * α - a - a - 0 + 0 = 2 * α - 2 * r - 2 * a by ring] at htot
      exact ⟨_, half_pos hL, (unreg_eventually_ge_and_isBigO hL
        (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1⟩
    · have hL : 0 < 2 * α := by positivity
      have h1 := ((isBigO_natCast_pred_sub_rpow (2 * r)).trans_isLittleO
        (isLittleO_natCast_rpow_of_lt (by linarith : 2 * r - 1 < 2 * r - q))).tendsto_div_nhds_zero
      have h3 := unreg_tendsto_div_of_gt a (by linarith : 2 * r - 1 < 2 * r - q)
      have h4 : Tendsto (fun k : ℕ ↦ a * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - 1)) *
          ((k : ℝ) ^ (2 * r - 1) / (k : ℝ) ^ (2 * r - q))) atTop (𝓝 0) := by
        have hlt0 := (isLittleO_natCast_rpow_of_lt
          (by linarith : 2 * r - 1 < 2 * r - q)).tendsto_div_nhds_zero
        simpa only [mul_one, mul_zero] using
          ((unreg_tendsto_pred_div_one (2 * r - 1)).const_mul a).mul hlt0
      have htot := (((((h1.add (tendsto_const_nhds (x := 2 * α))).sub h3).sub h4).sub h5).add h6)
      rw [show 0 + 2 * α - 0 - 0 - 0 + 0 = 2 * α by ring] at htot
      exact ⟨_, half_pos hL, (unreg_eventually_ge_and_isBigO hL
        (htot.congr' (hrew.mono fun _ h ↦ h.symm))).1⟩
  have hm_ge : ∀ k : ℕ, 2 ≤ k → 2 * lam * (a - (2 * r + delta)) * (k : ℝ) ^ (2 * r + delta - 1) ≤
      unregM lam delta r a k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmvt : (k : ℝ) ^ (2 * r + delta) - (2 * r + delta) * (k : ℝ) ^ (2 * r + delta - 1) ≤
        ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) := by
      simpa only [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using
        rpow_sub_one_ge_of_one_le (Nat.one_le_cast.mpr (by omega : 1 ≤ k)) (by linarith)
    have heq : unregM lam delta r a k = 2 * lam * (((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) -
        (k : ℝ) ^ (2 * r + delta) + a * (k : ℝ) ^ (2 * r + delta - 1)) := by
      simp only [unregM, unregB, unregA, stepSeq_def, unreg_natCast_rpow_sq (by omega : 1 ≤ k - 1),
        unreg_natCast_rpow_sq (by omega : 1 ≤ k)]
      rw [show ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) =
          ((k - 1 : ℕ) : ℝ) ^ (2 * r) * ((k - 1 : ℕ) : ℝ) ^ delta by rw [← Real.rpow_add hk1_pos],
        show (k : ℝ) ^ (2 * r + delta) = (k : ℝ) ^ (2 * r) * (k : ℝ) ^ delta by
          rw [← Real.rpow_add hk_pos],
        show (k : ℝ) ^ (2 * r + delta - 1) = (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r * (k : ℝ) ^ delta by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring]; ring
    rw [heq]; nlinarith [hlam.le]
  have hbu_ge : ∀ᶠ k : ℕ in atTop, (lam ^ 2 / 2) * (k : ℝ) ^ (2 * r + 2 * delta) ≤
      unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 /
        (k : ℝ) ^ (2 * r + 2 * delta)) atTop (𝓝 (lam ^ 2)) := by
      have hm := (unreg_tendsto_pred_div_one (2 * r + 2 * delta)).const_mul (lam ^ 2)
      rw [mul_one] at hm
      refine hm.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
      simp only [unregB, stepSeq_def, mul_pow, unreg_natCast_rpow_sq (by omega : 1 ≤ k - 1)]
      rw [mul_left_comm (((k - 1 : ℕ) : ℝ) ^ (2 * r)) (lam ^ 2),
        ← Real.rpow_add (Nat.cast_pos.mpr (by omega))]; ring
    exact (unreg_eventually_ge_and_isBigO (sq_pos_of_pos hlam) hlim).1
  refine ⟨c_nu, c_eta, ha0, ha_gt, hc_nu, hc_eta, hμ_bigO, hν_bigO, ?_⟩
  filter_upwards [eventually_ge_atTop 3, (tendsto_sub_atTop_nat 1).eventually hA_le,
    (tendsto_sub_atTop_nat 1).eventually hμ_ge, (tendsto_sub_atTop_nat 1).eventually hν_ge,
    hη_ge, hbu_ge, hμ_ge, hν_ge] with k hk3 h1 h2 h3 h5 h6 h9 h10
  exact ⟨hk3, h1.1, h1.2, le_trans (by positivity) h2, le_trans (by positivity) h3,
    hm_ge k (by omega), h5, h6, h9, h10⟩

private lemma unreg_energy_summary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) {α q p lam delta r a : ℝ}
    (hlam : 0 < lam) {c_m c_eta c_u : ℝ} (hcm : 0 < c_m) (hceta : 0 < c_eta) (hcu : 0 < c_u)
    (x₀ x₁ : H) {K : ℕ} (hK3 : 3 ≤ K) {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k)
    (hβ_lt : ∀ k ≥ K, β k ≤ 1 / 2) (hβ_sum : Summable β)
    (hcoeff : ∀ k ≥ K,
      0 ≤ unregA a r (k - 1) ∧ unregA a r (k - 1) ≤ unregB r (k - 1) ∧
      0 ≤ unregMu lam delta r a (k - 1) ∧ 0 ≤ unregNu α q r a (k - 1) ∧
      c_m * (k : ℝ) ^ (2 * r + delta - 1) ≤ unregM lam delta r a k ∧
      c_eta * (k : ℝ) ^ (2 * r - q) ≤ unregEta α q r a k ∧
      c_u * (k : ℝ) ^ (2 * r + 2 * delta) ≤
        unregB r (k - 1) ^ 2 * stepSeq lam delta (k - 1) ^ 2 ∧
      (0 ≤ unregN α q r a k ∨ -unregN α q r a k ≤ β k * unregNu α q r a k)) :
    let x := piatrSeq f α q 0 p lam delta x₀ x₁
    let u := sdiSubgrad f α q 0 p lam delta x
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (unregE f α q p lam delta r a x₀ x₁ xStar) atTop (𝓝 L)) ∧
      (∃ C₁ : ℝ, ∀ k ≥ K, unregE f α q p lam delta r a x₀ x₁ xStar k ≤ C₁) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (2 * r + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * r - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * r + 2 * delta) * ‖u k‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ max (unregN α q r a k) 0 * ‖x k - xStar‖ ^ 2) := by
  intro x u; let E := unregE f α q p lam delta r a x₀ x₁ xStar
  let t1 : ℕ → ℝ := fun k ↦
    c_m * (k : ℝ) ^ (2 * r + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)
  let t2 : ℕ → ℝ := fun k ↦ c_eta * (k : ℝ) ^ (2 * r - q) * ‖x k - x (k - 1)‖ ^ 2
  let t3 : ℕ → ℝ := fun k ↦ c_u * (k : ℝ) ^ (2 * r + 2 * delta) * ‖u k‖ ^ 2
  let t4 : ℕ → ℝ := fun k ↦ max (unregN α q r a k) 0 * ‖x k - xStar‖ ^ 2
  have hE_nn : ∀ k ≥ K, 0 ≤ E k := fun k hk ↦ by
    have hc_k := hcoeff k hk
    have hf_k := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
      (by omega : 2 ≤ k - 1)).2
    exact add_nonneg (add_nonneg (mul_nonneg hc_k.2.2.1 hf_k) (sq_nonneg _))
      (mul_nonneg hc_k.2.2.2.1 (sq_nonneg _))
  have ht_nn : ∀ k ≥ K, 0 ≤ t1 k ∧ 0 ≤ t2 k ∧ 0 ≤ t3 k ∧ 0 ≤ t4 k := fun k hk ↦
    ⟨mul_nonneg (mul_nonneg hcm.le (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
        (by omega : 2 ≤ k)).2,
      by positivity, by positivity, mul_nonneg (le_max_right _ _) (sq_nonneg _)⟩
  have hnu_le_E : ∀ k ≥ K, unregNu α q r a k * ‖x k - xStar‖ ^ 2 ≤ E (k + 1) := fun k hk ↦ by
    have hc_nxt := hcoeff (k + 1) (by omega)
    simp only [Nat.add_one_sub_one] at hc_nxt
    have hf_k := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
      (by omega : 2 ≤ k)).2
    dsimp only [E, unregE, unregV, x]; simp only [Nat.add_one_sub_one]
    linarith [mul_nonneg hc_nxt.2.2.1 hf_k,
      sq_nonneg ‖unregA a r k • (piatrSeq f α q 0 p lam delta x₀ x₁ k - xStar) +
        unregB r k • (piatrSeq f α q 0 p lam delta x₀ x₁ (k + 1) -
          piatrSeq f α q 0 p lam delta x₀ x₁ k +
          stepSeq lam delta k • sdiSubgrad f α q 0 p lam delta
            (piatrSeq f α q 0 p lam delta x₀ x₁) (k + 1))‖]
  have hstep_all : ∀ k ≥ K,
      E (k + 1) - E k + (t1 k + t2 k + t3 k + t4 k) ≤ β k * E (k + 1) := fun k hk ↦ by
    have hc_k := hcoeff k hk
    have hf_k := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
      (by omega : 2 ≤ k)).2
    have hE_le := unregE_step_le hf_prop hf_conv hf_lsc hxStar (α := α) (q := q) (p := p)
      (delta := delta) (r := r) (a := a) hlam x₀ x₁ (by omega : 3 ≤ k) hc_k.1 hc_k.2.1
    have hn_split : t4 k - unregN α q r a k * ‖x k - xStar‖ ^ 2 ≤ β k * E (k + 1) := by
      dsimp only [t4]
      rcases hc_k.2.2.2.2.2.2.2 with hn0 | hn_neg
      · rw [max_eq_left hn0, sub_self]; exact mul_nonneg (hβ_nn k) (hE_nn (k + 1) (by omega))
      · rcases le_total 0 (unregN α q r a k) with h0 | h0
        · rw [max_eq_left h0, sub_self]; exact mul_nonneg (hβ_nn k) (hE_nn (k + 1) (by omega))
        · rw [max_eq_right h0, zero_mul, zero_sub]
          have h1 := mul_le_mul_of_nonneg_right hn_neg (sq_nonneg ‖x k - xStar‖)
          have h2 := mul_le_mul_of_nonneg_left (hnu_le_E k hk) (hβ_nn k)
          linarith
    dsimp only [t1, t2, t3]
    linarith [hE_le, mul_le_mul_of_nonneg_right hc_k.2.2.2.2.1 hf_k,
      mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.1 (sq_nonneg ‖x k - x (k - 1)‖),
      mul_le_mul_of_nonneg_right hc_k.2.2.2.2.2.2.1 (sq_nonneg ‖u k‖), hn_split]
  have hE_ratio : ∀ k ≥ K, E (k + 1) ≤ Real.exp (2 * β k) * E k := fun k hk ↦ by
    have ht := ht_nn k hk
    have h1 : (1 - β k) * E (k + 1) ≤ E k := by linarith [hstep_all k hk]
    have hβ_pos : 0 < 1 - β k := by linarith [hβ_lt k hk]
    have hdiv : E (k + 1) ≤ (1 - β k)⁻¹ * E k := by
      rw [inv_mul_eq_div]; exact (le_div_iff₀' hβ_pos).mpr h1
    have hinv_le : (1 - β k)⁻¹ ≤ Real.exp (2 * β k) := by
      have hlin : (1 - β k)⁻¹ ≤ 1 + 2 * β k := by
        rw [inv_eq_one_div, div_le_iff₀ hβ_pos]
        have hsq : 0 ≤ β k * (1 - 2 * β k) := mul_nonneg (hβ_nn k) (by linarith [hβ_lt k hk])
        linarith
      exact hlin.trans (by linarith [Real.add_one_le_exp (2 * β k)])
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le (hE_nn k hk))
  have hSβ_nn : 0 ≤ ∑' j : ℕ, β j := tsum_nonneg hβ_nn
  let C₁ : ℝ := Real.exp (2 * ∑' j : ℕ, β j) * E K
  have hC1_nn : 0 ≤ C₁ := mul_nonneg (Real.exp_pos _).le (hE_nn K le_rfl)
  have hE_bd : ∀ k ≥ K, E k ≤ C₁ := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hind : ∀ n : ℕ, E (K + n) ≤ Real.exp (2 * ∑ j ∈ Finset.range n, β (K + j)) * E K := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_assoc, mul_left_comm, ← add_assoc]
        exact (hE_ratio (K + n) (Nat.le_add_right K n)).trans
          (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
    have hsum_le : ∑ j ∈ Finset.range m, β (K + j) ≤ ∑' j : ℕ, β j := by
      rw [Finset.range_eq_Ico, show ∑ j ∈ Finset.Ico 0 m, β (K + j) =
          ∑ j ∈ Finset.Ico 0 m, β (j + K) by exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm],
        Finset.sum_Ico_add' β 0 m K, Nat.zero_add]
      exact hβ_sum.sum_le_tsum (Finset.Ico K (m + K)) fun j _ ↦ hβ_nn j
    exact (hind m).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (hE_nn K le_rfl))
  let ω : ℕ → ℝ := fun k ↦ C₁ * β k
  have hω_nn : ∀ k : ℕ, 0 ≤ ω k := fun k ↦ mul_nonneg hC1_nn (hβ_nn k)
  have hω_sum : Summable ω := hβ_sum.mul_left C₁
  have hstep_ω : ∀ k ≥ K, E (k + 1) - E k + (t1 k + t2 k + t3 k + t4 k) ≤ ω k := fun k hk ↦
    (hstep_all k hk).trans (by
      dsimp only [ω]; rw [mul_comm C₁]; exact mul_le_mul_of_nonneg_left (hE_bd (k + 1) (by omega))
        (hβ_nn k))
  have hdiff_le : ∀ m : ℕ, E (m + K + 1) - E (m + K) ≤ ω (m + K) := fun m ↦ by
    have ht := ht_nn (m + K) (Nat.le_add_left K m)
    linarith [hstep_ω (m + K) (Nat.le_add_left K m)]
  obtain ⟨L, hL0, hLlim⟩ := (tendsto_of_diff_le_summable (a := fun m ↦ E (m + K))
    (ω := fun m ↦ ω (m + K)) (K := 0) (fun m ↦ hE_nn (m + K) (Nat.le_add_left K m))
    (fun m _ ↦ by simpa only [Nat.add_right_comm] using hdiff_le m)
    ((summable_nat_add_iff K).mpr hω_sum)).2
  have hsum_Icc_eq : ∀ {m : ℕ}, K ≤ m →
      ∑ k ∈ Finset.Icc K m, (E (k + 1) - E k) = E (m + 1) - E K := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  have hsum_combo : Summable (fun k ↦ t1 k + t2 k + t3 k + t4 k) :=
    summable_of_eventually_nonneg_of_sum_Icc_le (K := K) (C := E K + ∑' k : ℕ, ω k)
      (fun k hk ↦ by have := ht_nn k hk; linarith) fun n ↦ by
        by_cases hn : n < K
        · rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]
          exact add_nonneg (hE_nn K le_rfl) (tsum_nonneg hω_nn)
        · have hsub : ∑ k ∈ Finset.Icc K n, (t1 k + t2 k + t3 k + t4 k) ≤
              ∑ k ∈ Finset.Icc K n, ω k - ∑ k ∈ Finset.Icc K n, (E (k + 1) - E k) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_le_sum fun k hk ↦ by linarith [hstep_ω k (Finset.mem_Icc.mp hk).1]
          linarith [hsum_Icc_eq (Nat.le_of_not_lt hn), hE_nn (n + 1) (by omega),
            hω_sum.sum_le_tsum (Finset.Icc K n) fun k _ ↦ hω_nn k]
  have hpart : ∀ (s : ℕ → ℝ), (∀ k ≥ K, 0 ≤ s k ∧ s k ≤ t1 k + t2 k + t3 k + t4 k) →
      Summable s := fun s hs ↦
    Summable.of_norm_bounded_eventually_nat hsum_combo.norm ((eventually_ge_atTop K).mono fun k hk ↦
      by
        have h0 := (hs k hk).1; have hle := (hs k hk).2
        rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)
  refine ⟨⟨L, hL0, (tendsto_add_atTop_iff_nat K).mp hLlim⟩, ⟨C₁, hE_bd⟩,
    by simpa only [t1, mul_assoc, inv_mul_cancel_left₀ hcm.ne'] using (hpart t1 fun k hk ↦
      ⟨(ht_nn k hk).1, by have := ht_nn k hk; linarith⟩).mul_left c_m⁻¹,
    by simpa only [t2, mul_assoc, inv_mul_cancel_left₀ hceta.ne'] using (hpart t2 fun k hk ↦
      ⟨(ht_nn k hk).2.1, by have := ht_nn k hk; linarith⟩).mul_left c_eta⁻¹,
    by simpa only [t3, mul_assoc, inv_mul_cancel_left₀ hcu.ne'] using (hpart t3 fun k hk ↦
      ⟨(ht_nn k hk).2.2.1, by have := ht_nn k hk; linarith⟩).mul_left c_u⁻¹,
    hpart t4 fun k hk ↦ ⟨(ht_nn k hk).2.2.2, by have := ht_nn k hk; linarith⟩⟩

private lemma unreg_tendsto_B_step_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℕ → H} {lam : ℝ} (hlam : 0 < lam) {delta r : ℝ}
    (hu : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-r - delta)) :
    Tendsto (fun k : ℕ ↦ (unregB r k * stepSeq lam delta k) • u (k + 1)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h1 : (fun k : ℕ ↦ |unregB r k * stepSeq lam delta k|) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (r + delta) :=
    Asymptotics.isBigO_iff.mpr ⟨lam, (eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [unregB, stepSeq_def, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg hk_pos.le r) (mul_nonneg hlam.le (Real.rpow_nonneg hk_pos.le _))),
        Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le (r + delta)), mul_left_comm,
        ← Real.rpow_add hk_pos, abs_of_nonneg (mul_nonneg hlam.le
          (Real.rpow_nonneg hk_pos.le (r + delta)))]⟩
  have hpow_o : (fun k : ℕ ↦ ‖(unregB r k * stepSeq lam delta k) • u (k + 1)‖) =o[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (r + delta) * (k : ℝ) ^ (-r - delta) :=
    (h1.mul_isLittleO (isLittleO_rpow_comp_add hu 1).norm_left).congr'
      (Eventually.of_forall fun k ↦ by dsimp only; rw [norm_smul, Real.norm_eq_abs])
      EventuallyEq.rfl
  have hnorm_o := hpow_o.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1,
    (eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hk), show r + delta + (-r - delta) = 0 by ring,
        Real.rpow_zero, norm_one, one_mul]⟩)
  simpa only [mul_one] using hnorm_o.tendsto_div_nhds_zero.congr fun _ ↦ by rw [div_one]

/-- Unregularized (`c = 0`) version of `convergence_algorithm_part_one`:
when $c = 0$, the fast convergence rates and weighted summability hold for arbitrary
$p \in \mathbb{R}$. -/
theorem unregularized_convergence_rates_part_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q lam delta : ℝ}
    (p : ℝ) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1))
    (x₀ x₁ : H) :
    let x := piatrSeq f α q 0 p lam delta x₀ x₁
    let u := sdiSubgrad f α q 0 p lam delta x
    (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-q - delta - 1)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] (fun k ↦ (k : ℝ) ^ (-(q + 1) / 2)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2 - delta)) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (q + delta) * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + 2 * delta + 1) * ‖u k‖ ^ 2) := by
  intro x u; obtain ⟨xStar, hxStar⟩ := hne; rw [(iInf_eq_of_isMinOn hf_prop hxStar).1]
  set r : ℝ := (q + 1) / 2
  have ⟨hα0, hδ, hq0, hq1⟩ : 0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 := by
    rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hr0 : 1 / 2 < r := by dsimp only [r]; linarith
  have hq_one : q = 1 → 3 < α ∧ 2 * r + delta < α - 1 := fun hq_eq ↦ by
    rcases hparam with ⟨_, _, _, hq_lt⟩ | ⟨hα3, _, hδα, _⟩
    · exact absurd hq_eq hq_lt.ne
    · refine ⟨hα3, ?_⟩; dsimp only [r]; rw [hq_eq]; linarith
  obtain ⟨c_nu, c_eta, ha0, ha_gt, hc_nu, hc_eta, _, _, hev⟩ :=
    unreg_common_setup hα0 hq0 hq1 hδ hlam hr0 le_rfl hq_one
  set a : ℝ := if q = 1 then ((2 * r + delta) + (α - 1)) / 2 else 2 * r + delta + 1
  have hβ_exists : ∃ β : ℕ → ℝ, (∀ k, 0 ≤ β k) ∧ (∀ᶠ k : ℕ in atTop, β k ≤ 1 / 2) ∧
      Summable β ∧ ∀ᶠ k : ℕ in atTop,
        0 ≤ unregN α q r a k ∨ -unregN α q r a k ≤ β k * unregNu α q r a k := by
    rcases hparam with ⟨_, _, _, hq_lt⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨Cn, hCn⟩ := (isBigO_natCast_second_diff_rpow q).bound
      let C : ℝ := max (a * Cn / c_nu) 0
      refine ⟨fun k ↦ C * (k : ℝ) ^ (q - 2), fun k ↦ by positivity, ?_,
        (Real.summable_nat_rpow.mpr (by linarith : q - 2 < -1)).mul_left C, ?_⟩
      · have h0 : Tendsto (fun k : ℕ ↦ C * (k : ℝ) ^ (q - 2)) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - q) |>.comp
            tendsto_natCast_atTop_atTop |>.congr fun k ↦ by
              dsimp only [Function.comp_def]; congr 1; ring).const_mul C
        exact (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
      · filter_upwards [eventually_ge_atTop 2, hCn, hev] with k hk hCnk hevk
        right
        have h21 : 2 * r - 1 = q := by dsimp only [r]; ring
        rw [unreg_N_eq hk, h21, sub_self]
        simp only [Real.rpow_zero, sub_self, mul_zero, add_zero]
        have hν_k := hevk.2.2.2.2.2.2.2.2.2
        rw [show 2 * r - 1 - q = 0 by dsimp only [r]; ring, Real.rpow_zero, mul_one] at hν_k
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hCnk
        have hneg : -(((k + 1 : ℕ) : ℝ) ^ q + ((k - 1 : ℕ) : ℝ) ^ q - 2 * (k : ℝ) ^ q) ≤
            Cn * (k : ℝ) ^ (q - 2) := (neg_le_abs _).trans hCnk
        have hmul : -(a * (((k + 1 : ℕ) : ℝ) ^ q + ((k - 1 : ℕ) : ℝ) ^ q - 2 * (k : ℝ) ^ q)) ≤
            a * Cn * (k : ℝ) ^ (q - 2) := by
          rw [← mul_neg, mul_assoc]; exact mul_le_mul_of_nonneg_left hneg ha0.le
        have hC_ge : a * Cn / c_nu ≤ C := le_max_left _ _
        have hmulC : a * Cn * (k : ℝ) ^ (q - 2) ≤ C * (k : ℝ) ^ (q - 2) * c_nu := by
          have h1 : a * Cn ≤ C * c_nu := (div_le_iff₀ hc_nu).mp hC_ge
          have hpow := Real.rpow_nonneg (Nat.cast_nonneg k) (q - 2)
          nlinarith
        exact hmul.trans (hmulC.trans (mul_le_mul_of_nonneg_left hν_k (by positivity)))
    · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, Eventually.of_forall fun _ ↦ by norm_num,
        summable_zero, (eventually_ge_atTop 2).mono fun k hk ↦ Or.inl ?_⟩
      rw [unreg_N_eq hk, show 2 * r - 1 = 1 by dsimp only [r]; ring, sub_self]
      simp only [Real.rpow_one, Real.rpow_zero, sub_self, mul_zero, add_zero]
      rw [show ((k + 1 : ℕ) : ℝ) + ((k - 1 : ℕ) : ℝ) - 2 * (k : ℝ) = 0 by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring,
        mul_zero]
  obtain ⟨β, hβ_nn, hβ_lt_ev, hβ_sum, hn_cond⟩ := hβ_exists
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hev.and hn_cond).and hβ_lt_ev)
  have hK3 : 3 ≤ K := (hK K le_rfl).1.1.1
  have hcm : 0 < 2 * lam * (a - (2 * r + delta)) :=
    mul_pos (mul_pos zero_lt_two hlam) (sub_pos.mpr ha_gt)
  obtain ⟨_, ⟨C₁, hC₁⟩, hsum_f, hsum_v, hsum_u, _⟩ :=
    unreg_energy_summary hf_prop hf_conv hf_lsc hxStar hlam hcm hc_eta
      (half_pos (sq_pos_of_pos hlam)) x₀ x₁ (K := K) hK3 hβ_nn
      (fun k hk ↦ (hK k hk).2) hβ_sum fun k hk ↦ by
        obtain ⟨⟨⟨_, hA0, hAB_le, hμp, hνp, hm_k, hη_k, hu_k, _⟩, hn_k⟩, _⟩ := hK k hk
        exact ⟨hA0, hAB_le, hμp, hνp, hm_k, hη_k, hu_k, hn_k⟩
  have hf_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + delta) *
      ((f (x k)).toReal - (f xStar).toReal)) := by
    simpa only [show 2 * r + delta - 1 = q + delta by dsimp only [r]; ring] using hsum_f
  have hv_sum : Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
    simpa only [show 2 * r - q = 1 by dsimp only [r]; ring, Real.rpow_one] using hsum_v
  have hu_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + 2 * delta + 1) * ‖u k‖ ^ 2) := by
    simpa only [show 2 * r + 2 * delta = q + 2 * delta + 1 by dsimp only [r]; ring] using hsum_u
  have hu_little : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2 - delta) :=
    (isLittleO_of_summable_rpow_mul_norm_sq hu_sum).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have hcomp : ∀ k ≥ K, unregMu lam delta r a k * ((f (x k)).toReal - (f xStar).toReal) ≤
      max C₁ 0 ∧ unregV f α q p lam delta r a x₀ x₁ xStar (k + 1) ≤ max C₁ 0 ∧
      unregNu α q r a k * ‖x k - xStar‖ ^ 2 ≤ max C₁ 0 := fun k hk ↦ by
    have hnxt := (hK (k + 1) (by omega)).1.1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have hf_nn := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta
      x₀ x₁ (by omega : 2 ≤ k)).2
    have hE_k : unregE f α q p lam delta r a x₀ x₁ xStar (k + 1) ≤ max C₁ 0 :=
      (hC₁ (k + 1) (by omega)).trans (le_max_left C₁ 0)
    dsimp only [unregE] at hE_k; simp only [Nat.add_one_sub_one] at hE_k
    have h1 := mul_nonneg hnxt.1 hf_nn
    have h2 : 0 ≤ unregV f α q p lam delta r a x₀ x₁ xStar (k + 1) := sq_nonneg _
    have h3 := mul_nonneg hnxt.2.1 (sq_nonneg ‖x k - xStar‖)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hf_bigO : (fun k : ℕ ↦ (f (x k)).toReal - (f xStar).toReal) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-q - delta - 1) := by
    have hbd : ∀ᶠ k : ℕ in atTop,
        (k : ℝ) ^ (q + delta + 1) * ‖(f (x k)).toReal - (f xStar).toReal‖ ≤ max C₁ 0 / lam := by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hμ_k := (hK k hk).1.1.2.2.2.2.2.2.2.2.1
      rw [show 2 * r + delta = q + delta + 1 by dsimp only [r]; ring] at hμ_k
      have hf_nn := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta
        x₀ x₁ (by omega : 2 ≤ k)).2
      rw [Real.norm_of_nonneg hf_nn]
      exact (le_div_iff₀ hlam).mpr
        (by linarith [mul_le_mul_of_nonneg_right hμ_k hf_nn, (hcomp k hk).1])
    exact (isBigO_rpow_of_rpow_mul_norm_le hbd).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have hdx_bigO : (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2) :=
    by
    have hu_bd : ∀ᶠ k : ℕ in atTop, ‖(unregB r k * stepSeq lam delta k) • u (k + 1)‖ ≤ 1 :=
      ((tendsto_zero_iff_norm_tendsto_zero.mp (unreg_tendsto_B_step_smul (r := r)
        (delta := delta) hlam (hu_little.congr' EventuallyEq.rfl (Eventually.of_forall fun k ↦
          congrArg ((k : ℝ) ^ ·) (by dsimp only [r]; ring))))).eventually
        (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    have hbd_next : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ r * ‖x (k + 1) - x k‖ ≤
        Real.sqrt (max C₁ 0) + a * Real.sqrt (max C₁ 0 / c_nu) + 1 := by
      filter_upwards [eventually_ge_atTop K, hu_bd] with k hk hu1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hV_bd : ‖unregA a r k • (x k - xStar) +
          unregB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))‖ ≤
          Real.sqrt (max C₁ 0) := by
        simpa only [unregV, Nat.add_one_sub_one, Real.sqrt_sq (norm_nonneg _)] using
          Real.sqrt_le_sqrt (hcomp k hk).2.1
      have hν_k := (hK k hk).1.1.2.2.2.2.2.2.2.2.2
      rw [show 2 * r - 1 - q = 0 by dsimp only [r]; ring, Real.rpow_zero, mul_one] at hν_k
      have hsq_le : ‖x k - xStar‖ ^ 2 ≤ max C₁ 0 / c_nu := (le_div_iff₀ hc_nu).mpr (by
        linarith [mul_le_mul_of_nonneg_right hν_k (sq_nonneg ‖x k - xStar‖), (hcomp k hk).2.2])
      have hnorm_le : ‖x k - xStar‖ ≤ Real.sqrt (max C₁ 0 / c_nu) := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le
      have hr1_le : (k : ℝ) ^ (r - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (by omega : 1 ≤ k)) (by dsimp only [r]; linarith)
      have hxstar_bd : ‖unregA a r k • (x k - xStar)‖ ≤ a * Real.sqrt (max C₁ 0 / c_nu) := by
        rw [unregA, norm_smul,
          Real.norm_of_nonneg (mul_nonneg ha0.le (Real.rpow_nonneg hk_pos.le _))]
        calc a * (k : ℝ) ^ (r - 1) * ‖x k - xStar‖ ≤ a * 1 * Real.sqrt (max C₁ 0 / c_nu) := by
              gcongr
          _ = a * Real.sqrt (max C₁ 0 / c_nu) := by ring
      have hdecomp : unregB r k • (x (k + 1) - x k) = (unregA a r k • (x k - xStar) +
          unregB r k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))) -
          unregA a r k • (x k - xStar) - (unregB r k * stepSeq lam delta k) • u (k + 1) := by
        module
      rw [show (k : ℝ) ^ r * ‖x (k + 1) - x k‖ = ‖unregB r k • (x (k + 1) - x k)‖ by
        rw [unregB, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le r)], hdecomp]
      linarith [norm_sub_le ((unregA a r k • (x k - xStar) + unregB r k • (x (k + 1) - x k +
          stepSeq lam delta k • u (k + 1))) - unregA a r k • (x k - xStar))
          ((unregB r k * stepSeq lam delta k) • u (k + 1)),
        norm_sub_le (unregA a r k • (x k - xStar) + unregB r k • (x (k + 1) - x k +
          stepSeq lam delta k • u (k + 1))) (unregA a r k • (x k - xStar))]
    refine (isBigO_rpow_comp_sub (isBigO_rpow_of_rpow_mul_norm_le hbd_next) 1).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by dsimp only; rw [Nat.sub_add_cancel hk])
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by dsimp only [r]; ring))
  exact ⟨hf_bigO, hdx_bigO, hu_little, hf_sum, hv_sum, hu_sum⟩

private lemma unreg_part_two_extract {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x u : ℕ → H) (xStar : H) (q s lam delta a c_nu : ℝ) (ha0 : 0 < a) (hc_nu : 0 < c_nu)
    (hlam : 0 < lam) (hq1 : q ≤ 1)
    (f_gap : ℕ → ℝ) (hf_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ f_gap k)
    (E : ℕ → ℝ) (hE_zero : Tendsto (fun k : ℕ ↦ E (k + 1)) atTop (𝓝 0))
    (hμ_bd : ∀ᶠ k : ℕ in atTop, lam * (k : ℝ) ^ (2 * s + delta) * f_gap k ≤ E (k + 1))
    (hν_bd : ∀ᶠ k : ℕ in atTop, c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2 ≤ E (k + 1))
    (hV_bd : ∀ᶠ k : ℕ in atTop, ‖unregA a s k • (x k - xStar) +
      unregB s k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))‖ ^ 2 ≤ E (k + 1))
    (hu_little : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s - delta)) :
    f_gap =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s - delta)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) := by
  have ht_zero : ∀ {g : ℕ → H} {b : ℕ → ℝ}, Tendsto b atTop (𝓝 0) →
      (∀ᶠ k : ℕ in atTop, ‖g k‖ ^ 2 ≤ b k) → Tendsto g atTop (𝓝 0) := fun {g b} hb hle ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsq := squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) hle hb
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hf_little : f_gap =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-2 * s - delta) := by
    have hμ_zero : Tendsto (fun k : ℕ ↦ lam * (k : ℝ) ^ (2 * s + delta) * ‖f_gap k‖)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hE_zero
      exact (hf_nn.and hμ_bd).mono fun k ⟨hnn, hbd⟩ ↦ by rwa [Real.norm_of_nonneg hnn]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop 1,
      hμ_zero.eventually (gt_mem_nhds (mul_pos hlam hε))] with k hk hlt
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      show (-2 * s - delta : ℝ) = -(2 * s + delta) by ring, Real.rpow_neg hk_pos.le]
    have hmul : lam * (‖f_gap k‖ * (k : ℝ) ^ (2 * s + delta)) ≤ lam * ε := by
      rw [mul_comm ‖f_gap k‖, ← mul_assoc]; exact hlt.le
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mpr (le_of_mul_le_mul_left hmul hlam)
  have hdx_little : (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
    have hν_zero : Tendsto (fun k : ℕ ↦ c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hν_bd hE_zero
    have ha_zero : Tendsto (fun k : ℕ ↦ unregA a s k • (x k - xStar)) atTop (𝓝 0) := by
      refine ht_zero (b := fun k ↦ (a ^ 2 / c_nu) *
          (c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2))
        (by simpa only [mul_zero] using hν_zero.const_mul (a ^ 2 / c_nu)) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hpow_le := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
        (by linarith : 2 * (s - 1) ≤ 2 * s - 1 - q)
      rw [unregA, norm_smul, Real.norm_of_nonneg (mul_nonneg ha0.le
          (Real.rpow_nonneg hk_pos.le _)), mul_pow, mul_pow, unreg_natCast_rpow_sq hk]
      calc a ^ 2 * (k : ℝ) ^ (2 * (s - 1)) * ‖x k - xStar‖ ^ 2
          ≤ a ^ 2 * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg a)) (sq_nonneg _)
        _ = (a ^ 2 / c_nu) * (c_nu * (k : ℝ) ^ (2 * s - 1 - q) * ‖x k - xStar‖ ^ 2) := by
            field_simp [hc_nu.ne']
    have hv_zero : Tendsto (fun k : ℕ ↦ unregA a s k • (x k - xStar) +
        unregB s k • (x (k + 1) - x k + stepSeq lam delta k • u (k + 1))) atTop (𝓝 0) :=
      ht_zero hE_zero hV_bd
    have hb_zero : Tendsto (fun k : ℕ ↦ unregB s k • (x (k + 1) - x k)) atTop (𝓝 0) := by
      simpa only [sub_zero] using ((hv_zero.sub ha_zero).sub
        (unreg_tendsto_B_step_smul hlam hu_little)).congr fun k ↦ by module
    have hnext_o : (fun k : ℕ ↦ x (k + 1) - x k) =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_zero_iff_norm_tendsto_zero.mp hb_zero).eventually (gt_mem_nhds hε)] with k hk hlt
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [unregB, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le s)] at hlt
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), Real.rpow_neg hk_pos.le]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hk_pos s)).mpr (by rw [mul_comm]; exact hlt.le)
    refine (isLittleO_rpow_comp_sub hnext_o 1).congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦ by dsimp only; rw [Nat.sub_add_cancel hk])
      EventuallyEq.rfl
  exact ⟨hf_little, hdx_little⟩

/-- Unregularized (`c = 0`) version of `convergence_algorithm_part_two`:
for every $s \in (1/2, (q + 1)/2)$, the $o$-rates and weighted summability hold for arbitrary
$p \in \mathbb{R}$. -/
theorem unregularized_convergence_rates_part_two
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q lam delta : ℝ}
    (p : ℝ) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1))
    (x₀ x₁ : H) {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < (q + 1) / 2) :
    let x := piatrSeq f α q 0 p lam delta x₀ x₁
    let u := sdiSubgrad f α q 0 p lam delta x
    (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s - delta)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s - delta)) ∧
      Summable (fun k : ℕ ↦
        (k : ℝ) ^ (2 * s + delta - 1) * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) := by
  intro x u; obtain ⟨xStar, hxStar⟩ := hne; rw [(iInf_eq_of_isMinOn hf_prop hxStar).1]
  have ⟨hα0, hδ, hq0, hq1⟩ : 0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 := by
    rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hq_one : q = 1 → 3 < α ∧ 2 * s + delta < α - 1 := fun hq_eq ↦ by
    rcases hparam with ⟨_, _, _, hq_lt⟩ | ⟨hα3, _, hδα, _⟩
    · exact absurd hq_eq hq_lt.ne
    · refine ⟨hα3, ?_⟩; rw [hq_eq] at hs1; linarith
  obtain ⟨c_nu, c_eta, ha0, ha_gt, hc_nu, hc_eta, hμ_bigO, hν_bigO, hev⟩ :=
    unreg_common_setup hα0 hq0 hq1 hδ hlam hs0 hs1.le hq_one
  set a : ℝ := if q = 1 then ((2 * s + delta) + (α - 1)) / 2 else 2 * s + delta + 1
  obtain ⟨c_n, hc_n, hn_ge⟩ : ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      C * (k : ℝ) ^ (2 * s - 2 - q) ≤ unregN α q s a k := by
    rcases hparam with ⟨hα, _, _, hq_lt⟩ | ⟨hα, _, _, rfl⟩
    · have hL : 0 < α * a * (1 + q - 2 * s) := mul_pos (mul_pos hα ha0) (by linarith)
      have h2 : Tendsto (fun k : ℕ ↦ -(α * a) * ((((k + 1 : ℕ) : ℝ) ^ (2 * s - 1 - q) -
          (k : ℝ) ^ (2 * s - 1 - q)) / (k : ℝ) ^ (2 * s - 2 - q)))
          atTop (𝓝 (-(α * a) * (2 * s - 1 - q))) :=
        ((tendsto_natCast_succ_sub_rpow_div (2 * s - 1 - q)).const_mul (-(α * a))).congr
          fun _ ↦ by rw [show 2 * s - 1 - q - 1 = 2 * s - 2 - q by ring]
      have htot := (unreg_tendsto_second_diff_div_of_gt a
        (by linarith : (2 * s - 1) - 2 < 2 * s - 2 - q)).add h2
      rw [show 0 + -(α * a) * (2 * s - 1 - q) = α * a * (1 + q - 2 * s) by ring] at htot
      obtain ⟨hge, -⟩ := unreg_eventually_ge_and_isBigO (g := unregN α q s a)
        (γ := 2 * s - 2 - q) hL (htot.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ by
          dsimp only; rw [unreg_N_eq hk, add_div]; ring))
      exact ⟨_, half_pos hL, hge⟩
    · have hL : 0 < a * (2 - 2 * s) * (α + 1 - 2 * s) :=
        mul_pos (mul_pos ha0 (by linarith)) (by linarith)
      have h1 : Tendsto (fun k : ℕ ↦ a * ((((k + 1 : ℕ) : ℝ) ^ (2 * s - 1) +
          ((k - 1 : ℕ) : ℝ) ^ (2 * s - 1) - 2 * (k : ℝ) ^ (2 * s - 1)) /
          (k : ℝ) ^ (2 * s - 2 - 1))) atTop (𝓝 (a * ((2 * s - 1) * (2 * s - 2)))) := by
        have hm := (tendsto_natCast_second_diff_rpow_div (2 * s - 1)).const_mul a
        rw [show (2 * s - 1 - 1 : ℝ) = 2 * s - 2 by ring] at hm
        exact hm.congr fun _ ↦ by congr 3; ring
      have h2 : Tendsto (fun k : ℕ ↦ -(α * a) * ((((k + 1 : ℕ) : ℝ) ^ (2 * s - 1 - 1) -
          (k : ℝ) ^ (2 * s - 1 - 1)) / (k : ℝ) ^ (2 * s - 2 - 1)))
          atTop (𝓝 (-(α * a) * (2 * s - 2))) :=
        ((tendsto_natCast_succ_sub_rpow_div (2 * s - 2)).const_mul (-(α * a))).congr fun _ ↦ by
          rw [show (2 * s - 1 - 1 : ℝ) = 2 * s - 2 by ring]
      have htot := h1.add h2
      rw [show a * ((2 * s - 1) * (2 * s - 2)) + -(α * a) * (2 * s - 2) =
          a * (2 - 2 * s) * (α + 1 - 2 * s) by ring] at htot
      obtain ⟨hge, -⟩ := unreg_eventually_ge_and_isBigO (g := unregN α 1 s a)
        (γ := 2 * s - 2 - 1) hL (htot.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ by
          dsimp only; rw [unreg_N_eq hk, add_div]; ring))
      exact ⟨_, half_pos hL, hge⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hev.and hn_ge)
  have hK3 : 3 ≤ K := (hK K le_rfl).1.1
  have hcm : 0 < 2 * lam * (a - (2 * s + delta)) :=
    mul_pos (mul_pos zero_lt_two hlam) (sub_pos.mpr ha_gt)
  obtain ⟨⟨L, hL0, hElim⟩, _, hsum_f, hsum_v, hsum_u, hsum_n⟩ :=
    unreg_energy_summary hf_prop hf_conv hf_lsc hxStar hlam hcm hc_eta
      (half_pos (sq_pos_of_pos hlam)) x₀ x₁ (K := K) hK3 (β := fun _ ↦ 0) (fun _ ↦ le_rfl)
      (fun _ _ ↦ by norm_num) summable_zero fun k hk ↦ by
        obtain ⟨⟨_, hA0, hAB_le, hμp, hνp, hm_k, hη_k, hu_k, _⟩, hn_k⟩ := hK k hk
        exact ⟨hA0, hAB_le, hμp, hνp, hm_k, hη_k, hu_k,
          Or.inl ((mul_nonneg hc_n.le (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans hn_k)⟩
  have hsum_nn : ∀ {f0 g0 : ℕ → ℝ}, Summable g0 →
      (∀ᶠ k : ℕ in atTop, 0 ≤ f0 k ∧ f0 k ≤ g0 k) → Summable f0 := fun hg hfg ↦
    Summable.of_norm_bounded_eventually_nat hg.norm (hfg.mono fun _ ⟨h0, hle⟩ ↦ by
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)
  have hsum_xstar : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) := by
    have hbd := hsum_nn (f0 := fun k : ℕ ↦ c_n * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2))
      hsum_n ((eventually_ge_atTop K).mono fun k hk ↦ ⟨by positivity, by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hK k hk).2.trans (le_max_left _ _))
          (sq_nonneg ‖x k - xStar‖)⟩)
    simpa only [inv_mul_cancel_left₀ hc_n.ne'] using hbd.mul_left c_n⁻¹
  have hsum_shift : ∀ {a0 : ℕ → ℝ} {γ : ℝ}, (∀ k, 0 ≤ a0 k) →
      Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * a0 k) →
      Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * a0 (k + 1)) := fun {a0 γ} ha0_nn hsum ↦ by
    obtain ⟨C, hC⟩ := (isBigO_natCast_rpow_add 1 γ).bound
    refine Summable.of_norm_bounded_eventually_nat (((summable_nat_add_iff 1).mpr hsum).mul_left
      (max C 0)) ?_
    filter_upwards [eventually_ge_atTop 1, hC] with k _ hCk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hCk
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (ha0_nn (k + 1)))]
    calc (k : ℝ) ^ γ * a0 (k + 1) ≤ (C * ((k + 1 : ℕ) : ℝ) ^ γ) * a0 (k + 1) :=
          mul_le_mul_of_nonneg_right hCk (ha0_nn (k + 1))
      _ ≤ max C 0 * (((k + 1 : ℕ) : ℝ) ^ γ * a0 (k + 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left C 0)
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (ha0_nn (k + 1)))
  have hsum_invE : Summable (fun k : ℕ ↦
      (k : ℝ)⁻¹ * unregE f α q p lam delta s a x₀ x₁ xStar (k + 1)) := by
    have hsum_v1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) := by
      simpa only [Nat.add_sub_cancel] using hsum_shift (a0 := fun k ↦ ‖x k - x (k - 1)‖ ^ 2)
        (fun _ ↦ sq_nonneg _) hsum_v
    have hsum_u1 := hsum_shift (a0 := fun k ↦ ‖u k‖ ^ 2) (fun _ ↦ sq_nonneg _) hsum_u
    obtain ⟨Cμ, hCμ⟩ := hμ_bigO.bound; obtain ⟨Cν, hCν⟩ := hν_bigO.bound
    let dom : ℕ → ℝ := fun k ↦
      max Cμ 0 * ((k : ℝ) ^ (2 * s + delta - 1) * ((f (x k)).toReal - (f xStar).toReal)) +
        (3 * a ^ 2 + max Cν 0) * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) +
        3 * ((k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) +
        3 * lam ^ 2 * ((k : ℝ) ^ (2 * s + 2 * delta) * ‖u (k + 1)‖ ^ 2)
    have hdom_sum : Summable dom :=
      (((hsum_f.mul_left _).add (hsum_xstar.mul_left _)).add (hsum_v1.mul_left _)).add
        (hsum_u1.mul_left _)
    refine Summable.of_norm_bounded_eventually_nat hdom_sum ?_
    filter_upwards [eventually_ge_atTop K, hCμ, hCν] with k hk hCμ_k hCν_k
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hnxt := (hK (k + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have hf_nn := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta
      x₀ x₁ (by omega : 2 ≤ k)).2
    have hE_nn : 0 ≤ unregE f α q p lam delta s a x₀ x₁ xStar (k + 1) := by
      simp only [unregE, Nat.add_one_sub_one]
      exact add_nonneg (add_nonneg (mul_nonneg hnxt.1 hf_nn) (sq_nonneg _))
        (mul_nonneg hnxt.2.1 (sq_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) hE_nn)]
    have hinv_mul : ∀ (g : ℕ → ℝ) (γ C : ℝ), ‖g k‖ ≤ C * ‖(k : ℝ) ^ γ‖ →
        ∀ v ≥ 0, (k : ℝ)⁻¹ * (g k * v) ≤ max C 0 * ((k : ℝ) ^ (γ - 1) * v) :=
      fun g γ C hCk v hv ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _)] at hCk
        have hg := (le_abs_self (g k)).trans (hCk.trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hk_pos.le _)))
        calc (k : ℝ)⁻¹ * (g k * v) ≤ (k : ℝ)⁻¹ * (max C 0 * (k : ℝ) ^ γ * v) := by gcongr
          _ = max C 0 * ((k : ℝ) ^ (γ - 1) * v) := by
              rw [← Real.rpow_neg_one k, show (k : ℝ) ^ (-1 : ℝ) * (max C 0 * (k : ℝ) ^ γ * v) =
                max C 0 * (((k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ γ) * v) by ring,
                ← Real.rpow_add hk_pos, neg_add_eq_sub]
    have h1 := hinv_mul (unregMu lam delta s a) (2 * s + delta) Cμ hCμ_k _ hf_nn
    have h2 := hinv_mul (unregNu α q s a) (2 * s - 1 - q) Cν hCν_k _ (sq_nonneg ‖x k - xStar‖)
    rw [show 2 * s - 1 - q - 1 = 2 * s - 2 - q by ring] at h2
    have hinv_v : ∀ {c0 : ℝ} (_ : 0 ≤ c0) {e0 e1 : ℝ} (_ : 2 * e0 - 1 ≤ e1) (w : H),
        (k : ℝ)⁻¹ * ‖(c0 * (k : ℝ) ^ e0) • w‖ ^ 2 ≤ c0 ^ 2 * ((k : ℝ) ^ e1 * ‖w‖ ^ 2) :=
      fun {c0} hc0 {e0 e1} hle w ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hk_pos.le _)), mul_pow,
          mul_pow, unreg_natCast_rpow_sq hk1, ← Real.rpow_neg_one k]
        have hpow : (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (2 * e0) = (k : ℝ) ^ (2 * e0 - 1) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
        have hcmp := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk1) hle
        calc (k : ℝ) ^ (-1 : ℝ) * (c0 ^ 2 * (k : ℝ) ^ (2 * e0) * ‖w‖ ^ 2)
            = c0 ^ 2 * ((k : ℝ) ^ (2 * e0 - 1) * ‖w‖ ^ 2) := by rw [← hpow]; ring
          _ ≤ c0 ^ 2 * ((k : ℝ) ^ e1 * ‖w‖ ^ 2) := by gcongr
    have hnv1 := hinv_v ha0.le (by linarith : 2 * (s - 1) - 1 ≤ 2 * s - 2 - q) (x k - xStar)
    have hnv2 := hinv_v zero_le_one (by linarith : 2 * s - 1 ≤ 2 * s - q) (x (k + 1) - x k)
    have hnv3 := hinv_v hlam.le (by linarith : 2 * (s + delta) - 1 ≤ 2 * s + 2 * delta) (u (k + 1))
    rw [← unregA] at hnv1; rw [one_mul, ← unregB, one_pow, one_mul] at hnv2
    rw [show lam * (k : ℝ) ^ (s + delta) = unregB s k * stepSeq lam delta k by
      rw [unregB, stepSeq_def, mul_left_comm, ← Real.rpow_add hk_pos]] at hnv3
    have hV_three : ∀ v1 v2 v3 : H, ‖v1 + v2 + v3‖ ^ 2 ≤ 3 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2 + ‖v3‖ ^ 2) :=
      fun v1 v2 v3 ↦ by
        have hp := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (v1 + v2) v3).trans
          (add_le_add (norm_add_le v1 v2) le_rfl)) 2
        nlinarith [sq_nonneg (‖v1‖ - ‖v2‖), sq_nonneg (‖v2‖ - ‖v3‖), sq_nonneg (‖v3‖ - ‖v1‖)]
    have hV_le : (k : ℝ)⁻¹ * unregV f α q p lam delta s a x₀ x₁ xStar (k + 1) ≤
        3 * a ^ 2 * ((k : ℝ) ^ (2 * s - 2 - q) * ‖x k - xStar‖ ^ 2) +
        3 * ((k : ℝ) ^ (2 * s - q) * ‖x (k + 1) - x k‖ ^ 2) +
        3 * lam ^ 2 * ((k : ℝ) ^ (2 * s + 2 * delta) * ‖u (k + 1)‖ ^ 2) := by
      rw [show unregV f α q p lam delta s a x₀ x₁ xStar (k + 1) =
        ‖unregA a s k • (x k - xStar) + unregB s k • (x (k + 1) - x k) +
          (unregB s k * stepSeq lam delta k) • u (k + 1)‖ ^ 2 by
        simp only [unregV, Nat.add_one_sub_one]; congr 2; module]
      linarith only [mul_le_mul_of_nonneg_left (hV_three (unregA a s k • (x k - xStar))
        (unregB s k • (x (k + 1) - x k)) ((unregB s k * stepSeq lam delta k) • u (k + 1)))
        (inv_nonneg.mpr hk_pos.le), hnv1, hnv2, hnv3]
    dsimp only [dom, unregE]; simp only [Nat.add_one_sub_one, mul_add]
    linarith only [h1, h2, hV_le]
  have hL_zero : L = 0 := by
    by_contra hL_ne; have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL_ne)
    have hE_ge : ∀ᶠ k : ℕ in atTop, L / 2 ≤ unregE f α q p lam delta s a x₀ x₁ xStar (k + 1) :=
      ((hElim.comp (tendsto_add_atTop_nat 1)).eventually
        (lt_mem_nhds (half_lt_self hL_pos))).mono fun _ h ↦ by
          simpa only [Function.comp_def] using h.le
    exact Real.not_summable_one_div_natCast (by
      simpa only [one_div, mul_inv_cancel_right₀ (half_pos hL_pos).ne'] using
        (hsum_nn (f0 := fun k : ℕ ↦ (k : ℝ)⁻¹ * (L / 2)) hsum_invE
          (hE_ge.mono fun k hE_k ↦ ⟨by positivity,
            mul_le_mul_of_nonneg_left hE_k (inv_nonneg.mpr (Nat.cast_nonneg k))⟩)).mul_right
          (L / 2)⁻¹)
  have hE_zero : Tendsto (fun k : ℕ ↦ unregE f α q p lam delta s a x₀ x₁ xStar (k + 1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hL_zero] using hElim.comp (tendsto_add_atTop_nat 1)
  have hcomp_le : ∀ k ≥ K, unregMu lam delta s a k * ((f (x k)).toReal - (f xStar).toReal) ≤
      unregE f α q p lam delta s a x₀ x₁ xStar (k + 1) ∧
      unregV f α q p lam delta s a x₀ x₁ xStar (k + 1) ≤
        unregE f α q p lam delta s a x₀ x₁ xStar (k + 1) ∧
      unregNu α q s a k * ‖x k - xStar‖ ^ 2 ≤
        unregE f α q p lam delta s a x₀ x₁ xStar (k + 1) := fun k hk ↦ by
    have hnxt := (hK (k + 1) (by omega)).1.2.2.2; simp only [Nat.add_one_sub_one] at hnxt
    have hf_nn := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀
      x₁ (by omega : 2 ≤ k)).2
    have h1 := mul_nonneg hnxt.1 hf_nn
    have h2 : 0 ≤ unregV f α q p lam delta s a x₀ x₁ xStar (k + 1) := sq_nonneg _
    have h3 := mul_nonneg hnxt.2.1 (sq_nonneg ‖x k - xStar‖)
    dsimp only [unregE]; simp only [Nat.add_one_sub_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hu_little : u =o[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-s - delta) :=
    (isLittleO_of_summable_rpow_mul_norm_sq hsum_u).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ congrArg ((k : ℝ) ^ ·) (by ring))
  have ⟨hf_little, hdx_little⟩ := unreg_part_two_extract x u xStar q s lam delta a c_nu ha0 hc_nu
    hlam hq1 (fun k ↦ (f (x k)).toReal - (f xStar).toReal)
    ((eventually_ge_atTop 2).mono fun k hk ↦
      (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁ hk).2)
    (unregE f α q p lam delta s a x₀ x₁ xStar) hE_zero
    ((eventually_ge_atTop K).mono fun k hk ↦
      (mul_le_mul_of_nonneg_right (hK k hk).1.2.2.2.2.2.2.2.2.1
        (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁
          (by omega)).2).trans (hcomp_le k hk).1)
    ((eventually_ge_atTop K).mono fun k hk ↦
      (mul_le_mul_of_nonneg_right (hK k hk).1.2.2.2.2.2.2.2.2.2 (sq_nonneg _)).trans
        (hcomp_le k hk).2.2)
    ((eventually_ge_atTop K).mono fun k hk ↦ by
      simpa only [unregV, Nat.add_one_sub_one] using (hcomp_le k hk).2.1)
    hu_little
  exact ⟨hf_little, hdx_little, hu_little, hsum_f, hsum_v, hsum_u⟩

/-- Unregularized (`c = 0`) version of `weak_convergence_algorithm`:
when $c = 0$, the (PIATR) sequence converges weakly to a global minimizer of $f$ for arbitrary
$p \in \mathbb{R}$ (with $0 < q < 1$, $\alpha > 0$, $\delta \ge 0$, or $q = 1$, $\alpha > 3$,
$0 \le \delta < \alpha - 3$). -/
theorem unregularized_weak_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q lam delta : ℝ}
    (p : ℝ) (hlam : 0 < lam)
    (hparam : (0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q < 1) ∨
      (3 < α ∧ 0 ≤ delta ∧ delta < α - 3 ∧ q = 1))
    (x₀ x₁ : H) :
    ∃ xBar : H, IsMinOn f Set.univ xBar ∧
      Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (piatrSeq f α q 0 p lam delta x₀ x₁ k))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  set x := piatrSeq f α q 0 p lam delta x₀ x₁; set u := sdiSubgrad f α q 0 p lam delta x
  obtain ⟨hf_bigO, _, _, _, hv_sum, hu_sum⟩ :=
    unregularized_convergence_rates_part_one hf_prop hf_conv hf_lsc hne p hlam hparam x₀ x₁
  have ⟨hα0, _, hq0, hq1⟩ : 0 < α ∧ 0 ≤ delta ∧ 0 < q ∧ q ≤ 1 := by
    rcases hparam with h | h <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hlim_norm : ∀ z ∈ {w : H | IsMinOn f Set.univ w},
      ∃ l : ℝ, Tendsto (fun k : ℕ ↦ ‖x k - z‖) atTop (𝓝 l) := by
    intro z hz; let h : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
    let ω : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 + (lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2 +
      (lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2
    have hω_nn : ∀ k : ℕ, 0 ≤ ω k := fun k ↦ by dsimp only [ω]; positivity
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop 1).and (eventually_alphaSeq_nonneg α hq0))
    have hrec : ∀ k ≥ k₀, max (h (k + 1) - h k) 0 ≤
        alphaSeq α q k * max (h k - h (k - 1)) 0 + ω k := fun k hk ↦ by
      obtain ⟨hk1, hαk⟩ := hk₀ k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hα_le : alphaSeq α q k ≤ 1 := alphaSeq_le_one hα0.le q k
      have hsdi : x (k + 1) - x k = alphaSeq α q k • (x k - x (k - 1)) -
          stepSeq lam delta k • u (k + 1) := by
        have hs := piatrSeq_eq_sdi f α q 0 p hlam delta x₀ x₁ (k := k + 1) (by omega)
        simp only [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega, tikhSeq_def, zero_div,
          sub_zero, one_smul] at hs
        change x (k + 1) = alphaSeq α q k • (x k - x (k - 1)) - stepSeq lam delta k • u (k + 1) +
          x k at hs; rw [hs]; module
      have hdiff : h (k + 1) - h k =
          (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 + ⟪x (k + 1) - x k, x k - z⟫_ℝ := by
        have hpol := norm_add_sq_real (x (k + 1) - x k) (x k - z)
        rw [show x (k + 1) - x k + (x k - z) = x (k + 1) - z by abel] at hpol
        dsimp only [h]; linarith
      have hinner : ⟪x (k + 1) - x k, x k - z⟫_ℝ = alphaSeq α q k * ⟪x k - x (k - 1), x k - z⟫_ℝ -
          stepSeq lam delta k * ⟪u (k + 1), x k - z⟫_ℝ := by
        rw [hsdi, inner_sub_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
      have h1 : alphaSeq α q k * ⟪x k - x (k - 1), x k - z⟫_ℝ ≤
          alphaSeq α q k * max (h k - h (k - 1)) 0 + (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by
        have hp := norm_sub_sq_real (x k - z) (x k - x (k - 1))
        rw [show (x k - z) - (x k - x (k - 1)) = x (k - 1) - z by abel, real_inner_comm] at hp
        have h2x : ⟪x k - x (k - 1), x k - z⟫_ℝ = (h k - h (k - 1)) +
            (1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2 := by dsimp only [h]; linarith [hp]
        rw [h2x, mul_add, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hαk)
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have h2 : -stepSeq lam delta k * ⟪u (k + 1), x k - z⟫_ℝ ≤
          (lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2 +
          (lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2 := by
        have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
          (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q 0 p hlam delta x₀ x₁
            (k := k + 1) (by omega)) (iInf_eq_of_isMinOn hf_prop hz).2.2
        have hfx := (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hz α q p hlam delta x₀ x₁
          (by omega : 2 ≤ k + 1)).2
        rw [innerₗ_apply_apply, show z - x (k + 1) = -(x (k + 1) - z) by abel, inner_neg_left,
          real_inner_comm] at hi
        have hsp : ⟪u (k + 1), x k - z⟫_ℝ =
            -⟪u (k + 1), x (k + 1) - x k⟫_ℝ + ⟪u (k + 1), x (k + 1) - z⟫_ℝ := by
          rw [← inner_neg_right, ← inner_add_right,
            show -(x (k + 1) - x k) + (x (k + 1) - z) = x k - z by abel]
        have hcs : -⟪u (k + 1), x k - z⟫_ℝ ≤ ‖u (k + 1)‖ * ‖x (k + 1) - x k‖ := by
          linarith [real_inner_le_norm (u (k + 1)) (x (k + 1) - x k)]
        have h2le := two_mul_le_add_sq ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖)
          ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖)
        rw [mul_pow, mul_pow, unreg_natCast_rpow_sq hk1, unreg_natCast_rpow_sq hk1,
          show 2 * ((1 - q) / 2) = 1 - q by ring,
          show 2 * ((q + 2 * delta - 1) / 2) = q + 2 * delta - 1 by ring] at h2le
        have hcross : 2 * ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖) *
            ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖) =
            2 * (k : ℝ) ^ delta * (‖u (k + 1)‖ * ‖x (k + 1) - x k‖) := by
          rw [show 2 * ((k : ℝ) ^ ((1 - q) / 2) * ‖x (k + 1) - x k‖) *
              ((k : ℝ) ^ ((q + 2 * delta - 1) / 2) * ‖u (k + 1)‖) =
              2 * ((k : ℝ) ^ ((1 - q) / 2) * (k : ℝ) ^ ((q + 2 * delta - 1) / 2)) *
                (‖u (k + 1)‖ * ‖x (k + 1) - x k‖) by ring,
            ← Real.rpow_add hk_pos, show (1 - q) / 2 + (q + 2 * delta - 1) / 2 = delta by ring]
        have hmul := mul_le_mul_of_nonneg_left hcs (stepSeq_pos hlam delta hk1).le
        have hmul2 := mul_le_mul_of_nonneg_left (le_of_eq_of_le hcross.symm h2le) (half_pos hlam).le
        rw [stepSeq_def] at hmul ⊢; linarith
      exact max_le (by dsimp only [ω]; linarith)
        (add_nonneg (mul_nonneg hαk (le_max_right _ _)) (hω_nn k))
    have hsum_ω : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ω k) := by
      have hv_add : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖x (k + 1) - x k‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hv_sum
      have hu_add : Summable (fun k : ℕ ↦
          ((k + 1 : ℕ) : ℝ) ^ (q + 2 * delta + 1) * ‖u (k + 1)‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hu_sum
      have hq_le : ∀ {k : ℕ}, 1 ≤ k → (k : ℝ) ^ q ≤ (k : ℝ) := fun hk ↦ by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hq1
      have hsum_nn : ∀ {f0 g0 : ℕ → ℝ}, Summable g0 →
          (∀ᶠ k : ℕ in atTop, 0 ≤ f0 k ∧ f0 k ≤ g0 k) → Summable f0 := fun hg hfg ↦
        Summable.of_norm_bounded_eventually_nat hg.norm (hfg.mono fun _ ⟨h0, hle⟩ ↦ by
          rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)
      have ht1 := hsum_nn (f0 := fun k : ℕ ↦ (k : ℝ) ^ q * ((1 / 2 : ℝ) * ‖x k - x (k - 1)‖ ^ 2))
        (hv_sum.mul_left (1 / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦
          ⟨by positivity, by nlinarith [hq_le hk, sq_nonneg ‖x k - x (k - 1)‖]⟩)
      have ht2 := hsum_nn
        (f0 := fun k : ℕ ↦ (k : ℝ) ^ q * ((1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2))
        (hv_add.mul_left (1 / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          have hle := (hq_le hk).trans (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          exact ⟨by positivity, by nlinarith [sq_nonneg ‖x (k + 1) - x k‖]⟩)
      have ht3 := hsum_nn
        (f0 := fun k : ℕ ↦ (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2))
        (hv_add.mul_left (lam / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          refine ⟨by positivity, ?_⟩
          rw [show (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (1 - q) * ‖x (k + 1) - x k‖ ^ 2) =
              (lam / 2) * (((k : ℝ) ^ q * (k : ℝ) ^ (1 - q)) * ‖x (k + 1) - x k‖ ^ 2) by ring,
            ← Real.rpow_add (Nat.cast_pos.mpr hk), show q + (1 - q) = 1 by ring, Real.rpow_one]
          gcongr; omega)
      have ht4 := hsum_nn (f0 := fun k : ℕ ↦
          (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2))
        (hu_add.mul_left (lam / 2)) ((eventually_ge_atTop 1).mono fun k hk ↦ by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hle := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk)
            (by linarith : 2 * q + 2 * delta - 1 ≤ q + 2 * delta + 1)).trans
            (Real.rpow_le_rpow hk_pos.le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
              (by linarith : 0 ≤ q + 2 * delta + 1))
          refine ⟨by positivity, ?_⟩
          rw [show (k : ℝ) ^ q * ((lam / 2) * (k : ℝ) ^ (q + 2 * delta - 1) * ‖u (k + 1)‖ ^ 2) =
              (lam / 2) * (((k : ℝ) ^ q * (k : ℝ) ^ (q + 2 * delta - 1)) * ‖u (k + 1)‖ ^ 2) by
                ring,
            ← Real.rpow_add hk_pos, show q + (q + 2 * delta - 1) = 2 * q + 2 * delta - 1 by ring]
          gcongr)
      exact (((ht1.add ht2).add ht3).add ht4).congr fun k ↦ by dsimp only [ω]; ring
    have ha_sum := summable_of_le_alphaSeq_mul_add (a := fun k ↦ max (h k - h (k - 1)) 0)
      (fun _ ↦ le_max_right _ _) hω_nn hrec hq0 hq1 (fun hq_eq ↦ by
        rcases hparam with ⟨_, _, _, hq_lt⟩ | ⟨hα3, _⟩
        · exact absurd hq_eq hq_lt.ne
        · linarith) (fun _ ↦ hα0) hsum_ω
    obtain ⟨L, _, hLlim⟩ := tendsto_of_summable_posPart_diff (a := h)
      (fun _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      (by simpa only [Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr ha_sum)
    have hsq : Tendsto (fun k : ℕ ↦ ‖x k - z‖ ^ 2) atTop (𝓝 (2 * L)) := by
      simpa [two_mul, mul_assoc] using (hLlim.const_mul 2).congr fun k ↦ by dsimp only [h]; ring
    exact ⟨Real.sqrt (2 * L), by simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (2 * L)).comp hsq⟩
  have hcluster : Optimization.weakSeqClusterSet x ⊆ {w : H | IsMinOn f Set.univ w} := by
    intro w ⟨φ, hφ_mono, hφ_lim⟩; obtain ⟨xStar, hxStar⟩ := hne
    have ⟨hiInf, hbotStar, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar; rw [hiInf] at hf_bigO
    have hf_lim : Tendsto (f ∘ x) atTop (𝓝 (f xStar)) := by
      have hsub := tendsto_zero_of_isBigO_rpow hf_bigO (by linarith : -q - delta - 1 < 0)
      have hcoe := EReal.tendsto_coe.2 (by simpa only [zero_add] using
        (hsub.add tendsto_const_nhds).congr fun k ↦ by ring :
          Tendsto (fun k : ℕ ↦ (f (x k)).toReal) atTop (𝓝 (f xStar).toReal))
      rw [EReal.coe_toReal htopStar hbotStar] at hcoe
      exact hcoe.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ EReal.coe_toReal
        (piatrSeq_zero_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q p hlam delta x₀ x₁ hk).1
        (hf_prop.ne_bot _))
    exact isMinOn_univ_iff.mpr fun y ↦ (VariationalAnalysis.le_of_tendsto_toWeakSpace
      hf_conv hf_lsc hφ_lim (hf_lim.comp hφ_mono.tendsto_atTop)).trans
      (isMinOn_univ_iff.mp hxStar y)
  exact (Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub hne
    hlim_norm hcluster).exists

end Unregularized

end Papers.arxiv_2302_02115

end
