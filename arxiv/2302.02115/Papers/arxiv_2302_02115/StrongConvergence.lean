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

public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2302_02115.Algorithm

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Papers.arxiv_2302_02115.StrongRates
import Papers.arxiv_2302_02115.TikhonovPath
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strong Convergence of (PIATR) Under Subcritical Tikhonov Regularization

Formalization of the subcritical strong convergence theorem from Szilárd Csaba László's preprint
*On the convergence of an inertial proximal algorithm with a Tikhonov regularization term*
(`arXiv:2302.02115v1`), establishing $\liminf_{k \to +\infty} \|x_k - x^*\| = 0$ and full strong
convergence $x_k \to x^*$ to the minimal-norm minimizer $x^* \in \mathrm{argmin}\, f$ whenever
$(x_k)$ remains eventually inside the open ball $B(0, \|x^*\|)$ or eventually in its complement,
for $0 < q < 1$, $1 < p < q + 1$, and either $p - q - 1 < \delta < 0$ with $\lambda > 0$ or
$\delta = 0$ with $\lambda \in (0, 1)$. All results are proved under standard Lean axioms.

## Main declarations

- `strong_convergence_algorithm`: establishes $\liminf_{k \to +\infty} \|x_k - x^*\| = 0$ and
  strong convergence $x_k \to x^*$ when either $\|x_k\| < \|x^*\|$ eventually or
  $\|x^*\| \le \|x_k\|$ eventually.

## Source correspondence

- `\label{strconvergencealgorithm}`: `strong_convergence_algorithm`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2302_02115

/-! ### 1. Objective convergence, weak-cluster extraction, and Radon–Riesz helpers -/

section Helpers

private lemma iInf_eq_of_isMinOn {H : Type*} {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    (⨅ z : H, f z) = f xStar ∧ f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ⟨le_antisymm (iInf_le f xStar) (le_iInf (isMinOn_univ_iff.mp hxStar)),
    hf_prop.ne_bot xStar, ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar z₀)⟩

private lemma piatrSeq_apply_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    f (piatrSeq f α q c p lam delta x₀ x₁ k) ≠ ⊤ ∧
      0 ≤ (f (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal - (f xStar).toReal := by
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
  have ⟨_, hbot, _⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  exact ⟨htop, sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hxStar _) hbot htop)⟩

private lemma tikhonovFunc_gap_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal -
      (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (VariationalAnalysis.tikhonovMin f (tikhSeq c p k))).toReal := by
  have hx_top := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta
    x₀ x₁ hk).1
  have hquad := tikhonovFunc_tikhSeq_add_sq_le hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ k) hx_top
  linarith [mul_nonneg (half_pos (tikhSeq_pos hc p (by omega : 1 ≤ k))).le
    (sq_nonneg ‖piatrSeq f α q c p lam delta x₀ x₁ k -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p k)‖)]

private lemma bounded_and_tendsto_f_piatrSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {α q c p lam delta : ℝ} (hα : 0 < α) (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hp1 : 1 < p) (hpq : p < q + 1)
    (hparam : (p - q - 1 < delta ∧ delta < 0 ∧ 0 < lam) ∨
      (delta = 0 ∧ 0 < lam ∧ lam < 1))
    {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    Bornology.IsBounded (Set.range x) ∧ Tendsto (f ∘ x) atTop (𝓝 (f xStar)) := by
  intro x
  have ⟨hδ, hlam, hδ0, hpδ⟩ :
      delta ≤ 0 ∧ 0 < lam ∧ (delta = 0 → lam < 1) ∧ 0 < p + delta := by
    rcases hparam with ⟨_, _, _⟩ | ⟨rfl, _, _⟩
    · exact ⟨by linarith, by linarith, fun h ↦ absurd h (by linarith), by linarith⟩
    · exact ⟨le_rfl, by linarith, fun _ ↦ by linarith, by linarith⟩
  obtain ⟨hx_bdd, hf_bigO, -⟩ := strong_convergence_rates_subcritical hf_prop hf_conv hf_lsc
    ⟨xStar, hxStar_min⟩ hα hq0 hq1 hp1 hc hlam hδ hδ0 hpq x₀ x₁
  obtain ⟨hiInf, hbotStar, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar_min
  rw [hiInf] at hf_bigO
  have hsub := tendsto_zero_of_isBigO_rpow hf_bigO (by linarith : -p - delta < 0)
  have hcoe := EReal.tendsto_coe.2 (by
    simpa only [zero_add] using (hsub.add tendsto_const_nhds).congr fun k ↦ by ring :
      Tendsto (fun k : ℕ ↦ (f (x k)).toReal) atTop (𝓝 (f xStar).toReal))
  rw [EReal.coe_toReal htopStar hbotStar] at hcoe
  refine ⟨hx_bdd, hcoe.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ EReal.coe_toReal ?_ ?_)⟩
  · exact (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar_min α q c p hlam delta x₀ x₁ hk).1
  · exact hf_prop.ne_bot _

private lemma tendsto_of_tendsto_f_of_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    {y : ℕ → H} (hf_lim : Tendsto (f ∘ y) atTop (𝓝 (f xStar)))
    {u : ℕ → ℝ} (hu_lim : Tendsto u atTop (𝓝 ‖xStar‖))
    (hyu : ∀ᶠ n : ℕ in atTop, ‖y n‖ ≤ u n) :
    Tendsto y atTop (𝓝 xStar) := by
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  have hy_bd : ∀ᶠ n : ℕ in atTop, ‖y n‖ ≤ ‖xStar‖ + 1 :=
    (hyu.and (hu_lim.eventually (gt_mem_nhds (lt_add_one ‖xStar‖)))).mono fun _ ⟨h1, h2⟩ ↦
      h1.trans h2.le
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hψ.eventually hy_bd)
  let σ : ℕ → ℕ := fun m ↦ m + K
  have hσ_mono : StrictMono σ := fun _ _ h ↦ Nat.add_lt_add_right h K
  have hcompact : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (‖xStar‖ + 1)) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := H)) 0 (‖xStar‖ + 1)
  obtain ⟨-, ⟨xBar, -, rfl⟩, τ, hτ_mono, hweak⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcompact
      (x := fun m ↦ toWeakSpace ℝ H (y (ψ (σ m))))
      (fun m ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
        (hK (σ m) (Nat.le_add_left K m))))
  have hφ_top : Tendsto (fun m ↦ ψ (σ (τ m))) atTop atTop :=
    hψ.comp (hσ_mono.comp hτ_mono).tendsto_atTop
  have hxBar_min : IsMinOn f Set.univ xBar := isMinOn_univ_iff.mpr fun w ↦
    (VariationalAnalysis.le_of_tendsto_toWeakSpace hf_conv hf_lsc hweak
      (hf_lim.comp hφ_top)).trans (isMinOn_univ_iff.mp hxStar_min w)
  have hxBar_norm_le : ‖xBar‖ ≤ ‖xStar‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ m : ℕ in atTop, ‖y (ψ (σ (τ m)))‖ ≤ ‖xStar‖ + ε := hφ_top.eventually
      ((hyu.and (hu_lim.eventually (gt_mem_nhds (lt_add_of_pos_right ‖xStar‖ hε)))).mono
        fun _ ⟨h1, h2⟩ ↦ h1.trans h2.le)
    exact VariationalAnalysis.norm_le_of_tendsto_toWeakSpace_of_forall_norm_le hweak hev
  obtain ⟨_, _, hz_uniq⟩ :=
    VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal hf_conv hf_lsc ⟨xStar, hxStar_min⟩
  have hxBar_eq : xBar = xStar :=
    (hz_uniq xBar ⟨hxBar_min, fun w hw ↦ hxBar_norm_le.trans (hxStar_norm w hw)⟩).trans
      (hz_uniq xStar ⟨hxStar_min, hxStar_norm⟩).symm
  subst hxBar_eq
  have hliminf := TauCeti.norm_le_liminf_of_tendsto_toWeakSpace hweak
  have hlimsup : Filter.limsup (fun m ↦ ‖y (ψ (σ (τ m)))‖) atTop ≤ ‖xBar‖ := by
    have hu_comp : Tendsto (fun m ↦ u (ψ (σ (τ m)))) atTop (𝓝 ‖xBar‖) := hu_lim.comp hφ_top
    calc Filter.limsup (fun m ↦ ‖y (ψ (σ (τ m)))‖) atTop
        ≤ Filter.limsup (fun m ↦ u (ψ (σ (τ m)))) atTop :=
          limsup_le_limsup (hφ_top.eventually hyu)
            (IsCoboundedUnder.of_frequently_ge (a := 0)
              (Frequently.of_forall fun _ ↦ norm_nonneg _))
            hu_comp.isBoundedUnder_le
      _ = ‖xBar‖ := hu_comp.limsup_eq
  have hnorm_lim : Tendsto (fun m ↦ ‖y (ψ (σ (τ m)))‖) atTop (𝓝 ‖xBar‖) :=
    tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
      (isBoundedUnder_of ⟨‖xBar‖ + 1, fun m ↦ hK (σ (τ m)) (Nat.le_add_left K (τ m))⟩)
      (isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
  exact ⟨fun m ↦ σ (τ m),
    VariationalAnalysis.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hweak hnorm_lim⟩

end Helpers

/-! ### 2. Case I outer-complement energy remainder and strong convergence -/

section OuterComplement

private noncomputable def sec3R (aSeq bSeq : ℕ → ℝ) (α q c p lam delta : ℝ) (k : ℕ) : ℝ :=
  sec3A aSeq bSeq c p lam delta (k - 1) -
    aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) -
    sec3Sigma bSeq aSeq α q c p lam delta k +
    sec3Sigma bSeq aSeq α q c p lam delta (k - 1) -
    sec3T aSeq bSeq α q c p lam delta k

private lemma rpow_sq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
  rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma rpow_mul_eq {x : ℝ} (hx : 0 < x) {a b d : ℝ} (h : a + b = d) :
    x ^ a * x ^ b = x ^ d := by rw [← Real.rpow_add hx, h]

private lemma mul_rpow_ab {a x r : ℝ} (hx : 0 < x) :
    a * x ^ (r - 1) * x ^ r = a * x ^ (2 * r - 1) := by
  rw [mul_assoc, ← Real.rpow_add hx]; congr 2; ring

private lemma sec3R_rpow_eq (α q c p lam delta r a : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    sec3R (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k =
      lam * c * (((k - 2 : ℕ) : ℝ) ^ (2 * r + delta - p) -
          ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta - p) +
          ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) * (k : ℝ) ^ (-p) -
          ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta) * ((k - 1 : ℕ) : ℝ) ^ (-p)) +
        a * c * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - p) - (k : ℝ) ^ (2 * r - 1 - p)) +
        c ^ 2 * (k : ℝ) ^ (2 * r - 2 * p) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [sec3R, sec3A_def, sec3Sigma_def, sec3Sigma_def, sec3T_def, show k - 1 - 1 = k - 2 by omega]
  simp only [alphaSeq_def, tikhSeq_def, stepSeq_def, div_eq_mul_inv,
    ← Real.rpow_neg hk_pos.le, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_neg hk2_pos.le]
  rw [rpow_sq hk_pos.le, rpow_sq hk1_pos.le, rpow_sq hk2_pos.le, mul_rpow_ab hk_pos,
    mul_rpow_ab hk1_pos]
  have h1 : ((k - 2 : ℕ) : ℝ) ^ (2 * r) * (lam * ((k - 2 : ℕ) : ℝ) ^ delta) =
      lam * ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta) := by
    rw [mul_left_comm, ← Real.rpow_add hk2_pos]
  have h2 : ((k - 1 : ℕ) : ℝ) ^ (2 * r) * (lam * ((k - 1 : ℕ) : ℝ) ^ delta) =
      lam * ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) := by
    rw [mul_left_comm, ← Real.rpow_add hk1_pos]
  rw [h1, h2]
  have h3 := rpow_mul_eq hk2_pos (by ring : 2 * r + delta + -p = 2 * r + delta - p)
  have h4 := rpow_mul_eq hk1_pos (by ring : 2 * r + delta + -p = 2 * r + delta - p)
  have h5 := rpow_mul_eq hk1_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p)
  have h6 := rpow_mul_eq hk_pos (by ring : 2 * r - 1 + -p = 2 * r - 1 - p)
  have h7 : (k : ℝ) ^ (2 * r) * ((k : ℝ) ^ (-p)) ^ 2 = (k : ℝ) ^ (2 * r - 2 * p) := by
    rw [rpow_sq hk_pos.le, ← Real.rpow_add hk_pos]; congr 1; ring
  linear_combination lam * c * (h3 - h4) + a * c * (h5 - h6) + c ^ 2 * h7

private lemma sec3R_rpow_isBigO {q p delta : ℝ} (hq1 : q < 1) (hpq : p < q + 1)
    (hδ : delta ≤ 0) (α c lam a : ℝ) :
    sec3R (fun j ↦ a * (j : ℝ) ^ ((q + 1) / 2 - 1)) (fun j ↦ (j : ℝ) ^ ((q + 1) / 2))
        α q c p lam delta =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (q + 1 - 2 * p) := by
  set r : ℝ := (q + 1) / 2
  have hr2 : 2 * r = q + 1 := by dsimp only [r]; ring
  have hp2 : p < 2 := by linarith
  have hexp1 : 2 * r + delta - p - 2 ≤ q + 1 - 2 * p := by linarith
  have hexp2 : 2 * r - 1 - p - 1 ≤ q + 1 - 2 * p := by linarith
  have h1 : (fun k : ℕ ↦ ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta) *
      (((k - 2 : ℕ) : ℝ) ^ (-p) + (k : ℝ) ^ (-p) - 2 * ((k - 1 : ℕ) : ℝ) ^ (-p))) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (q + 1 - 2 * p) := by
    have hu : (fun k : ℕ ↦ ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta) := isBigO_natCast_sub_rpow 2 (2 * r + delta)
    have h2d : (fun k : ℕ ↦ ((k - 2 : ℕ) : ℝ) ^ (-p) + (k : ℝ) ^ (-p) -
        2 * ((k - 1 : ℕ) : ℝ) ^ (-p)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p - 2) := by
      refine (isBigO_rpow_comp_sub (isBigO_natCast_second_diff_rpow (-p)) 1).congr'
        ((eventually_ge_atTop 2).mono fun k hk ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega, add_comm]
    refine ((hu.mul h2d).trans (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono
      fun k hk ↦ ?_⟩)).trans (isBigO_natCast_rpow_of_le hexp1)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _)
        (Real.rpow_nonneg hk_pos.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_add hk_pos, show 2 * r + delta + (-p - 2) = 2 * r + delta - p - 2 by ring]
  have h2 : (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) -
      ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta)) * (((k - 1 : ℕ) : ℝ) ^ (-p) - (k : ℝ) ^ (-p))) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (q + 1 - 2 * p) := by
    have hud : (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ (2 * r + delta) -
        ((k - 2 : ℕ) : ℝ) ^ (2 * r + delta)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (2 * r + delta - 1) := by
      refine (isBigO_rpow_comp_sub (isBigO_natCast_pred_sub_rpow (2 * r + delta)) 1).neg_left.congr'
        ((eventually_ge_atTop 2).mono fun k hk ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [show k - 1 - 1 = k - 2 by omega, neg_sub]
    have hhd : (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ (-p) - (k : ℝ) ^ (-p)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p - 1) := isBigO_natCast_pred_sub_rpow (-p)
    refine ((hud.mul hhd).trans (Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono
      fun k hk ↦ ?_⟩)).trans (isBigO_natCast_rpow_of_le hexp1)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk_pos.le _)
        (Real.rpow_nonneg hk_pos.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _),
      ← Real.rpow_add hk_pos, show 2 * r + delta - 1 + (-p - 1) = 2 * r + delta - p - 2 by ring]
  have h3 : (fun k : ℕ ↦ a * c * (((k - 1 : ℕ) : ℝ) ^ (2 * r - 1 - p) -
      (k : ℝ) ^ (2 * r - 1 - p))) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (q + 1 - 2 * p) :=
    ((isBigO_natCast_pred_sub_rpow (2 * r - 1 - p)).const_mul_left (a * c)).trans
      (isBigO_natCast_rpow_of_le hexp2)
  have h4 : (fun k : ℕ ↦ c ^ 2 * (k : ℝ) ^ (2 * r - 2 * p)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (q + 1 - 2 * p) := by
    rw [hr2]; exact (Asymptotics.isBigO_refl _ atTop).const_mul_left (c ^ 2)
  refine ((((h1.sub h2).const_mul_left (lam * c)).add h3).add h4).congr'
    ((eventually_ge_atTop 3).mono fun k hk ↦ ?_) EventuallyEq.rfl
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only; rw [sec3R_rpow_eq α q c p lam delta r a hk,
    ← rpow_mul_eq hk2_pos (by ring : 2 * r + delta + -p = 2 * r + delta - p),
    ← rpow_mul_eq hk1_pos (by ring : 2 * r + delta + -p = 2 * r + delta - p)]
  ring

private lemma sum_Icc_sub_eq (F : ℕ → ℝ) {K m : ℕ} (hm : K ≤ m) :
    ∑ k ∈ Finset.Icc K m, (F (k + 1) - F k) = F (m + 1) - F K := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]; ring

private lemma sum_Icc_sub_pred_eq (G : ℕ → ℝ) {K m : ℕ} (hm : K ≤ m) :
    ∑ k ∈ Finset.Icc K m, (G k - G (k - 1)) = G m - G (K - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_one_sub_one, ih]; ring

private lemma eventually_pos_mul_rpow_le_of_isTheta {g : ℕ → ℝ} {γ : ℝ}
    (hθ : g =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (hpos : ∀ᶠ k : ℕ in atTop, 0 < g k) :
    ∃ c₀ > 0, ∀ᶠ k : ℕ in atTop, c₀ * (k : ℝ) ^ γ ≤ g k := by
  obtain ⟨C, hC_pos, hC⟩ := hθ.2.exists_pos
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hpos, hC.bound] with k _ hg hbd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) γ), Real.norm_of_nonneg hg.le]
    at hbd
  exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)

private lemma tendsto_of_eventually_norm_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {α q c p lam delta : ℝ} (hα : 0 < α) (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hp1 : 1 < p) (hpq : p < q + 1)
    (hparam : (p - q - 1 < delta ∧ delta < 0 ∧ 0 < lam) ∨
      (delta = 0 ∧ 0 < lam ∧ lam < 1))
    {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    (x₀ x₁ : H) (hf_lim : Tendsto (f ∘ piatrSeq f α q c p lam delta x₀ x₁) atTop (𝓝 (f xStar)))
    (hge : ∀ᶠ k : ℕ in atTop, ‖xStar‖ ≤ ‖piatrSeq f α q c p lam delta x₀ x₁ k‖) :
    Tendsto (piatrSeq f α q c p lam delta x₀ x₁) atTop (𝓝 xStar) := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; set u := sdiSubgrad f α q c p lam delta x
  set ox : ℕ → H := fun k ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
  have ⟨hδ, hlam, hδ0⟩ : delta ≤ 0 ∧ 0 < lam ∧ (delta = 0 → lam < 1) := by
    rcases hparam with ⟨_, _, _⟩ | ⟨rfl, _, _⟩
    · exact ⟨by linarith, by linarith, fun h ↦ absurd h (by linarith)⟩
    · exact ⟨le_rfl, by linarith, fun _ ↦ by linarith⟩
  set r : ℝ := (q + 1) / 2; set a : ℝ := q + 2; set s : ℝ := c / (2 * α)
  set aSeq : ℕ → ℝ := fun j ↦ a * (j : ℝ) ^ (r - 1)
  set bSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ r; set sSeq : ℕ → ℝ := fun j ↦ s / (j : ℝ) ^ (p - q)
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < c / α := div_lt_div_of_pos_left hc (by positivity) (by linarith)
  obtain ⟨K₀, hK₀, hfrom⟩ := sec3Energy_rpow_sum_le_from hf_prop hf_conv hf_lsc
    ⟨xStar, hxStar_min⟩ hq0 hq1 hp1 hpq.le hα hc hlam hδ hδ0 le_rfl (by linarith : 1 + q < a)
    hs_pos hs_lt x u
    (fun _ hk ↦ sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
    (fun _ hk ↦ piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ hk)
  have hev_a : ∀ᶠ k : ℕ in atTop, a ≤ ((k - 1 : ℕ) : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_ge a
    exact (eventually_ge_atTop (M + 1)).mono fun k hk ↦
      hM.trans (by exact_mod_cast (by omega : M ≤ k - 1))
  have hev_lam1 : ∀ᶠ k : ℕ in atTop, stepSeq lam delta (k - 1) < 1 :=
    (tendsto_sub_atTop_nat 1).eventually (eventually_stepSeq_lt_one hδ hδ0)
  have hev_ab := (eventually_rpow_ab_diff_pos hq1 hα (by linarith : 0 < a) r).2
  have hev_ge_prev : ∀ᶠ k : ℕ in atTop, ‖xStar‖ ≤ ‖x (k - 1)‖ :=
    (tendsto_sub_atTop_nat 1).eventually hge
  obtain ⟨hSig_th, hSig_pos⟩ :=
    sec3Sigma_rpow_isTheta_and_pos hq0 (by linarith : 0 < p) hc hδ hδ0 α r a
  obtain ⟨c_sig, hc_sig, hsig_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta hSig_th hSig_pos
  obtain ⟨hA_th, hA_pos⟩ :=
    sec3A_rpow_isTheta_and_pos hc (by linarith : 0 < p) hlam hδ (by linarith : 0 < a) r
  obtain ⟨C_A, hCA_pos, hA_bd⟩ := hA_th.1.exists_pos
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp ((eventually_ge_atTop (K₀ + 2)).and
    (hev_a.and (hev_lam1.and (hev_ab.and (hge.and (hev_ge_prev.and hA_pos))))))
  have hK₃_ge : K₀ ≤ K₃ := by have := (hK₃ K₃ le_rfl).1; omega
  have hpos_k := (hfrom K₃ hK₃_ge).1
  set η : ℝ := (q + 1 - p) / 2; set γ : ℝ := max (q + 1 - 2 * p) (-1 + η)
  have hη : 0 < η := by dsimp only [η]; linarith
  have hγ_lo : -1 < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγ_hi : γ + 1 < q + 1 - p := by
    dsimp only [γ, η]
    rcases le_total (q + 1 - 2 * p) (-1 + (q + 1 - p) / 2) with h | h
    · rw [max_eq_right h]; linarith only [hq1, hpq]
    · rw [max_eq_left h]; linarith only [hp1]
  have hR_bigO : sec3R aSeq bSeq α q c p lam delta =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ :=
    (sec3R_rpow_isBigO hq1 hpq hδ α c lam a).trans (isBigO_natCast_rpow_of_le (le_max_left _ _))
  obtain ⟨C_R, hCR_pos, hCR⟩ := (isBigO_nat_iff_exists_pos (K := 1) (fun _ hk ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) γ)).mp hR_bigO
  let F : ℕ → ℝ := fun k ↦ sec3Energy f aSeq bSeq α q c p lam delta x u k -
    sec3Sigma bSeq aSeq α q c p lam delta (k - 1) * ‖xStar‖ ^ 2
  have hF_step : ∀ k ≥ K₃, F (k + 1) - F k ≤
      (sec3A aSeq bSeq c p lam delta k * ‖ox k‖ ^ 2 -
        sec3A aSeq bSeq c p lam delta (k - 1) * ‖ox (k - 1)‖ ^ 2) +
        C_R * ‖xStar‖ ^ 2 * (k : ℝ) ^ γ + sec3S f aSeq bSeq α q c p sSeq k := fun k hk ↦ by
    have hpk := hK₃ k hk; have h3k : 3 ≤ k := by have := hpk.1; omega
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmu_diff : 0 ≤ (2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1)) *
        stepSeq lam delta (k - 1) := by
      have hfac : 2 * (bSeq (k - 1)) ^ 2 - 2 * aSeq (k - 1) * bSeq (k - 1) =
          2 * ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) * (((k - 1 : ℕ) : ℝ) - a) := by
        dsimp only [aSeq, bSeq]
        rw [rpow_sq hk1_pos.le, mul_assoc (2 : ℝ) (a * _) _, mul_rpow_ab hk1_pos,
          show ((k - 1 : ℕ) : ℝ) ^ (2 * r) = ((k - 1 : ℕ) : ℝ) ^ (2 * r - 1) *
            ((k - 1 : ℕ) : ℝ) by
          rw [← rpow_mul_eq hk1_pos (by ring : (2 * r - 1) + 1 = 2 * r), Real.rpow_one]]; ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hpk.2.1))
        (stepSeq_pos hlam delta (by omega)).le
    have hab_step : 0 ≤ aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) := by
      dsimp only [aSeq, bSeq]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hq0])
        (Real.rpow_nonneg hk1_pos.le _)) (Real.rpow_nonneg hk1_pos.le _))
        (stepSeq_pos hlam delta (by omega)).le
    have hsdi := piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ (k := k + 1) (by omega)
    rw [Nat.add_one_sub_one, show k + 1 - 2 = k - 1 by omega] at hsdi
    have hmaster := sec3Energy_step_le hf_prop hf_conv hf_lsc aSeq bSeq sSeq α q hc p hlam delta x u
      h3k (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar_min α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k - 1)).1
      (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ k))
      hsdi hmu_diff hab_step (div_pos hs_pos (Real.rpow_pos_of_pos hk1_pos _)) hpk.2.2.2.1.le
    have hk_p := hpos_k k hk
    have hxi_nn : 0 ≤ sec3Xi bSeq lam delta k * ‖u k‖ ^ 2 :=
      mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
    have hm_nn : 0 ≤ sec3M aSeq bSeq lam delta k *
        ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
          (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
            (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) :=
      mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
        hxStar_min α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
    have hn_nn : 0 ≤ sec3N aSeq bSeq α q c p sSeq k *
        ‖x (k - 1) - VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 :=
      mul_nonneg hk_p.2.2.2.2.2.1.le (sq_nonneg _)
    have heta_nn : 0 ≤ sec3Eta aSeq bSeq α q c p k * ‖x k - x (k - 1)‖ ^ 2 :=
      mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
    have hT_nn : 0 ≤ sec3T aSeq bSeq α q c p lam delta k * (‖x (k - 1)‖ ^ 2 - ‖xStar‖ ^ 2) :=
      mul_nonneg hk_p.2.2.2.2.2.2.2.1.le
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg xStar) hpk.2.2.2.2.2.1 2))
    have hcoef_nn : 0 ≤ sec3A aSeq bSeq c p lam delta (k - 1) -
        aSeq (k - 1) * bSeq (k - 1) * stepSeq lam delta (k - 1) * tikhSeq c p (k - 1) := by
      rw [sec3A_def, show k - 1 - 1 = k - 2 by omega]
      have hanti : 0 ≤ tikhSeq c p (k - 2) - tikhSeq c p (k - 1) :=
        sub_nonneg.mpr (tikhSeq_antitone hc.le (by linarith only [hp1] : 0 ≤ p)
          (by omega : 1 ≤ k - 2) (by omega : 1 ≤ k - 1) (by omega : k - 2 ≤ k - 1))
      have h1 := mul_nonneg (mul_nonneg (sq_nonneg (bSeq (k - 2)))
        (stepSeq_nonneg hlam.le delta (k - 2))) hanti
      have ha_nn : 0 ≤ aSeq (k - 1) :=
        mul_nonneg (by linarith only [hq0]) (Real.rpow_nonneg hk1_pos.le _)
      have hb_nn : 0 ≤ bSeq (k - 1) := Real.rpow_nonneg hk1_pos.le r
      have h2 := mul_nonneg (sub_nonneg.mpr hpk.2.2.1.le)
        (mul_nonneg (mul_nonneg ha_nn hb_nn) (tikhSeq_nonneg hc.le p (k - 1)))
      exact (add_nonneg h1 h2).trans_eq (by ring)
    have hox_sq : ‖ox (k - 1)‖ ^ 2 ≤ ‖xStar‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_tikhonovMin_tikhSeq_le_of_isMinOn hf_prop hf_conv hf_lsc hc p
        (by omega : 1 ≤ k - 1) hxStar_min) 2
    have hox_le := mul_le_mul_of_nonneg_left hox_sq hcoef_nn
    have hR_le : sec3R aSeq bSeq α q c p lam delta k * ‖xStar‖ ^ 2 ≤
        C_R * ‖xStar‖ ^ 2 * (k : ℝ) ^ γ := by
      have hbd := (Real.le_norm_self _).trans (hCR k (by omega))
      exact (mul_le_mul_of_nonneg_right hbd (sq_nonneg ‖xStar‖)).trans_eq (by ring)
    dsimp only [F, ox] at hox_le ⊢
    rw [Nat.add_one_sub_one]; rw [sec3R] at hR_le
    linarith only [hmaster, hxi_nn, hm_nn, hn_nn, heta_nn, hT_nn, hox_le, hR_le]
  have hsum_S : Summable (sec3S f aSeq bSeq α q c p sSeq) :=
    summable_sec3S_rpow hf_prop hf_conv hf_lsc ⟨xStar, hxStar_min⟩ hq1 hp1 hpq.le le_rfl
      (Or.inl hpq) hα hc (by linarith only [hq0] : 0 < a) s
  obtain ⟨C_sum, hCsum_pos, hIcc_rpow⟩ := sum_Icc_natCast_rpow_le hγ_lo (by omega : 1 ≤ K₃)
  set C_S : ℝ := ∑' k : ℕ, ‖sec3S f aSeq bSeq α q c p sSeq k‖
  set C_F : ℝ := F K₃ - sec3A aSeq bSeq c p lam delta (K₃ - 1) * ‖ox (K₃ - 1)‖ ^ 2 + C_S
  set C_G : ℝ := C_R * ‖xStar‖ ^ 2 * C_sum
  have hsig_diff_bd : ∀ n ≥ K₃, sec3Sigma bSeq aSeq α q c p lam delta n *
      (‖x n‖ ^ 2 - ‖xStar‖ ^ 2) ≤
      C_F + sec3A aSeq bSeq c p lam delta n * ‖xStar‖ ^ 2 + C_G * (n : ℝ) ^ (γ + 1) := fun n hn ↦ by
    have hsum_F := Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc K₃ n) ↦
      hF_step k (Finset.mem_Icc.mp hk).1
    rw [sum_Icc_sub_eq F hn, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_Icc_sub_pred_eq (fun k ↦ sec3A aSeq bSeq c p lam delta k * ‖ox k‖ ^ 2) hn,
      ← Finset.mul_sum] at hsum_F
    have hox_sq_n : ‖ox n‖ ^ 2 ≤ ‖xStar‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_tikhonovMin_tikhSeq_le_of_isMinOn hf_prop hf_conv hf_lsc hc p
        (by omega : 1 ≤ n) hxStar_min) 2
    have hA_term : sec3A aSeq bSeq c p lam delta n * ‖ox n‖ ^ 2 ≤
        sec3A aSeq bSeq c p lam delta n * ‖xStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hox_sq_n (hK₃ n hn).2.2.2.2.2.2.le
    have hR_sum : C_R * ‖xStar‖ ^ 2 * ∑ k ∈ Finset.Icc K₃ n, (k : ℝ) ^ γ ≤
        C_G * (n : ℝ) ^ (γ + 1) :=
      (mul_le_mul_of_nonneg_left (hIcc_rpow n)
        (by positivity : 0 ≤ C_R * ‖xStar‖ ^ 2)).trans_eq (by dsimp only [C_G]; ring)
    have hS_sum : ∑ k ∈ Finset.Icc K₃ n, sec3S f aSeq bSeq α q c p sSeq k ≤ C_S :=
      (Finset.sum_le_sum fun k _ ↦ Real.le_norm_self _).trans
        (hsum_S.norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
    have hnxt := hpos_k (n + 1) (by omega); simp only [Nat.add_one_sub_one] at hnxt
    have hmu_nn : 0 ≤ sec3Mu bSeq lam delta n *
        ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p n) (x n)).toReal -
          (VariationalAnalysis.tikhonovFunc f (tikhSeq c p n)
            (VariationalAnalysis.tikhonovMin f (tikhSeq c p n))).toReal) :=
      mul_nonneg hnxt.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar_min
        α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ n))
    have hV_nn := sec3V_nonneg f aSeq bSeq c p lam delta x u (n + 1)
    have hnu_nn : 0 ≤ sec3Nu aSeq bSeq α q c p n *
        ‖x n - VariationalAnalysis.tikhonovMin f (tikhSeq c p n)‖ ^ 2 :=
      mul_nonneg hnxt.2.1.le (sq_nonneg _)
    have hF_lo : sec3Sigma bSeq aSeq α q c p lam delta n * (‖x n‖ ^ 2 - ‖xStar‖ ^ 2) ≤
        F (n + 1) := by
      dsimp only [F]; rw [sec3Energy_def, Nat.add_one_sub_one]
      linarith only [hmu_nn, hV_nn, hnu_nn]
    dsimp only [C_F]; linarith only [hsum_F, hA_term, hR_sum, hS_sum, hF_lo]
  have hsq_diff_lim : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2 - ‖xStar‖ ^ 2) atTop (𝓝 0) := by
    let bound : ℕ → ℝ := fun n ↦ (C_F / c_sig) * (n : ℝ) ^ (-(q + 1 - p)) +
      (C_A * ‖xStar‖ ^ 2 / c_sig) * (n : ℝ) ^ (-1 : ℝ) +
      (C_G / c_sig) * (n : ℝ) ^ (γ + 1 - (q + 1 - p))
    have hbd_lim : Tendsto bound atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (C_F / c_sig) * (n : ℝ) ^ (-(q + 1 - p))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_natCast_rpow_zero (by linarith only [hpq] : -(q + 1 - p) < 0)).const_mul _
      have ht2 : Tendsto (fun n : ℕ ↦ (C_A * ‖xStar‖ ^ 2 / c_sig) * (n : ℝ) ^ (-1 : ℝ))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_natCast_rpow_zero (by norm_num : (-1 : ℝ) < 0)).const_mul _
      have ht3 : Tendsto (fun n : ℕ ↦ (C_G / c_sig) * (n : ℝ) ^ (γ + 1 - (q + 1 - p)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_natCast_rpow_zero
          (by linarith only [hγ_hi] : γ + 1 - (q + 1 - p) < 0)).const_mul _
      simpa only [add_zero] using (ht1.add ht2).add ht3
    refine squeeze_zero' (hge.mono fun n hn ↦ sub_nonneg.mpr
      (pow_le_pow_left₀ (norm_nonneg xStar) hn 2)) ?_ hbd_lim
    filter_upwards [eventually_ge_atTop K₃, hge, hsig_lo, hA_bd.bound]
      with n hn hxn hsig hAbd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiff_nn : 0 ≤ ‖x n‖ ^ 2 - ‖xStar‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg xStar) hxn 2)
    rw [show 2 * r - p = q + 1 - p by dsimp only [r]; ring] at hsig
    rw [show 2 * r - 1 - p = q - p by dsimp only [r]; ring,
      Real.norm_of_nonneg (hK₃ n hn).2.2.2.2.2.2.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hAbd
    have hpow_qp : 0 < (n : ℝ) ^ (q + 1 - p) := Real.rpow_pos_of_pos hn_pos _
    have hden_pos : 0 < c_sig * (n : ℝ) ^ (q + 1 - p) := mul_pos hc_sig hpow_qp
    have h1 := (mul_le_mul_of_nonneg_right hsig hdiff_nn).trans (hsig_diff_bd n hn)
    have h2 : sec3A aSeq bSeq c p lam delta n * ‖xStar‖ ^ 2 ≤
        C_A * ‖xStar‖ ^ 2 * (n : ℝ) ^ (q - p) :=
      (mul_le_mul_of_nonneg_right hAbd (sq_nonneg ‖xStar‖)).trans_eq (by ring)
    have h3 : c_sig * (n : ℝ) ^ (q + 1 - p) * (‖x n‖ ^ 2 - ‖xStar‖ ^ 2) ≤
        C_F + C_A * ‖xStar‖ ^ 2 * (n : ℝ) ^ (q - p) + C_G * (n : ℝ) ^ (γ + 1) := by
      linarith only [h1, h2]
    have hdiv := div_le_div_of_nonneg_right h3 hden_pos.le
    rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
    refine hdiv.trans_eq ?_
    have e1 : ((n : ℝ) ^ (q + 1 - p))⁻¹ = (n : ℝ) ^ (-(q + 1 - p)) :=
      (Real.rpow_neg hn_pos.le _).symm
    have e2 : (n : ℝ) ^ (q - p) / (n : ℝ) ^ (q + 1 - p) = (n : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; ring
    have e3 : (n : ℝ) ^ (γ + 1) / (n : ℝ) ^ (q + 1 - p) = (n : ℝ) ^ (γ + 1 - (q + 1 - p)) :=
      (Real.rpow_sub hn_pos _ _).symm
    dsimp only [bound]
    rw [add_div, add_div, div_mul_eq_div_div_swap C_F, div_eq_mul_inv _ ((n : ℝ) ^ (q + 1 - p)),
      e1, show C_A * ‖xStar‖ ^ 2 * (n : ℝ) ^ (q - p) / (c_sig * (n : ℝ) ^ (q + 1 - p)) =
        (C_A * ‖xStar‖ ^ 2 / c_sig) * ((n : ℝ) ^ (q - p) / (n : ℝ) ^ (q + 1 - p)) by ring,
      e2, show C_G * (n : ℝ) ^ (γ + 1) / (c_sig * (n : ℝ) ^ (q + 1 - p)) =
        (C_G / c_sig) * ((n : ℝ) ^ (γ + 1) / (n : ℝ) ^ (q + 1 - p)) by ring, e3]; ring
  have hsq_lim : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ 2) atTop (𝓝 (‖xStar‖ ^ 2)) := by
    simpa only [zero_add] using (hsq_diff_lim.add tendsto_const_nhds).congr fun _ ↦ by ring
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 ‖xStar‖) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto (‖xStar‖ ^ 2)).comp hsq_lim
  exact tendsto_of_tendsto_f_of_norm_le hf_conv hf_lsc hxStar_min hxStar_norm
    hf_lim hnorm_lim (Eventually.of_forall fun _ ↦ le_rfl)

end OuterComplement

/-! ### 3. Main strong convergence theorem -/

section MainTheorem

/-- Strong convergence theorem for (PIATR) under subcritical Tikhonov regularization
($0 < q < 1$, $1 < p < q + 1$, and either $p - q - 1 < \delta < 0$ with $\lambda > 0$ or
$\delta = 0$ with $\lambda \in (0, 1)$): $\liminf_{k \to +\infty} \|x_k - x^*\| = 0$, and if
$(x_k)$ lies eventually inside $B(0, \|x^*\|)$ or eventually in $B(0, \|x^*\|)^c$, then
$(x_k)$ converges strongly to the minimal-norm minimizer $x^*$. -/
theorem strong_convergence_algorithm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {α q c p lam delta : ℝ} (hα : 0 < α) (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hp1 : 1 < p) (hpq : p < q + 1)
    (hparam : (p - q - 1 < delta ∧ delta < 0 ∧ 0 < lam) ∨
      (delta = 0 ∧ 0 < lam ∧ lam < 1))
    {xStar : H} (hxStar_min : IsMinOn f Set.univ xStar)
    (hxStar_norm : ∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖)
    (x₀ x₁ : H) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    Filter.liminf (fun k : ℕ ↦ ‖x k - xStar‖) atTop = 0 ∧
      ((∀ᶠ k : ℕ in atTop, ‖x k‖ < ‖xStar‖) → Tendsto x atTop (𝓝 xStar)) ∧
      ((∀ᶠ k : ℕ in atTop, ‖xStar‖ ≤ ‖x k‖) → Tendsto x atTop (𝓝 xStar)) := by
  intro x
  obtain ⟨hx_bdd, hf_lim⟩ := bounded_and_tendsto_f_piatrSeq hf_prop hf_conv hf_lsc hα hc hq0 hq1
    hp1 hpq hparam hxStar_min x₀ x₁
  have hcase_in : (∀ᶠ k : ℕ in atTop, ‖x k‖ < ‖xStar‖) → Tendsto x atTop (𝓝 xStar) := fun hlt ↦
    tendsto_of_tendsto_f_of_norm_le hf_conv hf_lsc hxStar_min hxStar_norm
      hf_lim tendsto_const_nhds (hlt.mono fun _ h ↦ h.le)
  have hcase_out : (∀ᶠ k : ℕ in atTop, ‖xStar‖ ≤ ‖x k‖) → Tendsto x atTop (𝓝 xStar) := fun hge ↦
    tendsto_of_eventually_norm_ge hf_prop hf_conv hf_lsc hα hc hq0 hq1 hp1 hpq hparam
      hxStar_min hxStar_norm x₀ x₁ hf_lim hge
  have hliminf : Filter.liminf (fun k : ℕ ↦ ‖x k - xStar‖) atTop = 0 := by
    by_cases hge : ∀ᶠ k : ℕ in atTop, ‖xStar‖ ≤ ‖x k‖
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp (hcase_out hge)).liminf_eq
    · have hfreq : ∃ᶠ k : ℕ in atTop, ‖x k‖ < ‖xStar‖ :=
        (not_eventually.mp hge).mono fun _ ↦ not_le.mp
      obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop hfreq
      have hsub_lim : Tendsto (fun n : ℕ ↦ x (φ n)) atTop (𝓝 xStar) :=
        tendsto_of_tendsto_f_of_norm_le hf_conv hf_lsc hxStar_min hxStar_norm
          (hf_lim.comp hφ_mono.tendsto_atTop) tendsto_const_nhds
          (Eventually.of_forall fun n ↦ (hφ_lt n).le)
      have hsub_norm := tendsto_iff_norm_sub_tendsto_zero.mp hsub_lim
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
      have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) (fun k : ℕ ↦ ‖x k - xStar‖) :=
        IsCoboundedUnder.of_frequently_le (a := M + ‖xStar‖) (Frequently.of_forall fun k ↦
          (norm_sub_le (x k) xStar).trans (add_le_add (hM (x k) (mem_range_self k)) le_rfl))
      have hbd_ge : atTop.IsBoundedUnder (· ≥ ·) (fun k : ℕ ↦ ‖x k - xStar‖) :=
        isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩
      have h0 : 0 ≤ Filter.liminf (fun k : ℕ ↦ ‖x k - xStar‖) atTop :=
        le_liminf_of_le hcobdd (Eventually.of_forall fun k ↦ norm_nonneg _)
      have h1 : Filter.liminf (fun k : ℕ ↦ ‖x k - xStar‖) atTop ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub_norm.eventually (gt_mem_nhds hε))
        have hfreq_ε : ∃ᶠ k : ℕ in atTop, ‖x k - xStar‖ ≤ ε := by
          rw [frequently_atTop]
          intro K
          refine ⟨φ (max K N), (le_max_left K N).trans (hφ_mono.id_le _),
            (hN (max K N) (le_max_right K N)).le⟩
        exact liminf_le_of_frequently_le hfreq_ε hbd_ge
      exact le_antisymm h1 h0
  exact ⟨hliminf, hcase_in, hcase_out⟩

end MainTheorem
end Papers.arxiv_2302_02115
end
