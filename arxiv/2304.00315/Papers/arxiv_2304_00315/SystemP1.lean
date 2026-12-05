module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2304_00315.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2304_00315.Gateaux
import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.Morrey
import Papers.arxiv_2304_00315.StrongMinPrinciple
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Existence and Positivity of Principal Eigenfunctions for System $(P_p^1)$

Variational, Morrey, and minimization theory for system $(P_p^1)$ in H. Bueno and
A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems and variations*
(`arXiv:2304.00315`), proving Theorem 1 (`\label{thm1}`, `main.tex:256-264`) under standard
Lean axioms.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Section 1: Sobolev Closure, Global Morrey Estimate, and Integral Continuity -/

/-- The zero function belongs to $W_0^{r,p}(\Omega)$ for all $p > 0$. -/
theorem memW0sp_zero {r p : ℝ} (hp : 0 < p) : MemW0sp Ω r p (fun _ : Rn N ↦ 0) := by
  rw [memW0sp_iff, memC0_iff]
  refine ⟨⟨continuous_const, fun _ _ ↦ rfl⟩, fun htop ↦ ?_⟩
  have hpow : gagliardo r p (fun _ : Rn N ↦ 0) ^ p = 0 := by
    rw [gagliardo_pow_eq_lintegral hp]; simp [ENNReal.zero_rpow_of_pos hp]
  rw [htop, ENNReal.top_rpow_of_pos hp] at hpow; exact ENNReal.top_ne_zero hpow

/-- Scaling preserves membership in $W_0^{r,p}(\Omega)$ for $p > 0$. -/
theorem memW0sp_smul {r p : ℝ} (hp : 0 < p) (c : ℝ) {u : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) : MemW0sp Ω r p (fun x ↦ c * u x) := by
  rw [memW0sp_iff, memC0_iff] at hu ⊢
  refine ⟨⟨continuous_const.mul hu.1.1, fun x hx ↦ by rw [hu.1.2 x hx, mul_zero]⟩, ?_⟩
  rw [gagliardo_smul hp c u]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2

/-- Addition preserves membership in $W_0^{r,p}(\Omega)$ for $p \ge 1$. -/
theorem memW0sp_add {r p : ℝ} (hp : 1 ≤ p) {u v : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) (hv : MemW0sp Ω r p v) : MemW0sp Ω r p (fun x ↦ u x + v x) := by
  rw [memW0sp_iff, memC0_iff] at hu hv ⊢
  exact ⟨⟨hu.1.1.add hv.1.1, fun x hx ↦ by rw [hu.1.2 x hx, hv.1.2 x hx, add_zero]⟩,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.2, hv.2⟩) (gagliardo_add_le hp hu.1.1 hv.1.1)⟩

/-- Taking absolute values preserves membership in $W_0^{r,p}(\Omega)$ for $p > 0$. -/
theorem memW0sp_abs {r p : ℝ} (hp : 0 < p) {u : Rn N → ℝ} (hu : MemW0sp Ω r p u) :
    MemW0sp Ω r p (fun x ↦ |u x|) := by
  rw [memW0sp_iff, memC0_iff] at hu ⊢
  exact ⟨⟨hu.1.1.abs, fun x hx ↦ by rw [hu.1.2 x hx, abs_zero]⟩,
    ne_top_of_le_ne_top hu.2 (gagliardo_abs_le hp u)⟩

/-- Pairing with the zero test function vanishes. -/
theorem fracPLapPairing_zero_right (r p : ℝ) (u : Rn N → ℝ) :
    fracPLapPairing r p u (fun _ ↦ 0) = 0 := by rw [fracPLapPairing_def]; simp

private theorem memC0_sub {u v : Rn N → ℝ} (hu : MemC0 Ω u) (hv : MemC0 Ω v) :
    MemC0 Ω (fun x ↦ u x - v x) := by
  rw [memC0_iff] at hu hv ⊢
  exact ⟨hu.1.sub hv.1, fun x hx ↦ by rw [hu.2 x hx, hv.2 x hx, sub_self]⟩

private theorem tendsto_pt_of_tendsto_supNorm (hΩb : Bornology.IsBounded Ω)
    {u : ℕ → Rn N → ℝ} {u₀ : Rn N → ℝ} (huc : ∀ n, MemC0 Ω (u n)) (hu₀c : MemC0 Ω u₀)
    (hunif : Tendsto (fun n ↦ supNorm fun x ↦ u n x - u₀ x) atTop (𝓝 0)) (x : Rn N) :
    Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)) := by
  rw [Metric.tendsto_atTop] at hunif ⊢
  intro ε hε; obtain ⟨K, hK⟩ := hunif ε hε; refine ⟨K, fun n hn ↦ ?_⟩
  have h1 := hK n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at h1
  rw [Real.dist_eq]
  exact (abs_le_supNorm_of_memC0 hΩb (memC0_sub (huc n) hu₀c) x).trans_lt h1

private theorem morreyConst_pos [NeZero N] {r p : ℝ} (hr0 : 0 < r) (hp : (N : ℝ) / r < p) :
    0 < morreyConst N r p := by
  have hp0 : 0 < p :=
    (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hr0).trans hp
  have hα : 0 < r - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hr0).mp hp).trans_eq (mul_comm _ _)
  have h1 : 0 < 1 - (2 : ℝ) ^ (-(r - (N : ℝ) / p)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))
  have hV : 0 < volume.real (ball (0 : Rn N) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rw [morreyConst_def]; positivity

/-- Global Morrey estimate $\|u\|_\infty \le C [u]_{r,p}$ on $W_0^{r,p}(\Omega)$ for a bounded
domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$) and $p > N/r$. -/
theorem morrey_supNorm_le_gagliardo [NeZero N] (hΩb : Bornology.IsBounded Ω)
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp : (N : ℝ) / r < p) :
    ∃ C > 0, ∀ u, MemW0sp Ω r p u → supNorm u ≤ C * gagliardoReal r p u := by
  have hp0 : 0 < p :=
    (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) hr0).trans hp
  have hα : 0 < r - (N : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ hp0]; exact ((div_lt_iff₀ hr0).mp hp).trans_eq (mul_comm _ _)
  obtain ⟨y₀, hy₀⟩ := compl_nonempty_of_isBounded hΩb
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
  let D : ℝ := max R 0 + ‖y₀‖ + 1
  have hD : 0 < D := by positivity
  let C : ℝ := morreyConst N r p * D ^ (r - (N : ℝ) / p)
  have hC : 0 < C := mul_pos (morreyConst_pos hr0 hp) (Real.rpow_pos_of_pos hD _)
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  rw [memW0sp_iff, memC0_iff] at hu
  refine supNorm_le_of_forall_le (mul_nonneg hC.le (gagliardoReal_nonneg r p u)) fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
    have hdist : ‖x - y₀‖ ≤ D :=
      (norm_sub_le x y₀).trans (by dsimp only [D]; linarith [le_max_left R 0])
    have hmor := morrey_inequality hr0 hr1 hp hu.1.1 hu.2 x y₀
    rw [hu.1.2 y₀ hy₀, sub_zero] at hmor
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hdist hα.le
    calc |u x| ≤ morreyConst N r p * gagliardoReal r p u * ‖x - y₀‖ ^ (r - (N : ℝ) / p) := hmor
      _ ≤ C * gagliardoReal r p u := by
          dsimp only [C]; nlinarith [mul_nonneg (morreyConst_pos hr0 hp).le
            (gagliardoReal_nonneg r p u)]
  · rw [hu.1.2 x hx, abs_zero]; exact mul_nonneg hC.le (gagliardoReal_nonneg r p u)

/-- Any function $u \in C_0(\overline{\Omega})$ has $|u|^q \in L^1(\Omega)$ on bounded $\Omega$
for $q \ge 0$. -/
theorem integrableOn_abs_rpow_of_memC0 (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 0 ≤ q)
    {u : Rn N → ℝ} (hu : MemC0 Ω u) : IntegrableOn (fun x ↦ |u x| ^ q) Ω volume :=
  ((((memC0_iff Ω u).mp hu).1.abs.rpow_const fun _ ↦ Or.inr hq).continuousOn.integrableOn_compact
    hΩb.isCompact_closure).mono_set subset_closure

/-- Uniform convergence in $C_0(\overline{\Omega})$ implies convergence of
$\int_\Omega |u_n|^q\,\mathrm{d}x$ for $q > 0$ on bounded open $\Omega$. -/
theorem tendsto_integral_abs_rpow_of_tendsto_supNorm
    (_hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 0 < q)
    {u_n : ℕ → Rn N → ℝ} {u : Rn N → ℝ} (hun : ∀ n, MemC0 Ω (u_n n)) (hu : MemC0 Ω u)
    (hunif : Tendsto (fun n ↦ supNorm fun x ↦ u_n n x - u x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ω, |u_n n x| ^ q) atTop (𝓝 (∫ x in Ω, |u x| ^ q)) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top⟩
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hunif) 1 zero_lt_one
  let S : Finset ℝ := insert (supNorm u + 1) ((Finset.range K).image fun n ↦ supNorm (u_n n))
  let M : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hM_ge_u : supNorm u + 1 ≤ M := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hM0 : 0 ≤ M := by linarith [supNorm_nonneg u]
  have hM_bound : ∀ n, supNorm (u_n n) ≤ M := fun n ↦ by
    by_cases hn : n < K
    · exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · have hdist := hK n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (supNorm_nonneg _)] at hdist
      refine supNorm_le_of_forall_le hM0 fun x ↦ ?_
      have htri : |u_n n x| ≤ |u_n n x - u x| + |u x| := by
        simpa [sub_add_cancel] using abs_add_le (u_n n x - u x) (u x)
      linarith [abs_le_supNorm_of_memC0 hΩb (memC0_sub (hun n) hu) x,
        abs_le_supNorm_of_memC0 hΩb hu x]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ q)
    (fun n ↦ (((memC0_iff Ω (u_n n)).mp (hun n)).1.abs.rpow_const
      fun _ ↦ Or.inr hq.le).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        ((abs_le_supNorm_of_memC0 hΩb (hun n) x).trans (hM_bound n)) hq.le)
    (Eventually.of_forall fun x ↦ (continuous_abs.rpow_const fun _ ↦
      Or.inr hq.le).continuousAt.tendsto.comp (tendsto_pt_of_tendsto_supNorm hΩb hun hu hunif x))

/-! ### Section 2: Strict Positivity of $\Lambda_1(p)$ and Euler–Lagrange Equation -/

private theorem denomP1_nonneg (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) : 0 ≤ denomP1 Ω p α β x₀ u v := by
  rw [denomP1_apply]; exact mul_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem denomP1_pos_of_memXstpStar {s t p : ℝ} {α β : ℝ → ℝ} {x₀ : Rn N}
    {u v : Rn N → ℝ} (hadm : MemXstpStar Ω s t p α x₀ u v) : 0 < denomP1 Ω p α β x₀ u v := by
  rw [memXstpStar_iff] at hadm
  have hint_pos : 0 < ∫ x in Ω, |u x| ^ (α p) := lt_of_le_of_ne
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (left_ne_zero_of_mul hadm.2).symm
  rw [denomP1_apply]
  exact mul_pos hint_pos (Real.rpow_pos_of_pos (abs_pos.mpr (right_ne_zero_of_mul hadm.2)) _)

private theorem qstp_nonneg {s t p : ℝ} (hp : 0 < p) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) : 0 ≤ Qstp Ω s t p α β x₀ u v := by
  rw [Qstp_apply]; exact div_nonneg (add_nonneg (mul_nonneg (one_div_nonneg.mpr hp.le)
    (Real.rpow_nonneg (gagliardoReal_nonneg s p u) _)) (mul_nonneg (one_div_nonneg.mpr hp.le)
    (Real.rpow_nonneg (gagliardoReal_nonneg t p v) _))) (denomP1_nonneg Ω p α β x₀ u v)

private theorem bddBelow_qstp {s t p : ℝ} (hp : 0 < p) (α β : ℝ → ℝ) (x₀ : Rn N) :
    BddBelow {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧ r = Qstp Ω s t p α β x₀ u v} :=
  ⟨0, by rintro r ⟨u, v, _, rfl⟩; exact qstp_nonneg hp α β x₀ u v⟩

private theorem exists_memXstpStar_pos (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {s t p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hp1 : 1 ≤ p)
    {α : ℝ → ℝ} (hα : 0 ≤ α p) {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    ∃ u₀ v₀ : Rn N → ℝ, MemXstpStar Ω s t p α x₀ u₀ v₀ := by
  obtain ⟨u₀, hu₀W, _, hu₀_pos⟩ := exists_pos_memW0sp_at hΩo hΩb hs0 (hst.trans_lt ht1) hp1 hx₀
  obtain ⟨v₀, hv₀W, _, hv₀_pos⟩ := exists_pos_memW0sp_at hΩo hΩb (hs0.trans_le hst) ht1 hp1 hx₀
  have hu₀C : MemC0 Ω u₀ := ((memW0sp_iff Ω s p u₀).mp hu₀W).1
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hΩo x₀ hx₀
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousAt_iff.mp
    ((memC0_iff Ω u₀).mp hu₀C).1.continuousAt (u₀ x₀ / 2) (half_pos hu₀_pos)
  let δ : ℝ := min δ₁ δ₂
  have hball_sub : ball x₀ δ ⊆ Ω := (ball_subset_ball (min_le_left _ _)).trans hball₁
  have hint_u := integrableOn_abs_rpow_of_memC0 hΩb hα hu₀C
  have hvol : 0 < volume.real (ball x₀ δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (lt_min hδ₁ hδ₂)).ne' measure_ball_lt_top.ne
  have hlow : volume.real (ball x₀ δ) * (u₀ x₀ / 2) ^ (α p) ≤ ∫ x in Ω, |u₀ x| ^ (α p) := by
    refine le_trans ?_ (setIntegral_mono_set hint_u
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall fun x hx ↦ hball_sub hx))
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hint_u.mono_set hball_sub) measurableSet_ball fun x hx ↦ ?_
    have hx2 := hcont ((mem_ball.mp hx).trans_le (min_le_right _ _)); rw [Real.dist_eq] at hx2
    exact Real.rpow_le_rpow (half_pos hu₀_pos).le
      ((by linarith [(abs_lt.mp hx2).1] : u₀ x₀ / 2 ≤ u₀ x).trans (le_abs_self _)) hα
  have hint_pos := lt_of_lt_of_le (mul_pos hvol (Real.rpow_pos_of_pos (half_pos hu₀_pos) _)) hlow
  exact ⟨u₀, v₀, (memXstpStar_iff ..).mpr
    ⟨(memXstp_iff ..).mpr ⟨hu₀W, hv₀W⟩, mul_ne_zero hint_pos.ne' hv₀_pos.ne'⟩⟩

/-- Strict positivity of the principal eigenvalue $\Lambda_1(p) > 0$ for system $(P_p^1)$
(`main.tex:259`). -/
theorem lambda1_pos [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {s t θ p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    0 < Lambda1 Ω s t p α β x₀ := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hα1, hβ1, hαβ⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpt : (N : ℝ) / t < p := (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp
  obtain ⟨u₀, v₀, hadm₀⟩ := exists_memXstpStar_pos hΩo hΩb hs0 hst ht1 hp1.le hα0.le hx₀
  obtain ⟨C₁, hC₁, hmor₁⟩ := morrey_supNorm_le_gagliardo hΩb hs0 hs1 hp
  obtain ⟨C₂, hC₂, hmor₂⟩ := morrey_supNorm_le_gagliardo hΩb ht0 ht1 hpt
  have hvol_pos : 0 < volume.real Ω := by
    obtain ⟨x₁, hx₁⟩ := hΩne; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x₁ hx₁
    exact ENNReal.toReal_pos (lt_of_lt_of_le (measure_ball_pos volume x₁ hδ)
      (measure_mono hball)).ne' hΩb.measure_lt_top.ne
  let K : ℝ := volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p) * p
  have hK : 0 < K := by positivity
  rw [Lambda1_def]
  refine lt_of_lt_of_le (inv_pos.mpr hK)
    (le_csInf ⟨Qstp Ω s t p α β x₀ u₀ v₀, u₀, v₀, hadm₀, rfl⟩ ?_)
  rintro _ ⟨u, v, hadm, rfl⟩
  have hden_pos := denomP1_pos_of_memXstpStar (β := β) hadm
  obtain ⟨hxst, _⟩ := (memXstpStar_iff ..).mp hadm
  obtain ⟨huW, hvW⟩ := (memXstp_iff ..).mp hxst
  have huC := ((memW0sp_iff Ω s p u).mp huW).1; have hvC := ((memW0sp_iff Ω t p v).mp hvW).1
  have hu_int : ∫ x in Ω, |u x| ^ (α p) ≤ volume.real Ω * (C₁ * gagliardoReal s p u) ^ (α p) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_abs_rpow_of_memC0 hΩb hα0.le huC)
      (integrableOn_const hΩb.measure_lt_top.ne) hΩo.measurableSet fun x _ ↦
        Real.rpow_le_rpow (abs_nonneg _)
          ((abs_le_supNorm_of_memC0 hΩb huC x).trans (hmor₁ u huW)) hα0.le
  have hv_pt : |v x₀| ^ (β p) ≤ (C₂ * gagliardoReal t p v) ^ (β p) := Real.rpow_le_rpow
    (abs_nonneg _) ((abs_le_supNorm_of_memC0 hΩb hvC x₀).trans (hmor₂ v hvW)) hβ0.le
  have hyoung : gagliardoReal s p u ^ (α p) * gagliardoReal t p v ^ (β p) ≤
      p * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
    have hgu := gagliardoReal_nonneg s p u; have hgv := gagliardoReal_nonneg t p v
    have hy := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hα0.le hp0.le)
      (div_nonneg hβ0.le hp0.le) (Real.rpow_nonneg hgu p) (Real.rpow_nonneg hgv p)
      (by rw [← add_div, hαβ, div_self hp0.ne'])
    rw [← Real.rpow_mul hgu, ← Real.rpow_mul hgv, mul_div_cancel₀ _ hp0.ne',
      mul_div_cancel₀ _ hp0.ne', div_eq_mul_inv, div_eq_mul_inv] at hy
    rw [one_div]
    nlinarith [show α p ≤ p by linarith, show β p ≤ p by linarith,
      mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hgu p),
      mul_nonneg (inv_nonneg.mpr hp0.le) (Real.rpow_nonneg hgv p)]
  have hden_le : denomP1 Ω p α β x₀ u v ≤
      K * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
    rw [denomP1_apply]
    calc (∫ x in Ω, |u x| ^ (α p)) * |v x₀| ^ (β p)
        ≤ (volume.real Ω * (C₁ * gagliardoReal s p u) ^ (α p)) *
            (C₂ * gagliardoReal t p v) ^ (β p) :=
          mul_le_mul hu_int hv_pt (Real.rpow_nonneg (abs_nonneg _) _)
            (mul_nonneg measureReal_nonneg
              (Real.rpow_nonneg (mul_nonneg hC₁.le (gagliardoReal_nonneg s p u)) _))
      _ = (volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p)) *
            (gagliardoReal s p u ^ (α p) * gagliardoReal t p v ^ (β p)) := by
          rw [Real.mul_rpow hC₁.le (gagliardoReal_nonneg s p u),
            Real.mul_rpow hC₂.le (gagliardoReal_nonneg t p v)]; ring
      _ ≤ (volume.real Ω * C₁ ^ (α p) * C₂ ^ (β p)) *
            (p * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p)) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
      _ = K * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) := by
          dsimp only [K]; ring
  rw [Qstp_apply, le_div_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hden_le (inv_nonneg.mpr hK.le)).trans_eq (by field_simp [hK.ne'])

/-- Every normalized minimizer $(u, v) \in S_p$ attaining $\Lambda_1(p)$ is a weak solution to
system $(P_p^1)$ with $\lambda = \Lambda_1(p)$. -/
theorem weakSolP1_of_minimizer (hΩb : Bornology.IsBounded Ω) {s t p : ℝ} (hp1 : 1 < p)
    {α β : ℝ → ℝ} (hα1 : 1 < α p) (hβ1 : 1 < β p) {x₀ : Rn N} {u v : Rn N → ℝ}
    (hsp : MemSp Ω s t p α β x₀ u v)
    (hmin : Qstp Ω s t p α β x₀ u v = Lambda1 Ω s t p α β x₀) :
    IsWeakSolP1 Ω s t p α β x₀ (Lambda1 Ω s t p α β x₀) u v := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  obtain ⟨hxst, hden_eq⟩ := (memSp_iff ..).mp hsp
  obtain ⟨huW, hvW⟩ := (memXstp_iff ..).mp hxst
  have huC : MemC0 Ω u := ((memW0sp_iff Ω s p u).mp huW).1
  rw [isWeakSolP1_def, memXstp_iff]
  refine ⟨⟨huW, hvW⟩, fun φ ψ hφψ ↦ ?_⟩
  obtain ⟨hφW, hψW⟩ := (memXstp_iff ..).mp hφψ
  let lam := Lambda1 Ω s t p α β x₀
  let uτ : ℝ → Rn N → ℝ := fun τ x ↦ u x + τ * φ x
  let vτ : ℝ → Rn N → ℝ := fun τ x ↦ v x + τ * ψ x
  let num : ℝ → ℝ := fun τ ↦
    (1 / p) * gagliardoReal s p (uτ τ) ^ p + (1 / p) * gagliardoReal t p (vτ τ) ^ p
  let den : ℝ → ℝ := fun τ ↦ denomP1 Ω p α β x₀ (uτ τ) (vτ τ)
  let f : ℝ → ℝ := fun τ ↦ num τ - lam * den τ
  have hnum_deriv := (hasDerivAt_gagliardoReal_pow hp1 huW hφW).add
    (hasDerivAt_gagliardoReal_pow hp1 hvW hψW)
  have hden_deriv : HasDerivAt den
      (α p * (∫ x in Ω, signedPow (α p) (u x) * φ x) * |v x₀| ^ (β p) +
        β p * (∫ x in Ω, |u x| ^ (α p)) * signedPow (β p) (v x₀) * ψ x₀) 0 := by
    rw [show den = fun τ ↦ (∫ x in Ω, |u x + τ * φ x| ^ (α p)) * |v x₀ + τ * ψ x₀| ^ (β p) from
      funext fun τ ↦ by simp only [den, denomP1_apply, uτ, vτ]]
    have hmul := (hasDerivAt_integral_abs_rpow hΩb hα1 huC
      ((memW0sp_iff Ω s p φ).mp hφW).1).mul (hasDerivAt_abs_rpow hβ1 (v x₀) (ψ x₀))
    simp only [zero_mul, add_zero] at hmul; exact hmul.congr_deriv (by ring)
  have hden0 : den 0 = 1 := by simpa [den, uτ, vτ] using hden_eq
  have hf0 : f 0 = 0 := by
    have hq : Qstp Ω s t p α β x₀ u v = num 0 / den 0 := by simp [Qstp_apply, num, den, uτ, vτ]
    rw [hq, hden0, div_one] at hmin; dsimp only [f, lam]; rw [hmin, hden0, mul_one, sub_self]
  have hf_min : IsLocalMin f 0 := by
    refine (hden_deriv.continuousAt.eventually
      (lt_mem_nhds (by linarith [hden0] : (0 : ℝ) < den 0))).mono fun τ hτ_pos ↦ ?_
    have hden_τ : den τ = (∫ x in Ω, |uτ τ x| ^ (α p)) * |vτ τ x₀| ^ (β p) := by
      simp only [den, denomP1_apply]
    have hleft_ne : ∫ x in Ω, |uτ τ x| ^ (α p) ≠ 0 := fun h0 ↦ by
      rw [hden_τ, h0, zero_mul] at hτ_pos; exact hτ_pos.ne' rfl
    have hv_ne : vτ τ x₀ ≠ 0 := fun h0 ↦ by
      rw [hden_τ, h0, abs_zero, Real.zero_rpow hβ0.ne', mul_zero] at hτ_pos; exact hτ_pos.ne' rfl
    have hadmτ : MemXstpStar Ω s t p α x₀ (uτ τ) (vτ τ) := (memXstpStar_iff ..).mpr
      ⟨(memXstp_iff ..).mpr ⟨memW0sp_add hp1.le huW (memW0sp_smul hp0 τ hφW),
        memW0sp_add hp1.le hvW (memW0sp_smul hp0 τ hψW)⟩, mul_ne_zero hleft_ne hv_ne⟩
    have hlam_le : lam ≤ num τ / den τ := by
      dsimp only [lam]; rw [Lambda1_def]
      simpa only [Qstp_apply, num, den] using
        csInf_le (bddBelow_qstp hp0 α β x₀) ⟨uτ τ, vτ τ, hadmτ, rfl⟩
    rw [hf0]; exact sub_nonneg.mpr ((le_div_iff₀ hτ_pos).mp hlam_le)
  exact sub_eq_zero.mp (hf_min.hasDerivAt_eq_zero (hnum_deriv.sub (hden_deriv.const_mul lam)))

/-! ### Section 3: Theorem 1 (Existence and Strict Positivity for $(P_p^1)$) -/

private theorem denomP1_abs (Ω : Set (Rn N)) (p : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N)
    (u v : Rn N → ℝ) :
    denomP1 Ω p α β x₀ (fun x ↦ |u x|) (fun x ↦ |v x|) = denomP1 Ω p α β x₀ u v := by
  simp [denomP1_apply, abs_abs]

private theorem denomP1_smul (Ω : Set (Rn N)) {p : ℝ} {α β : ℝ → ℝ}
    (hαβ : α p + β p = p) (x₀ : Rn N) {c : ℝ} (hc : 0 < c) (u v : Rn N → ℝ) :
    denomP1 Ω p α β x₀ (fun x ↦ c * u x) (fun x ↦ c * v x) =
      c ^ p * denomP1 Ω p α β x₀ u v := by
  rw [denomP1_apply, denomP1_apply]
  have hint : ∫ x in Ω, |c * u x| ^ (α p) = c ^ (α p) * ∫ x in Ω, |u x| ^ (α p) := by
    rw [← integral_const_mul]; congr 1 with x
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  have hpt : |c * v x₀| ^ (β p) = c ^ (β p) * |v x₀| ^ (β p) := by
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [hint, hpt, show (c ^ (α p) * ∫ x in Ω, |u x| ^ (α p)) * (c ^ (β p) * |v x₀| ^ (β p)) =
    (c ^ (α p) * c ^ (β p)) * ((∫ x in Ω, |u x| ^ (α p)) * |v x₀| ^ (β p)) by ring,
    ← Real.rpow_add hc, hαβ]

private theorem qstp_abs_le {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} (x₀ : Rn N)
    {u v : Rn N → ℝ} (hu : MemW0sp Ω s p u) (hv : MemW0sp Ω t p v) :
    Qstp Ω s t p α β x₀ (fun x ↦ |u x|) (fun x ↦ |v x|) ≤ Qstp Ω s t p α β x₀ u v := by
  rw [Qstp_apply, Qstp_apply, denomP1_abs]
  refine div_le_div_of_nonneg_right ?_ (denomP1_nonneg Ω p α β x₀ u v)
  have hu_le := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _)
    (gagliardoReal_abs_le hp ((memW0sp_iff Ω s p u).mp hu).2) hp.le
  have hv_le := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _)
    (gagliardoReal_abs_le hp ((memW0sp_iff Ω t p v).mp hv).2) hp.le
  gcongr

private theorem qstp_smul {s t p : ℝ} (hp : 0 < p) {α β : ℝ → ℝ} (hαβ : α p + β p = p)
    (x₀ : Rn N) {c : ℝ} (hc : 0 < c) (u v : Rn N → ℝ) :
    Qstp Ω s t p α β x₀ (fun x ↦ c * u x) (fun x ↦ c * v x) = Qstp Ω s t p α β x₀ u v := by
  rw [Qstp_apply, Qstp_apply, denomP1_smul Ω hαβ x₀ hc u v, gagliardoReal_smul hp c u,
    gagliardoReal_smul hp c v, abs_of_pos hc, Real.mul_rpow hc.le (gagliardoReal_nonneg s p u),
    Real.mul_rpow hc.le (gagliardoReal_nonneg t p v)]
  rw [show (1 / p) * (c ^ p * gagliardoReal s p u ^ p) +
      (1 / p) * (c ^ p * gagliardoReal t p v ^ p) =
      c ^ p * ((1 / p) * gagliardoReal s p u ^ p + (1 / p) * gagliardoReal t p v ^ p) by ring,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc p).ne']

private theorem memW0sp_and_gagliardoReal_le_of_tendsto {r p A : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    {w : ℕ → Rn N → ℝ} {w₀ : Rn N → ℝ} (hw : ∀ m, MemW0sp Ω r p (w m)) (hw₀C : MemC0 Ω w₀)
    (hpt : ∀ x, Tendsto (fun m ↦ w m x) atTop (𝓝 (w₀ x)))
    (hlim : Tendsto (fun m ↦ gagliardoReal r p (w m)) atTop (𝓝 A)) :
    MemW0sp Ω r p w₀ ∧ gagliardoReal r p w₀ ≤ A := by
  have hlim_e : Tendsto (fun m ↦ gagliardo r p (w m)) atTop (𝓝 (ENNReal.ofReal A)) := by
    have heq : (fun m ↦ gagliardo r p (w m)) = fun m ↦ ENNReal.ofReal (gagliardoReal r p (w m)) :=
      funext fun m ↦ by
        rw [gagliardoReal_apply, ENNReal.ofReal_toReal ((memW0sp_iff ..).mp (hw m)).2]
    rw [heq]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hle : gagliardo r p w₀ ≤ ENNReal.ofReal A :=
    (gagliardo_le_liminf_of_tendsto hp (fun m ↦ ((memC0_iff ..).mp
      ((memW0sp_iff ..).mp (hw m)).1).1.measurable.aemeasurable) hpt).trans_eq hlim_e.liminf_eq
  refine ⟨(memW0sp_iff ..).mpr ⟨hw₀C, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩, ?_⟩
  rw [gagliardoReal_apply]
  simpa [ENNReal.toReal_ofReal hA] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Theorem 1 (`main.tex:256-264`): for each $p > N/s$, $\Lambda_1(p) > 0$, there exists a
normalized minimizer $(u_p, v_p) \in S_p$ attaining $\Lambda_1(p)$, $u_p, v_p > 0$ in $\Omega$,
and $(u_p, v_p)$ is a weak solution to system $(P_p^1)$ with $\lambda = \Lambda_1(p)$. -/
theorem thm1 [NeZero N] (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hΩconn : IsConnected Ω) {s t θ p : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1)
    {α β : ℝ → ℝ} (hExp : IsExponentPair N s α β θ) (hp : (N : ℝ) / s < p)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω) :
    0 < Lambda1 Ω s t p α β x₀ ∧
      ∃ u v : Rn N → ℝ, MemSp Ω s t p α β x₀ u v ∧
        Qstp Ω s t p α β x₀ u v = Lambda1 Ω s t p α β x₀ ∧
        (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) ∧
        IsWeakSolP1 Ω s t p α β x₀ (Lambda1 Ω s t p α β x₀) u v := by
  have ht0 : 0 < t := hs0.trans_le hst; have hs1 : s < 1 := hst.trans_lt ht1
  obtain ⟨hα1, hβ1, hαβ⟩ := ((isExponentPair_iff N s α β θ).mp hExp).2.2.1 p hp
  have hα0 : 0 < α p := zero_lt_one.trans hα1; have hβ0 : 0 < β p := zero_lt_one.trans hβ1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpt : (N : ℝ) / t < p := (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hs0 hst).trans_lt hp
  have hlam_pos := lambda1_pos hΩo hΩb hΩne hs0 hst ht1 hExp hp hx₀
  obtain ⟨u₀, v₀, hadm₀⟩ := exists_memXstpStar_pos hΩo hΩb hs0 hst ht1 hp1.le hα0.le hx₀
  have hmin_seq : ∀ n : ℕ, ∃ U V : Rn N → ℝ, MemSp Ω s t p α β x₀ U V ∧
      (∀ x, 0 ≤ U x ∧ 0 ≤ V x) ∧ Qstp Ω s t p α β x₀ U V <
        Lambda1 Ω s t p α β x₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : sInf {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧
        r = Qstp Ω s t p α β x₀ u v} < Lambda1 Ω s t p α β x₀ + 1 / ((n : ℝ) + 1) := by
      rw [← Lambda1_def]; linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    obtain ⟨r, ⟨w₁, w₂, hadm, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt
      (⟨Qstp Ω s t p α β x₀ u₀ v₀, u₀, v₀, hadm₀, rfl⟩ :
        {r : ℝ | ∃ u v, MemXstpStar Ω s t p α x₀ u v ∧ r = Qstp Ω s t p α β x₀ u v}.Nonempty) hlt
    have hden_pos := denomP1_pos_of_memXstpStar (β := β) hadm
    let c : ℝ := denomP1 Ω p α β x₀ w₁ w₂ ^ (-(1 / p))
    have hc : 0 < c := Real.rpow_pos_of_pos hden_pos _
    obtain ⟨hw₁₂, _⟩ := (memXstpStar_iff ..).mp hadm; obtain ⟨hw₁, hw₂⟩ := (memXstp_iff ..).mp hw₁₂
    refine ⟨fun x ↦ c * |w₁ x|, fun x ↦ c * |w₂ x|, ?_,
      fun x ↦ ⟨mul_nonneg hc.le (abs_nonneg _), mul_nonneg hc.le (abs_nonneg _)⟩,
      ((qstp_smul hp0 hαβ x₀ hc _ _).trans_le (qstp_abs_le hp0 x₀ hw₁ hw₂)).trans_lt hr_lt⟩
    rw [memSp_iff, memXstp_iff, denomP1_smul Ω hαβ x₀ hc, denomP1_abs]
    refine ⟨⟨memW0sp_smul hp0 c (memW0sp_abs hp0 hw₁),
      memW0sp_smul hp0 c (memW0sp_abs hp0 hw₂)⟩, ?_⟩
    rw [show c ^ p = (denomP1 Ω p α β x₀ w₁ w₂)⁻¹ by dsimp only [c]; rw [← Real.rpow_mul
      hden_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one],
      inv_mul_cancel₀ hden_pos.ne']
  choose U V hUV_sp hUV_nn hUV_lt using hmin_seq
  let M : ℝ := (p * (Lambda1 Ω s t p α β x₀ + 1)) ^ (1 / p)
  have hUV_bdd : ∀ n, gagliardoReal s p (U n) ≤ M ∧ gagliardoReal t p (V n) ≤ M := fun n ↦ by
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hq := (hUV_lt n).le; rw [Qstp_apply, ((memSp_iff ..).mp (hUV_sp n)).2, div_one] at hq
    have hna : 0 ≤ (1 / p) * gagliardoReal s p (U n) ^ p :=
      mul_nonneg (one_div_nonneg.mpr hp0.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)
    have hnb : 0 ≤ (1 / p) * gagliardoReal t p (V n) ^ p :=
      mul_nonneg (one_div_nonneg.mpr hp0.le) (Real.rpow_nonneg (gagliardoReal_nonneg _ _ _) _)
    have hle : ∀ {a : ℝ}, 0 ≤ a → (1 / p) * a ^ p ≤ Lambda1 Ω s t p α β x₀ + 1 → a ≤ M :=
      fun {a} ha h ↦ by
        have hap : a ^ p ≤ p * (Lambda1 Ω s t p α β x₀ + 1) := by
          have h' := mul_le_mul_of_nonneg_left h hp0.le
          rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at h'
        calc a = (a ^ p) ^ (1 / p) := by
              rw [← Real.rpow_mul ha, mul_one_div_cancel hp0.ne', Real.rpow_one]
          _ ≤ M := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hap (one_div_nonneg.mpr hp0.le)
    exact ⟨hle (gagliardoReal_nonneg _ _ _) (by linarith),
      hle (gagliardoReal_nonneg _ _ _) (by linarith)⟩
  have hU_mem : ∀ n, MemW0sp Ω s p (U n) :=
    fun n ↦ ((memXstp_iff ..).mp ((memSp_iff ..).mp (hUV_sp n)).1).1
  have hV_mem : ∀ n, MemW0sp Ω t p (V n) :=
    fun n ↦ ((memXstp_iff ..).mp ((memSp_iff ..).mp (hUV_sp n)).1).2
  obtain ⟨u, φ₁, hφ₁_mono, huC, _, hu_unif⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb hs0 hs1
    hp (fun _ ↦ le_rfl) hU_mem (fun n ↦ (hUV_bdd n).1)
  obtain ⟨v, φ₂, hφ₂_mono, hvC, _, hv_unif⟩ := exists_uniform_subseq_of_gagliardo_bdd hΩb ht0 ht1
    hpt (fun _ ↦ le_rfl) (fun k ↦ hV_mem (φ₁ k)) (fun k ↦ (hUV_bdd (φ₁ k)).2)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hKcc : IsCompact (Icc (0 : ℝ) M ×ˢ Icc (0 : ℝ) M) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨A, B⟩, hAB_mem, η, hη_mono, hAB_lim⟩ := hKcc.tendsto_subseq
    (x := fun k ↦ (gagliardoReal s p (U (φ k)), gagliardoReal t p (V (φ k))))
    (fun k ↦ ⟨⟨gagliardoReal_nonneg _ _ _, (hUV_bdd (φ k)).1⟩,
      ⟨gagliardoReal_nonneg _ _ _, (hUV_bdd (φ k)).2⟩⟩)
  let ψ : ℕ → ℕ := fun m ↦ φ (η m)
  have hψ_mono : StrictMono ψ := (hφ₁_mono.comp hφ₂_mono).comp hη_mono
  have hA_lim : Tendsto (fun m ↦ gagliardoReal s p (U (ψ m))) atTop (𝓝 A) :=
    (continuous_fst.tendsto _).comp hAB_lim
  have hB_lim : Tendsto (fun m ↦ gagliardoReal t p (V (ψ m))) atTop (𝓝 B) :=
    (continuous_snd.tendsto _).comp hAB_lim
  have hu_unif_ψ : Tendsto (fun m ↦ supNorm fun x ↦ U (ψ m) x - u x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, ψ, φ] using
      hu_unif.comp (hφ₂_mono.comp hη_mono).tendsto_atTop
  have hv_unif_ψ : Tendsto (fun m ↦ supNorm fun x ↦ V (ψ m) x - v x) atTop (𝓝 0) := by
    simpa only [supNorm_apply, Function.comp_def, ψ, φ] using hv_unif.comp hη_mono.tendsto_atTop
  have hu_memC : ∀ m, MemC0 Ω (U (ψ m)) := fun m ↦ ((memW0sp_iff ..).mp (hU_mem (ψ m))).1
  have hv_memC : ∀ m, MemC0 Ω (V (ψ m)) := fun m ↦ ((memW0sp_iff ..).mp (hV_mem (ψ m))).1
  have hpt_U := tendsto_pt_of_tendsto_supNorm hΩb hu_memC huC hu_unif_ψ
  have hpt_V := tendsto_pt_of_tendsto_supNorm hΩb hv_memC hvC hv_unif_ψ
  have hu_nn : ∀ x, 0 ≤ u x := fun x ↦
    ge_of_tendsto (hpt_U x) (Eventually.of_forall fun m ↦ (hUV_nn (ψ m) x).1)
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦
    ge_of_tendsto (hpt_V x) (Eventually.of_forall fun m ↦ (hUV_nn (ψ m) x).2)
  obtain ⟨huW, hu_greal⟩ := memW0sp_and_gagliardoReal_le_of_tendsto hp0 hAB_mem.1.1
    (fun m ↦ hU_mem (ψ m)) huC hpt_U hA_lim
  obtain ⟨hvW, hv_greal⟩ := memW0sp_and_gagliardoReal_le_of_tendsto hp0 hAB_mem.2.1
    (fun m ↦ hV_mem (ψ m)) hvC hpt_V hB_lim
  have hden_eq : denomP1 Ω p α β x₀ u v = 1 := by
    have hden_lim : Tendsto (fun m ↦ denomP1 Ω p α β x₀ (U (ψ m)) (V (ψ m))) atTop
        (𝓝 (denomP1 Ω p α β x₀ u v)) := by
      simpa only [denomP1_apply, Function.comp_def] using
        (tendsto_integral_abs_rpow_of_tendsto_supNorm hΩo hΩb hα0 hu_memC huC hu_unif_ψ).mul
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ0.le).continuousAt.tendsto.comp
            (hpt_V x₀))
    rw [show (fun m ↦ denomP1 Ω p α β x₀ (U (ψ m)) (V (ψ m))) = fun _ ↦ (1 : ℝ) from
      funext fun m ↦ ((memSp_iff ..).mp (hUV_sp (ψ m))).2] at hden_lim
    exact tendsto_nhds_unique hden_lim tendsto_const_nhds
  have huv_sp : MemSp Ω s t p α β x₀ u v :=
    (memSp_iff ..).mpr ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩, hden_eq⟩
  have hq_eq : Qstp Ω s t p α β x₀ u v = Lambda1 Ω s t p α β x₀ := by
    have hAB_le : (1 / p) * A ^ p + (1 / p) * B ^ p ≤ Lambda1 Ω s t p α β x₀ := by
      have hLHS := (((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
        hA_lim).const_mul (1 / p)).add (((Real.continuous_rpow_const
          hp0.le).continuousAt.tendsto.comp hB_lim).const_mul (1 / p))
      have hRHS : Tendsto (fun m ↦ Lambda1 Ω s t p α β x₀ + 1 / ((ψ m : ℝ) + 1))
          atTop (𝓝 (Lambda1 Ω s t p α β x₀)) := by
        simpa only [add_zero, Function.comp_def] using
          (tendsto_const_nhds (x := Lambda1 Ω s t p α β x₀)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ_mono.tendsto_atTop).atTop_add
                tendsto_const_nhds))
      refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun m ↦ ?_)
      have hq := (hUV_lt (ψ m)).le
      rwa [Qstp_apply, ((memSp_iff ..).mp (hUV_sp (ψ m))).2, div_one] at hq
    have hq_le : Qstp Ω s t p α β x₀ u v ≤ Lambda1 Ω s t p α β x₀ := by
      rw [Qstp_apply, hden_eq, div_one]
      have ha := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) hu_greal hp0.le
      have hb := Real.rpow_le_rpow (gagliardoReal_nonneg _ _ _) hv_greal hp0.le
      exact (add_le_add (mul_le_mul_of_nonneg_left ha (one_div_nonneg.mpr hp0.le))
        (mul_le_mul_of_nonneg_left hb (one_div_nonneg.mpr hp0.le))).trans hAB_le
    have hvx_ne : v x₀ ≠ 0 := fun hv0 ↦ by
      rw [denomP1_apply, hv0, abs_zero, Real.zero_rpow hβ0.ne', mul_zero] at hden_eq
      exact zero_ne_one hden_eq
    have hint_ne : ∫ x in Ω, |u x| ^ (α p) ≠ 0 := fun hint0 ↦ by
      rw [denomP1_apply, hint0, zero_mul] at hden_eq; exact zero_ne_one hden_eq
    have hlb : Lambda1 Ω s t p α β x₀ ≤ Qstp Ω s t p α β x₀ u v := by
      rw [Lambda1_def]; exact csInf_le (bddBelow_qstp hp0 α β x₀) ⟨u, v, (memXstpStar_iff ..).mpr
        ⟨(memXstp_iff ..).mpr ⟨huW, hvW⟩, mul_ne_zero hint_ne hvx_ne⟩, rfl⟩
    exact le_antisymm hq_le hlb
  have hweak := weakSolP1_of_minimizer hΩb hp1 hα1 hβ1 huv_sp hq_eq
  have hweak_eq := ((isWeakSolP1_def ..).mp hweak).2
  have hu_ex : ∃ x₁ ∈ Ω, 0 < u x₁ := by
    by_contra hnone; push Not at hnone
    have hint0 : ∫ x in Ω, |u x| ^ (α p) = 0 := by
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        simp [le_antisymm (hnone x hx) (hu_nn x), Real.zero_rpow hα0.ne'], integral_zero]
    rw [denomP1_apply, hint0, zero_mul] at hden_eq; exact zero_ne_one hden_eq
  have hv_ex : ∃ x₁ ∈ Ω, 0 < v x₁ := ⟨x₀, hx₀, lt_of_le_of_ne (hv_nn x₀) fun hv0 ↦ by
    rw [denomP1_apply, ← hv0, abs_zero, Real.zero_rpow hβ0.ne', mul_zero] at hden_eq
    exact zero_ne_one hden_eq⟩
  have hu_pos : ∀ x ∈ Ω, 0 < u x := strong_min_principle_weak_supersol hΩo hΩb
    hΩconn.isPreconnected hs0 hs1 hp huW hu_nn hu_ex fun φ hφW hφ_nn ↦ by
      have heq := hweak_eq φ (fun _ ↦ 0) ((memXstp_iff ..).mpr ⟨hφW, memW0sp_zero hp0⟩)
      rw [fracPLapPairing_zero_right, add_zero] at heq; simp only [mul_zero, add_zero] at heq
      rw [heq]
      exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg hα0.le
        (integral_nonneg fun x ↦ mul_nonneg ((signedPow_nonneg_iff (u x)).mpr (hu_nn x))
          (hφ_nn x))) (Real.rpow_nonneg (abs_nonneg _) _))
  have hv_pos : ∀ x ∈ Ω, 0 < v x := strong_min_principle_weak_supersol hΩo hΩb
    hΩconn.isPreconnected ht0 ht1 hpt hvW hv_nn hv_ex fun ψ hψW hψ_nn ↦ by
      have heq := hweak_eq (fun _ ↦ 0) ψ ((memXstp_iff ..).mpr ⟨memW0sp_zero hp0, hψW⟩)
      rw [fracPLapPairing_zero_right, zero_add] at heq
      simp only [mul_zero, integral_zero, zero_mul, zero_add] at heq; rw [heq]
      exact mul_nonneg hlam_pos.le (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
        ((signedPow_nonneg_iff (v x₀)).mpr (hv_nn x₀))) (hψ_nn x₀))
  exact ⟨hlam_pos, u, v, huv_sp, hq_eq, fun x hx ↦ ⟨hu_pos x hx, hv_pos x hx⟩, hweak⟩

end

end Papers.arxiv_2304_00315
