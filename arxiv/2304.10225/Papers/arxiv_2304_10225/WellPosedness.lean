module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10225.SimplexWellPosedness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Active-Horizon Well-Posedness for the Rescaled Trend-Cycle System

This module proves global active-horizon existence and simplex invariance of solutions to the
rescaled trend-cycle ODE system from Section 2 and Section 3 (`\label{conservation lemma}` and
`\label{Lem positivity}`) of Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun,
*"Mathematical modeling of trend cycle: Fad, Fashion and Classic"* (`arXiv:2304.10225v1`), across
all parameter regimes $p \in \mathbb{R}$, $\delta \ge 0$, $m_1, m_2, m_3, m_4 > 0$,
$\ell_\alpha, \ell_\beta \in \mathbb{R}$, and initial states $S_0 > 0, I_0 > 0, R_0 \ge 0$
with $S_0 + I_0 + R_0 = 1$, by gluing the pre-transition trajectory (`SimplexWellPosedness`) to
the post-transition continuation for both $p \ge 0$ and $p < 0$.

## Main declarations

- `Papers.arxiv_2304_10225.exists_isRescaledTrendSol`: existence of a global active-horizon
  solution $(S, I, R)$ satisfying `IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R`, initial
  conditions $(S(0), I(0), R(0)) = (S_0, I_0, R_0)$, conservation $S(t) + I(t) + R(t) = 1$, and
  strict positivity $S(t) > 0, I(t) > 0$ on $[0, T_*)$ and $R(t) > 0$ on $(0, T_*)$.
- `Papers.arxiv_2304_10225.exists_isUnscaledTrendSol`: corresponding active-horizon existence
  for the unscaled population-$N$ system (`IsUnscaledTrendSol`) for any $N > 0$.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2
  and Section 3:
  `exists_isRescaledTrendSol`, `exists_isUnscaledTrendSol`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2304_10225

/-! ### 4. Post-Transition Continuation (`0 ≤ p` and `p < 0` Truncation Limit) -/

private def postFluxNonneg (CStar p i : ℝ) : ℝ :=
  CStar * (max 0 i) ^ (p + 1)

private lemma lipschitzOnWith_postFluxNonneg {CStar p : ℝ} (hC : 0 < CStar) (hp : 0 ≤ p) :
    ∃ K : ℝ≥0, LipschitzOnWith K (postFluxNonneg CStar p) (Set.Icc (-3 : ℝ) 3) := by
  let K0 : ℝ := (p + 1) * (3 : ℝ) ^ p
  have hK0_nonneg : 0 ≤ K0 := by positivity
  have hpow_lip : LipschitzOnWith ⟨K0, hK0_nonneg⟩ (fun u : ℝ ↦ u ^ (p + 1)) (Set.Icc 0 3) := by
    refine lipschitzOnWith_Icc_of_hasDerivAt (f' := fun u : ℝ ↦ (p + 1) * u ^ p) ?_ ?_ ?_
    · exact Continuous.continuousOn (Real.continuous_rpow_const (by linarith))
    · intro x hx
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx.1.ne')
    · intro x hx
      rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1.le p))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2.le hp) (by linarith)
  have hmax_maps : Set.MapsTo (fun i : ℝ ↦ max 0 i) (Set.Icc (-3 : ℝ) 3) (Set.Icc 0 3) := by
    intro i hi
    exact ⟨le_max_left _ _, max_le (by norm_num) hi.2⟩
  have hcomp_lip := hpow_lip.comp (LipschitzWith.id.const_max 0).lipschitzOnWith hmax_maps
  refine ⟨⟨CStar * K0, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun i₁ hi₁ i₂ hi₂ ↦ ?_⟩
  have hlip := hcomp_lip.dist_le_mul i₁ hi₁ i₂ hi₂
  rw [Real.dist_eq, Real.dist_eq] at hlip ⊢
  change |(max 0 i₁) ^ (p + 1) - (max 0 i₂) ^ (p + 1)| ≤ K0 * 1 * |i₁ - i₂| at hlip
  rw [mul_one] at hlip
  dsimp [postFluxNonneg]
  change |CStar * (max 0 i₁) ^ (p + 1) - CStar * (max 0 i₂) ^ (p + 1)| ≤ CStar * K0 * |i₁ - i₂|
  rw [← mul_sub, abs_mul, abs_of_pos hC, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlip hC.le

private def postFluxTrunc (CStar p η i : ℝ) : ℝ :=
  CStar * (max η i) ^ p * i

private lemma lipschitzOnWith_postFluxTrunc {CStar p η : ℝ}
    (hC : 0 < CStar) (hp : p < 0) (hη : 0 < η) :
    ∃ K : ℝ≥0, LipschitzOnWith K (postFluxTrunc CStar p η) (Set.Icc (-3 : ℝ) 3) := by
  let Kp : ℝ := (-p) * η ^ (p - 1)
  have hKp_nonneg : 0 ≤ Kp := mul_nonneg (neg_nonneg.mpr hp.le) (Real.rpow_nonneg hη.le _)
  have hrpow_lip : LipschitzOnWith ⟨Kp, hKp_nonneg⟩ (fun u : ℝ ↦ u ^ p) (Set.Ici η) := by
    refine lipschitzOnWith_Ici_of_hasDerivAt (f' := fun u : ℝ ↦ p * u ^ (p - 1)) ?_ ?_ ?_
    · intro x hx
      exact (Real.continuousAt_rpow_const x p (Or.inl (hη.trans_le hx).ne')).continuousWithinAt
    · intro x hx
      exact Real.hasDerivAt_rpow_const (p := p) (Or.inl (hη.trans hx).ne')
    · intro x hx
      rw [abs_mul, abs_of_neg hp, abs_of_pos (Real.rpow_pos_of_pos (hη.trans hx) _)]
      change (-p) * x ^ (p - 1) ≤ (-p) * η ^ (p - 1)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hη hx.le (by linarith)) (by linarith)
  have hmax_maps : Set.MapsTo (fun i : ℝ ↦ max η i) Set.univ (Set.Ici η) :=
    fun _ _ ↦ le_max_left _ _
  have hbase_lip := lipschitzOnWith_univ.mp
    (hrpow_lip.comp (LipschitzWith.id.const_max η).lipschitzOnWith hmax_maps)
  let Ktot : ℝ := CStar * (3 * Kp + η ^ p)
  have hKtot_nonneg : 0 ≤ Ktot := by positivity
  refine ⟨⟨Ktot, hKtot_nonneg⟩, LipschitzOnWith.of_dist_le_mul fun i₁ hi₁ i₂ hi₂ ↦ ?_⟩
  have hlip := hbase_lip.dist_le_mul i₁ i₂
  rw [Real.dist_eq, Real.dist_eq] at hlip ⊢
  change |(max η i₁) ^ p - (max η i₂) ^ p| ≤ Kp * 1 * |i₁ - i₂| at hlip
  rw [mul_one] at hlip
  have hmax_le : (max η i₂) ^ p ≤ η ^ p :=
    Real.rpow_le_rpow_of_nonpos hη (le_max_left η i₂) hp.le
  have hi₁_abs : |i₁| ≤ 3 := abs_le.mpr hi₁
  dsimp [postFluxTrunc]
  calc |CStar * (max η i₁) ^ p * i₁ - CStar * (max η i₂) ^ p * i₂|
      = CStar * |((max η i₁) ^ p - (max η i₂) ^ p) * i₁ + (max η i₂) ^ p * (i₁ - i₂)| := by
          rw [← abs_of_pos hC, ← abs_mul]
          congr 1
          rw [abs_of_pos hC]
          ring
    _ ≤ CStar * (|((max η i₁) ^ p - (max η i₂) ^ p) * i₁| + |(max η i₂) ^ p * (i₁ - i₂)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hC.le
    _ = CStar * (|(max η i₁) ^ p - (max η i₂) ^ p| * |i₁| + (max η i₂) ^ p * |i₁ - i₂|) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hη.trans_le (le_max_left _ _)) _)]
    _ ≤ CStar * ((Kp * |i₁ - i₂|) * 3 + η ^ p * |i₁ - i₂|) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hlip hi₁_abs (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hmax_le (abs_nonneg _))) hC.le
    _ = Ktot * |i₁ - i₂| := by dsimp [Ktot]; ring

private def IsPostTransitionSol
    (m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar : ℝ) (S₂ I₂ R₂ : ℝ → ℝ) (T₂ : EReal) : Prop :=
  (ts : EReal) < T₂ ∧
  (S₂ ts = S_ts ∧ I₂ ts = I_ts ∧ R₂ ts = R_ts) ∧
  (∀ t, ts ≤ t → (t : EReal) < T₂ →
    0 < S₂ t ∧ 0 < I₂ t ∧ 0 < R₂ t ∧ S₂ t + I₂ t + R₂ t = 1) ∧
  (HasDerivWithinAt S₂ (rescaledSDrift m₁ m₂ ℓα δ (S₂ ts) (I₂ ts) (R₂ ts)) (Set.Ici ts) ts ∧
    HasDerivWithinAt I₂
      (adoptionRate m₁ m₂ ℓα (I₂ ts) * I₂ ts * S₂ ts - CStar * (I₂ ts) ^ (p + 1))
      (Set.Ici ts) ts ∧
    HasDerivWithinAt R₂ (CStar * (I₂ ts) ^ (p + 1) - δ * R₂ ts) (Set.Ici ts) ts) ∧
  (∀ t, ts < t → (t : EReal) < T₂ →
    HasDerivAt S₂ (rescaledSDrift m₁ m₂ ℓα δ (S₂ t) (I₂ t) (R₂ t)) t ∧
    HasDerivAt I₂
      (adoptionRate m₁ m₂ ℓα (I₂ t) * I₂ t * S₂ t - CStar * (I₂ t) ^ (p + 1)) t ∧
    HasDerivAt R₂ (CStar * (I₂ t) ^ (p + 1) - δ * R₂ t) t) ∧
  (∀ T : ℝ, T₂ = (T : EReal) →
    ts < T ∧ ContinuousOn S₂ (Set.Icc ts T) ∧ ContinuousOn I₂ (Set.Icc ts T) ∧
      ContinuousOn R₂ (Set.Icc ts T) ∧ I₂ T = 0)

private lemma exists_postTransition_sol_of_nonneg
    {m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hS : 0 < S_ts) (hI : 0 < I_ts) (hR : 0 < R_ts) (hsum : S_ts + I_ts + R_ts = 1)
    (hC : 0 < CStar) :
    ∃ S₂ I₂ R₂ : ℝ → ℝ, ∃ T₂ : EReal,
      IsPostTransitionSol m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar S₂ I₂ R₂ T₂ := by
  obtain ⟨Kφ, hKφ⟩ := lipschitzOnWith_postFluxNonneg hC hp
  let Mφ : ℝ := CStar * (3 : ℝ) ^ p
  have hMφ : 0 ≤ Mφ := by positivity
  have hφ_pos : ∀ i > 0, 0 < postFluxNonneg CStar p i := by
    intro i hi
    dsimp [postFluxNonneg]
    rw [max_eq_right hi.le]
    exact mul_pos hC (Real.rpow_pos_of_pos hi _)
  have hφ_bound : ∀ i ∈ Set.Icc (-3 : ℝ) 3, |postFluxNonneg CStar p i| ≤ Mφ * |i| := by
    intro i hi
    dsimp [postFluxNonneg]
    rcases le_or_gt i 0 with hle | hgt
    · rw [max_eq_left hle, Real.zero_rpow (by linarith), mul_zero, abs_zero]
      exact mul_nonneg hMφ (abs_nonneg _)
    · rw [max_eq_right hgt.le, abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hgt _)),
        abs_of_pos hgt, Real.rpow_add hgt p 1, Real.rpow_one]
      have hrp : i ^ p ≤ (3 : ℝ) ^ p := Real.rpow_le_rpow hgt.le hi.2 hp
      calc CStar * (i ^ p * i) = (CStar * i ^ p) * i := by ring
        _ ≤ (CStar * (3 : ℝ) ^ p) * i :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hC.le) hgt.le
        _ = Mφ * i := rfl
  obtain ⟨X, hX0, hXd_ici, hXd_ioi, hX_inv⟩ := exists_global_trendField_sol
    hm₁ hm₂ hδ hMφ hφ_pos hφ_bound hKφ ts (S_ts, I_ts, R_ts) ⟨hS, hI, hR.le, hsum⟩
  refine ⟨fun t ↦ (X t).1, fun t ↦ (X t).2.1, fun t ↦ (X t).2.2, ⊤, ?_⟩
  have hX0' : (X ts).1 = S_ts ∧ (X ts).2.1 = I_ts ∧ (X ts).2.2 = R_ts :=
    ⟨congrArg Prod.fst hX0, congrArg (fun x : StateVec ↦ x.2.1) hX0,
      congrArg (fun x : StateVec ↦ x.2.2) hX0⟩
  have hflux_eq : ∀ t ≥ ts, postFluxNonneg CStar p (X t).2.1 = CStar * (X t).2.1 ^ (p + 1) := by
    intro t ht
    have hIt : 0 < (X t).2.1 := (hX_inv t ht).1.2.1
    dsimp [postFluxNonneg]
    rw [max_eq_right hIt.le]
  refine ⟨EReal.coe_lt_top ts, hX0', ?_, ?_, ?_, ?_⟩
  · intro t ht _
    rcases eq_or_lt_of_le ht with rfl | hgt
    · dsimp only
      rw [hX0'.1, hX0'.2.1, hX0'.2.2]
      exact ⟨hS, hI, hR, hsum⟩
    · have hi := (hX_inv t ht).1
      exact ⟨hi.1, hi.2.1, (hX_inv t ht).2 hgt, hi.2.2.2⟩
  · have hd0 := hXd_ici ts le_rfl
    rw [trendField_apply] at hd0
    rw [hflux_eq ts le_rfl] at hd0
    exact ⟨hasDerivWithinAt_fst hd0, hasDerivWithinAt_snd1 hd0, hasDerivWithinAt_snd2 hd0⟩
  · intro t ht _
    have hdt := hXd_ioi t ht
    rw [trendField_apply] at hdt
    rw [hflux_eq t ht.le] at hdt
    exact ⟨hasDerivAt_fst hdt, hasDerivAt_snd1 hdt, hasDerivAt_snd2 hdt⟩
  · intro T hT
    exact absurd hT (EReal.coe_ne_top T).symm

private lemma continuousOn_Icc_extend_left {f : ℝ → ℝ} {a b l : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Ico a b)) (hlim : Tendsto f (𝓝[<] b) (𝓝 l)) :
    ContinuousOn (fun t ↦ if t = b then l else f t) (Set.Icc a b) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)
    refine ⟨δ₀, hδ₀, fun τ hτ hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt'
    · simp [hε]
    · simp only [hlt'.ne, ↓reduceIte]
      exact hsub ⟨hdist, hlt'⟩
  · have hnhds : Set.Ico a b ∈ 𝓝[Set.Icc a b] t :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Icc a b) (Iio_mem_nhds hlt))
        fun _ h ↦ ⟨h.1.1, h.2⟩
    exact ((hf t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hτ.2.ne)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne)

private lemma exists_postTransition_sol_of_neg
    {m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hδ : 0 ≤ δ) (hp : p < 0)
    (hS : 0 < S_ts) (hI : 0 < I_ts) (hR : 0 < R_ts) (hsum : S_ts + I_ts + R_ts = 1)
    (hC : 0 < CStar) :
    ∃ S₂ I₂ R₂ : ℝ → ℝ, ∃ T₂ : EReal,
      IsPostTransitionSol m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar S₂ I₂ R₂ T₂ := by
  let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * I_ts
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hη_strictAnti : StrictAnti η := by
    intro a b hab
    dsimp [η]
    have hpow : (1 / 2 : ℝ) ^ (b + 1) < (1 / 2 : ℝ) ^ (a + 1) := by
      rw [one_div_pow, one_div_pow, ← inv_eq_one_div, ← inv_eq_one_div]
      exact inv_strictAnti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) (a + 1))
        (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : a + 1 < b + 1))
    exact mul_lt_mul_of_pos_right hpow hI
  have hη_lt_I : ∀ k, η k < I_ts := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    dsimp [η]
    nlinarith
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) * I_ts) atTop (𝓝 ((0 * (1 / 2)) * I_ts)) :=
      ((h0.mul_const (1 / 2 : ℝ)).mul_const I_ts).congr fun k ↦ by ring
    simpa [η] using h1
  have htrunc_ex : ∀ k : ℕ, ∃ Xk : ℝ → StateVec,
      Xk ts = (S_ts, I_ts, R_ts) ∧
      (∀ t ∈ Set.Ici ts,
        HasDerivWithinAt Xk (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk t))
          (Set.Ici ts) t) ∧
      (∀ t ∈ Set.Ioi ts,
        HasDerivAt Xk (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk t)) t) ∧
      (∀ t ∈ Set.Ici ts, strictInSimplex (Xk t) ∧ (ts < t → 0 < (Xk t).2.2)) := by
    intro k
    obtain ⟨Kk, hKk⟩ := lipschitzOnWith_postFluxTrunc hC hp (hη_pos k)
    refine exists_global_trendField_sol hm₁ hm₂ hδ
      (Mφ := CStar * (η k) ^ p) (by positivity)
      (fun i hi ↦ by
        dsimp [postFluxTrunc]
        exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos
          ((hη_pos k).trans_le (le_max_left _ _)) _)) hi)
      (fun i _ ↦ by
        dsimp [postFluxTrunc]
        rw [abs_mul, abs_mul, abs_of_pos hC,
          abs_of_pos (Real.rpow_pos_of_pos ((hη_pos k).trans_le (le_max_left _ _)) _)]
        have hle : (max (η k) i) ^ p ≤ (η k) ^ p :=
          Real.rpow_le_rpow_of_nonpos (hη_pos k) (le_max_left _ _) hp.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) (abs_nonneg i))
      hKk ts (S_ts, I_ts, R_ts) ⟨hS, hI, hR.le, hsum⟩
  let Xk : ℕ → ℝ → StateVec := fun k ↦ Classical.choose (htrunc_ex k)
  have hXk_spec : ∀ k : ℕ,
      Xk k ts = (S_ts, I_ts, R_ts) ∧
      (∀ t ∈ Set.Ici ts,
        HasDerivWithinAt (Xk k) (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk k t))
          (Set.Ici ts) t) ∧
      (∀ t ∈ Set.Ioi ts,
        HasDerivAt (Xk k) (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk k t)) t) ∧
      (∀ t ∈ Set.Ici ts, strictInSimplex (Xk k t) ∧ (ts < t → 0 < (Xk k t).2.2)) :=
    fun k ↦ Classical.choose_spec (htrunc_ex k)
  let hitSet : ℕ → Set ℝ := fun k ↦ {t : ℝ | ts < t ∧ (Xk k t).2.1 ≤ η k}
  by_cases hemp : ∃ k₀ : ℕ, hitSet k₀ = ∅
  · obtain ⟨k₀, hk₀⟩ := hemp
    have hge_η : ∀ t ≥ ts, η k₀ ≤ (Xk k₀ t).2.1 := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hgt
      · have h0 := congrArg (fun x : StateVec ↦ x.2.1) (hXk_spec k₀).1
        rw [h0]
        exact (hη_lt_I k₀).le
      · by_contra hlt
        push Not at hlt
        have hmem : t ∈ hitSet k₀ := ⟨hgt, hlt.le⟩
        rw [hk₀] at hmem
        exact hmem
    have hflux_eq : ∀ t ≥ ts,
        postFluxTrunc CStar p (η k₀) (Xk k₀ t).2.1 = CStar * (Xk k₀ t).2.1 ^ (p + 1) := by
      intro t ht
      have hge := hge_η t ht
      have hpos : 0 < (Xk k₀ t).2.1 := (hη_pos k₀).trans_le hge
      dsimp [postFluxTrunc]
      rw [max_eq_right hge, mul_assoc, ← Real.rpow_add_one hpos.ne' p]
    refine ⟨fun t ↦ (Xk k₀ t).1, fun t ↦ (Xk k₀ t).2.1, fun t ↦ (Xk k₀ t).2.2, ⊤, ?_⟩
    have hX0' : (Xk k₀ ts).1 = S_ts ∧ (Xk k₀ ts).2.1 = I_ts ∧ (Xk k₀ ts).2.2 = R_ts :=
      ⟨congrArg Prod.fst (hXk_spec k₀).1, congrArg (fun x : StateVec ↦ x.2.1) (hXk_spec k₀).1,
        congrArg (fun x : StateVec ↦ x.2.2) (hXk_spec k₀).1⟩
    refine ⟨EReal.coe_lt_top ts, hX0', ?_, ?_, ?_, ?_⟩
    · intro t ht _
      rcases eq_or_lt_of_le ht with rfl | hgt
      · dsimp only
        rw [hX0'.1, hX0'.2.1, hX0'.2.2]
        exact ⟨hS, hI, hR, hsum⟩
      · have hi := ((hXk_spec k₀).2.2.2 t ht).1
        exact ⟨hi.1, hi.2.1, ((hXk_spec k₀).2.2.2 t ht).2 hgt, hi.2.2.2⟩
    · have hd0 := (hXk_spec k₀).2.1 ts le_rfl
      rw [trendField_apply] at hd0
      rw [hflux_eq ts le_rfl] at hd0
      exact ⟨hasDerivWithinAt_fst hd0, hasDerivWithinAt_snd1 hd0, hasDerivWithinAt_snd2 hd0⟩
    · intro t ht _
      have hdt := (hXk_spec k₀).2.2.1 t ht
      rw [trendField_apply] at hdt
      rw [hflux_eq t ht.le] at hdt
      exact ⟨hasDerivAt_fst hdt, hasDerivAt_snd1 hdt, hasDerivAt_snd2 hdt⟩
    · intro T hT
      exact absurd hT (EReal.coe_ne_top T).symm
  · push Not at hemp
    let T : ℕ → ℝ := fun k ↦ sInf (hitSet k)
    have hT_props : ∀ k : ℕ, ts < T k ∧ (Xk k (T k)).2.1 = η k ∧
        ∀ t ∈ Set.Ico ts (T k), η k < (Xk k t).2.1 := by
      intro k
      have hcontI : ContinuousOn (fun t ↦ (Xk k t).2.1) (Set.Ici ts) :=
        fun t ht ↦ (hasDerivWithinAt_snd1 ((hXk_spec k).2.1 t ht)).continuousWithinAt
      have hts_val : (Xk k ts).2.1 = I_ts :=
        congrArg (fun x : StateVec ↦ x.2.1) (hXk_spec k).1
      have hopen : {t : ℝ | η k < (Xk k t).2.1} ∈ 𝓝[Set.Ici ts] ts :=
        (hcontI ts le_rfl).tendsto.eventually (Ioi_mem_nhds (hts_val ▸ hη_lt_I k))
      obtain ⟨δk, hδk, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hopen
      have hlb : ts + δk / 2 ≤ T k := by
        refine le_csInf (hemp k) fun t ht ↦ ?_
        by_contra hlt
        push Not at hlt
        have hball : t ∈ Metric.ball ts δk ∩ Set.Ici ts := by
          refine ⟨?_, ht.1.le⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          linarith
        exact (hsub hball).not_ge ht.2
      have hts_lt_Tk : ts < T k := by linarith
      have hleft : ∀ t ∈ Set.Ico ts (T k), η k < (Xk k t).2.1 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · rw [hts_val]
          exact hη_lt_I k
        · by_contra hle
          push Not at hle
          exact (csInf_le ⟨ts, fun _ (h : _ ∈ hitSet k) ↦ h.1.le⟩
            (⟨hgt, hle⟩ : t ∈ hitSet k)).not_gt ht.2
      have hge_Tk : η k ≤ (Xk k (T k)).2.1 := by
        have hlim : Tendsto (fun t ↦ (Xk k t).2.1) (𝓝[<] (T k)) (𝓝 ((Xk k (T k)).2.1)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hts_lt_Tk]
          exact (hcontI (T k) hts_lt_Tk.le).mono_left
            (nhdsWithin_mono (T k) fun _ hx ↦ hx.1.le)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hts_lt_Tk] with t ht
        exact (hleft t ⟨ht.1.le, ht.2⟩).le
      have hle_Tk : (Xk k (T k)).2.1 ≤ η k := by
        have hclos : T k ∈ closure (hitSet k) := csInf_mem_closure (hemp k) ⟨ts, fun _ h ↦ h.1.le⟩
        have hhit_closed : IsClosed (Set.Ici ts ∩ (fun t ↦ (Xk k t).2.1) ⁻¹' Set.Iic (η k)) :=
          hcontI.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
        have hsub_closed : hitSet k ⊆ Set.Ici ts ∩ (fun t ↦ (Xk k t).2.1) ⁻¹' Set.Iic (η k) :=
          fun t ht ↦ ⟨ht.1.le, ht.2⟩
        exact (hhit_closed.closure_subset_iff.mpr hsub_closed hclos).2
      exact ⟨hts_lt_Tk, le_antisymm hle_Tk hge_Tk, hleft⟩
    have hstep_compat : ∀ k : ℕ, T k < T (k + 1) ∧
      Set.EqOn (Xk k) (Xk (k + 1)) (Set.Icc ts (T k)) := by
      intro k
      obtain ⟨Kk1, hKk1⟩ := lipschitzOnWith_postFluxTrunc hC hp (hη_pos (k + 1))
      obtain ⟨_, Kvec, _, _, hvec_lip⟩ :=
        exists_lipschitz_bound_trendField hm₁ hm₂ hδ
          (Mφ := 3 * (CStar * (η (k + 1)) ^ p)) (by positivity)
          (fun i hi ↦ by
            dsimp [postFluxTrunc]
            rw [abs_mul, abs_mul, abs_of_pos hC,
              abs_of_pos (Real.rpow_pos_of_pos ((hη_pos (k + 1)).trans_le (le_max_left _ _)) _)]
            have hle : (max (η (k + 1)) i) ^ p ≤ (η (k + 1)) ^ p :=
              Real.rpow_le_rpow_of_nonpos (hη_pos (k + 1)) (le_max_left _ _) hp.le
            have hi_abs : |i| ≤ 3 := abs_le.mpr hi
            calc CStar * (max (η (k + 1)) i) ^ p * |i|
                ≤ (CStar * (η (k + 1)) ^ p) * 3 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hle hC.le) hi_abs (abs_nonneg i) (by
                    positivity)
              _ = 3 * (CStar * (η (k + 1)) ^ p) := by ring)
          hKk1
      have hEq : Set.EqOn (Xk k) (Xk (k + 1)) (Set.Icc ts (T k)) := by
        refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hvec_lip) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · exact fun t ht ↦ ((hXk_spec k).2.1 t ht.1).continuousWithinAt.mono
            (fun _ h ↦ h.1)
        · intro t ht
          have hdt : HasDerivWithinAt (Xk k)
              (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk k t))
              (Set.Ici t) t :=
            ((hXk_spec k).2.1 t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
          have hge_ηk : η k ≤ (Xk k t).2.1 := ((hT_props k).2.2 t ht).le
          have hge_ηk1 : η (k + 1) ≤ (Xk k t).2.1 :=
            (hη_strictAnti (Nat.lt_succ_self k)).le.trans hge_ηk
          have hflux_eq : postFluxTrunc CStar p (η k) (Xk k t).2.1 =
              postFluxTrunc CStar p (η (k + 1)) (Xk k t).2.1 := by
            dsimp [postFluxTrunc]
            rw [max_eq_right hge_ηk, max_eq_right hge_ηk1]
          simpa [hflux_eq] using hdt
        · intro t ht
          have hb := ((hXk_spec k).2.2.2 t ht.1).1.toInSimplex.abs_bounds
          exact ⟨hb.1.trans (by norm_num : (1 : ℝ) ≤ 3),
            hb.2.1.trans (by norm_num : (1 : ℝ) ≤ 3),
            hb.2.2.trans (by norm_num : (1 : ℝ) ≤ 3)⟩
        · exact fun t ht ↦ ((hXk_spec (k + 1)).2.1 t ht.1).continuousWithinAt.mono
            (fun _ h ↦ h.1)
        · intro t ht
          exact ((hXk_spec (k + 1)).2.1 t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
        · intro t ht
          have hb := ((hXk_spec (k + 1)).2.2.2 t ht.1).1.toInSimplex.abs_bounds
          exact ⟨hb.1.trans (by norm_num : (1 : ℝ) ≤ 3),
            hb.2.1.trans (by norm_num : (1 : ℝ) ≤ 3),
            hb.2.2.trans (by norm_num : (1 : ℝ) ≤ 3)⟩
        · rw [(hXk_spec k).1, (hXk_spec (k + 1)).1]
      have hTk_lt : T k < T (k + 1) := by
        by_contra hle
        push Not at hle
        have hmem : T (k + 1) ∈ Set.Icc ts (T k) := ⟨(hT_props (k + 1)).1.le, hle⟩
        have heq_val := congrArg (fun x : StateVec ↦ x.2.1) (hEq hmem)
        rw [(hT_props (k + 1)).2.1] at heq_val
        have hge_ηk : η k ≤ (Xk k (T (k + 1))).2.1 := by
          rcases eq_or_lt_of_le hle with h_eq | hlt
          · rw [h_eq, (hT_props k).2.1]
          · exact ((hT_props k).2.2 (T (k + 1)) ⟨(hT_props (k + 1)).1.le, hlt⟩).le
        have hlt_η := hη_strictAnti (Nat.lt_succ_self k)
        rw [Nat.succ_eq_add_one] at hlt_η
        linarith
      exact ⟨hTk_lt, hEq⟩
    have hT_strictMono : StrictMono T := strictMono_nat_of_lt_succ fun k ↦ (hstep_compat k).1
    have hcompat : ∀ {k m : ℕ}, k ≤ m → Set.EqOn (Xk k) (Xk m) (Set.Icc ts (T k)) := by
      intro k m hkm
      induction m, hkm using Nat.le_induction with
      | base => exact Set.eqOn_refl _ _
      | succ m hkm ih =>
        intro t ht
        rw [ih ht]
        exact (hstep_compat m).2 ⟨ht.1, ht.2.trans (hT_strictMono.monotone hkm)⟩
    let TStarEReal : EReal := ⨆ k : ℕ, (T k : EReal)
    have hts_lt_TStar : (ts : EReal) < TStarEReal :=
      (EReal.coe_lt_coe_iff.mpr (hT_props 0).1).trans_le (le_iSup (fun k : ℕ ↦ (T k : EReal)) 0)
    have hex_idx : ∀ {t : ℝ}, (t : EReal) < TStarEReal → ∃ k : ℕ, t < T k := by
      intro t ht
      by_contra hnone
      push Not at hnone
      have hle : TStarEReal ≤ (t : EReal) :=
        iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (hnone k)
      exact ht.not_ge hle
    let idx : ℝ → ℕ := by
      classical
      exact fun t ↦ if h : ∃ k : ℕ, t < T k then Nat.find h else 0
    have hidx_lt : ∀ {t : ℝ}, (t : EReal) < TStarEReal → t < T (idx t) := by
      classical
      intro t ht
      have hex := hex_idx ht
      dsimp [idx]
      split_ifs
      exact Nat.find_spec hex
    have hX₂_agrees : ∀ (k : ℕ) {t : ℝ}, t ∈ Set.Icc ts (T k) → Xk (idx t) t = Xk k t := by
      intro k t ht
      have ht_lt_TStar : (t : EReal) < TStarEReal :=
        (EReal.coe_le_coe_iff.mpr ht.2).trans_lt
          ((EReal.coe_lt_coe_iff.mpr (hT_strictMono (Nat.lt_succ_self k))).trans_le
            (le_iSup (fun j : ℕ ↦ (T j : EReal)) (k + 1)))
      have hk_idx := hidx_lt ht_lt_TStar
      rcases le_total (idx t) k with hle | hge
      · exact hcompat hle ⟨ht.1, hk_idx.le⟩
      · exact (hcompat hge ht).symm
    let X₂raw : ℝ → StateVec := fun t ↦ Xk (idx t) t
    have hX₂_sol : ∀ t, ts ≤ t → (t : EReal) < TStarEReal →
        (0 < (X₂raw t).1 ∧ 0 < (X₂raw t).2.1 ∧ 0 < (X₂raw t).2.2 ∧
          (X₂raw t).1 + (X₂raw t).2.1 + (X₂raw t).2.2 = 1) ∧
        HasDerivWithinAt X₂raw
          (trendField m₁ m₂ ℓα δ (fun u ↦ CStar * u ^ (p + 1)) (X₂raw t)) (Set.Ici ts) t ∧
        (ts < t →
          HasDerivAt X₂raw
            (trendField m₁ m₂ ℓα δ (fun u ↦ CStar * u ^ (p + 1)) (X₂raw t)) t) := by
      intro t ht htT
      set k := idx t
      have htk : t < T k := hidx_lt htT
      have hmem_ico : t ∈ Set.Ico ts (T k) := ⟨ht, htk⟩
      have heq_t : X₂raw t = Xk k t := rfl
      have hge_ηk : η k ≤ (Xk k t).2.1 := ((hT_props k).2.2 t hmem_ico).le
      have hI_pos : 0 < (Xk k t).2.1 := (hη_pos k).trans_le hge_ηk
      have hflux_eq : postFluxTrunc CStar p (η k) (Xk k t).2.1 = CStar * (Xk k t).2.1 ^ (p + 1) :=
        by
        dsimp [postFluxTrunc]
        rw [max_eq_right hge_ηk, mul_assoc, ← Real.rpow_add_one hI_pos.ne' p]
      have hcongr : Set.EqOn X₂raw (Xk k) (Set.Ico ts (T k)) :=
        fun τ hτ ↦ hX₂_agrees k ⟨hτ.1, hτ.2.le⟩
      have hnhds_ici : Set.Ico ts (T k) ∈ 𝓝[Set.Ici ts] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici ts) (Iio_mem_nhds htk))
          fun τ hτ ↦ ⟨hτ.1, hτ.2⟩
      have hd_ici : HasDerivWithinAt X₂raw
          (trendField m₁ m₂ ℓα δ (fun u ↦ CStar * u ^ (p + 1)) (X₂raw t)) (Set.Ici ts) t := by
        have hk_d : HasDerivWithinAt (Xk k)
            (trendField m₁ m₂ ℓα δ (postFluxTrunc CStar p (η k)) (Xk k t)) (Set.Ico ts (T k)) t :=
          ((hXk_spec k).2.1 t ht).mono fun _ h ↦ h.1
        simp only [trendField_apply] at hk_d ⊢
        rw [hflux_eq, ← heq_t] at hk_d
        exact (hk_d.congr_of_mem hcongr hmem_ico).mono_of_mem_nhdsWithin hnhds_ici
      refine ⟨?_, hd_ici, fun hgt ↦ ?_⟩
      · rcases eq_or_lt_of_le ht with rfl | hgt
        · rw [heq_t, (hXk_spec k).1]
          exact ⟨hS, hI, hR, hsum⟩
        · have hi := ((hXk_spec k).2.2.2 t ht).1
          rw [heq_t]
          exact ⟨hi.1, hi.2.1, ((hXk_spec k).2.2.2 t ht).2 hgt, hi.2.2.2⟩
      · have hnhds_ioo : Set.Ioo ts (T k) ∈ 𝓝 t := Ioo_mem_nhds hgt htk
        have hk_d := (hXk_spec k).2.2.1 t hgt
        simp only [trendField_apply] at hk_d ⊢
        rw [hflux_eq, ← heq_t] at hk_d
        exact hk_d.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds_ioo fun τ hτ ↦ hcongr ⟨hτ.1.le, hτ.2⟩)
    cases hTStar_eq : TStarEReal with
    | bot => exact absurd hTStar_eq ((EReal.bot_lt_coe ts).trans hts_lt_TStar).ne'
    | top =>
      refine ⟨fun t ↦ (X₂raw t).1, fun t ↦ (X₂raw t).2.1, fun t ↦ (X₂raw t).2.2, ⊤, ?_⟩
      have hts_lt : (ts : EReal) < TStarEReal := hts_lt_TStar
      rw [hTStar_eq] at hts_lt
      have hX0' : (X₂raw ts).1 = S_ts ∧ (X₂raw ts).2.1 = I_ts ∧ (X₂raw ts).2.2 = R_ts := by
        have heq := hX₂_agrees 0 ⟨le_rfl, (hT_props 0).1.le⟩
        dsimp [X₂raw]
        rw [heq, (hXk_spec 0).1]
        exact ⟨rfl, rfl, rfl⟩
      refine ⟨hts_lt, hX0', ?_, ?_, ?_, ?_⟩
      · intro t ht _
        exact (hX₂_sol t ht (hTStar_eq ▸ EReal.coe_lt_top t)).1
      · have hd0 := (hX₂_sol ts le_rfl (hTStar_eq ▸ EReal.coe_lt_top ts)).2.1
        exact ⟨hasDerivWithinAt_fst hd0, hasDerivWithinAt_snd1 hd0, hasDerivWithinAt_snd2 hd0⟩
      · intro t ht _
        have hdt := (hX₂_sol t ht.le (hTStar_eq ▸ EReal.coe_lt_top t)).2.2 ht
        exact ⟨hasDerivAt_fst hdt, hasDerivAt_snd1 hdt, hasDerivAt_snd2 hdt⟩
      · intro T' hT'
        exact absurd hT' (EReal.coe_ne_top T').symm
    | coe Tlim =>
      have hts_lt_Tlim : ts < Tlim := by
        apply EReal.coe_lt_coe_iff.mp
        rw [← hTStar_eq]
        exact hts_lt_TStar
      have hTk_lt_Tlim : ∀ k : ℕ, T k < Tlim := by
        intro k
        apply EReal.coe_lt_coe_iff.mp
        rw [← hTStar_eq]
        exact (EReal.coe_lt_coe_iff.mpr (hT_strictMono (Nat.lt_succ_self k))).trans_le
          (le_iSup (fun j : ℕ ↦ (T j : EReal)) (k + 1))
      have hT_tendsto : Tendsto T atTop (𝓝 Tlim) := by
        have hbdd : BddAbove (Set.range T) := ⟨Tlim, by rintro _ ⟨k, rfl⟩; exact (hTk_lt_Tlim k).le⟩
        have hsup : ⨆ k, T k = Tlim := by
          apply EReal.coe_injective
          apply le_antisymm
          · exact EReal.coe_le_coe_iff.mpr (ciSup_le fun k ↦ (hTk_lt_Tlim k).le)
          · rw [← hTStar_eq]
            exact iSup_le fun k ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hbdd k)
        rw [← hsup]
        exact tendsto_atTop_ciSup hT_strictMono.monotone hbdd
      have hI_tendsto : Tendsto (fun t ↦ (X₂raw t).2.1) (𝓝[<] Tlim) (𝓝 0) := by
        have hrpow_tendsto : Tendsto (fun k ↦ (η k) ^ p) atTop atTop := by
          have hinv : Tendsto (fun k ↦ (η k)⁻¹) atTop atTop :=
            Tendsto.inv_tendsto_nhdsGT_zero
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tendsto
                (Eventually.of_forall hη_pos))
          have hpos_p : 0 < -p := neg_pos.mpr hp
          have hpow := (tendsto_rpow_atTop hpos_p).comp hinv
          refine hpow.congr fun k ↦ ?_
          rw [Function.comp_apply, Real.inv_rpow (hη_pos k).le, ← Real.rpow_neg (hη_pos k).le,
            neg_neg]
        obtain ⟨k₀, hk₀⟩ := (hrpow_tendsto.eventually_gt_atTop ((m₁ + 1) / CStar)).exists
        have hC_ηk₀ : m₁ + 1 < CStar * (η k₀) ^ p := (div_lt_iff₀' hC).mp hk₀
        have hI_ub : ∀ k ≥ k₀, ∀ t ∈ Set.Ico (T k) Tlim, (X₂raw t).2.1 ≤ η k := by
          intro k hk t ht
          by_contra hgt
          push Not at hgt
          let B : Set ℝ := Set.Icc (T k) t ∩ (fun τ ↦ (X₂raw τ).2.1) ⁻¹' Set.Iic (η k)
          have hB_cont : ContinuousOn (fun τ ↦ (X₂raw τ).2.1) (Set.Icc (T k) t) := by
            intro τ hτ
            have hτT : (τ : EReal) < TStarEReal := by
              rw [hTStar_eq]
              exact EReal.coe_lt_coe_iff.mpr (hτ.2.trans_lt ht.2)
            exact (hasDerivWithinAt_snd1
              (hX₂_sol τ ((hT_props k).1.le.trans hτ.1) hτT).2.1).continuousWithinAt.mono
              (fun _ h ↦ (hT_props k).1.le.trans h.1)
          have hB_closed : IsClosed B :=
            hB_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          have hTk_mem_B : T k ∈ B := by
            refine ⟨⟨le_rfl, ht.1⟩, ?_⟩
            have heq := congrArg (fun x : StateVec ↦ x.2.1)
              (hX₂_agrees k ⟨(hT_props k).1.le, le_rfl⟩)
            change (Xk (idx (T k)) (T k)).2.1 ≤ η k
            rw [heq, (hT_props k).2.1]
          let s₁ := sSup B
          have hs₁_mem : s₁ ∈ B := hB_closed.csSup_mem ⟨T k, hTk_mem_B⟩ ⟨t, fun _ h ↦ h.1.2⟩
          have hs₁_lt_t : s₁ < t := lt_of_le_of_ne hs₁_mem.1.2 fun h ↦ hgt.not_ge (h ▸ hs₁_mem.2)
          have hs₁_TStar : (s₁ : EReal) < TStarEReal := by
            rw [hTStar_eq]
            exact EReal.coe_lt_coe_iff.mpr (hs₁_lt_t.trans ht.2)
          have hs₁_gt_ts : ts < s₁ := (hT_props k).1.trans_le hs₁_mem.1.1
          have hsol_s₁ := hX₂_sol s₁ hs₁_gt_ts.le hs₁_TStar
          have hdI_s₁ := hasDerivAt_snd1 (hsol_s₁.2.2 hs₁_gt_ts)
          have hs₁_eq_ηk : (X₂raw s₁).2.1 = η k := by
            refine le_antisymm hs₁_mem.2 ?_
            have hlim : Tendsto (fun τ ↦ (X₂raw τ).2.1) (𝓝[>] s₁) (𝓝 ((X₂raw s₁).2.1)) :=
              hdI_s₁.continuousAt.continuousWithinAt
            refine ge_of_tendsto hlim ?_
            filter_upwards [Ioo_mem_nhdsGT hs₁_lt_t] with τ hτ
            by_contra hle
            push Not at hle
            have hτB : τ ∈ B := ⟨⟨hs₁_mem.1.1.trans hτ.1.le, hτ.2.le⟩, le_of_lt hle⟩
            exact (le_csSup ⟨t, fun _ (h : _ ∈ B) ↦ h.1.2⟩ hτB).not_gt hτ.1
          have hdI_neg : adoptionRate m₁ m₂ ℓα (X₂raw s₁).2.1 * (X₂raw s₁).2.1 * (X₂raw s₁).1 -
              CStar * (X₂raw s₁).2.1 ^ (p + 1) < 0 := by
            rw [hs₁_eq_ηk, Real.rpow_add (hη_pos k) p 1, Real.rpow_one]
            have hS_le1 : (X₂raw s₁).1 ≤ 1 := by
              linarith [hsol_s₁.1.2.1, hsol_s₁.1.2.2.1, hsol_s₁.1.2.2.2]
            have hαS : adoptionRate m₁ m₂ ℓα (η k) * (X₂raw s₁).1 ≤ m₁ := by
              calc adoptionRate m₁ m₂ ℓα (η k) * (X₂raw s₁).1
                  ≤ m₁ * 1 := mul_le_mul (adoptionRate_le hm₁.le) hS_le1 hsol_s₁.1.1.le hm₁.le
                _ = m₁ := mul_one _
            have hηk_le_ηk₀ : η k ≤ η k₀ := hη_strictAnti.antitone hk
            have hrpow_ge : (η k₀) ^ p ≤ (η k) ^ p :=
              Real.rpow_le_rpow_of_nonpos (hη_pos k) hηk_le_ηk₀ hp.le
            have hC_ηk : m₁ + 1 < CStar * (η k) ^ p :=
              hC_ηk₀.trans_le (mul_le_mul_of_nonneg_left hrpow_ge hC.le)
            nlinarith [hη_pos k]
          have hslope := hasDerivAt_iff_tendsto_slope.mp hdI_s₁
          have hev_neg : ∀ᶠ τ in 𝓝[>] s₁, (τ - s₁)⁻¹ * ((X₂raw τ).2.1 - (X₂raw s₁).2.1) < 0 :=
            (hslope.mono_left (nhdsWithin_mono s₁ fun _ h ↦ ne_of_gt h)).eventually
              (Iio_mem_nhds hdI_neg)
          obtain ⟨τ, hτ_mem, hτ_slope⟩ :=
            ((hev_neg.and (Ioo_mem_nhdsGT hs₁_lt_t)).and self_mem_nhdsWithin).exists
          have hτ_diff_neg : (X₂raw τ).2.1 - (X₂raw s₁).2.1 < 0 := by
            have hinv_pos : 0 < (τ - s₁)⁻¹ := inv_pos.mpr (sub_pos.mpr hτ_slope)
            have hprod := hτ_mem.1
            nlinarith
          have hτ_le_η : (X₂raw τ).2.1 ≤ η k := by linarith [hs₁_eq_ηk, hτ_diff_neg]
          have hτ_in_B : τ ∈ B :=
            ⟨⟨hs₁_mem.1.1.trans hτ_slope.le, hτ_mem.2.2.le⟩, hτ_le_η⟩
          exact (le_csSup ⟨t, fun _ (h : _ ∈ B) ↦ h.1.2⟩ hτ_in_B).not_gt hτ_slope
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hη_tendsto ε hε
        let k := max k₀ k₁
        have hηk_lt : η k < ε := by
          have hk := hk₁ k (le_max_right _ _)
          rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos k)] at hk
          exact hk
        filter_upwards [Ioo_mem_nhdsLT (hTk_lt_Tlim k)] with t ht
        have hlt_TStar : (t : EReal) < TStarEReal := by
          rw [hTStar_eq]
          exact EReal.coe_lt_coe_iff.mpr ht.2
        have hpos := (hX₂_sol t ((hT_props k).1.le.trans ht.1.le) hlt_TStar).1.2.1
        have hle := hI_ub k (le_max_left _ _) t ⟨ht.1.le, ht.2⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        exact hle.trans_lt hηk_lt
      let KS : ℝ := m₁ + δ + 1
      have hKS_pos : 0 < KS := by positivity
      have hS_lip : LipschitzOnWith ⟨KS, hKS_pos.le⟩ (fun t ↦ (X₂raw t).1) (Set.Ico ts Tlim) := by
        refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
        wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
        · rw [dist_comm, dist_comm t₁ t₂]
          exact this (t₁ := t₂) (t₂ := t₁) ht₂ ht₁ (le_of_not_ge h12)
        rcases eq_or_lt_of_le h12 with rfl | hlt
        · simp
        · have hsub : Set.Icc t₁ t₂ ⊆ Set.Ico ts Tlim :=
            fun τ hτ ↦ ⟨ht₁.1.trans hτ.1, hτ.2.trans_lt ht₂.2⟩
          have hcont_seg : ContinuousOn (fun τ ↦ (X₂raw τ).1) (Set.Icc t₁ t₂) := by
            intro τ hτ
            have hτT : (τ : EReal) < TStarEReal := by
              rw [hTStar_eq]
              exact EReal.coe_lt_coe_iff.mpr (hsub hτ).2
            exact (hasDerivWithinAt_fst (hX₂_sol τ (hsub hτ).1 hτT).2.1).continuousWithinAt.mono
              (fun _ (h : _ ∈ Set.Icc t₁ t₂) ↦ (hsub h).1)
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ (X₂raw τ).1)
            (fun τ ↦ rescaledSDrift m₁ m₂ ℓα δ (X₂raw τ).1 (X₂raw τ).2.1 (X₂raw τ).2.2)
            hlt hcont_seg fun τ hτ ↦ by
              have hτ_ico := hsub ⟨hτ.1.le, hτ.2.le⟩
              have hτT : (τ : EReal) < TStarEReal := by
                rw [hTStar_eq]
                exact EReal.coe_lt_coe_iff.mpr hτ_ico.2
              exact hasDerivAt_fst ((hX₂_sol τ hτ_ico.1 hτT).2.2 (ht₁.1.trans_lt hτ.1))
          have hc_ico := hsub ⟨hc.1.le, hc.2.le⟩
          have hcT : (c : EReal) < TStarEReal := by
            rw [hTStar_eq]
            exact EReal.coe_lt_coe_iff.mpr hc_ico.2
          have hsol_c := (hX₂_sol c hc_ico.1 hcT).1
          have hS_le1 : (X₂raw c).1 ≤ 1 := by linarith [hsol_c.2.1, hsol_c.2.2.1, hsol_c.2.2.2]
          have hI_le1 : (X₂raw c).2.1 ≤ 1 := by linarith [hsol_c.1, hsol_c.2.2.1, hsol_c.2.2.2]
          have hR_le1 : (X₂raw c).2.2 ≤ 1 := by linarith [hsol_c.1, hsol_c.2.1, hsol_c.2.2.2]
          have hd_bound : |rescaledSDrift m₁ m₂ ℓα δ (X₂raw c).1 (X₂raw c).2.1 (X₂raw c).2.2| ≤
            KS := by
            rw [rescaledSDrift_apply]
            have hrewrite : -adoptionRate m₁ m₂ ℓα (X₂raw c).2.1 * (X₂raw c).2.1 * (X₂raw c).1 +
                δ * (X₂raw c).2.2 =
                -(adoptionRate m₁ m₂ ℓα (X₂raw c).2.1 * (X₂raw c).2.1 * (X₂raw c).1) +
                δ * (X₂raw c).2.2 := by ring
            calc |-adoptionRate m₁ m₂ ℓα (X₂raw c).2.1 * (X₂raw c).2.1 * (X₂raw c).1 +
                    δ * (X₂raw c).2.2|
                ≤ |-(adoptionRate m₁ m₂ ℓα (X₂raw c).2.1 * (X₂raw c).2.1 * (X₂raw c).1)| +
                    |δ * (X₂raw c).2.2| := by rw [hrewrite]; exact abs_add_le _ _
              _ = adoptionRate m₁ m₂ ℓα (X₂raw c).2.1 * (X₂raw c).2.1 * (X₂raw c).1 +
                    δ * (X₂raw c).2.2 := by
                  rw [abs_neg, abs_of_pos (mul_pos (mul_pos (adoptionRate_pos hm₁) hsol_c.2.1)
                    hsol_c.1),
                    abs_of_nonneg (mul_nonneg hδ hsol_c.2.2.1.le)]
              _ ≤ m₁ * 1 * 1 + δ * 1 :=
                  add_le_add
                    (mul_le_mul (mul_le_mul (adoptionRate_le hm₁.le) hI_le1 hsol_c.2.1.le hm₁.le)
                      hS_le1 hsol_c.1.le (by positivity))
                    (mul_le_mul_of_nonneg_left hR_le1 hδ)
              _ ≤ KS := by dsimp [KS]; linarith
          have hdiff : (X₂raw t₂).1 - (X₂raw t₁).1 =
              rescaledSDrift m₁ m₂ ℓα δ (X₂raw c).1 (X₂raw c).2.1 (X₂raw c).2.2 * (t₂ - t₁) := by
            rw [hslope]
            exact (div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')).symm
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (X₂raw t₁).1, abs_sub_comm t₁,
            hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
          change |rescaledSDrift m₁ m₂ ℓα δ (X₂raw c).1 (X₂raw c).2.1 (X₂raw c).2.2| * (t₂ - t₁) ≤
            KS * (t₂ - t₁)
          exact mul_le_mul_of_nonneg_right hd_bound (sub_nonneg.mpr hlt.le)
      let seqT : ℕ → ℝ := fun n ↦ Tlim - (Tlim - ts) / (n + 2 : ℝ)
      have hseqT_mem : ∀ n, seqT n ∈ Set.Ico ts Tlim := by
        intro n
        have hpos_div : 0 < (Tlim - ts) / (n + 2 : ℝ) := by positivity
        have hle_div : (Tlim - ts) / (n + 2 : ℝ) ≤ Tlim - ts :=
          div_le_self (sub_nonneg.mpr hts_lt_Tlim.le) (by linarith)
        dsimp [seqT]
        exact ⟨by linarith, by linarith⟩
      have hseqT_tendsto : Tendsto seqT atTop (𝓝 Tlim) := by
        have h0 : Tendsto (fun n : ℕ ↦ (Tlim - ts) / (n + 2 : ℝ)) atTop (𝓝 0) := by
          have h1 := (tendsto_const_nhds (x := Tlim - ts)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
          convert h1.congr (fun n ↦ ?_) using 2
          · ring
          · simp only [Function.comp_apply]
            push_cast
            ring
        simpa [seqT] using tendsto_const_nhds.sub h0
      have hcauchy : CauchySeq (fun n ↦ (X₂raw (seqT n)).1) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseqT_tendsto (ε / (2 * KS)) (by positivity)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hlip := hS_lip.dist_le_mul (seqT m) (hseqT_mem m) (seqT n) (hseqT_mem n)
        have hdm := hN m hm
        have hdn := hN n hn
        have hdist_mn : dist (seqT m) (seqT n) < ε / KS := by
          calc dist (seqT m) (seqT n)
              ≤ dist (seqT m) Tlim + dist Tlim (seqT n) := dist_triangle _ _ _
            _ = dist (seqT m) Tlim + dist (seqT n) Tlim := by rw [dist_comm Tlim]
            _ < ε / (2 * KS) + ε / (2 * KS) := add_lt_add hdm hdn
            _ = ε / KS := by field_simp; ring
        calc dist (X₂raw (seqT m)).1 (X₂raw (seqT n)).1
            ≤ KS * dist (seqT m) (seqT n) := hlip
          _ < KS * (ε / KS) := mul_lt_mul_of_pos_left hdist_mn hKS_pos
          _ = ε := mul_div_cancel₀ _ hKS_pos.ne'
      obtain ⟨S_T, hST_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hS_tendsto : Tendsto (fun t ↦ (X₂raw t).1) (𝓝[<] Tlim) (𝓝 S_T) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hclose : ∀ᶠ t in 𝓝[<] Tlim, Tlim - t < ε / KS :=
          ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).eventually
            (Iio_mem_nhds (by linarith [div_pos hε hKS_pos] : Tlim - Tlim < ε / KS))
        filter_upwards [Ioo_mem_nhdsLT hts_lt_Tlim, hclose] with t ht hlt_eps
        have hbound : dist (X₂raw t).1 S_T ≤ KS * dist t Tlim := by
          refine le_of_tendsto_of_tendsto'
            (tendsto_const_nhds.dist hST_lim)
            ((tendsto_const_nhds.dist hseqT_tendsto).const_mul KS) fun n ↦ ?_
          exact hS_lip.dist_le_mul t ⟨ht.1.le, ht.2⟩ (seqT n) (hseqT_mem n)
        rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub] at hbound
        calc dist (X₂raw t).1 S_T ≤ KS * (Tlim - t) := hbound
          _ < KS * (ε / KS) := mul_lt_mul_of_pos_left hlt_eps hKS_pos
          _ = ε := mul_div_cancel₀ _ hKS_pos.ne'
      have hR_tendsto : Tendsto (fun t ↦ (X₂raw t).2.2) (𝓝[<] Tlim) (𝓝 (1 - S_T)) := by
        have hev : (fun t ↦ (X₂raw t).2.2) =ᶠ[𝓝[<] Tlim] fun t ↦ 1 - (X₂raw t).1 - (X₂raw t).2.1 :=
          by
          filter_upwards [Ioo_mem_nhdsLT hts_lt_Tlim] with t ht
          have hlt_TStar : (t : EReal) < TStarEReal := by
            rw [hTStar_eq]
            exact EReal.coe_lt_coe_iff.mpr ht.2
          linarith [(hX₂_sol t ht.1.le hlt_TStar).1.2.2.2]
        have hlim : Tendsto (fun t ↦ 1 - (X₂raw t).1 - (X₂raw t).2.1) (𝓝[<] Tlim)
            (𝓝 (1 - S_T - 0)) :=
          (tendsto_const_nhds.sub hS_tendsto).sub hI_tendsto
        rw [sub_zero] at hlim
        exact hlim.congr' hev.symm
      let S₂ : ℝ → ℝ := fun t ↦ if t = Tlim then S_T else (X₂raw t).1
      let I₂ : ℝ → ℝ := fun t ↦ if t = Tlim then 0 else (X₂raw t).2.1
      let R₂ : ℝ → ℝ := fun t ↦ if t = Tlim then 1 - S_T else (X₂raw t).2.2
      refine ⟨S₂, I₂, R₂, (Tlim : EReal), ?_⟩
      have hX0' : S₂ ts = S_ts ∧ I₂ ts = I_ts ∧ R₂ ts = R_ts := by
        have heq := hX₂_agrees 0 ⟨le_rfl, (hT_props 0).1.le⟩
        dsimp [S₂, I₂, R₂, X₂raw]
        rw [ite_eq_right (fun h ↦ absurd h hts_lt_Tlim.ne),
          ite_eq_right (fun h ↦ absurd h hts_lt_Tlim.ne),
          ite_eq_right (fun h ↦ absurd h hts_lt_Tlim.ne),
          heq, (hXk_spec 0).1]
        exact ⟨rfl, rfl, rfl⟩
      have hcongr_ico : ∀ t ∈ Set.Ico ts Tlim, S₂ t = (X₂raw t).1 ∧ I₂ t = (X₂raw t).2.1 ∧
          R₂ t = (X₂raw t).2.2 := fun _ ht ↦
        ⟨ite_eq_right fun h ↦ absurd h ht.2.ne,
         ite_eq_right fun h ↦ absurd h ht.2.ne,
         ite_eq_right fun h ↦ absurd h ht.2.ne⟩
      refine ⟨EReal.coe_lt_coe_iff.mpr hts_lt_Tlim, hX0', ?_, ?_, ?_, ?_⟩
      · intro t ht htT
        have ht_lt : t < Tlim := EReal.coe_lt_coe_iff.mp htT
        have hc := hcongr_ico t ⟨ht, ht_lt⟩
        rw [hc.1, hc.2.1, hc.2.2]
        exact (hX₂_sol t ht (hTStar_eq ▸ htT)).1
      · have hnhds : Set.Ico ts Tlim ∈ 𝓝[Set.Ici ts] ts :=
          Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici ts) (Iio_mem_nhds hts_lt_Tlim))
            fun _ h ↦ h
        have hd0 := (hX₂_sol ts le_rfl (hTStar_eq ▸ EReal.coe_lt_coe_iff.mpr hts_lt_Tlim)).2.1
        have hS0 := (((hasDerivWithinAt_fst hd0).mono Set.Ico_subset_Ici_self).congr_of_mem
          (fun τ hτ ↦ (hcongr_ico τ hτ).1) ⟨le_rfl, hts_lt_Tlim⟩).mono_of_mem_nhdsWithin hnhds
        have hI0 := (((hasDerivWithinAt_snd1 hd0).mono Set.Ico_subset_Ici_self).congr_of_mem
          (fun τ hτ ↦ (hcongr_ico τ hτ).2.1) ⟨le_rfl, hts_lt_Tlim⟩).mono_of_mem_nhdsWithin hnhds
        have hR0 := (((hasDerivWithinAt_snd2 hd0).mono Set.Ico_subset_Ici_self).congr_of_mem
          (fun τ hτ ↦ (hcongr_ico τ hτ).2.2) ⟨le_rfl, hts_lt_Tlim⟩).mono_of_mem_nhdsWithin hnhds
        have hc_ts := hcongr_ico ts ⟨le_rfl, hts_lt_Tlim⟩
        have hX₂_ts : X₂raw ts = (S₂ ts, I₂ ts, R₂ ts) :=
          Prod.ext hc_ts.1.symm (Prod.ext hc_ts.2.1.symm hc_ts.2.2.symm)
        rw [hX₂_ts] at hS0 hI0 hR0
        exact ⟨hS0, hI0, hR0⟩
      · intro t ht htT
        have ht_lt : t < Tlim := EReal.coe_lt_coe_iff.mp htT
        have hnhds : Set.Ioo ts Tlim ∈ 𝓝 t := Ioo_mem_nhds ht ht_lt
        have hdt := (hX₂_sol t ht.le (hTStar_eq ▸ htT)).2.2 ht
        have hSt := (hasDerivAt_fst hdt).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (hcongr_ico τ ⟨hτ.1.le, hτ.2⟩).1)
        have hIt := (hasDerivAt_snd1 hdt).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (hcongr_ico τ ⟨hτ.1.le, hτ.2⟩).2.1)
        have hRt := (hasDerivAt_snd2 hdt).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (hcongr_ico τ ⟨hτ.1.le, hτ.2⟩).2.2)
        have hc_t := hcongr_ico t ⟨ht.le, ht_lt⟩
        have hX₂_eq : X₂raw t = (S₂ t, I₂ t, R₂ t) :=
          Prod.ext hc_t.1.symm (Prod.ext hc_t.2.1.symm hc_t.2.2.symm)
        rw [hX₂_eq] at hSt hIt hRt
        exact ⟨hSt, hIt, hRt⟩
      · intro T' hT'
        obtain rfl : Tlim = T' := EReal.coe_injective hT'
        have hc_ico : ContinuousOn (fun τ ↦ (X₂raw τ).1) (Set.Ico ts Tlim) := fun τ hτ ↦
          (hasDerivWithinAt_fst (hX₂_sol τ hτ.1
            (hTStar_eq ▸ EReal.coe_lt_coe_iff.mpr hτ.2)).2.1).continuousWithinAt.mono
            fun _ h ↦ h.1
        have hcI_ico : ContinuousOn (fun τ ↦ (X₂raw τ).2.1) (Set.Ico ts Tlim) := fun τ hτ ↦
          (hasDerivWithinAt_snd1 (hX₂_sol τ hτ.1
            (hTStar_eq ▸ EReal.coe_lt_coe_iff.mpr hτ.2)).2.1).continuousWithinAt.mono
            fun _ h ↦ h.1
        have hcR_ico : ContinuousOn (fun τ ↦ (X₂raw τ).2.2) (Set.Ico ts Tlim) := fun τ hτ ↦
          (hasDerivWithinAt_snd2 (hX₂_sol τ hτ.1
            (hTStar_eq ▸ EReal.coe_lt_coe_iff.mpr hτ.2)).2.1).continuousWithinAt.mono
            fun _ h ↦ h.1
        refine ⟨hts_lt_Tlim,
          continuousOn_Icc_extend_left hts_lt_Tlim hc_ico hS_tendsto,
          continuousOn_Icc_extend_left hts_lt_Tlim hcI_ico hI_tendsto,
          continuousOn_Icc_extend_left hts_lt_Tlim hcR_ico hR_tendsto, ?_⟩
        simp [I₂]

/-! ### 5. Piecewise Gluing at `t_*` and Main Well-Posedness Theorems -/

/-- Global active-horizon existence and simplex invariance for the rescaled trend-cycle ODE
system: for every parameter tuple $p \in \mathbb{R}$, $\delta \ge 0$,
$m_1, m_2, m_3, m_4 > 0$, $\ell_\alpha, \ell_\beta \in \mathbb{R}$ and every initial state
$S_0 > 0, I_0 > 0, R_0 \ge 0$ with $S_0 + I_0 + R_0 = 1$, there exists a trajectory $(S, I, R)$
solving `IsRescaledTrendSol` on `[0, T_*)`, satisfying $(S(0), I(0), R(0)) = (S_0, I_0, R_0)$,
preserving $S(t) + I(t) + R(t) = 1$, and maintaining $S(t) > 0, I(t) > 0$ on $[0, T_*)$ and
$R(t) > 0$ on $(0, T_*)$. -/
theorem exists_isRescaledTrendSol
    {m₁ m₂ m₃ m₄ ℓα ℓβ p δ S₀ I₀ R₀ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hδ : 0 ≤ δ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR₀ : 0 ≤ R₀)
    (hsum : S₀ + I₀ + R₀ = 1) :
    ∃ S I R : ℝ → ℝ,
      IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R ∧
      (S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        0 < S t ∧ 0 < I t ∧ 0 ≤ R t ∧ S t + I t + R t = 1) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I), 0 < t → 0 < R t) := by
  obtain ⟨S₁, I₁, R₁, hinit₁, hd_ici₁, hd_ioi₁, hinv₁⟩ :=
    exists_preTransition_global_sol hm₁ hm₂ hm₃ hm₄ hδ hS₀ hI₀ hR₀ hsum
  cases htStar_eq : transitionTimeEReal I₁ ⊤ with
  | bot => exact absurd htStar_eq (transitionTimeEReal_ne_bot I₁ ⊤)
  | top =>
    have hext_top : extinctionTimeEReal I₁ = ⊤ :=
      extinctionTimeEReal_eq_top_iff.mpr fun t ht ↦ (hinv₁ t ht.le).1.2.1.ne'
    refine ⟨S₁, I₁, R₁, ?_, hinit₁, ?_, ?_⟩
    · refine IsRescaledTrendSol.mk
        ⟨(hasDerivWithinAt_fst (hd_ici₁ 0 le_rfl)).continuousWithinAt,
          (hasDerivWithinAt_snd1 (hd_ici₁ 0 le_rfl)).continuousWithinAt,
          (hasDerivWithinAt_snd2 (hd_ici₁ 0 le_rfl)).continuousWithinAt⟩ ?_ ?_ ?_ ?_
      · intro t ht
        rw [hext_top, horizonSet_top] at ht ⊢
        exact hasDerivWithinAt_fst (hd_ici₁ t ht)
      · intro t ht
        rw [hext_top, horizonSet_top] at ht ⊢
        rw [htStar_eq, rejectionRate_top]
        exact hasDerivWithinAt_snd1 (hd_ici₁ t ht)
      · intro t ht
        rw [hext_top, horizonSet_top] at ht ⊢
        rw [htStar_eq, rejectionRate_top]
        exact hasDerivWithinAt_snd2 (hd_ici₁ t ht)
      · intro T _ hT
        rw [hext_top] at hT
        exact absurd hT (EReal.coe_ne_top T).symm
    · intro t ht
      rw [hext_top, horizonSet_top] at ht
      exact (hinv₁ t ht).1
    · intro t ht hpos
      rw [hext_top, horizonSet_top] at ht
      exact (hinv₁ t ht).2 hpos
  | coe ts =>
    have hts_nonneg : 0 ≤ ts := by
      apply EReal.coe_nonneg.mp
      rw [← htStar_eq]
      exact nonneg_transitionTimeEReal I₁ ⊤
    rcases eq_or_lt_of_le hts_nonneg with rfl | hts_pos
    · have heq_zero :=
      equilibrium_of_transitionTimeEReal_eq_zero hm₁ hI₀ hinit₁ hd_ici₁ hd_ioi₁ htStar_eq
      have hd1 : -adoptionRate m₁ m₂ ℓα I₀ * I₀ * S₀ + δ * R₀ = 0 := congrArg Prod.fst heq_zero
      have hd2 : adoptionRate m₁ m₂ ℓα I₀ * I₀ * S₀ - preFlux m₃ m₄ ℓβ I₀ = 0 :=
        congrArg (fun x : StateVec ↦ x.2.1) heq_zero
      have hd3 : preFlux m₃ m₄ ℓβ I₀ - δ * R₀ = 0 :=
        congrArg (fun x : StateVec ↦ x.2.2) heq_zero
      have hR₀_pos : 0 < R₀ := by
        have hprod : 0 < δ * R₀ := by
          have hpf : 0 < preFlux m₃ m₄ ℓβ I₀ := mul_pos (preRejectionRate_pos hm₃) hI₀
          linarith
        exact (mul_pos_iff.mp hprod).resolve_right (fun h ↦ hδ.not_gt h.1) |>.2
      let Sc : ℝ → ℝ := fun _ ↦ S₀
      let Ic : ℝ → ℝ := fun _ ↦ I₀
      let Rc : ℝ → ℝ := fun _ ↦ R₀
      have hext_top : extinctionTimeEReal Ic = ⊤ :=
        extinctionTimeEReal_eq_top_iff.mpr fun _ _ ↦ hI₀.ne'
      have htrans_zero : transitionTimeEReal Ic (extinctionTimeEReal Ic) = ((0 : ℝ) : EReal) := by
        rw [hext_top]
        refine le_antisymm ?_ (nonneg_transitionTimeEReal Ic ⊤)
        by_contra hlt
        push Not at hlt
        obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < transitionTimeEReal Ic ⊤ := by
          cases htr : transitionTimeEReal Ic ⊤ with
          | bot => exact absurd htr (transitionTimeEReal_ne_bot Ic ⊤)
          | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
          | coe r =>
            rw [htr] at hlt
            have hr : 0 < r := EReal.coe_lt_coe_iff.mp hlt
            exact ⟨r / 2, half_pos hr, EReal.coe_lt_coe_iff.mpr (half_lt_self hr)⟩
        have hmem : ε ∈ transitionSetOn Ic ⊤ := by
          simp [Ic, transitionSetOn_top, hε_pos]
        exact hε_lt.not_ge (sInf_le ⟨ε, hmem, rfl⟩)
      refine ⟨Sc, Ic, Rc, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
      · refine IsRescaledTrendSol.mk
          ⟨continuousWithinAt_const, continuousWithinAt_const, continuousWithinAt_const⟩ ?_ ?_ ?_ ?_
        · intro t ht
          rw [hext_top, horizonSet_top] at ht ⊢
          rw [rescaledSDrift_apply, hd1]
          exact hasDerivWithinAt_const t (Set.Ici 0) S₀
        · intro t ht
          rw [htrans_zero, rescaledIDrift_apply]
          rw [hext_top, horizonSet_top] at ht ⊢
          rcases eq_or_lt_of_le ht with rfl | hgt
          · rw [rejectionRate_coe_self]
            have h0 : adoptionRate m₁ m₂ ℓα I₀ * I₀ * S₀ - preRejectionRate m₃ m₄ ℓβ I₀ * I₀ = 0 :=
              hd2
            rw [h0]
            exact hasDerivWithinAt_const 0 (Set.Ici 0) I₀
          · rw [rejectionRate_mul_of_gt_coe hgt hI₀, transitionConst_mul_rpow_add_one hI₀]
            have h0 : adoptionRate m₁ m₂ ℓα I₀ * I₀ * S₀ - preRejectionRate m₃ m₄ ℓβ I₀ * I₀ = 0 :=
              hd2
            rw [h0]
            exact hasDerivWithinAt_const t (Set.Ici 0) I₀
        · intro t ht
          rw [htrans_zero, rescaledRDrift_apply]
          rw [hext_top, horizonSet_top] at ht ⊢
          rcases eq_or_lt_of_le ht with rfl | hgt
          · rw [rejectionRate_coe_self]
            have h0 : preRejectionRate m₃ m₄ ℓβ I₀ * I₀ - δ * R₀ = 0 := hd3
            rw [h0]
            exact hasDerivWithinAt_const 0 (Set.Ici 0) R₀
          · rw [rejectionRate_mul_of_gt_coe hgt hI₀, transitionConst_mul_rpow_add_one hI₀]
            have h0 : preRejectionRate m₃ m₄ ℓβ I₀ * I₀ - δ * R₀ = 0 := hd3
            rw [h0]
            exact hasDerivWithinAt_const t (Set.Ici 0) R₀
        · intro T _ hT
          rw [hext_top] at hT
          exact absurd hT (EReal.coe_ne_top T).symm
      · intro _ _
        exact ⟨hS₀, hI₀, hR₀, hsum⟩
      · intro _ _ _
        exact hR₀_pos
    · have hinv_ts := hinv₁ ts hts_pos.le
      set S_ts := S₁ ts
      set I_ts := I₁ ts
      set R_ts := R₁ ts
      have hR_ts_pos : 0 < R_ts := hinv_ts.2 hts_pos
      set CStar := transitionConst m₃ m₄ ℓβ p I_ts
      have hC_pos : 0 < CStar := transitionConst_pos hm₃ hinv_ts.1.2.1
      have hex_post : ∃ S₂ I₂ R₂ : ℝ → ℝ, ∃ T₂ : EReal,
          IsPostTransitionSol m₁ m₂ ℓα p δ ts S_ts I_ts R_ts CStar S₂ I₂ R₂ T₂ := by
        rcases le_or_gt 0 p with hp | hp
        · exact exists_postTransition_sol_of_nonneg hm₁ hm₂ hδ hp
            hinv_ts.1.1 hinv_ts.1.2.1 hR_ts_pos hinv_ts.1.2.2.2 hC_pos
        · exact exists_postTransition_sol_of_neg hm₁ hm₂ hδ hp
            hinv_ts.1.1 hinv_ts.1.2.1 hR_ts_pos hinv_ts.1.2.2.2 hC_pos
      obtain ⟨S₂, I₂, R₂, T₂, hts_lt_T₂, hinit₂, hinv₂, hd_ts₂, hd_ioo₂, hterm₂⟩ := hex_post
      let S : ℝ → ℝ := fun t ↦ if t ≤ ts then S₁ t else S₂ t
      let I : ℝ → ℝ := fun t ↦ if t ≤ ts then I₁ t else I₂ t
      let R : ℝ → ℝ := fun t ↦ if t ≤ ts then R₁ t else R₂ t
      have h_le_eq : ∀ t ≤ ts, S t = S₁ t ∧ I t = I₁ t ∧ R t = R₁ t := fun t ht ↦
        ⟨ite_eq_left_iff.mpr fun h ↦ absurd ht h,
         ite_eq_left_iff.mpr fun h ↦ absurd ht h,
         ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩
      have h_ge_eq : ∀ t ≥ ts, S t = S₂ t ∧ I t = I₂ t ∧ R t = R₂ t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hgt
        · simp [S, I, R, hinit₂.1, hinit₂.2.1, hinit₂.2.2, S_ts, I_ts, R_ts]
        · exact ⟨ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
            ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
            ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge⟩
      have hext_eq_T₂ : extinctionTimeEReal I = T₂ := by
        cases hT₂_eq : T₂ with
        | bot => exact absurd hT₂_eq ((EReal.bot_lt_coe ts).trans hts_lt_T₂).ne'
        | top =>
          refine extinctionTimeEReal_eq_top_iff.mpr fun t ht ↦ ?_
          rcases le_or_gt t ts with hle | hgt
          · rw [(h_le_eq t hle).2.1]
            exact (hinv₁ t ht.le).1.2.1.ne'
          · rw [(h_ge_eq t hgt.le).2.1]
            exact (hinv₂ t hgt.le (hT₂_eq ▸ EReal.coe_lt_top t)).2.1.ne'
        | coe T =>
          have hts_lt_T : ts < T := by
            apply EReal.coe_lt_coe_iff.mp
            rw [← hT₂_eq]
            exact hts_lt_T₂
          obtain ⟨_, _, _, _, hIT₂⟩ := hterm₂ T hT₂_eq
          refine (extinctionTimeEReal_eq_coe_of_isLeast (hts_pos.trans hts_lt_T) ?_ ?_).1
          · rw [(h_ge_eq T hts_lt_T.le).2.1, hIT₂]
          · intro t ht
            rcases le_or_gt t ts with hle | hgt
            · rw [(h_le_eq t hle).2.1]
              exact (hinv₁ t ht.1.le).1.2.1.ne'
            · rw [(h_ge_eq t hgt.le).2.1]
              exact (hinv₂ t hgt.le (hT₂_eq ▸ EReal.coe_lt_coe_iff.mpr ht.2)).2.1.ne'
      have htrans_eq_ts : transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal) := by
        have hts_lt_ext : (ts : EReal) < extinctionTimeEReal I := hext_eq_T₂ ▸ hts_lt_T₂
        have hd_ts_zero : deriv I ts = 0 := by
          have hdI₁_cont : ContinuousAt (deriv I₁) ts := by
            have hev : deriv I₁ =ᶠ[𝓝 ts] fun τ ↦
                (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ τ, I₁ τ, R₁ τ)).2.1 :=
              Filter.eventuallyEq_of_mem (Ioi_mem_nhds hts_pos) fun τ hτ ↦
                (hasDerivAt_snd1 (hd_ioi₁ τ hτ)).deriv
            have hcont_rhs : ContinuousAt (fun τ ↦
                (trendField m₁ m₂ ℓα δ (preFlux m₃ m₄ ℓβ) (S₁ τ, I₁ τ, R₁ τ)).2.1) ts := by
              simp only [trendField_apply, preFlux_apply]
              have hS₁_c := (hasDerivAt_fst (hd_ioi₁ ts hts_pos)).continuousAt
              have hI₁_c := (hasDerivAt_snd1 (hd_ioi₁ ts hts_pos)).continuousAt
              have hα_c := (continuous_adoptionRate m₁ m₂ ℓα).continuousAt.comp hI₁_c
              have hβ_c := (continuous_preRejectionRate m₃ m₄ ℓβ).continuousAt.comp hI₁_c
              exact ((hα_c.mul hI₁_c).mul hS₁_c).sub (hβ_c.mul hI₁_c)
            exact hcont_rhs.congr hev.symm
          have hdI₁_ts : deriv I₁ ts = 0 :=
            deriv_eq_zero_at_transitionTime htStar_eq hdI₁_cont
          have hleft : HasDerivWithinAt I 0 (Set.Iic ts) ts := by
            have hd := hasDerivAt_snd1 (hd_ioi₁ ts hts_pos)
            have hval := hd.deriv
            rw [hdI₁_ts] at hval
            rw [← hval] at hd
            exact (hd.hasDerivWithinAt (s := Set.Iic ts)).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ).2.1) le_rfl
          have hright : HasDerivWithinAt I 0 (Set.Ici ts) ts := by
            have hd := hd_ts₂.2.1.congr_of_mem (fun τ hτ ↦ (h_ge_eq τ hτ).2.1) le_rfl
            have hval_eq : adoptionRate m₁ m₂ ℓα (I₂ ts) * I₂ ts * S₂ ts -
                CStar * (I₂ ts) ^ (p + 1) = 0 := by
              rw [hinit₂.1, hinit₂.2.1]
              dsimp [CStar]
              rw [transitionConst_mul_rpow_add_one hinv_ts.1.2.1]
              have hdI₁_val := (hasDerivAt_snd1 (hd_ioi₁ ts hts_pos)).deriv
              rw [hdI₁_ts] at hdI₁_val
              simp only [trendField_apply, preFlux_apply] at hdI₁_val
              exact hdI₁_val.symm
            rwa [hval_eq] at hd
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact (hasDerivWithinAt_univ.mp hunion).deriv
        refine (transitionTimeEReal_eq_coe_of_isLeast hts_pos hts_lt_ext hd_ts_zero ?_).1
        intro t ht
        have hev : I =ᶠ[𝓝 t] I₁ :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ (h_le_eq τ hτ.2.le).2.1
        rw [hev.deriv_eq]
        exact deriv_ne_zero_of_lt_transitionTimeEReal ht.1 (EReal.coe_lt_top t)
          (htStar_eq ▸ EReal.coe_lt_coe_iff.mpr ht.2)
      refine ⟨S, I, R, ?_, ?_, ?_, ?_⟩
      · refine IsRescaledTrendSol.mk ?_ ?_ ?_ ?_ ?_
        · have hnhds : Set.Ico 0 ts ∈ 𝓝[Set.Ici 0] 0 :=
            Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hts_pos))
              fun _ h ↦ ⟨h.1, h.2⟩
          refine ⟨?_, ?_, ?_⟩
          · exact ((hasDerivWithinAt_fst (hd_ici₁ 0
            le_rfl)).continuousWithinAt.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (h_le_eq τ hτ.2.le).1)
              (h_le_eq 0 hts_pos.le).1)
          · exact ((hasDerivWithinAt_snd1 (hd_ici₁ 0
            le_rfl)).continuousWithinAt.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (h_le_eq τ hτ.2.le).2.1)
              (h_le_eq 0 hts_pos.le).2.1)
          · exact ((hasDerivWithinAt_snd2 (hd_ici₁ 0
            le_rfl)).continuousWithinAt.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ hτ ↦ (h_le_eq τ hτ.2.le).2.2)
              (h_le_eq 0 hts_pos.le).2.2)
        · intro t ht
          rcases lt_trichotomy t ts with hlt | h_eq | hgt
          · have hnhds : Set.Ico 0 ts ∈ 𝓝[horizonSet (extinctionTimeEReal I)] t :=
              Filter.mem_of_superset
                (inter_mem_nhdsWithin (horizonSet (extinctionTimeEReal I)) (Iio_mem_nhds hlt))
                fun _ h ↦ ⟨h.1.1, h.2⟩
            have hd :=
              ((hasDerivWithinAt_fst (hd_ici₁ t ht.1)).mono Set.Ico_subset_Ici_self).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ.2.le).1) ⟨ht.1, hlt⟩
            rw [← (h_le_eq t hlt.le).1, ← (h_le_eq t hlt.le).2.1, ← (h_le_eq t hlt.le).2.2] at hd
            exact hd.mono_of_mem_nhdsWithin hnhds
          · rw [h_eq]
            have hleft :=
              ((hasDerivAt_fst (hd_ioi₁ ts hts_pos)).hasDerivWithinAt (s :=
                Set.Iic ts)).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ).1) le_rfl
            have hright := hd_ts₂.1.congr_of_mem (fun τ hτ ↦ (h_ge_eq τ hτ).1) le_rfl
            rw [← (h_le_eq ts le_rfl).1, ← (h_le_eq ts le_rfl).2.1,
              ← (h_le_eq ts le_rfl).2.2] at hleft
            rw [← (h_ge_eq ts le_rfl).1, ← (h_ge_eq ts le_rfl).2.1,
              ← (h_ge_eq ts le_rfl).2.2] at hright
            have hunion := hleft.union hright
            rw [Set.Iic_union_Ici] at hunion
            exact (hasDerivWithinAt_univ.mp hunion).hasDerivWithinAt
          · have htT₂ : (t : EReal) < T₂ := hext_eq_T₂ ▸ ht.2
            have hnhds : Set.Ioi ts ∈ 𝓝 t := Ioi_mem_nhds hgt
            have hd := (hd_ioo₂ t hgt htT₂).1.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ (hτ : ts < τ) ↦ (h_ge_eq τ hτ.le).1)
            rw [← (h_ge_eq t hgt.le).1, ← (h_ge_eq t hgt.le).2.1,
              ← (h_ge_eq t hgt.le).2.2] at hd
            exact hd.hasDerivWithinAt
        · intro t ht
          rw [htrans_eq_ts]
          rcases lt_trichotomy t ts with hlt | h_eq | hgt
          · have hnhds : Set.Ico 0 ts ∈ 𝓝[horizonSet (extinctionTimeEReal I)] t :=
              Filter.mem_of_superset
                (inter_mem_nhdsWithin (horizonSet (extinctionTimeEReal I)) (Iio_mem_nhds hlt))
                fun _ h ↦ ⟨h.1.1, h.2⟩
            have hd :=
              ((hasDerivWithinAt_snd1 (hd_ici₁ t ht.1)).mono Set.Ico_subset_Ici_self).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ.2.le).2.1) ⟨ht.1, hlt⟩
            simp only [trendField_apply, preFlux_apply] at hd
            rw [← (h_le_eq t hlt.le).1, ← (h_le_eq t hlt.le).2.1,
              ← rejectionRate_of_le_coe hlt.le (m₃ := m₃) (m₄ := m₄) (ℓβ := ℓβ) (p := p) (x := I),
              ← rescaledIDrift_apply] at hd
            exact hd.mono_of_mem_nhdsWithin hnhds
          · rw [h_eq]
            have hleft :=
              ((hasDerivAt_snd1 (hd_ioi₁ ts hts_pos)).hasDerivWithinAt (s :=
                Set.Iic ts)).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ).2.1) le_rfl
            have hright := hd_ts₂.2.1.congr_of_mem (fun τ hτ ↦ (h_ge_eq τ hτ).2.1) le_rfl
            simp only [trendField_apply, preFlux_apply] at hleft
            rw [← (h_le_eq ts le_rfl).1, ← (h_le_eq ts le_rfl).2.1,
              ← rejectionRate_coe_self m₃ m₄ ℓβ p I ts, ← rescaledIDrift_apply] at hleft
            have hval_r : adoptionRate m₁ m₂ ℓα (I₂ ts) * I₂ ts * S₂ ts -
                CStar * (I₂ ts) ^ (p + 1) =
                rescaledIDrift m₁ m₂ ℓα (rejectionRate m₃ m₄ ℓβ p I (ts : EReal) ts)
                  (S ts) (I ts) := by
              rw [hinit₂.1, hinit₂.2.1, rejectionRate_coe_self, rescaledIDrift_apply,
                (h_le_eq ts le_rfl).1, (h_le_eq ts le_rfl).2.1]
              dsimp [CStar, S_ts, I_ts]
              rw [transitionConst_mul_rpow_add_one hinv_ts.1.2.1]
            rw [hval_r] at hright
            have hunion := hleft.union hright
            rw [Set.Iic_union_Ici] at hunion
            exact (hasDerivWithinAt_univ.mp hunion).hasDerivWithinAt
          · have htT₂ : (t : EReal) < T₂ := hext_eq_T₂ ▸ ht.2
            have hnhds : Set.Ioi ts ∈ 𝓝 t := Ioi_mem_nhds hgt
            have hd := (hd_ioo₂ t hgt htT₂).2.1.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ (hτ : ts < τ) ↦ (h_ge_eq τ hτ.le).2.1)
            have hIt_pos : 0 < I t := by
              rw [(h_ge_eq t hgt.le).2.1]
              exact (hinv₂ t hgt.le htT₂).2.1
            have hval_r : adoptionRate m₁ m₂ ℓα (I₂ t) * I₂ t * S₂ t -
                CStar * (I₂ t) ^ (p + 1) =
                rescaledIDrift m₁ m₂ ℓα (rejectionRate m₃ m₄ ℓβ p I (ts : EReal) t)
                  (S t) (I t) := by
              rw [rescaledIDrift_apply, rejectionRate_mul_of_gt_coe hgt hIt_pos,
                (h_ge_eq t hgt.le).1, (h_ge_eq t hgt.le).2.1, (h_le_eq ts le_rfl).2.1]
            rw [hval_r] at hd
            exact hd.hasDerivWithinAt
        · intro t ht
          rw [htrans_eq_ts]
          rcases lt_trichotomy t ts with hlt | h_eq | hgt
          · have hnhds : Set.Ico 0 ts ∈ 𝓝[horizonSet (extinctionTimeEReal I)] t :=
              Filter.mem_of_superset
                (inter_mem_nhdsWithin (horizonSet (extinctionTimeEReal I)) (Iio_mem_nhds hlt))
                fun _ h ↦ ⟨h.1.1, h.2⟩
            have hd :=
              ((hasDerivWithinAt_snd2 (hd_ici₁ t ht.1)).mono Set.Ico_subset_Ici_self).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ.2.le).2.2) ⟨ht.1, hlt⟩
            simp only [trendField_apply, preFlux_apply] at hd
            rw [← (h_le_eq t hlt.le).2.1, ← (h_le_eq t hlt.le).2.2,
              ← rejectionRate_of_le_coe hlt.le (m₃ := m₃) (m₄ := m₄) (ℓβ := ℓβ) (p := p) (x := I),
              ← rescaledRDrift_apply] at hd
            exact hd.mono_of_mem_nhdsWithin hnhds
          · rw [h_eq]
            have hleft :=
              ((hasDerivAt_snd2 (hd_ioi₁ ts hts_pos)).hasDerivWithinAt (s :=
                Set.Iic ts)).congr_of_mem
              (fun τ hτ ↦ (h_le_eq τ hτ).2.2) le_rfl
            have hright := hd_ts₂.2.2.congr_of_mem (fun τ hτ ↦ (h_ge_eq τ hτ).2.2) le_rfl
            simp only [trendField_apply, preFlux_apply] at hleft
            rw [← (h_le_eq ts le_rfl).2.1, ← (h_le_eq ts le_rfl).2.2,
              ← rejectionRate_coe_self m₃ m₄ ℓβ p I ts, ← rescaledRDrift_apply] at hleft
            have hval_r : CStar * (I₂ ts) ^ (p + 1) - δ * R₂ ts =
                rescaledRDrift δ (rejectionRate m₃ m₄ ℓβ p I (ts : EReal) ts)
                  (I ts) (R ts) := by
              rw [hinit₂.2.1, hinit₂.2.2, rejectionRate_coe_self, rescaledRDrift_apply,
                (h_le_eq ts le_rfl).2.1, (h_le_eq ts le_rfl).2.2]
              dsimp [CStar, I_ts, R_ts]
              rw [transitionConst_mul_rpow_add_one hinv_ts.1.2.1]
            rw [hval_r] at hright
            have hunion := hleft.union hright
            rw [Set.Iic_union_Ici] at hunion
            exact (hasDerivWithinAt_univ.mp hunion).hasDerivWithinAt
          · have htT₂ : (t : EReal) < T₂ := hext_eq_T₂ ▸ ht.2
            have hnhds : Set.Ioi ts ∈ 𝓝 t := Ioi_mem_nhds hgt
            have hd := (hd_ioo₂ t hgt htT₂).2.2.congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem hnhds fun τ (hτ : ts < τ) ↦ (h_ge_eq τ hτ.le).2.2)
            have hIt_pos : 0 < I t := by
              rw [(h_ge_eq t hgt.le).2.1]
              exact (hinv₂ t hgt.le htT₂).2.1
            have hval_r : CStar * (I₂ t) ^ (p + 1) - δ * R₂ t =
                rescaledRDrift δ (rejectionRate m₃ m₄ ℓβ p I (ts : EReal) t)
                  (I t) (R t) := by
              rw [rescaledRDrift_apply, rejectionRate_mul_of_gt_coe hgt hIt_pos,
                (h_ge_eq t hgt.le).2.1, (h_ge_eq t hgt.le).2.2, (h_le_eq ts le_rfl).2.1]
            rw [hval_r] at hd
            exact hd.hasDerivWithinAt
        · intro T _ hT
          rw [hext_eq_T₂] at hT
          obtain ⟨hts_lt_T, hcS₂, hcI₂, hcR₂, hIT₂⟩ := hterm₂ T hT
          have hseg : Set.Icc 0 T = Set.Icc 0 ts ∪ Set.Icc ts T :=
            (Set.Icc_union_Icc_eq_Icc hts_pos.le hts_lt_T.le).symm
          have hcS₁ : ContinuousOn S (Set.Icc 0 ts) :=
            ContinuousOn.congr
              (fun t (ht : t ∈
                Set.Icc 0 ts) ↦ (hasDerivWithinAt_fst (hd_ici₁ t ht.1)).continuousWithinAt.mono
                fun _ (h : _ ∈ Set.Icc 0 ts) ↦ h.1)
              (fun t (ht : t ∈ Set.Icc 0 ts) ↦ (h_le_eq t ht.2).1)
          have hcI₁ : ContinuousOn I (Set.Icc 0 ts) :=
            ContinuousOn.congr
              (fun t (ht : t ∈
                Set.Icc 0 ts) ↦ (hasDerivWithinAt_snd1 (hd_ici₁ t ht.1)).continuousWithinAt.mono
                fun _ (h : _ ∈ Set.Icc 0 ts) ↦ h.1)
              (fun t (ht : t ∈ Set.Icc 0 ts) ↦ (h_le_eq t ht.2).2.1)
          have hcR₁ : ContinuousOn R (Set.Icc 0 ts) :=
            ContinuousOn.congr
              (fun t (ht : t ∈
                Set.Icc 0 ts) ↦ (hasDerivWithinAt_snd2 (hd_ici₁ t ht.1)).continuousWithinAt.mono
                fun _ (h : _ ∈ Set.Icc 0 ts) ↦ h.1)
              (fun t (ht : t ∈ Set.Icc 0 ts) ↦ (h_le_eq t ht.2).2.2)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hseg]
            exact hcS₁.union_of_isClosed (hcS₂.congr fun t ht ↦ (h_ge_eq t ht.1).1)
              isClosed_Icc isClosed_Icc
          · rw [hseg]
            exact hcI₁.union_of_isClosed (hcI₂.congr fun t ht ↦ (h_ge_eq t ht.1).2.1)
              isClosed_Icc isClosed_Icc
          · rw [hseg]
            exact hcR₁.union_of_isClosed (hcR₂.congr fun t ht ↦ (h_ge_eq t ht.1).2.2)
              isClosed_Icc isClosed_Icc
          · rw [(h_ge_eq T hts_lt_T.le).2.1, hIT₂]
      · refine ⟨?_, ?_, ?_⟩
        · rw [(h_le_eq 0 hts_pos.le).1, hinit₁.1]
        · rw [(h_le_eq 0 hts_pos.le).2.1, hinit₁.2.1]
        · rw [(h_le_eq 0 hts_pos.le).2.2, hinit₁.2.2]
      · intro t ht
        rcases le_or_gt t ts with hle | hgt
        · rw [(h_le_eq t hle).1, (h_le_eq t hle).2.1, (h_le_eq t hle).2.2]
          exact (hinv₁ t ht.1).1
        · rw [(h_ge_eq t hgt.le).1, (h_ge_eq t hgt.le).2.1, (h_ge_eq t hgt.le).2.2]
          have hi := hinv₂ t hgt.le (hext_eq_T₂ ▸ ht.2)
          exact ⟨hi.1, hi.2.1, hi.2.2.1.le, hi.2.2.2⟩
      · intro t ht hpos
        rcases le_or_gt t ts with hle | hgt
        · rw [(h_le_eq t hle).2.2]
          exact (hinv₁ t ht.1).2 hpos
        · rw [(h_ge_eq t hgt.le).2.2]
          exact (hinv₂ t hgt.le (hext_eq_T₂ ▸ ht.2)).2.2.1

/-- Global active-horizon existence and positivity for the unscaled population-$N$ trend-cycle
system for any $0 < N$ and initial compartments
$S_0 > 0, I_0 > 0, R_0 \ge 0$ with $S_0 + I_0 + R_0 = N$. -/
theorem exists_isUnscaledTrendSol
    {N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S₀ I₀ R₀ : ℝ}
    (hN : 0 < N) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hδ : 0 ≤ δ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hR₀ : 0 ≤ R₀)
    (hsum : S₀ + I₀ + R₀ = N) :
    ∃ S I R : ℝ → ℝ,
      IsUnscaledTrendSol N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R ∧
      (S 0 = S₀ ∧ I 0 = I₀ ∧ R 0 = R₀) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        0 < S t ∧ 0 < I t ∧ 0 ≤ R t ∧ S t + I t + R t = N) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I), 0 < t → 0 < R t) := by
  have hN0 : N ≠ 0 := hN.ne'
  have hsum_scaled : S₀ / N + I₀ / N + R₀ / N = 1 := by
    calc S₀ / N + I₀ / N + R₀ / N = (S₀ + I₀ + R₀) / N := by ring
      _ = N / N := by rw [hsum]
      _ = 1 := div_self hN0
  obtain ⟨s, i, r, hsol, hinit, hinv, hRpos⟩ :=
    exists_isRescaledTrendSol hm₁ hm₂ hm₃ hm₄ hδ (div_pos hS₀ hN) (div_pos hI₀ hN)
      (div_nonneg hR₀ hN.le) hsum_scaled
  refine ⟨fun t ↦ N * s t, fun t ↦ N * i t, fun t ↦ N * r t, ?_, ?_, ?_, ?_⟩
  · rw [isUnscaledTrendSol_iff_isRescaledTrendSol hN]
    have hS_eq : (fun t ↦ N * s t / N) = s := by ext t; exact mul_div_cancel_left₀ _ hN0
    have hI_eq : (fun t ↦ N * i t / N) = i := by ext t; exact mul_div_cancel_left₀ _ hN0
    have hR_eq : (fun t ↦ N * r t / N) = r := by ext t; exact mul_div_cancel_left₀ _ hN0
    rwa [hS_eq, hI_eq, hR_eq]
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [hinit.1]; exact mul_div_cancel₀ _ hN0
    · dsimp only; rw [hinit.2.1]; exact mul_div_cancel₀ _ hN0
    · dsimp only; rw [hinit.2.2]; exact mul_div_cancel₀ _ hN0
  · intro t ht
    have hext : extinctionTimeEReal (fun τ ↦ N * i τ) = extinctionTimeEReal i := by
      have hdiv := extinctionTimeEReal_div_const (I := fun τ ↦ N * i τ) hN0
      have hfun : (fun τ ↦ N * i τ / N) = i := by ext τ; exact mul_div_cancel_left₀ _ hN0
      rw [hfun] at hdiv
      exact hdiv.symm
    rw [hext] at ht
    obtain ⟨hS, hI, hR, htot⟩ := hinv t ht
    refine ⟨mul_pos hN hS, mul_pos hN hI, mul_nonneg hN.le hR, ?_⟩
    calc N * s t + N * i t + N * r t = N * (s t + i t + r t) := by ring
      _ = N * 1 := by rw [htot]
      _ = N := mul_one N
  · intro t ht hpos
    have hext : extinctionTimeEReal (fun τ ↦ N * i τ) = extinctionTimeEReal i := by
      have hdiv := extinctionTimeEReal_div_const (I := fun τ ↦ N * i τ) hN0
      have hfun : (fun τ ↦ N * i τ / N) = i := by ext τ; exact mul_div_cancel_left₀ _ hN0
      rw [hfun] at hdiv
      exact hdiv.symm
    rw [hext] at ht
    exact mul_pos hN (hRpos t ht hpos)

end Papers.arxiv_2304_10225
