module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2306_09041.Foundations

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global Forward Well-Posedness and Simplex Invariance

Global forward existence, uniqueness, and positive invariance of $\Delta_2$ and $\Delta_2^\circ$
for the 3D language-competition ODE $\dot x = \mathrm{vecField}\, p\, x$ of Kariyapperuma and
De Silva (`arXiv:2306.09041v1`, Sections 3.3 and 4):

1. **Regularity and simplex geometry**: `contDiff_vecField`, `locallyLipschitz_vecField`,
   `isCompact_simplex`, and `convex_simplex`.
2. **Conservation and positive invariance**: `localSol_sum_one`, `localSol_mem_simplex`,
   `localSol_mem_openSimplex`, `globalSol_sum_one`, `globalSol_mem_simplex`,
   `globalSol_mem_openSimplex`, `isPositivelyInvariant_openSimplex`, and
   `isPositivelyInvariant_simplex`.
3. **Global forward well-posedness on $\Delta_2^\circ$**:
   `existsUnique_globalForwardODESol_openSimplex` and `exists_globalForwardODESol_openSimplex`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Sections 3.3 & 4:
  Eqs. (11)–(13) (`\eqref{ref:model_eq_1}`–`\eqref{ref:model_eq_2}`) and Section 4 (line 326).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

section WellPosednessHelpers

private lemma continuousOn_coord_wp {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ContinuousOn x D) (i : Fin n) : ContinuousOn (fun t ↦ x t i) D :=
  (continuous_apply i).comp_continuousOn hx

private lemma hasDerivWithinAt_coord_wp {n : ℕ} {D : Set ℝ} {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {t : ℝ} (hx : HasDerivWithinAt x v D t) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) D t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hx

private lemma abs_rpow_le_mul_abs {u y R : ℝ} (hu : |u| ≤ R) (hy : 1 ≤ y) :
    |u ^ y| ≤ R ^ (y - 1) * |u| := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 ≤ y - 1 := by linarith
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have habs_pos : 0 < |u| := abs_pos.mpr hneg.ne
    have hpow : |u ^ y| ≤ |u| ^ y := by
      rw [Real.rpow_def_of_neg hneg, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.log_neg_eq_log u,
        ← abs_of_neg hneg, ← Real.rpow_def_of_pos habs_pos]
      exact mul_le_of_le_one_right (Real.rpow_nonneg habs_pos.le _) (Real.abs_cos_le_one _)
    have hsplit : |u| ^ y = |u| ^ (y - 1) * |u| := by
      conv_lhs => rw [← sub_add_cancel y 1]
      exact Real.rpow_add_one habs_pos.ne' (y - 1)
    exact hpow.trans
      (hsplit ▸ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow habs_pos.le hu hy1) habs_pos.le)
  · simp [Real.zero_rpow hy0.ne']
  · have habs : |u| = u := abs_of_pos hpos
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos y), habs]
    have hsplit : u ^ y = u ^ (y - 1) * u := by
      conv_lhs => rw [← sub_add_cancel y 1]
      exact Real.rpow_add_one hpos.ne' (y - 1)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le (habs ▸ hu) hy1) hpos.le

private lemma abs_rpow_le_of_le {u y R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (hy : 1 ≤ y) :
    |u ^ y| ≤ R ^ y := by
  have hR0 : 0 < R := by linarith
  have hsplit : R ^ y = R ^ (y - 1) * R := by
    conv_lhs => rw [← sub_add_cancel y 1]
    exact Real.rpow_add_one hR0.ne' (y - 1)
  exact (abs_rpow_le_mul_abs hu hy).trans
    (hsplit ▸ mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hR0.le _))

private lemma abs_src_mul_transitionProb_le_src (p : ModelParams) {s dst src R : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 1 ≤ R) (hdst : |dst| ≤ R) (hsrc : |src| ≤ R) :
    |src * transitionProb p s dst src| ≤ (p.rate * R ^ p.alpha * R ^ p.beta) * |src| := by
  have hrate : 0 ≤ p.rate := p.rate_pos.le
  rw [transitionProb_apply, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.rate_pos,
    abs_of_nonneg hs0]
  have ha := abs_rpow_le_of_le hR hdst p.one_le_alpha
  have hb := abs_rpow_le_of_le hR hsrc p.one_le_beta
  have hprod : p.rate * s * |dst ^ p.alpha| * |src ^ p.beta| ≤
      p.rate * 1 * R ^ p.alpha * R ^ p.beta := by gcongr
  nlinarith [abs_nonneg src]

private lemma abs_src_mul_transitionProb_le_dst (p : ModelParams) {s dst src R : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hR : 1 ≤ R) (hdst : |dst| ≤ R) (hsrc : |src| ≤ R) :
    |src * transitionProb p s dst src| ≤ (p.rate * R ^ p.alpha * R ^ p.beta) * |dst| := by
  have hrate : 0 ≤ p.rate := p.rate_pos.le
  have hR0 : 0 < R := by linarith
  have hsplit : R ^ p.alpha = R ^ (p.alpha - 1) * R := by
    conv_lhs => rw [← sub_add_cancel p.alpha 1]
    exact Real.rpow_add_one hR0.ne' (p.alpha - 1)
  rw [transitionProb_apply, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos p.rate_pos,
    abs_of_nonneg hs0]
  have ha := abs_rpow_le_mul_abs hdst p.one_le_alpha
  have hb := abs_rpow_le_of_le hR hsrc p.one_le_beta
  have h1 : |src| * (p.rate * s * |dst ^ p.alpha| * |src ^ p.beta|) ≤
      R * (p.rate * 1 * (R ^ (p.alpha - 1) * |dst|) * R ^ p.beta) := by gcongr
  calc
    |src| * (p.rate * s * |dst ^ p.alpha| * |src ^ p.beta|)
        ≤ R * (p.rate * 1 * (R ^ (p.alpha - 1) * |dst|) * R ^ p.beta) := h1
    _ = (p.rate * (R ^ (p.alpha - 1) * R) * R ^ p.beta) * |dst| := by ring
    _ = (p.rate * R ^ p.alpha * R ^ p.beta) * |dst| := by rw [← hsplit]

private lemma abs_vecField_le_mul_abs (p : ModelParams) {R : ℝ} (hR : 1 ≤ R)
    {z : Fin 3 → ℝ} (hz : ∀ j : Fin 3, |z j| ≤ R) (i : Fin 3) :
    |vecField p z i| ≤ (4 * p.rate * R ^ p.alpha * R ^ p.beta) * |z i| := by
  have hR0 : 0 ≤ R := by linarith
  set B := p.rate * R ^ p.alpha * R ^ p.beta
  have hB : 0 ≤ B := by positivity [p.rate_pos]
  fin_cases i
  · simp only [Fin.zero_eta, vecField_zero, rhsM1_def]
    have h1 := abs_src_mul_transitionProb_le_dst p p.sM1_pos.le p.sM1_lt_one.le hR (hz 0) (hz 2)
    have h2 := abs_src_mul_transitionProb_le_src p p.sB_pos.le p.sB_le_one hR (hz 2) (hz 0)
    have htri := abs_sub_le (z 2 * transitionProb p p.sM1 (z 0) (z 2)) 0
      (z 0 * transitionProb p p.sB (z 2) (z 0))
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hprod : 0 ≤ B * |z 0| := mul_nonneg hB (abs_nonneg _)
    dsimp only [B] at h1 h2 hprod
    linarith
  · simp only [Fin.mk_one, vecField_one, rhsM2_def]
    have h1 := abs_src_mul_transitionProb_le_dst p p.sM2_pos.le p.sM2_lt_one.le hR (hz 1) (hz 2)
    have h2 := abs_src_mul_transitionProb_le_src p p.sB_pos.le p.sB_le_one hR (hz 2) (hz 1)
    have htri := abs_sub_le (z 2 * transitionProb p p.sM2 (z 1) (z 2)) 0
      (z 1 * transitionProb p p.sB (z 2) (z 1))
    rw [sub_zero, zero_sub, abs_neg] at htri
    have hprod : 0 ≤ B * |z 1| := mul_nonneg hB (abs_nonneg _)
    dsimp only [B] at h1 h2 hprod
    linarith
  · simp only [Fin.reduceFinMk, vecField_two, rhsB_def]
    have h1 := abs_src_mul_transitionProb_le_dst p p.sB_pos.le p.sB_le_one hR (hz 2) (hz 0)
    have h2 := abs_src_mul_transitionProb_le_dst p p.sB_pos.le p.sB_le_one hR (hz 2) (hz 1)
    have h3 := abs_src_mul_transitionProb_le_src p p.sM1_pos.le p.sM1_lt_one.le hR (hz 0) (hz 2)
    have h4 := abs_src_mul_transitionProb_le_src p p.sM2_pos.le p.sM2_lt_one.le hR (hz 1) (hz 2)
    have ht1 := abs_sub_le
      (z 0 * transitionProb p p.sB (z 2) (z 0) + z 1 * transitionProb p p.sB (z 2) (z 1) -
        z 2 * transitionProb p p.sM1 (z 0) (z 2))
      0 (z 2 * transitionProb p p.sM2 (z 1) (z 2))
    have ht2 := abs_sub_le
      (z 0 * transitionProb p p.sB (z 2) (z 0) + z 1 * transitionProb p p.sB (z 2) (z 1))
      0 (z 2 * transitionProb p p.sM1 (z 0) (z 2))
    have ht3 := abs_add_le
      (z 0 * transitionProb p p.sB (z 2) (z 0)) (z 1 * transitionProb p p.sB (z 2) (z 1))
    rw [sub_zero, zero_sub, abs_neg] at ht1 ht2
    linarith

private lemma coord_sq_le_mul_exp {p : ModelParams} {x₀ : Fin 3 → ℝ} {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) {R : ℝ} (hR : 1 ≤ R)
    (hbound : ∀ s ∈ Icc 0 T, ∀ j : Fin 3, |x s j| ≤ R) (i : Fin 3)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    (x b i) ^ 2 ≤
      (x a i) ^ 2 * Real.exp (2 * (4 * p.rate * R ^ p.alpha * R ^ p.beta) * (b - a)) := by
  set C := 2 * (4 * p.rate * R ^ p.alpha * R ^ p.beta)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ (x s i) ^ 2) (V' := fun s ↦ 2 * x s i * vecField p (x s) i) (lam := -C)
    (((continuousOn_coord_wp hx.continuousOn i).mono (Icc_subset_Icc ha0 hbT)).pow 2)
    (fun s hs ↦ by
      have d := (hasDerivWithinAt_coord_wp
        (hx.hasDerivWithinAt_Ici ⟨ha0.trans hs.1, hs.2.trans_le hbT⟩) i).pow 2
      convert d using 1
      norm_num)
    (fun s hs ↦ by
      have hvf := abs_vecField_le_mul_abs p hR (hbound s ⟨ha0.trans hs.1, hs.2.le.trans hbT⟩) i
      calc
        2 * x s i * vecField p (x s) i ≤ |2 * x s i * vecField p (x s) i| := le_abs_self _
        _ = 2 * |x s i| * |vecField p (x s) i| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |x s i| * ((4 * p.rate * R ^ p.alpha * R ^ p.beta) * |x s i|) := by gcongr
        _ = C * |x s i| ^ 2 := by dsimp only [C]; ring
        _ = -(-C) * (x s i) ^ 2 := by rw [sq_abs, neg_neg])
    ⟨hab, le_rfl⟩
  simpa only [neg_neg, neg_mul] using hle

private lemma outflow_le_rate (p : ModelParams) {c d q : ℝ} (hc : 0 ≤ c) (hcu : c ≤ 1)
    (hd : 0 ≤ d) (hdu : d ≤ 1) (hq : q ≤ 1) :
    p.rate * q * d ^ p.alpha * c ^ (p.beta + 1) ≤ p.rate * c := by
  have hda : d ^ p.alpha ≤ 1 := Real.rpow_le_one hd hdu (by linarith [p.one_le_alpha])
  have hcb : c ^ p.beta ≤ 1 := Real.rpow_le_one hc hcu (by linarith [p.one_le_beta])
  have hq1 : q * (d ^ p.alpha * c ^ p.beta) ≤ 1 :=
    (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg hc _)) hq).trans
      ((mul_le_mul hda hcb (Real.rpow_nonneg hc _) zero_le_one).trans_eq (mul_one _))
  rw [Real.rpow_add_one' hc (by linarith [p.one_le_beta])]
  have hrc : 0 ≤ p.rate * c := mul_nonneg p.rate_pos.le hc
  calc
    p.rate * q * d ^ p.alpha * (c ^ p.beta * c)
        = (p.rate * c) * (q * (d ^ p.alpha * c ^ p.beta)) := by ring
    _ ≤ (p.rate * c) * 1 := mul_le_mul_of_nonneg_left hq1 hrc
    _ = p.rate * c := mul_one _

end WellPosednessHelpers

section RegularityAndCompactness

/-- For any parameter tuple `p : ModelParams` (where $\alpha, \beta \ge 1$), `vecField p` is
continuously differentiable (`ContDiff ℝ 1`) on all of `Fin 3 → ℝ`. -/
theorem contDiff_vecField (p : ModelParams) : ContDiff ℝ 1 (vecField p) := by
  rw [contDiff_pi]
  have hα : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ p.alpha) :=
    Real.contDiff_rpow_const_of_le (by exact_mod_cast p.one_le_alpha)
  have hβ : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ p.beta) :=
    Real.contDiff_rpow_const_of_le (by exact_mod_cast p.one_le_beta)
  have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff
  have htr : ∀ (s : ℝ) (i j : Fin 3),
      ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ transitionProb p s (x i) (x j)) := fun s i j ↦ by
    have heq : (fun x : Fin 3 → ℝ ↦ transitionProb p s (x i) (x j)) =
        fun x ↦ (p.rate * s) * ((x i) ^ p.alpha) * ((x j) ^ p.beta) := by
      ext x; simp [transitionProb_apply]
    rw [heq]
    exact (contDiff_const.mul (hα.comp (hc i))).mul (hβ.comp (hc j))
  intro i
  fin_cases i
  · exact ((hc 2).mul (htr p.sM1 0 2)).sub ((hc 0).mul (htr p.sB 2 0))
  · exact ((hc 2).mul (htr p.sM2 1 2)).sub ((hc 1).mul (htr p.sB 2 1))
  · exact ((((hc 0).mul (htr p.sB 2 0)).add ((hc 1).mul (htr p.sB 2 1))).sub
      ((hc 2).mul (htr p.sM1 0 2))).sub ((hc 2).mul (htr p.sM2 1 2))

/-- For any parameter tuple `p : ModelParams`, `vecField p` is locally Lipschitz on `Fin 3 → ℝ`. -/
theorem locallyLipschitz_vecField (p : ModelParams) : LocallyLipschitz (vecField p) :=
  (contDiff_vecField p).locallyLipschitz

/-- The closed probability simplex $\Delta_2$ is compact in `Fin 3 → ℝ`. -/
theorem isCompact_simplex : IsCompact simplex := by
  rw [simplex_def]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (Fin 3)).continuous

/-- The closed probability simplex $\Delta_2$ is convex in `Fin 3 → ℝ`. -/
theorem convex_simplex : Convex ℝ simplex := by
  rw [simplex_def]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 3)

end RegularityAndCompactness

section SimplexInvariance

/-- Every local forward ODE solution of `vecField p` starting on $x_0(0) + x_0(1) + x_0(2) = 1$
preserves the sum $x(t)(0) + x(t)(1) + x(t)(2) = 1$ on $[0, T]$. -/
theorem localSol_sum_one {p : ModelParams} {x₀ : Fin 3 → ℝ} {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x)
    (hsum : x₀ 0 + x₀ 1 + x₀ 2 = 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 + x t 1 + x t 2 = 1 := by
  let S : ℝ → ℝ := fun s ↦ x s 0 + x s 1 + x s 2
  have hcont : ContinuousOn S (Icc 0 T) :=
    ((continuousOn_coord_wp hx.continuousOn 0).add
      (continuousOn_coord_wp hx.continuousOn 1)).add
      (continuousOn_coord_wp hx.continuousOn 2)
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt S 0 (Ici s) s := fun s hs ↦ by
    have hds := hx.hasDerivWithinAt_Ici hs
    have d0 := hasDerivWithinAt_coord_wp hds 0
    have d1 := hasDerivWithinAt_coord_wp hds 1
    have d2 := hasDerivWithinAt_coord_wp hds 2
    simpa only [S, vecField_sum_zero] using (d0.fun_add d1).fun_add d2
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hderiv
    (fun _ _ ↦ by simp) ht
  have hge := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -S s)
    (V' := fun _ ↦ 0) (lam := 0) hcont.neg
    (fun s hs ↦ by simpa only [neg_zero] using (hderiv s hs).fun_neg)
    (fun _ _ ↦ by simp) ht
  simp only [S, hx.apply_zero, hsum, sub_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    at hle hge
  linarith

/-- Positive invariance of the closed simplex $\Delta_2$ for any local forward ODE solution of
`vecField p` on $[0, T]$. -/
theorem localSol_mem_simplex {p : ModelParams} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ simplex)
    {T : ℝ} {x : ℝ → Fin 3 → ℝ} (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ simplex := by
  rw [mem_simplex_iff] at hx₀
  obtain ⟨hx0_nn, hx1_nn, hx2_nn, hxsum⟩ := hx₀
  intro t ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  set R := max M 1
  have hR : 1 ≤ R := le_max_right M 1
  have hbound : ∀ s ∈ Icc 0 T, ∀ j : Fin 3, |x s j| ≤ R := fun s hs j ↦ by
    have hj : |x s j| ≤ ‖x s‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x s) j
    exact hj.trans ((hM s hs).trans (le_max_left M 1))
  have hnonneg : ∀ i : Fin 3, 0 ≤ x t i := fun i ↦ by
    by_contra hneg
    push Not at hneg
    have hx0i : 0 ≤ x 0 i := by rw [hx.apply_zero]; fin_cases i <;> assumption
    obtain ⟨s, hs, hsi⟩ := intermediate_value_Icc' ht.1
      ((continuousOn_coord_wp hx.continuousOn i).mono (Icc_subset_Icc_right ht.2))
      ⟨hneg.le, hx0i⟩
    change x s i = 0 at hsi
    have hsq := coord_sq_le_mul_exp hx hR hbound i hs.1 hs.2 ht.2
    rw [hsi] at hsq
    norm_num at hsq
    have hpos_sq : 0 < (x t i) ^ 2 := sq_pos_of_neg hneg
    linarith
  rw [mem_simplex_iff]
  exact ⟨hnonneg 0, hnonneg 1, hnonneg 2, localSol_sum_one hx hxsum ht⟩

/-- Positive invariance of the open simplex $\Delta_2^\circ$ for any local forward ODE solution of
`vecField p` on $[0, T]$. -/
theorem localSol_mem_openSimplex {p : ModelParams} {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex)
    {T : ℝ} {x : ℝ → Fin 3 → ℝ} (hx : ODE.IsLocalForwardODESol (vecField p) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ openSimplex := by
  have hsim := localSol_mem_simplex (openSimplex_subset_simplex hx₀) hx
  rw [mem_openSimplex_iff] at hx₀
  obtain ⟨hx0_pos, hx1_pos, hx2_pos, _⟩ := hx₀
  set K := 2 * p.rate
  intro t ht
  have hpos : ∀ i : Fin 3, 0 < x t i := fun i ↦ by
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun s ↦ -(x s i)) (V' := fun s ↦ -(vecField p (x s) i)) (lam := K)
      (((continuousOn_coord_wp hx.continuousOn i).mono (Icc_subset_Icc_right ht.2)).neg)
      (fun s hs ↦ (hasDerivWithinAt_coord_wp
        (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le ht.2⟩) i).fun_neg)
      (fun s hs ↦ by
        obtain ⟨p0, p1, p2, hsum_s⟩ := mem_simplex_iff.mp (hsim s ⟨hs.1, hs.2.le.trans ht.2⟩)
        have u0 : x s 0 ≤ 1 := by linarith
        have u1 : x s 1 ≤ 1 := by linarith
        have u2 : x s 2 ≤ 1 := by linarith
        have hpos_K : ∀ z : ℝ, -K * -z = K * z := fun z ↦ by ring
        fin_cases i
        · simp only [Fin.zero_eta, vecField_zero, rhsM1_eq_rpow p p0 p2, hpos_K]
          have : 0 ≤ p.rate * p.sM1 * (x s 0) ^ p.alpha * (x s 2) ^ (p.beta + 1) := by
            have := Real.rpow_nonneg p0 p.alpha; have := Real.rpow_nonneg p2 (p.beta + 1)
            positivity [p.rate_pos, p.sM1_pos]
          have h2 := outflow_le_rate p p0 u0 p2 u2 p.sB_le_one
          have := mul_nonneg p.rate_pos.le p0
          dsimp only [K]; linarith
        · simp only [Fin.mk_one, vecField_one, rhsM2_eq_rpow p p1 p2, hpos_K]
          have : 0 ≤ p.rate * p.sM2 * (x s 1) ^ p.alpha * (x s 2) ^ (p.beta + 1) := by
            have := Real.rpow_nonneg p1 p.alpha; have := Real.rpow_nonneg p2 (p.beta + 1)
            positivity [p.rate_pos, p.sM2_pos]
          have h2 := outflow_le_rate p p1 u1 p2 u2 p.sB_le_one
          have := mul_nonneg p.rate_pos.le p1
          dsimp only [K]; linarith
        · simp only [Fin.reduceFinMk, vecField_two, rhsB_eq_rpow p p0 p1 p2, hpos_K]
          have : 0 ≤ p.rate * p.sB * (x s 2) ^ p.alpha * (x s 0) ^ (p.beta + 1) := by
            have := Real.rpow_nonneg p2 p.alpha; have := Real.rpow_nonneg p0 (p.beta + 1)
            positivity [p.rate_pos, p.sB_pos]
          have : 0 ≤ p.rate * p.sB * (x s 2) ^ p.alpha * (x s 1) ^ (p.beta + 1) := by
            have := Real.rpow_nonneg p2 p.alpha; have := Real.rpow_nonneg p1 (p.beta + 1)
            positivity [p.rate_pos, p.sB_pos]
          have hd1 := outflow_le_rate p p2 u2 p0 u0 p.sM1_lt_one.le
          have hd2 := outflow_le_rate p p2 u2 p1 u1 p.sM2_lt_one.le
          dsimp only [K]; linarith)
      ⟨ht.1, le_rfl⟩
    have hx0_i : 0 < x 0 i := by rw [hx.apply_zero]; fin_cases i <;> assumption
    have hexp_pos : 0 < x 0 i * Real.exp (-(K * (t - 0))) := mul_pos hx0_i (Real.exp_pos _)
    linarith
  rw [mem_openSimplex_iff]
  exact ⟨hpos 0, hpos 1, hpos 2, (mem_simplex_iff.mp (hsim t ht)).2.2.2⟩

/-- Every global forward ODE solution of `vecField p` starting on $x_0(0) + x_0(1) + x_0(2) = 1$
satisfies $x(t)(0) + x(t)(1) + x(t)(2) = 1$ for all $t \ge 0$. -/
theorem globalSol_sum_one {p : ModelParams} {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) (hsum : x₀ 0 + x₀ 1 + x₀ 2 = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 + x t 1 + x t 2 = 1 :=
  localSol_sum_one (hx.restrict_Icc ht) hsum ⟨ht, le_rfl⟩

/-- Positive invariance of the closed probability simplex $\Delta_2$ for any global forward
solution of `vecField p`. -/
theorem globalSol_mem_simplex {p : ModelParams}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ simplex) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    ∀ t ≥ 0, x t ∈ simplex := fun t ht ↦
  localSol_mem_simplex hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Positive invariance of the open probability simplex $\Delta_2^\circ$ for any global forward
solution of `vecField p`. -/
theorem globalSol_mem_openSimplex {p : ModelParams}
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ openSimplex) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol (vecField p) univ x₀ x) :
    ∀ t ≥ 0, x t ∈ openSimplex := fun t ht ↦
  localSol_mem_openSimplex hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Positive invariance of the open probability simplex $\Delta_2^\circ$ for `vecField p` in the
canonical sense of `ODE.IsPositivelyInvariant`. -/
theorem isPositivelyInvariant_openSimplex (p : ModelParams) :
    ODE.IsPositivelyInvariant (vecField p) openSimplex := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  exact globalSol_mem_openSimplex hx0 hx t ht

/-- Positive invariance of the closed probability simplex $\Delta_2$ for `vecField p` in the
canonical sense of `ODE.IsPositivelyInvariant`. -/
theorem isPositivelyInvariant_simplex (p : ModelParams) :
    ODE.IsPositivelyInvariant (vecField p) simplex := by
  rw [ODE.isPositivelyInvariant_iff]
  intro x hx hx0 t ht
  exact globalSol_mem_simplex hx0 hx t ht

end SimplexInvariance

section GlobalWellPosedness

/-- **Global forward ODE existence and uniqueness on `openSimplex`**: for every parameter tuple
`p : ModelParams` and every initial state `x₀ ∈ openSimplex`, there exists a unique global
forward ODE solution `x` on $[0, \infty)$ satisfying `x t ∈ openSimplex` for all $t \ge 0$. -/
theorem existsUnique_globalForwardODESol_openSimplex (p : ModelParams) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ openSimplex) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
      (∀ t ≥ 0, x t ∈ openSimplex) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ y → EqOn y x (Ici 0) := by
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → Fin 3 → ℝ,
      ODE.IsLocalForwardODESol (vecField p) univ x₀ T x → ∀ t ∈ Icc 0 T, x t ∈ simplex :=
    fun _ _ _ hx t ht ↦ openSimplex_subset_simplex (localSol_mem_openSimplex hx₀ hx t ht)
  obtain ⟨x, hx, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitz_vecField p).locallyLipschitzOn isCompact_simplex
    (subset_univ _) (openSimplex_subset_simplex hx₀) htrap
  exact ⟨x, hx, globalSol_mem_openSimplex hx₀ hx, huniq⟩

/-- Existence of a global forward ODE solution on `openSimplex` for every `p : ModelParams` and
`x₀ ∈ openSimplex`. -/
theorem exists_globalForwardODESol_openSimplex (p : ModelParams) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ openSimplex) :
    ∃ x : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ x :=
  let ⟨x, hx, _⟩ := existsUnique_globalForwardODESol_openSimplex p hx₀
  ⟨x, hx⟩

end GlobalWellPosedness

end Papers.arxiv_2306_09041
