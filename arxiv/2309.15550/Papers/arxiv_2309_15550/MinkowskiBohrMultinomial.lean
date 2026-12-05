module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Himadri Halder, Subhadip
   Pal, "Arithmetic Bohr radius for the Minkowski space", arXiv:2309.15550,
   https://arxiv.org/abs/2309.15550, DOI: https://doi.org/10.1515/forum-2023-0425. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15550.MinkowskiBohrRelations

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Multinomial and Minkowski Bounds Between $H^1_p(\mathbb{D})$ and $A_p(B_{\ell^n_q})$

This module formalizes Theorem 2.2 of Allu, Halder, and Pal (`arXiv:2309.15550v3`, Section 2),
establishing the two-sided comparison
$$H^1_p(\mathbb{D}) / n \le A_p(B_{\ell^n_q}) \le \bigl(H^1_p(\mathbb{D}) / n^{1/p}\bigr)^{1/q}$$
for $1 \le n$, $1 \le p < \infty$, and positive integer exponents $q \in \mathbb{N}$ (`1 ≤ q`),
with the lower bound holding for all real $1 \le q < \infty$.

## Main declarations

* `Papers.«arxiv-2309.15550».poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall`:
  lower bound $H^1_p(\mathbb{D}) / n \le A_p(B_{\ell^n_q})$ for all $1 \le n$, $1 \le p < \infty$,
  and real $1 \le q < \infty$.
* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_lpUnitBall_le_of_nat`: multinomial-power upper
  bound $A_p(B_{\ell^n_q}) \le (H^1_p(\mathbb{D}) / n^{1/p})^{1/q}$ for positive integer
  exponents $q \in \mathbb{N}$ (`1 ≤ q`).

## Source correspondence

In `AHP-Bohr-02.tex` (`arXiv:2309.15550v3`):

* `\label{Pal-Vasu-P4-thm-2.3}` (Theorem 2.2):
  `poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall`,
  `arithmeticBohrRadius_lpUnitBall_le_of_nat`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2309_15550

private lemma filter_pi_eq_const_of_support_singleton' {n k : ℕ} (j : Fin n) (α : Fin n → ℕ)
    (hsupp : ∀ i ≠ j, α i = 0) (hk : α j = k) :
    Finset.univ.filter
      (fun a : Fin k → Fin n ↦
        ∀ i : Fin n, Fintype.card {l : Fin k // a l = i} = α i) = {fun _ ↦ j} := by
  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h ↦ funext fun l ↦ ?_, fun h i ↦ ?_⟩
  · by_contra hne; have h0 := h (a l)
    simp [hsupp (a l) hne] at h0
  · subst h; by_cases hi : i = j
    · subst hi
      have hcard : Fintype.card {l : Fin k // (i : Fin n) = i} = k := by
        rw [Fintype.card_congr ⟨fun l ↦ l.1, fun l ↦ ⟨l, rfl⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_fin]
      rw [hcard, hk]
    · have hne' : ¬j = i := fun h1 ↦ hi h1.symm
      simp [hne', hsupp i hi]

private lemma hasSum_ofReal_geometric_mul_rel' {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ ↦ ENNReal.ofReal (c * q ^ (m + 1)))
      (ENNReal.ofReal (c * (q / (1 - q)))) := by
  have h1 : HasSum (fun m : ℕ ↦ c * (q ^ m * q)) (c * ((1 - q)⁻¹ * q)) :=
    ((hasSum_geometric_of_lt_one hq0 hq1).mul_right q).mul_left c
  have h2 : HasSum (fun m : ℕ ↦ c * q ^ (m + 1)) (c * (q / (1 - q))) := by
    convert h1 using 1
    · ext m; rw [pow_succ]
    · rw [div_eq_inv_mul]
  have hts : (∑' m : ℕ, ENNReal.ofReal (c * q ^ (m + 1))) =
      ENNReal.ofReal (c * (q / (1 - q))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hc (pow_nonneg hq0 _)) h2.summable,
      h2.tsum_eq]
  rw [← hts]
  exact CompleteLattice.summable.hasSum

/-- Lower bound in Theorem 2.2 (`\label{Pal-Vasu-P4-thm-2.3}`) for all `1 ≤ n`, `1 ≤ p`, and real
`1 ≤ q`: `H^1_p(𝔻) / n ≤ A_p(B_{\ell^n_q})`. -/
theorem poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall {n : ℕ} (hn : 1 ≤ n)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    poweredBohrRadius p (lpUnitBall ⊤ 1) / (n : ℝ≥0∞) ≤
      arithmeticBohrRadius p (lpUnitBall (ENNReal.ofReal q) n) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH1 : poweredBohrRadius p (lpUnitBall ⊤ 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) :=
    poweredBohrRadius_lpUnitBall_top_one hp_pos
  set rStar : ℝ := ((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)
  have hrStar_pos : 0 < rStar := by
    have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2 : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  rw [hH1, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn_pos,
    arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def]
  let j₀ : Fin n := ⟨0, hn⟩
  let r : Fin n → ℝ := Pi.single j₀ rStar
  have hr₀ (j : Fin n) : 0 ≤ r j := by
    by_cases hj : j = j₀
    · subst hj; simp [r, hrStar_pos.le]
    · simp [r, Pi.single_eq_of_ne hj]
  have hsum_r : (∑ j, r j) / (n : ℝ) = rStar / (n : ℝ) := by
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [r, Pi.single_eq_of_ne hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [r]
  rw [← hsum_r]
  refine le_sSup ⟨r, hr₀, rfl, fun f hf ↦ ?_⟩
  let g : (Fin 1 → ℂ) → ℂ := fun w ↦ f (Pi.single j₀ (w 0))
  have hmaps : MapsTo (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0))
      (lpUnitBall ⊤ 1) (lpUnitBall (ENNReal.ofReal q) n) := fun w hw ↦ by
    rw [lpUnitBall_top_eq_pi_ball] at hw
    have hw0 : ‖w 0‖ < 1 := mem_ball_zero_iff.mp (hw 0 trivial)
    rw [mem_lpUnitBall_ofReal_iff hq_pos, Finset.sum_eq_single j₀]
    · simpa using Real.rpow_lt_one (norm_nonneg _) hw0 hq_pos
    · intro j _ hj; simp [Pi.single_eq_of_ne hj, Real.zero_rpow hq_pos.ne']
    · intro h; exact absurd (Finset.mem_univ j₀) h
  let L_emb : (Fin 1 → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin n ↦
      if i = j₀ then ContinuousLinearMap.proj (0 : Fin 1) else 0
  have hdiff_single : DifferentiableOn ℂ
      (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0)) (lpUnitBall ⊤ 1) := by
    have heq : (fun w : Fin 1 → ℂ ↦ Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0)) = ⇑L_emb := by
      ext w i; by_cases hi : i = j₀
      · subst hi; simp [L_emb]
      · simp [L_emb, hi]
    rw [heq]; exact L_emb.differentiable.differentiableOn
  have hg_mem : g ∈ caratheodoryClass (lpUnitBall ⊤ 1) :=
    comp_mem_caratheodoryClass hdiff_single hmaps (by simp) hf
  have h1d_bound :
      (∑' β : Fin 1 → ℕ,
        (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 β‖ * ∏ i, |rStar| ^ β i)) ^ p) ≤
        (2 : ℝ≥0∞) ^ p := by
    have hg0 : g 0 = 1 := (mem_caratheodoryClass_iff.mp hg_mem).2.2
    have hcoeff_g (m : ℕ) : ‖holomorphicTaylorCoeff g 0 (fun _ : Fin 1 ↦ m + 1)‖ ≤ 2 :=
      norm_holomorphicTaylorCoeff_fin_one_le hg_mem (by omega : 1 ≤ m + 1)
    have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2p_lt : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    have hrStar_lt : rStar < 1 :=
      Real.rpow_lt_one (div_nonneg (by linarith) (by linarith))
        ((div_lt_one (by linarith)).mpr (by linarith)) (one_div_pos.mpr hp_pos)
    have hrStar_pow : rStar ^ p = (2 ^ p - 1) / (2 ^ (p + 1) - 1) := by
      dsimp [rStar]
      rw [← Real.rpow_mul (div_nonneg (by linarith) (by linarith)),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have h2p1_eq : (2 : ℝ) ^ (p + 1) = 2 * (2 : ℝ) ^ p := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hval : 1 + 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) = 2 ^ p := by
      rw [hrStar_pow]
      have hne : (2 : ℝ) ^ (p + 1) - 1 ≠ 0 := by linarith
      have hsub : (2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1) = 2 ^ p := by linarith [h2p1_eq]
      rw [show 1 - ((2 : ℝ) ^ p - 1) / ((2 : ℝ) ^ (p + 1) - 1) =
        ((2 : ℝ) ^ (p + 1) - 1 - (2 ^ p - 1)) / ((2 : ℝ) ^ (p + 1) - 1) by field_simp [hne], hsub]
      field_simp [hne, (by positivity : (2 : ℝ) ^ p ≠ 0)]; ring
    have hsum1d : poweredBohrSum p g (fun _ ↦ rStar) ≤ 1 := by
      rw [poweredBohrSum_le_one_iff hp_pos]
      simp only [holomorphicTaylorCoeff_zero, hg0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
      have hm_le (m : ℕ) :
          (∑ β ∈ Finset.Nat.antidiagonalTuple 1 (m + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 β‖ * ∏ _ : Fin 1, |rStar| ^ β 0)) ^ p) ≤
            ENNReal.ofReal ((2 * rStar ^ (m + 1)) ^ p) := by
        have hanti1 : Finset.Nat.antidiagonalTuple 1 (m + 1) = {fun _ : Fin 1 ↦ m + 1} := by
          ext β; simp [funext_iff, Fin.forall_fin_one]
        rw [hanti1, Finset.sum_singleton, Fin.prod_univ_one, abs_of_pos hrStar_pos]
        dsimp only
        rw [ENNReal.ofReal_rpow_of_nonneg
          (x := ‖holomorphicTaylorCoeff g 0 (fun _ : Fin 1 ↦ m + 1)‖ * rStar ^ (m + 1))
          (p := p) (by positivity) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (hcoeff_g m) (pow_nonneg hrStar_pos.le _)) hp_pos.le)
      have hgeom : HasSum (fun m : ℕ ↦ ENNReal.ofReal ((2 * rStar ^ (m + 1)) ^ p))
          (ENNReal.ofReal (2 ^ p * (rStar ^ p / (1 - rStar ^ p)))) := by
        convert hasSum_ofReal_geometric_mul_rel' (c := (2 : ℝ) ^ p) (q := rStar ^ p)
          (by positivity) (Real.rpow_nonneg hrStar_pos.le p)
          (Real.rpow_lt_one hrStar_pos.le hrStar_lt hp_pos) using 2 with m
        rw [Real.mul_rpow two_pos.le (pow_nonneg hrStar_pos.le _),
          ← Real.rpow_natCast rStar (m + 1), ← Real.rpow_mul hrStar_pos.le,
          mul_comm ((m + 1 : ℕ) : ℝ) p, Real.rpow_mul hrStar_pos.le, Real.rpow_natCast]
      have hterm_nonneg : 0 ≤ 2 ^ p * (rStar ^ p / (1 - rStar ^ p)) :=
        mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hrStar_pos.le p)
          (sub_nonneg.mpr (Real.rpow_le_one hrStar_pos.le hrStar_lt.le hp_pos.le)))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
      calc
        ENNReal.ofReal 1 +
            (∑' m : ℕ, ∑ β ∈ Finset.Nat.antidiagonalTuple 1 (m + 1),
              (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 β‖ * ∏ _ : Fin 1, |rStar| ^ β 0)) ^ p)
            ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 ^ p * (rStar ^ p / (1 - rStar ^ p))) :=
              add_le_add_right ((tsum_le_tsum hm_le).trans_eq hgeom.tsum_eq) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ p) := by
              rw [← ENNReal.ofReal_add zero_le_one hterm_nonneg, hval]
    rwa [poweredBohrSum_le_one_iff_tsum hp_pos] at hsum1d
  rw [poweredBohrSum_le_one_iff_tsum hp_pos, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  classical
  let s_diag : Finset (Fin n → ℕ) := s.filter fun α ↦ ∀ j : Fin n, j ≠ j₀ → α j = 0
  have hsum_eq :
      (∑ α ∈ s, (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) =
        ∑ α ∈ s_diag,
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ s) fun α _ hnot ↦ ?_
    simp only [s_diag, Finset.mem_filter, not_and, not_forall] at hnot
    obtain ⟨j, hj_ne, hj_pos⟩ := hnot ‹α ∈ s›
    have hprod0 : (∏ i : Fin n, |r i| ^ α i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (by simp [r, Pi.single_eq_of_ne hj_ne, zero_pow hj_pos])
    rw [hprod0, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp_pos]
  rw [hsum_eq]
  let emb : (Fin 1 → ℕ) ↪ (Fin n → ℕ) :=
    ⟨fun β ↦ Pi.single j₀ (β 0), fun β₁ β₂ h ↦ by
      ext i; fin_cases i
      simpa using congr_fun h j₀⟩
  let t : Finset (Fin 1 → ℕ) := s_diag.image fun α _ ↦ α j₀
  have himg_eq : s_diag = t.map emb := by
    ext α
    simp only [t, Finset.mem_map, Finset.mem_image]
    refine ⟨fun hα ↦ ?_, ?_⟩
    · refine ⟨fun _ : Fin 1 ↦ α j₀, ⟨α, hα, rfl⟩, ?_⟩
      ext j; by_cases hj : j = j₀
      · subst hj; change Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (α j₀) j₀ = α j₀; simp
      · change Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (α j₀) j = α j
        simp [Pi.single_eq_of_ne hj, (Finset.mem_filter.mp hα).2 j hj]
    · rintro ⟨β, ⟨α', hα', rfl⟩, rfl⟩
      convert hα' using 1
      ext j; by_cases hj : j = j₀
      · subst hj; change Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (α' j₀) j₀ = α' j₀; simp
      · change Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (α' j₀) j = α' j
        simp [Pi.single_eq_of_ne hj, (Finset.mem_filter.mp hα').2 j hj]
  rw [himg_eq, Finset.sum_map]
  refine le_trans (Finset.sum_le_sum fun β _ ↦ ?_)
    ((sum_le_tsum t (f := fun β : Fin 1 → ℕ ↦
      (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 β‖ * ∏ i, |rStar| ^ β i)) ^ p)).trans
      h1d_bound)
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp_pos.le
  have hcoeff_eq : holomorphicTaylorCoeff f 0 (emb β) = holomorphicTaylorCoeff g 0 β := by
    let emb1 : (Fin 1 → ℕ) → (Fin n → ℕ) := fun γ ↦ Pi.single j₀ (γ 0)
    have hemb1_inj : Function.Injective emb1 := fun γ₁ γ₂ h ↦ by
      ext i; fin_cases i
      simpa [emb1] using congr_fun h j₀
    have hhasSum_g : ∀ w ∈ lpUnitBall ⊤ 1,
        HasSum (fun γ : Fin 1 → ℕ ↦
          (∏ i, w i ^ γ i) • holomorphicTaylorCoeff f 0 (Pi.single j₀ (γ 0))) (g w) := by
      intro w hw
      have hf_sum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_lpUnitBall (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq) n)
        (isCompleteReinhardt_lpUnitBall (by positivity) n)
        (mem_caratheodoryClass_iff.mp hf).1 (hmaps hw)
      have hsum_emb := hemb1_inj.hasSum_iff
        (f := fun α : Fin n → ℕ ↦
          (∏ i, (Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0) i) ^ α i) •
            holomorphicTaylorCoeff f 0 α)
        (a := g w)
      rw [← hsum_emb] at hf_sum
      · convert hf_sum using 1
        ext γ
        have hprod : (∏ i : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0) i) ^ (emb1 γ i)) =
            ∏ i : Fin 1, w i ^ γ i := by
          rw [Finset.prod_eq_single j₀]
          · simp [emb1]
          · intro i _ hi; simp [emb1, Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [Function.comp_apply, hprod]
      · intro α hnot
        have hex_ne : ∃ i : Fin n, i ≠ j₀ ∧ α i ≠ 0 := by
          by_contra! hall
          apply hnot
          refine ⟨fun _ : Fin 1 ↦ α j₀, ?_⟩
          ext i; by_cases hi : i = j₀
          · subst hi; simp [emb1]
          · simp [emb1, Pi.single_eq_of_ne hi, hall i hi]
        obtain ⟨i, hi_ne, hi_nz⟩ := hex_ne
        have hprod0 : (∏ k : Fin n, (Pi.single (M := fun _ : Fin n ↦ ℂ) j₀ (w 0) k) ^ α k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [Pi.single_eq_of_ne hi_ne, zero_pow hi_nz])
        rw [hprod0, zero_smul]
    have huniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_lpUnitBall ENNReal.zero_lt_top 1)
      (isOpen_lpUnitBall le_top 1)
      (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
      (mem_caratheodoryClass_iff.mp hg_mem).1).unique
      (fun w hw ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_lpUnitBall le_top 1)
        (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
        (mem_caratheodoryClass_iff.mp hg_mem).1 hw) hhasSum_g
    exact (congr_fun huniq β).symm
  have hprod_emb : (∏ i : Fin n, |r i| ^ (emb β) i) = |rStar| ^ β 0 := by
    rw [Finset.prod_eq_single j₀]
    · change |r j₀| ^ (Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (β 0) j₀) = |rStar| ^ β 0
      simp [r]
    · intro i _ hi
      change |r i| ^ (Pi.single (M := fun _ : Fin n ↦ ℕ) j₀ (β 0) i) = 1
      simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  rw [hcoeff_eq, hprod_emb, Fin.prod_univ_one]

/-- Upper bound in Theorem 2.2 (`\label{Pal-Vasu-P4-thm-2.3}`) for all `1 ≤ n`, `1 ≤ p`, and
positive integer exponents `q : ℕ` (`1 ≤ q`):
`A_p(B_{\ell^n_q}) ≤ (H^1_p(𝔻) / n^{1/p})^{1/q}`. -/
theorem arithmeticBohrRadius_lpUnitBall_le_of_nat {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {q : ℕ} (hq : 1 ≤ q) :
    arithmeticBohrRadius p (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) ≤
      ENNReal.ofReal
        (((poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal / (n : ℝ) ^ (1 / p)) ^ (1 / (q : ℝ))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH1_eq : poweredBohrRadius p (lpUnitBall ⊤ 1) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) :=
    poweredBohrRadius_lpUnitBall_top_one hp_pos
  set rStar : ℝ := ((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)
  have hrStar_pos : 0 < rStar := by
    have h1 : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp_pos
    have h2 : (2 : ℝ) ^ p < (2 : ℝ) ^ (p + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (lt_add_one p)
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  have hH1_toReal : (poweredBohrRadius p (lpUnitBall ⊤ 1)).toReal = rStar := by
    rw [hH1_eq, ENNReal.toReal_ofReal hrStar_pos.le]
  rw [hH1_toReal, arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def]
  refine sSup_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
  let v : (Fin n → ℂ) → (Fin 1 → ℂ) := fun z _ ↦ ∑ j : Fin n, z j ^ q
  have hmaps_v : MapsTo v (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) (lpUnitBall ⊤ 1) := by
    intro z hz
    rw [mem_lpUnitBall_ofReal_iff hq_pos] at hz
    rw [lpUnitBall_top_eq_pi_ball]; intro _ _
    rw [mem_ball_zero_iff]
    calc
      ‖v z 0‖ ≤ ∑ j : Fin n, ‖z j ^ q‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖z j‖ ^ (q : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, Real.rpow_natCast]
      _ < 1 := hz
  have hv_diff : Differentiable ℂ v := by
    rw [differentiable_pi]; intro _
    suffices ∀ s : Finset (Fin n), Differentiable ℂ (fun z : Fin n → ℂ ↦ ∑ j ∈ s, z j ^ q) from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]; exact ((differentiable_apply j).pow q).fun_add ih
  let S_pq : ℝ := (∑ j : Fin n, r j ^ (p * (q : ℝ))) ^ (1 / p)
  have hSpq_nonneg : 0 ≤ S_pq :=
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _) _
  have hSpq_le : S_pq ≤ rStar := by
    suffices h_enn : ENNReal.ofReal S_pq ≤ poweredBohrRadius p (lpUnitBall ⊤ 1) by
      rw [hH1_eq, ENNReal.ofReal_le_ofReal_iff hrStar_pos.le] at h_enn; exact h_enn
    rw [poweredBohrRadius_def]
    refine le_sSup ⟨S_pq, hSpq_nonneg, rfl, fun f hf z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    have hw0 : ‖w 0‖ < 1 := by
      rw [lpUnitBall_top_eq_pi_ball] at hw; exact mem_ball_zero_iff.mp (hw 0 trivial)
    have hz_le : ‖((S_pq : ℂ) • w) 0‖ ≤ S_pq := by
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real, Real.norm_of_nonneg hSpq_nonneg]
      exact mul_le_of_le_one_right hSpq_nonneg hw0.le
    let u : (Fin n → ℂ) → ℂ := f ∘ v
    have hu_mem : u ∈ caratheodoryClass (lpUnitBall (ENNReal.ofReal (q : ℝ)) n) :=
      comp_mem_caratheodoryClass hv_diff.differentiableOn hmaps_v
        (by ext; simp [v, zero_pow (Nat.ne_of_gt hq)]) hf
    have hu_bound := hadm u hu_mem
    rw [poweredBohrSum_le_one_iff hp_pos] at hu_bound ⊢
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
    have hu0 : u 0 = 1 := (mem_caratheodoryClass_iff.mp hu_mem).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, hu0, norm_one, ENNReal.ofReal_one,
      ENNReal.one_rpow] at hu_bound ⊢
    classical
    have hcoeff_u (k : ℕ) (α : Fin n → ℕ)
        (hα : α ∈ Finset.Nat.antidiagonalTuple n k) :
        holomorphicTaylorCoeff u 0 (fun j ↦ q * α j) =
          holomorphicTaylorCoeff f 0 (fun _ ↦ k) * (Nat.multinomial Finset.univ α : ℂ) := by
      let c_u : (Fin n → ℕ) → ℂ := fun β ↦
        if h : ∃ α : Fin n → ℕ, (fun j ↦ q * α j) = β then
          holomorphicTaylorCoeff f 0 (fun _ ↦ ∑ j, h.choose j) *
            (Nat.multinomial Finset.univ h.choose : ℂ)
        else 0
      have hc_u_of (k' : ℕ) (α' : Fin n → ℕ)
          (hα' : α' ∈ Finset.Nat.antidiagonalTuple n k') :
          c_u (fun j ↦ q * α' j) =
            holomorphicTaylorCoeff f 0 (fun _ ↦ k') * (Nat.multinomial Finset.univ α' : ℂ) := by
        have hex : ∃ α'' : Fin n → ℕ, (fun j ↦ q * α'' j) = (fun j ↦ q * α' j) := ⟨α', rfl⟩
        have hch : hex.choose = α' := by
          ext j; exact Nat.mul_left_cancel hq (congr_fun hex.choose_spec j)
        simp only [c_u, hex, ↓reduceDIte, hch, Finset.Nat.mem_antidiagonalTuple.mp hα']
      have hhasSum_u : ∀ x ∈ lpUnitBall (ENNReal.ofReal (q : ℝ)) n,
          HasSum (fun β : Fin n → ℕ ↦ (∏ j, x j ^ β j) • c_u β) (u x) := by
        intro x hx
        have hvx : v x ∈ lpUnitBall ⊤ 1 := hmaps_v hx
        have hf_sum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
          (isOpen_lpUnitBall le_top 1) (isCompleteReinhardt_lpUnitBall ENNReal.zero_lt_top 1)
          (mem_caratheodoryClass_iff.mp hf).1 hvx
        have hf_group : HasSum (fun k : ℕ ↦
            (v x 0) ^ k * holomorphicTaylorCoeff f 0 (fun _ ↦ k)) (u x) := by
          let e1 : ℕ ≃ (Fin 1 → ℕ) :=
            ⟨fun k _ ↦ k, fun β ↦ β 0, fun _ ↦ rfl, fun β ↦ by ext i; fin_cases i; rfl⟩
          convert (e1.hasSum_iff).mpr hf_sum using 1
          · ext k; simp [e1, v, smul_eq_mul]
          · rfl
        have hinner (k : ℕ) :
            HasSum (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
              (∏ j, x j ^ (q * α.1 j)) •
                (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                  (Nat.multinomial Finset.univ α.1 : ℂ)))
              ((v x 0) ^ k * holomorphicTaylorCoeff f 0 (fun _ ↦ k)) := by
          convert hasSum_fintype
            (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
              (∏ j, x j ^ (q * α.1 j)) •
                (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                  (Nat.multinomial Finset.univ α.1 : ℂ))) using 1
          rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n k)
            (fun α ↦ (∏ j, x j ^ (q * α j)) •
              (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                (Nat.multinomial Finset.univ α : ℂ)))]
          have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
            (fun j ↦ x j ^ q) k
          simp only [v, hmult, Finset.sum_mul]
          refine Finset.sum_congr
            (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
            fun α _ ↦ ?_
          simp only [smul_eq_mul, pow_mul]
          ring
        have hsumm_sigma : Summable
            (fun p : Σ k : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
              (∏ j, x j ^ (q * p.2.1 j)) •
                (holomorphicTaylorCoeff f 0 (fun _ ↦ p.1) *
                  (Nat.multinomial Finset.univ p.2.1 : ℂ))) := by
          refine Summable.of_norm ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ?_)
          have hinner_norm (k : ℕ) :
              HasSum (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                ‖(∏ j, x j ^ (q * α.1 j)) •
                  (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                    (Nat.multinomial Finset.univ α.1 : ℂ))‖)
                (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k)‖ * (∑ j : Fin n, ‖x j‖ ^ q) ^ k) := by
            convert hasSum_fintype
              (fun α : {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k} ↦
                ‖(∏ j, x j ^ (q * α.1 j)) •
                  (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                    (Nat.multinomial Finset.univ α.1 : ℂ))‖) using 1
            rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n k)
              (fun α ↦ ‖(∏ j, x j ^ (q * α j)) •
                (holomorphicTaylorCoeff f 0 (fun _ ↦ k) *
                  (Nat.multinomial Finset.univ α : ℂ))‖)]
            have hmult := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
              (fun j ↦ ‖x j‖ ^ q) k
            simp only [hmult, Finset.mul_sum]
            refine Finset.sum_congr
              (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
              fun α _ ↦ ?_
            rw [norm_smul, norm_mul, norm_prod, Complex.norm_natCast]
            simp only [norm_pow, pow_mul]
            ring
          refine ⟨fun k ↦ (hinner_norm k).summable, ?_⟩
          have hcoeff_bd (k : ℕ) : ‖holomorphicTaylorCoeff f 0 (fun _ : Fin 1 ↦ k)‖ ≤ 2 := by
            cases k with
            | zero =>
              have h0 : (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 := rfl
              rw [h0, holomorphicTaylorCoeff_zero, hf0, norm_one]; norm_num
            | succ m => exact norm_holomorphicTaylorCoeff_fin_one_le hf (by omega : 1 ≤ m + 1)
          have hs_lt : (∑ j : Fin n, ‖x j‖ ^ q) < 1 := by
            rw [mem_lpUnitBall_ofReal_iff hq_pos] at hx
            convert hx using 1
            refine Finset.sum_congr rfl fun j _ ↦ (Real.rpow_natCast _ _).symm
          have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ) * (∑ j : Fin n, ‖x j‖ ^ q) ^ k) :=
            (summable_geometric_of_lt_one (Finset.sum_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)
              hs_lt).mul_left 2
          exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
            (fun k ↦ by
              rw [(hinner_norm k).tsum_eq]
              exact mul_le_mul_of_nonneg_right (hcoeff_bd k)
                (pow_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _) _))
            hgeom
        have hsigma := hf_group.sigma_of_hasSum hinner hsumm_sigma
        let emb_q : (Σ k : ℕ, {α : Fin n → ℕ // α ∈ Finset.Nat.antidiagonalTuple n k}) ↪
            (Fin n → ℕ) :=
          ⟨fun p ↦ fun j ↦ q * p.2.1 j, fun p₁ p₂ h ↦ by
            have hα_eq : p₁.2.1 = p₂.2.1 := by
              ext j; exact Nat.mul_left_cancel hq (congr_fun h j)
            have hk1 := Finset.Nat.mem_antidiagonalTuple.mp p₁.2.2
            have hk2 := Finset.Nat.mem_antidiagonalTuple.mp p₂.2.2
            have hk_eq : p₁.1 = p₂.1 := by rw [← hk1, ← hk2, hα_eq]
            rcases p₁ with ⟨k₁, α₁, hα₁⟩; rcases p₂ with ⟨k₂, α₂, hα₂⟩
            subst hk_eq; subst hα_eq; rfl⟩
        have hsum_emb := emb_q.injective.hasSum_iff
          (f := fun β : Fin n → ℕ ↦ (∏ j, x j ^ β j) • c_u β) (a := u x)
        rw [← hsum_emb]
        · convert hsigma using 1
          ext ⟨k', α', hα'⟩
          change ((∏ j, x j ^ (q * α' j)) • c_u (fun j ↦ q * α' j)) = _
          rw [hc_u_of k' α' hα']
        · intro β hnot
          have hnot_ex : ¬∃ α : Fin n → ℕ, (fun j ↦ q * α j) = β := by
            rintro ⟨α, rfl⟩
            exact hnot ⟨⟨∑ j, α j, α, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩, rfl⟩
          simp [c_u, hnot_ex]
      have huniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
        (nonempty_lpUnitBall (by positivity) n)
        (isOpen_lpUnitBall (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq_one) n)
        (isCompleteReinhardt_lpUnitBall (by positivity) n)
        (mem_caratheodoryClass_iff.mp hu_mem).1).unique
        (fun x hx ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
          (isOpen_lpUnitBall
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq_one) n)
          (isCompleteReinhardt_lpUnitBall (by positivity) n)
          (mem_caratheodoryClass_iff.mp hu_mem).1 hx) hhasSum_u
      exact (congr_fun huniq (fun j ↦ q * α j)).trans (hc_u_of k α hα)
    have hdeg_le (k : ℕ) :
        (∑ β ∈ Finset.Nat.antidiagonalTuple 1 (k + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 β‖ *
            ∏ i, |‖((S_pq : ℂ) • w) i‖| ^ β i)) ^ p) ≤
          ∑ α ∈ Finset.Nat.antidiagonalTuple n (q * (k + 1)),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff u 0 α‖ * ∏ j, |r j| ^ α j)) ^ p := by
      have hanti1 : Finset.Nat.antidiagonalTuple 1 (k + 1) = {fun _ : Fin 1 ↦ k + 1} := by
        ext β; simp [funext_iff, Fin.forall_fin_one]
      rw [hanti1, Finset.sum_singleton, Fin.prod_univ_one, abs_norm]
      let emb_a : (Fin n → ℕ) ↪ (Fin n → ℕ) :=
        ⟨fun α j ↦ q * α j, fun α₁ α₂ h ↦ by
          ext j; exact Nat.mul_left_cancel hq (congr_fun h j)⟩
      have hsub_a : (Finset.Nat.antidiagonalTuple n (k + 1)).map emb_a ⊆
          Finset.Nat.antidiagonalTuple n (q * (k + 1)) := by
        intro β hβ
        obtain ⟨α, hα, rfl⟩ := Finset.mem_map.mp hβ
        rw [Finset.Nat.mem_antidiagonalTuple] at hα ⊢
        change (∑ j : Fin n, q * α j) = q * (k + 1)
        rw [← Finset.mul_sum, hα]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub_a)
      rw [Finset.sum_map]
      have hSpq_pow : S_pq ^ (p * ((k + 1 : ℕ) : ℝ)) =
          (∑ j : Fin n, r j ^ (p * (q : ℝ))) ^ (k + 1) := by
        dsimp [S_pq]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _),
          ← mul_assoc, one_div_mul_cancel hp_pos.ne', one_mul, Real.rpow_natCast]
      have hmult_id :
          (∑ j : Fin n, r j ^ (p * (q : ℝ))) ^ (k + 1) =
            ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
              (Nat.multinomial Finset.univ α : ℝ) * ∏ j : Fin n, (|r j| ^ (q * α j)) ^ p := by
        have h1 := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
          (fun j ↦ r j ^ (p * (q : ℝ))) (k + 1)
        rw [h1]
        refine Finset.sum_congr
          (by ext α; simp [Finset.mem_piAntidiag, Finset.Nat.mem_antidiagonalTuple])
          fun α _ ↦ ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [abs_of_nonneg (hr₀ j), ← Real.rpow_natCast (r j ^ (p * (q : ℝ))) (α j),
          ← Real.rpow_natCast (r j) (q * α j), ← Real.rpow_mul (hr₀ j),
          ← Real.rpow_mul (hr₀ j), Nat.cast_mul]
        ring_nf
      have hlhs_le_rhs_real :
          (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * ‖((S_pq : ℂ) • w) 0‖ ^ (k + 1)) ^ p ≤
            ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
              (‖holomorphicTaylorCoeff u 0 (emb_a α)‖ * ∏ j, |r j| ^ (emb_a α) j) ^ p := by
        have hstep1 :
            (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * ‖((S_pq : ℂ) • w) 0‖ ^ (k + 1)) ^ p ≤
              ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                (∑ j : Fin n, r j ^ (p * (q : ℝ))) ^ (k + 1) := by
          calc
            (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * ‖((S_pq : ℂ) • w) 0‖ ^ (k + 1)) ^ p
                ≤ (‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ * S_pq ^ (k + 1)) ^ p :=
                  Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_le _)
                      (norm_nonneg _)) hp_pos.le
            _ = ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                  S_pq ^ (p * ((k + 1 : ℕ) : ℝ)) := by
                  rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg hSpq_nonneg _),
                    ← Real.rpow_natCast S_pq (k + 1), ← Real.rpow_mul hSpq_nonneg,
                    mul_comm ((k + 1 : ℕ) : ℝ) p]
            _ = ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ ^ p *
                  (∑ j : Fin n, r j ^ (p * (q : ℝ))) ^ (k + 1) := by rw [hSpq_pow]
        refine hstep1.trans ?_
        rw [hmult_id, Finset.mul_sum]
        refine Finset.sum_le_sum fun α hα ↦ ?_
        have hcu := hcoeff_u (k + 1) α hα
        have hmult_ge1 : (1 : ℝ) ≤ (Nat.multinomial Finset.univ α : ℝ) := by
          exact_mod_cast Nat.multinomial_pos Finset.univ α
        have hmult_le_pow : (Nat.multinomial Finset.univ α : ℝ) ≤
            (Nat.multinomial Finset.univ α : ℝ) ^ p :=
          Real.self_le_rpow_of_one_le hmult_ge1 hp
        have hprod_eq : (∏ j : Fin n, |r j| ^ (emb_a α) j) ^ p =
            ∏ j : Fin n, (|r j| ^ (q * α j)) ^ p := by
          change (∏ j : Fin n, |r j| ^ (q * α j)) ^ p = ∏ j : Fin n, (|r j| ^ (q * α j)) ^ p
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj,
              Real.mul_rpow (pow_nonneg (abs_nonneg _) _)
                (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _), ih]
        have hnorm_u : ‖holomorphicTaylorCoeff u 0 (emb_a α)‖ =
            ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
              (Nat.multinomial Finset.univ α : ℝ) := by
          change ‖holomorphicTaylorCoeff u 0 (fun j ↦ q * α j)‖ = _
          rw [hcu, norm_mul, Complex.norm_natCast]
        rw [hnorm_u,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _),
          Real.mul_rpow (norm_nonneg _) (by positivity), hprod_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmult_le_pow (Finset.prod_nonneg fun _ _ ↦ by positivity))
          (Real.rpow_nonneg (norm_nonneg _) p)
      dsimp only
      have hrhs_eq :
          (∑ x ∈ Finset.Nat.antidiagonalTuple n (k + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff u 0 (emb_a x)‖ *
              ∏ j, |r j| ^ (emb_a x) j)) ^ p) =
            ∑ x ∈ Finset.Nat.antidiagonalTuple n (k + 1),
              ENNReal.ofReal ((‖holomorphicTaylorCoeff u 0 (emb_a x)‖ *
                ∏ j, |r j| ^ (emb_a x) j) ^ p) :=
        Finset.sum_congr rfl fun x _ ↦
          ENNReal.ofReal_rpow_of_nonneg
            (x := ‖holomorphicTaylorCoeff u 0 (emb_a x)‖ * ∏ j, |r j| ^ (emb_a x) j) (p := p)
            (by positivity) hp_pos.le
      rw [hrhs_eq,
        ENNReal.ofReal_rpow_of_nonneg
          (x := ‖holomorphicTaylorCoeff f 0 (fun _ ↦ k + 1)‖ *
            ‖((S_pq : ℂ) • w) 0‖ ^ (k + 1)) (p := p) (by positivity) hp_pos.le,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact ENNReal.ofReal_le_ofReal hlhs_le_rhs_real
    let emb_m : ℕ ↪ ℕ :=
      ⟨fun k ↦ q * (k + 1) - 1, fun k₁ k₂ h ↦ by
        dsimp only at h
        have h1 : 1 ≤ q * (k₁ + 1) := Nat.mul_pos hq (Nat.succ_pos k₁)
        have h2 : 1 ≤ q * (k₂ + 1) := Nat.mul_pos hq (Nat.succ_pos k₂)
        have h3 : q * (k₁ + 1) = q * (k₂ + 1) := by omega
        exact Nat.succ_injective (Nat.mul_left_cancel hq h3)⟩
    have htsum_le :
        (∑' k : ℕ, ∑ β ∈ Finset.Nat.antidiagonalTuple 1 (k + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 β‖ *
            ∏ i, |‖((S_pq : ℂ) • w) i‖| ^ β i)) ^ p) ≤
          ∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff u 0 α‖ * ∏ j, |r j| ^ α j)) ^ p := by
      refine CompleteLattice.summable.tsum_le_tsum_of_inj emb_m emb_m.injective
        (fun _ _ ↦ bot_le) (fun k ↦ ?_) CompleteLattice.summable
      have heq_idx : emb_m k + 1 = q * (k + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos k))
      dsimp only [emb_m, Function.Embedding.coeFn_mk]
      rw [heq_idx]
      exact hdeg_le k
    exact (add_le_add_right htsum_le 1).trans hu_bound
  have hpq_ge : 1 ≤ p * (q : ℝ) := one_le_mul_of_one_le_of_one_le hp (by exact_mod_cast hq)
  have hpq_pos : 0 < p * (q : ℝ) := zero_lt_one.trans_le hpq_ge
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun j ↦ r j) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [mul_inv_cancel₀ hn_pos.ne']) (fun j _ ↦ hr₀ j) hpq_ge
  simp only [← div_eq_inv_mul] at hmean
  rw [← Finset.sum_div, ← Finset.sum_div] at hmean
  have hSpq_pow_le : (∑ j : Fin n, r j ^ (p * (q : ℝ))) ≤ rStar ^ p := by
    have h1 := Real.rpow_le_rpow hSpq_nonneg hSpq_le hp_pos.le
    dsimp [S_pq] at h1
    rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hr₀ j) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    exact h1
  have hpow_bound : ((∑ j : Fin n, r j) / (n : ℝ)) ^ (p * (q : ℝ)) ≤ rStar ^ p / (n : ℝ) :=
    hmean.trans (div_le_div_of_nonneg_right hSpq_pow_le hn_pos.le)
  refine ENNReal.ofReal_le_ofReal ?_
  have hstep := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ ↦ hr₀ j) hn_pos.le) _)
    hpow_bound (one_div_nonneg.mpr hpq_pos.le)
  rw [← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun j _ ↦ hr₀ j) hn_pos.le),
    mul_one_div_cancel hpq_pos.ne', Real.rpow_one] at hstep
  refine hstep.trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg hrStar_pos.le p) hn_pos.le,
    ← Real.rpow_mul hrStar_pos.le,
    show p * (1 / (p * (q : ℝ))) = 1 / (q : ℝ) by field_simp [hp_pos.ne', hq_pos.ne'],
    Real.div_rpow hrStar_pos.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le,
    show (1 / p) * (1 / (q : ℝ)) = 1 / (p * (q : ℝ)) by ring]

end Papers.arxiv_2309_15550
