module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical TV Concentration, Asymptotic Product TV Dichotomy, Compactness, and Lemma 1

Concentration of the empirical distribution $\hat{P}_{X^n}$ around $P_X$ for i.i.d. sequences,
the $0/1$ dichotomy for the asymptotic product total variation $\limsup_{n \to \infty}
d_{\mathrm{TV}}(P^{\otimes n}, Q^{\otimes n})$, conditional data-processing inequality for
$I(X; Y \mid Z)$, compactness attainment of $R(\Delta)$, $R^{(e)}(\Delta, \Pi)$, and
$R^{(s)}(\Delta, \Pi)$, and Lemma 1 ($\mathcal{R}^{(s)} \subseteq \mathcal{R}^{(e)}$) from
Niu–Gündüz–Bai–Han (`arXiv:2305.09318v2`, Sections II & IV).

## Main declarations

- `Papers.arxiv_2305_09318.expect_pmfTVDist_empiricalPMF_pi_le`,
  `Papers.arxiv_2305_09318.tendsto_expect_pmfTVDist_empiricalPMF_pi_zero`,
  `Papers.arxiv_2305_09318.tendsto_pmfTVDist_pi_one_of_ne`,
  `Papers.arxiv_2305_09318.asympProductTV_eq_one_of_ne`,
  `Papers.arxiv_2305_09318.pmfTVDist_pi_le_asympProductTV`.
- `Papers.arxiv_2305_09318.singleLetterCondMutualInfo_auxInducedChannel_le`,
  `Papers.arxiv_2305_09318.singleLetterCondMutualInfo_map_le`,
  `Papers.arxiv_2305_09318.singleLetterCondMutualInfo_map_equiv`,
  `Papers.arxiv_2305_09318.auxInducedChannel_map_equiv`,
  `Papers.arxiv_2305_09318.auxOutputCondMutualInfo_map_equiv`.
- `Papers.arxiv_2305_09318.exists_min_singleLetterCondMutualInfo`,
  `Papers.arxiv_2305_09318.exists_min_infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.exists_min_infoStrongRDP`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP_le_of_tendsto`,
  `Papers.arxiv_2305_09318.infoStrongRDP_le_of_tendsto`.
- `Papers.arxiv_2305_09318.strongMinusRegionGamma_subset_strongFullRegionGamma`,
  `Papers.arxiv_2305_09318.strongFullRegionGamma_subset_empiricalRegionGamma`,
  `Papers.arxiv_2305_09318.strongMinusRegionGamma_subset_empiricalRegionGamma`,
  `Papers.arxiv_2305_09318.strongPlusRegionGamma_subset_empiricalRegionGamma`,
  `Papers.arxiv_2305_09318.strongRegionGamma_subset_empiricalRegionGamma`,
  `Papers.arxiv_2305_09318.strongRegion_subset_empiricalRegion`,
  `Papers.arxiv_2305_09318.mem_strongRegionGamma_of_mem_strongFullRegionGamma`.

## Source correspondence

In `main.tex`:
- Section II, Definition 5 (lines 259, 276) & Lemma 1 (line 308):
  `asympProductTV_eq_one_of_ne` through `strongRegion_subset_empiricalRegion`.
- Section II, Theorems 2.3–2.4 (lines 320–335):
  `exists_min_infoEmpiricalRDP`, `exists_min_infoStrongRDP`, `infoEmpiricalRDP_le_of_tendsto`,
  `infoStrongRDP_le_of_tendsto`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

section EmpiricalConcentrationAndDichotomy
variable {X : Type*}

private lemma map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    p.map e b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha ((e.symm_apply_eq.mpr h).symm)
    simp [hne]

private lemma piSplit_toReal_general {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ j, PMF (α j)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_general {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (μ : ∀ j, PMF (α j)) (i : ι) (g : α i → ℝ) :
    (∑ z : ∀ j, α j, (PMF.pi μ z).toReal * g (z i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_general μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul_const {α : Type*} [Fintype α] {n : ℕ} (P : PMF α)
    {i j : Fin n} (hne : j ≠ i) (G : α → α → ℝ) :
    (∑ z : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) z).toReal * G (z i) (z j)) =
      ∑ a : α, ∑ b : α, (P a).toReal * (P b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ P) (eqv1 (a, rest))).toReal *
          G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (P a).toReal *
          ((PMF.pi (fun _ : {k // k ≠ i} ↦ P) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_general (fun _ : Fin n ↦ P) i a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul_general (fun _ : {k : Fin n // k ≠ i} ↦ P) j₀ (fun b ↦ G a b),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq_const {α : Type*} [Fintype α] {n : ℕ} (P : PMF α)
    {g : α → ℝ} (hmean : ∑ a : α, (P a).toReal * g a = 0) :
    (∑ z : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) z).toReal * (∑ i : Fin n, g (z i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (P a).toReal * (g a) ^ 2 := by
  have hexp : ∀ z : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ P) z).toReal * (∑ i : Fin n, g (z i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (PMF.pi (fun _ : Fin n ↦ P) z).toReal * (g (z i) * g (z j)) := fun z ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hrow : ∀ i : Fin n,
      (∑ z : Fin n → α, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ P) z).toReal * (g (z i) * g (z j))) =
        ∑ a : α, (P a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ z : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) z).toReal * (g (z i) * g (z j))) =
          if j = i then ∑ a : α, (P a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]
        exact sum_pi_eval_mul_general (fun _ : Fin n ↦ P) j (fun a ↦ (g a) ^ 2)
      · simp only [hji, ↓reduceIte]
        rw [sum_pi_pair_mul_const P hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (P a).toReal * (P b).toReal * (g a * g b)) =
            ((P a).toReal * g a) * ∑ b : α, (P b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, mul_zero]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_toReal_mul_abs_le_of_sq_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hsq : ∑ a : α, (μ a).toReal * (f a) ^ 2 ≤ B ^ 2) :
    ∑ a : α, (μ a).toReal * |f a| ≤ B := by
  set S : ℝ := ∑ a : α, (μ a).toReal * |f a|
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg (f a))
  have hvar_nn : 0 ≤ ∑ a : α, (μ a).toReal * (|f a| - S) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvar_eq : (∑ a : α, (μ a).toReal * (|f a| - S) ^ 2) =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2 := by
    have hpt : ∀ a : α, (μ a).toReal * (|f a| - S) ^ 2 =
        (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
          S ^ 2 * (μ a).toReal := fun a ↦ by
      calc (μ a).toReal * (|f a| - S) ^ 2
          = (μ a).toReal * |f a| ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by ring
        _ = (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by rw [sq_abs]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      μ.sum_toReal_eq_one, mul_one]
    change (∑ a : α, (μ a).toReal * (f a) ^ 2) - 2 * S * S + S ^ 2 =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2
    ring
  nlinarith

/-- Non-asymptotic $L^1$ concentration bound for the empirical distribution `empiricalPMF x` of
$n$ i.i.d.\ draws $x \sim P^{\otimes n}$:
$\mathbb{E}_{x \sim P^{\otimes n}}[d_{\mathrm{TV}}(\hat{P}_{x^n}, P)] \le
  \frac{|X|}{2 \sqrt{n}}$. -/
theorem expect_pmfTVDist_empiricalPMF_pi_le {n : ℕ} [NeZero n] [Fintype X] (P : PMF X) :
    (∑ x : Fin n → X,
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal * pmfTVDist (empiricalPMF x) P) ≤
      (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set Pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ P
  have coord_bound : ∀ a : X,
      (∑ x : Fin n → X, (Pₙ x).toReal * |(empiricalPMF x a).toReal - (P a).toReal|) ≤
        1 / Real.sqrt (n : ℝ) := fun a ↦ by
    let g : X → ℝ := fun b ↦ (if b = a then (1 : ℝ) else 0) - (P a).toReal
    have hg_mean : ∑ b : X, (P b).toReal * g b = 0 := by
      dsimp [g]
      simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_toReal_eq_one, mul_ite]
    have hg_sq : ∀ b : X, (g b) ^ 2 ≤ 1 := fun b ↦ by
      have hp0 : 0 ≤ (P a).toReal := ENNReal.toReal_nonneg
      have hp1 : (P a).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one a)
      dsimp [g]; split_ifs <;> nlinarith
    have hdiff : ∀ x : Fin n → X,
        (empiricalPMF x a).toReal - (P a).toReal = (n : ℝ)⁻¹ * ∑ i : Fin n, g (x i) := fun x ↦ by
      rw [toReal_empiricalPMF_apply]
      have hcard : ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
          ∑ i : Fin n, if x i = a then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, div_eq_inv_mul]
      dsimp [g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
    have hsq_le : (∑ x : Fin n → X,
        (Pₙ x).toReal * ((empiricalPMF x a).toReal - (P a).toReal) ^ 2) ≤
        (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      simp_rw [hdiff, mul_pow, ← mul_left_comm ((n : ℝ)⁻¹ ^ 2), ← Finset.mul_sum]
      rw [sum_pi_centered_sq_const P hg_mean]
      have hsum_sq : (∑ b : X, (P b).toReal * (g b) ^ 2) ≤ 1 := by
        calc ∑ b : X, (P b).toReal * (g b) ^ 2
            ≤ ∑ b : X, (P b).toReal * 1 :=
              Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (hg_sq b) ENNReal.toReal_nonneg
          _ = 1 := by simp [P.sum_toReal_eq_one]
      rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, one_div]
      calc (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ b : X, (P b).toReal * (g b) ^ 2)
          ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_sq hn_pos.le) (sq_nonneg _)
        _ = (n : ℝ)⁻¹ := by rw [sq, mul_one, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
    exact sum_toReal_mul_abs_le_of_sq_le Pₙ
      (fun x ↦ (empiricalPMF x a).toReal - (P a).toReal)
      (div_nonneg zero_le_one (Real.sqrt_nonneg _)) hsq_le
  have hsum : (∑ x : Fin n → X, (Pₙ x).toReal * pmfTVDist (empiricalPMF x) P) =
      2⁻¹ * ∑ a : X, ∑ x : Fin n → X,
        (Pₙ x).toReal * |(empiricalPMF x a).toReal - (P a).toReal| := by
    simp_rw [pmfTVDist_eq_half_sum_abs, ← mul_left_comm (2⁻¹ : ℝ), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  calc 2⁻¹ * ∑ a : X, ∑ x : Fin n → X,
        (Pₙ x).toReal * |(empiricalPMF x a).toReal - (P a).toReal|
      ≤ 2⁻¹ * ∑ _a : X, (1 / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ coord_bound a) (by norm_num)
    _ = (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The expected empirical total variation distance
$\mathbb{E}_{x \sim P^{\otimes (n+1)}}[d_{\mathrm{TV}}(\hat{P}_{x^{n+1}}, P)]$ tends to $0$ as
$n \to \infty$. -/
theorem tendsto_expect_pmfTVDist_empiricalPMF_pi_zero [Fintype X] (P : PMF X) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ x : Fin (n + 1) → X,
        (PMF.pi (fun _ : Fin (n + 1) ↦ P) x).toReal * pmfTVDist (empiricalPMF x) P)
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (1 / ((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hinv; rwa [Real.sqrt_zero] at hc
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ (Fintype.card X : ℝ) / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hm := (tendsto_const_nhds (x := (Fintype.card X : ℝ) / 2)).mul hsqrt
    rw [mul_zero] at hm
    refine hm.congr fun n ↦ ?_
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  refine squeeze_zero
    (fun n ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
    (fun n ↦ expect_pmfTVDist_empiricalPMF_pi_le P) hrhs

private lemma pmfSetProb_sub_le_pmfTVDist {α : Type*} [Fintype α] (P Q : PMF α) (A : Set α) :
    pmfSetProb P A - pmfSetProb Q A ≤ pmfTVDist P Q := by
  have hbdd : BddAbove (Set.range fun S : Set α ↦ |pmfSetProb P S - pmfSetProb Q S|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨S, rfl⟩
    have hP0 : 0 ≤ pmfSetProb P S := by
      rw [pmfSetProb_def]
      exact Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
    have hP1 : pmfSetProb P S ≤ 1 := by
      rw [pmfSetProb_def]
      exact (Finset.sum_le_sum fun x _ ↦
        Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x).trans_eq P.sum_toReal_eq_one
    have hQ0 : 0 ≤ pmfSetProb Q S := by
      rw [pmfSetProb_def]
      exact Finset.sum_nonneg fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
    have hQ1 : pmfSetProb Q S ≤ 1 := by
      rw [pmfSetProb_def]
      exact (Finset.sum_le_sum fun x _ ↦
        Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) x).trans_eq Q.sum_toReal_eq_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [pmfTVDist_eq_iSup_abs_sub]
  exact (le_abs_self _).trans (le_ciSup hbdd A)

/-- **Quantitative product total variation dichotomy**: for any two distributions $P, Q$ on a
finite alphabet `X`, blocklength $n \ge 1$, and threshold $c < 1$, if
$d_{\mathrm{TV}}(P^{\otimes n}, Q^{\otimes n}) \le c$, then
$$d_{\mathrm{TV}}(P, Q) \le \frac{3 |\mathcal{X}|}{(1 - c) \sqrt{n}}.$$ -/
theorem pmfTVDist_le_of_pmfTVDist_pi_le {n : ℕ} [NeZero n] [Fintype X] (P Q : PMF X)
    {c : ℝ} (hc : c < 1)
    (htv : pmfTVDist (PMF.pi fun _ : Fin n ↦ P) (PMF.pi fun _ : Fin n ↦ Q) ≤ c) :
    pmfTVDist P Q ≤ 3 * (Fintype.card X : ℝ) / ((1 - c) * Real.sqrt (n : ℝ)) := by
  by_cases heq : P = Q
  · subst heq; rw [pmfTVDist_self]; positivity
  · set δ : ℝ := pmfTVDist P Q
    have hδ_pos : 0 < δ :=
      lt_of_le_of_ne (pmfTVDist_nonneg P Q) (Ne.symm (pmfTVDist_eq_zero_iff.not.mpr heq))
    set Pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ P
    set Qₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ Q
    set eP : ℝ := ∑ x : Fin n → X, (Pₙ x).toReal * pmfTVDist (empiricalPMF x) P
    set eQ : ℝ := ∑ x : Fin n → X, (Qₙ x).toReal * pmfTVDist (empiricalPMF x) Q
    let A : Set (Fin n → X) := {x | pmfTVDist (empiricalPMF x) P ≤ δ / 3}
    have htv_ge : pmfSetProb Pₙ A - pmfSetProb Qₙ A ≤ pmfTVDist Pₙ Qₙ :=
      pmfSetProb_sub_le_pmfTVDist Pₙ Qₙ A
    have hP_compl : 1 - pmfSetProb Pₙ A ≤ (3 / δ) * eP := by
      have h1 : 1 - pmfSetProb Pₙ A = ∑ x : Fin n → X, Aᶜ.indicator (fun a ↦ (Pₙ a).toReal) x := by
        rw [← Pₙ.sum_toReal_eq_one, pmfSetProb_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
      rw [h1, show (3 / δ) * eP = ∑ x : Fin n → X,
          (3 / δ) * ((Pₙ x).toReal * pmfTVDist (empiricalPMF x) P) from Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
        exact mul_nonneg (div_nonneg (by norm_num) hδ_pos.le)
          (mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
      · rw [Set.indicator_of_mem (Set.mem_compl hx)]
        have hgt : δ / 3 < pmfTVDist (empiricalPMF x) P := not_le.mp hx
        have hratio : 1 ≤ (3 / δ) * pmfTVDist (empiricalPMF x) P := by
          rw [div_mul_eq_mul_div, one_le_div₀ hδ_pos]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := Pₙ x)]
    have hQ_A : pmfSetProb Qₙ A ≤ (3 / δ) * eQ := by
      rw [pmfSetProb_def, show (3 / δ) * eQ = ∑ x : Fin n → X,
          (3 / δ) * ((Qₙ x).toReal * pmfTVDist (empiricalPMF x) Q) from Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have htri := pmfTVDist_triangle P (empiricalPMF x) Q
        rw [pmfTVDist_comm P (empiricalPMF x)] at htri
        have hge : δ / 3 ≤ pmfTVDist (empiricalPMF x) Q := by
          change pmfTVDist (empiricalPMF x) P ≤ δ / 3 at hx; linarith
        have hratio : 1 ≤ (3 / δ) * pmfTVDist (empiricalPMF x) Q := by
          rw [div_mul_eq_mul_div, one_le_div₀ hδ_pos]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := Qₙ x)]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (div_nonneg (by norm_num) hδ_pos.le)
          (mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
    have heP_le : eP ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
      expect_pmfTVDist_empiricalPMF_pi_le P
    have heQ_le : eQ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
      expect_pmfTVDist_empiricalPMF_pi_le Q
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
    have h1c_le : 1 - c ≤ (3 / δ) * ((Fintype.card X : ℝ) / Real.sqrt (n : ℝ)) := by
      have h3δ_nn : 0 ≤ 3 / δ := div_nonneg (by norm_num) hδ_pos.le
      have hmul : (3 / δ) * (eP + eQ) ≤ (3 / δ) * ((Fintype.card X : ℝ) / Real.sqrt (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ h3δ_nn
        have : (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) +
            (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) =
            (Fintype.card X : ℝ) / Real.sqrt (n : ℝ) := by ring
        linarith
      linarith
    have hprod_le : δ * ((1 - c) * Real.sqrt (n : ℝ)) ≤ 3 * (Fintype.card X : ℝ) := by
      have hstep : (1 - c) * (δ * Real.sqrt (n : ℝ)) ≤ 3 * (Fintype.card X : ℝ) := by
        have hrew : (3 / δ) * ((Fintype.card X : ℝ) / Real.sqrt (n : ℝ)) =
            3 * (Fintype.card X : ℝ) / (δ * Real.sqrt (n : ℝ)) := by ring
        rw [hrew, le_div_iff₀ (mul_pos hδ_pos hsqrt_pos)] at h1c_le
        exact h1c_le
      linarith
    exact (le_div_iff₀ (mul_pos h1c_pos hsqrt_pos)).mpr hprod_le

/-- For any two distinct distributions $P \ne Q$ on a finite alphabet `X`, the product total
variation distance $d_{\mathrm{TV}}(P^{\otimes (n+1)}, Q^{\otimes (n+1)})$ tends to $1$ as
$n \to \infty$. -/
theorem tendsto_pmfTVDist_pi_one_of_ne [Fintype X] {P Q : PMF X} (hne : P ≠ Q) :
    Filter.Tendsto
      (fun n : ℕ ↦
        pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q))
      Filter.atTop (nhds 1) := by
  set δ : ℝ := pmfTVDist P Q
  have hδ_pos : 0 < δ :=
    lt_of_le_of_ne (pmfTVDist_nonneg P Q) (Ne.symm (pmfTVDist_eq_zero_iff.not.mpr hne))
  let eP : ℕ → ℝ := fun n ↦ ∑ x : Fin (n + 1) → X,
    (PMF.pi (fun _ : Fin (n + 1) ↦ P) x).toReal * pmfTVDist (empiricalPMF x) P
  let eQ : ℕ → ℝ := fun n ↦ ∑ x : Fin (n + 1) → X,
    (PMF.pi (fun _ : Fin (n + 1) ↦ Q) x).toReal * pmfTVDist (empiricalPMF x) Q
  have hlower : ∀ n : ℕ,
      1 - (3 / δ) * eP n - (3 / δ) * eQ n ≤
        pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q) := fun n ↦ by
    set Pₙ : PMF (Fin (n + 1) → X) := PMF.pi fun _ : Fin (n + 1) ↦ P
    set Qₙ : PMF (Fin (n + 1) → X) := PMF.pi fun _ : Fin (n + 1) ↦ Q
    let A : Set (Fin (n + 1) → X) := {x | pmfTVDist (empiricalPMF x) P ≤ δ / 3}
    have htv_ge : pmfSetProb Pₙ A - pmfSetProb Qₙ A ≤ pmfTVDist Pₙ Qₙ :=
      pmfSetProb_sub_le_pmfTVDist Pₙ Qₙ A
    have hP_compl : 1 - pmfSetProb Pₙ A ≤ (3 / δ) * eP n := by
      have h1 : 1 - pmfSetProb Pₙ A = ∑ x : Fin (n + 1) → X,
          Aᶜ.indicator (fun a ↦ (Pₙ a).toReal) x := by
        rw [← Pₙ.sum_toReal_eq_one, pmfSetProb_def, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
      rw [h1, show (3 / δ) * eP n = ∑ x : Fin (n + 1) → X,
          (3 / δ) * ((Pₙ x).toReal * pmfTVDist (empiricalPMF x) P) from Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
        exact mul_nonneg (div_nonneg (by norm_num) hδ_pos.le)
          (mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
      · rw [Set.indicator_of_mem (Set.mem_compl hx)]
        have hgt : δ / 3 < pmfTVDist (empiricalPMF x) P := not_le.mp hx
        have hratio : 1 ≤ (3 / δ) * pmfTVDist (empiricalPMF x) P := by
          rw [div_mul_eq_mul_div, one_le_div₀ hδ_pos]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := Pₙ x)]
    have hQ_A : pmfSetProb Qₙ A ≤ (3 / δ) * eQ n := by
      rw [pmfSetProb_def, show (3 / δ) * eQ n = ∑ x : Fin (n + 1) → X,
          (3 / δ) * ((Qₙ x).toReal * pmfTVDist (empiricalPMF x) Q) from Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
        have htri := pmfTVDist_triangle P (empiricalPMF x) Q
        rw [pmfTVDist_comm P (empiricalPMF x)] at htri
        have hge : δ / 3 ≤ pmfTVDist (empiricalPMF x) Q := by
          change pmfTVDist (empiricalPMF x) P ≤ δ / 3 at hx; linarith
        have hratio : 1 ≤ (3 / δ) * pmfTVDist (empiricalPMF x) Q := by
          rw [div_mul_eq_mul_div, one_le_div₀ hδ_pos]; linarith
        nlinarith [ENNReal.toReal_nonneg (a := Qₙ x)]
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (div_nonneg (by norm_num) hδ_pos.le)
          (mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
    linarith
  have ht_low : Filter.Tendsto (fun n : ℕ ↦ 1 - (3 / δ) * eP n - (3 / δ) * eQ n)
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (3 / δ) * eP n - (3 / δ) * eQ n)
        Filter.atTop (nhds (1 - (3 / δ) * 0 - (3 / δ) * 0)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 3 / δ)).mul
          (tendsto_expect_pmfTVDist_empiricalPMF_pi_zero P))).sub
        ((tendsto_const_nhds (x := 3 / δ)).mul
          (tendsto_expect_pmfTVDist_empiricalPMF_pi_zero Q))
    rwa [mul_zero, sub_zero, sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds
    hlower (fun _ ↦ pmfTVDist_le_one _ _)

/-- **Asymptotic product total variation dichotomy**: whenever $P \ne Q$,
$\mathrm{asympProductTV}\,P\,Q = 1$. -/
theorem asympProductTV_eq_one_of_ne [Fintype X] {P Q : PMF X} (hne : P ≠ Q) :
    asympProductTV P Q = 1 := by
  rw [asympProductTV_def]
  exact (tendsto_pmfTVDist_pi_one_of_ne hne).limsup_eq

/-- For every blocklength $n \in \mathbb{N}$, the $n$-fold product total variation distance is
bounded above by `asympProductTV P Q`. -/
theorem pmfTVDist_pi_le_asympProductTV {n : ℕ} [Fintype X] (P Q : PMF X) :
    pmfTVDist (PMF.pi fun _ : Fin n ↦ P) (PMF.pi fun _ : Fin n ↦ Q) ≤ asympProductTV P Q := by
  by_cases h : P = Q
  · subst h; simp
  · rw [asympProductTV_eq_one_of_ne h]; exact pmfTVDist_le_one _ _

end EmpiricalConcentrationAndDichotomy

/-! ### Conditional data processing, compactness attainment, and Lemma 1 -/

section DataProcessingCompactnessAndLemma1
variable {X Z U U' Y : Type*}

private lemma sum_toReal_mul_comp_pmf {α β : Type*} [Fintype α] [Fintype β] (q : PMF α)
    (f : α → β) (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma pmfShannonEntropyReal_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : PMF α) :
    pmfShannonEntropyReal (p.map e) = pmfShannonEntropyReal p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let em : α ≃ᵐ β := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [← shannonEntropyReal_toMeasure (p.map e), ← shannonEntropyReal_toMeasure p]
  change shannonEntropyReal ((p.map em).toMeasure) = _
  rw [← PMF.toMeasure_map _ _ em.measurable, shannonEntropyReal_map_equiv em]

/-- **Conditional data-processing inequality for auxiliary channels**: under the Markov condition
$X \perp Y \mid (U, Z)$ represented by `auxInducedChannel W_U W_Y`,
$I(X; Y \mid Z) \le I(X; U \mid Z)$. -/
theorem singleLetterCondMutualInfo_auxInducedChannel_le [Fintype X] [Fintype Z] [Fintype U]
    [Fintype Y] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) :
    singleLetterCondMutualInfo P_XZ (auxInducedChannel W_U W_Y) ≤
      singleLetterCondMutualInfo P_XZ W_U := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  set q_XZU : PMF ((X × Z) × U) := channelJointPMF P_XZ W_U
  set q_UZ : PMF (U × Z) := q_XZU.map (fun xzu ↦ (xzu.2, xzu.1.2))
  set q_XZY : PMF ((X × Z) × Y) := channelJointPMF P_XZ (auxInducedChannel W_U W_Y)
  set J : PMF (((X × Z) × U) × Y) := channelJointPMF q_XZU (fun xzu ↦ W_Y (xzu.2, xzu.1.2))
  have hJ_XZY : J.map (fun ω ↦ (ω.1.1, ω.2)) = q_XZY := by
    dsimp [J, q_XZU, q_XZY]
    simp only [channelJointPMF_def, auxInducedChannel_def, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hJ_UZY : J.map (fun ω ↦ ((ω.1.2, ω.1.1.2), ω.2)) = channelJointPMF q_UZ W_Y := by
    dsimp [J, q_XZU, q_UZ]
    simp only [channelJointPMF_def, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
  have hJ_YZ : J.map (fun ω ↦ (ω.2, ω.1.1.2)) = q_XZY.map (fun xzy ↦ (xzy.2, xzy.1.2)) := by
    rw [← hJ_XZY, PMF.map_comp]; rfl
  have hmarkov : pmfShannonEntropyReal J - pmfShannonEntropyReal q_XZU =
      pmfShannonEntropyReal (channelJointPMF q_UZ W_Y) - pmfShannonEntropyReal q_UZ := by
    rw [pmfShannonEntropyReal_channelJointPMF q_XZU (fun xzu ↦ W_Y (xzu.2, xzu.1.2)),
      pmfShannonEntropyReal_channelJointPMF q_UZ W_Y,
      sum_toReal_mul_comp_pmf q_XZU (fun xzu ↦ (xzu.2, xzu.1.2))
        (fun uz ↦ pmfShannonEntropyReal (W_Y uz))]
    ring
  have hU_m : AEMeasurable (fun ω : ((X × Z) × U) × Y ↦ ω.1.1.1) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hV_m : AEMeasurable (fun ω : ((X × Z) × U) × Y ↦ ω.1.2) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hW_m : AEMeasurable (fun ω : ((X × Z) × U) × Y ↦ (ω.2, ω.1.1.2)) J.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hnn := condMutualInfoRVReal_nonneg hU_m hV_m hW_m
  rw [condMutualInfoRVReal_eq_joint hU_m hV_m hW_m] at hnn
  have h1 : shannonEntropyRVReal (fun ω : ((X × Z) × U) × Y ↦ (ω.1.1.1, (ω.2, ω.1.1.2)))
      J.toMeasure = pmfShannonEntropyReal q_XZY := by
    let e1 : (X × Z) × Y ≃ X × (Y × Z) :=
      { toFun := fun w ↦ (w.1.1, (w.2, w.1.2)), invFun := fun w ↦ ((w.1, w.2.2), w.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω : ((X × Z) × U) × Y ↦ (ω.1.1.1, (ω.2, ω.1.1.2))) J
        Measurable.of_discrete,
      shannonEntropyReal_toMeasure,
      show (J.map fun ω : ((X × Z) × U) × Y ↦ (ω.1.1.1, (ω.2, ω.1.1.2))) =
        (J.map fun ω ↦ (ω.1.1, ω.2)).map e1 by rw [PMF.map_comp]; rfl,
      hJ_XZY, pmfShannonEntropyReal_map_equiv e1]
  have h2 : shannonEntropyRVReal (fun ω : ((X × Z) × U) × Y ↦ (ω.1.2, (ω.2, ω.1.1.2)))
      J.toMeasure = pmfShannonEntropyReal (channelJointPMF q_UZ W_Y) := by
    let e2 : (U × Z) × Y ≃ U × (Y × Z) :=
      { toFun := fun w ↦ (w.1.1, (w.2, w.1.2)), invFun := fun w ↦ ((w.1, w.2.2), w.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω : ((X × Z) × U) × Y ↦ (ω.1.2, (ω.2, ω.1.1.2))) J
        Measurable.of_discrete,
      shannonEntropyReal_toMeasure,
      show (J.map fun ω : ((X × Z) × U) × Y ↦ (ω.1.2, (ω.2, ω.1.1.2))) =
        (J.map fun ω ↦ ((ω.1.2, ω.1.1.2), ω.2)).map e2 by rw [PMF.map_comp]; rfl,
      hJ_UZY, pmfShannonEntropyReal_map_equiv e2]
  have h3 : shannonEntropyRVReal (fun ω : ((X × Z) × U) × Y ↦ ((ω.1.1.1, ω.1.2), (ω.2, ω.1.1.2)))
      J.toMeasure = pmfShannonEntropyReal J := by
    let e3 : ((X × Z) × U) × Y ≃ (X × U) × (Y × Z) :=
      { toFun := fun w ↦ ((w.1.1.1, w.1.2), (w.2, w.1.1.2))
        invFun := fun w ↦ (((w.1.1, w.2.2), w.1.2), w.2.1)
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω : ((X × Z) × U) × Y ↦ ((ω.1.1.1, ω.1.2), (ω.2, ω.1.1.2))) J
        Measurable.of_discrete,
      shannonEntropyReal_toMeasure,
      show (J.map fun ω : ((X × Z) × U) × Y ↦ ((ω.1.1.1, ω.1.2), (ω.2, ω.1.1.2))) =
        J.map e3 from rfl,
      pmfShannonEntropyReal_map_equiv e3]
  have h4 : shannonEntropyRVReal (fun ω : ((X × Z) × U) × Y ↦ (ω.2, ω.1.1.2))
      J.toMeasure = pmfShannonEntropyReal (q_XZY.map fun xzy ↦ (xzy.2, xzy.1.2)) := by
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω : ((X × Z) × U) × Y ↦ (ω.2, ω.1.1.2)) J Measurable.of_discrete,
      shannonEntropyReal_toMeasure, hJ_YZ]
  rw [h1, h2, h3, h4] at hnn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [singleLetterCondMutualInfo_def, singleLetterCondMutualInfo_def]
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
  change (pmfShannonEntropyReal P_XZ / Real.log 2 +
      pmfShannonEntropyReal (q_XZY.map fun xzy ↦ (xzy.2, xzy.1.2)) / Real.log 2 -
      pmfShannonEntropyReal (P_XZ.map Prod.snd) / Real.log 2 -
      pmfShannonEntropyReal q_XZY / Real.log 2) ≤
    (pmfShannonEntropyReal P_XZ / Real.log 2 +
      pmfShannonEntropyReal q_UZ / Real.log 2 -
      pmfShannonEntropyReal (P_XZ.map Prod.snd) / Real.log 2 -
      pmfShannonEntropyReal q_XZU / Real.log 2)
  have hdiv : 0 ≤ (pmfShannonEntropyReal q_UZ - pmfShannonEntropyReal q_XZU -
      pmfShannonEntropyReal (q_XZY.map fun xzy ↦ (xzy.2, xzy.1.2)) +
      pmfShannonEntropyReal q_XZY) / Real.log 2 :=
    div_nonneg (by linarith) hlog2.le
  linarith [
    show (pmfShannonEntropyReal q_UZ - pmfShannonEntropyReal q_XZU -
        pmfShannonEntropyReal (q_XZY.map fun xzy ↦ (xzy.2, xzy.1.2)) +
        pmfShannonEntropyReal q_XZY) / Real.log 2 =
      (pmfShannonEntropyReal P_XZ / Real.log 2 +
        pmfShannonEntropyReal q_UZ / Real.log 2 -
        pmfShannonEntropyReal (P_XZ.map Prod.snd) / Real.log 2 -
        pmfShannonEntropyReal q_XZU / Real.log 2) -
      (pmfShannonEntropyReal P_XZ / Real.log 2 +
        pmfShannonEntropyReal (q_XZY.map fun xzy ↦ (xzy.2, xzy.1.2)) / Real.log 2 -
        pmfShannonEntropyReal (P_XZ.map Prod.snd) / Real.log 2 -
        pmfShannonEntropyReal q_XZY / Real.log 2) by ring]

/-- Post-processing the output of a channel `W_U : X × Z → PMF U` by a deterministic map
`f : U → U'` cannot increase `singleLetterCondMutualInfo`. -/
theorem singleLetterCondMutualInfo_map_le [Fintype X] [Fintype Z] [Fintype U] [Fintype U']
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (f : U → U') :
    singleLetterCondMutualInfo P_XZ (fun xz ↦ (W_U xz).map f) ≤
      singleLetterCondMutualInfo P_XZ W_U := by
  have h := singleLetterCondMutualInfo_auxInducedChannel_le P_XZ W_U (fun uz ↦ PMF.pure (f uz.1))
  have heq : auxInducedChannel W_U (fun uz ↦ PMF.pure (f uz.1)) =
      fun xz ↦ (W_U xz).map f := by
    funext xz; rw [auxInducedChannel_def]
    exact PMF.bind_pure_comp f (W_U xz)
  rwa [heq] at h

/-- `singleLetterCondMutualInfo` is invariant under relabeling the output alphabet by an
equivalence `e : U ≃ U'`. -/
@[simp]
theorem singleLetterCondMutualInfo_map_equiv [Fintype X] [Fintype Z] [Fintype U] [Fintype U']
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (e : U ≃ U') :
    singleLetterCondMutualInfo P_XZ (fun xz ↦ (W_U xz).map e) =
      singleLetterCondMutualInfo P_XZ W_U := by
  refine le_antisymm (singleLetterCondMutualInfo_map_le P_XZ W_U e) ?_
  have h := singleLetterCondMutualInfo_map_le P_XZ (fun xz ↦ (W_U xz).map e) e.symm
  have hcomp : (fun xz ↦ ((W_U xz).map e).map e.symm) = W_U := by
    funext xz; rw [PMF.map_comp, show (⇑e.symm ∘ ⇑e) = id from funext e.left_inv, PMF.map_id]
  rwa [hcomp] at h

/-- Relabeling the auxiliary alphabet along `e : U ≃ U'` preserves `auxInducedChannel`. -/
@[simp]
theorem auxInducedChannel_map_equiv (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) (e : U ≃ U') :
    auxInducedChannel (fun xz ↦ (W_U xz).map e) (fun u'z ↦ W_Y (e.symm u'z.1, u'z.2)) =
      auxInducedChannel W_U W_Y := by
  funext xz; rw [auxInducedChannel_def, auxInducedChannel_def]; dsimp only
  rw [PMF.bind_map]; congr 1; funext u; simp

/-- Relabeling the auxiliary alphabet along `e : U ≃ U'` preserves `auxOutputCondMutualInfo`. -/
@[simp]
theorem auxOutputCondMutualInfo_map_equiv [Fintype Z] [Fintype U] [Fintype U'] [Fintype Y]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) (e : U ≃ U') :
    auxOutputCondMutualInfo P_XZ (fun xz ↦ (W_U xz).map e)
        (fun u'z ↦ W_Y (e.symm u'z.1, u'z.2)) =
      auxOutputCondMutualInfo P_XZ W_U W_Y := by
  rw [auxOutputCondMutualInfo_def, auxOutputCondMutualInfo_def,
    singleLetterCondMutualInfo_def, singleLetterCondMutualInfo_def]
  let P_UZ : PMF (U × Z) := (channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))
  let P_U'Z : PMF (U' × Z) :=
    (channelJointPMF P_XZ (fun xz ↦ (W_U xz).map e)).map (fun xzu ↦ (xzu.2, xzu.1.2))
  have hP : P_U'Z = P_UZ.map (Prod.map e id) := by
    dsimp only [P_U'Z, P_UZ]
    rw [channelJointPMF_def, channelJointPMF_def, PMF.map_bind, PMF.map_bind, PMF.map_bind]
    congr 1; funext xz; rw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  have hJ : channelJointPMF P_U'Z (fun u'z ↦ W_Y (e.symm u'z.1, u'z.2)) =
      (channelJointPMF P_UZ W_Y).map (Prod.map (Prod.map e id) id) := by
    rw [hP, channelJointPMF_def, channelJointPMF_def, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨u, z⟩; dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    rw [e.symm_apply_apply, PMF.map_comp]; rfl
  have h1 : pmfEntropyBase 2 P_U'Z = pmfEntropyBase 2 P_UZ := by
    rw [hP, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def]
    congr 1; exact pmfShannonEntropyReal_map_of_injective _
      (e.injective.prodMap Function.injective_id)
  have h2 : (channelJointPMF P_U'Z (fun u'z ↦ W_Y (e.symm u'z.1, u'z.2))).map
      (fun xzy ↦ (xzy.2, xzy.1.2)) =
      (channelJointPMF P_UZ W_Y).map (fun xzy ↦ (xzy.2, xzy.1.2)) := by rw [hJ, PMF.map_comp]; rfl
  have h3 : P_U'Z.map Prod.snd = P_UZ.map Prod.snd := by rw [hP, PMF.map_comp]; rfl
  have h4 : pmfEntropyBase 2 (channelJointPMF P_U'Z (fun u'z ↦ W_Y (e.symm u'z.1, u'z.2))) =
      pmfEntropyBase 2 (channelJointPMF P_UZ W_Y) := by
    rw [hJ, pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def]
    congr 1; exact pmfShannonEntropyReal_map_of_injective _
      ((e.injective.prodMap Function.injective_id).prodMap Function.injective_id)
  change pmfEntropyBase 2 P_U'Z + _ - pmfEntropyBase 2 (P_U'Z.map Prod.snd) - _ =
    pmfEntropyBase 2 P_UZ + _ - pmfEntropyBase 2 (P_UZ.map Prod.snd) - _
  rw [h1, h2, h3, h4]

private lemma map_uz_apply [Fintype X]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (u : U) (z : Z) :
    ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) (u, z) =
      ∑ x : X, P_XZ (x, z) * W_U (x, z) u := by
  let e : (X × Z) × U ≃ X × (U × Z) :=
    { toFun := fun xzu ↦ (xzu.1.1, (xzu.2, xzu.1.2))
      invFun := fun w ↦ ((w.1, w.2.2), w.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hcomp : (channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2)) =
      ((channelJointPMF P_XZ W_U).map e).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_snd_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_equiv_apply e, show e.symm (x, (u, z)) = ((x, z), u) from rfl, channelJointPMF_apply]

private def channelKernelSimplex (X Z : Type*) [Fintype X] :
    Set ((X × Z) × X → ℝ) :=
  {w | (∀ xzy, 0 ≤ w xzy) ∧ (∀ xz, ∑ y : X, w (xz, y) = 1)}

private lemma isCompact_channelKernelSimplex (X Z : Type*) [Fintype X] :
    IsCompact (channelKernelSimplex X Z) := by
  have heq : channelKernelSimplex X Z =
      (⋂ xzy : (X × Z) × X, {w : (X × Z) × X → ℝ | 0 ≤ w xzy}) ∩
      (⋂ xz : X × Z, {w : (X × Z) × X → ℝ | ∑ y : X, w (xz, y) = 1}) := by
    ext w; simp [channelKernelSimplex]
  have hclosed : IsClosed (channelKernelSimplex X Z) := by
    rw [heq]
    exact (isClosed_iInter fun xzy ↦
      isClosed_le continuous_const (continuous_apply xzy)).inter
      (isClosed_iInter fun xz ↦ isClosed_eq (by fun_prop) continuous_const)
  have hsub : channelKernelSimplex X Z ⊆ Set.Icc (0 : (X × Z) × X → ℝ) 1 := fun w ⟨hw0, hw1⟩ ↦
    ⟨hw0, fun ⟨xz, y⟩ ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 (xz, y'))
      (Finset.mem_univ y)).trans_eq (hw1 xz)⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private def kernelDistortionFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (w : (X × Z) × X → ℝ) : ℝ :=
  ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * w (xz, y) * D xz.1 y

private lemma continuous_kernelDistortionFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z))
    (D : X → X → ℝ) : Continuous (kernelDistortionFun P_XZ D) := by
  unfold kernelDistortionFun
  fun_prop

private def kernelOutputTVFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z))
    (w : (X × Z) × X → ℝ) : ℝ :=
  2⁻¹ * ∑ y : X,
    |(P_XZ.map Prod.fst y).toReal - ∑ xz : X × Z, (P_XZ xz).toReal * w (xz, y)|

private lemma continuous_kernelOutputTVFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) :
    Continuous (kernelOutputTVFun P_XZ) := by
  unfold kernelOutputTVFun
  fun_prop

private def kernelCondMutualInfoFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z))
    (w : (X × Z) × X → ℝ) : ℝ :=
  pmfEntropyBase 2 P_XZ +
    (∑ yz : X × Z, Real.negMulLog (∑ x : X, (P_XZ (x, yz.2)).toReal * w ((x, yz.2), yz.1))) /
      Real.log 2 -
    pmfEntropyBase 2 (P_XZ.map Prod.snd) -
    (∑ xzy : (X × Z) × X, Real.negMulLog ((P_XZ xzy.1).toReal * w xzy)) / Real.log 2

private lemma continuous_kernelCondMutualInfoFun [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) :
    Continuous (kernelCondMutualInfoFun P_XZ) := by
  unfold kernelCondMutualInfoFun
  have h1 : Continuous fun w : (X × Z) × X → ℝ ↦
      ∑ yz : X × Z, Real.negMulLog (∑ x : X, (P_XZ (x, yz.2)).toReal * w ((x, yz.2), yz.1)) := by
    have _ := Real.continuous_negMulLog
    fun_prop
  have h2 : Continuous fun w : (X × Z) × X → ℝ ↦
      ∑ xzy : (X × Z) × X, Real.negMulLog ((P_XZ xzy.1).toReal * w xzy) := by
    have _ := Real.continuous_negMulLog
    fun_prop
  exact ((continuous_const.add (h1.div_const _)).sub continuous_const).sub (h2.div_const _)

private lemma kernelCondMutualInfoFun_eq [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z))
    (W : X × Z → PMF X) :
    kernelCondMutualInfoFun P_XZ (fun xzy ↦ (W xzy.1 xzy.2).toReal) =
      singleLetterCondMutualInfo P_XZ W := by
  dsimp [kernelCondMutualInfoFun]
  rw [singleLetterCondMutualInfo_def,
    pmfEntropyBase_def 2 ((channelJointPMF P_XZ W).map (fun xzy ↦ (xzy.2, xzy.1.2))),
    pmfEntropyBase_def 2 (channelJointPMF P_XZ W)]
  simp only [Nat.cast_ofNat]
  have h1 : (∑ yz : X × Z,
      Real.negMulLog (∑ x : X, (P_XZ (x, yz.2)).toReal * (W (x, yz.2) yz.1).toReal)) =
      ∑ yz : X × Z, Real.negMulLog
        (((channelJointPMF P_XZ W).map (fun xzy ↦ (xzy.2, xzy.1.2)) yz).toReal) := by
    refine Finset.sum_congr rfl fun ⟨y, z⟩ _ ↦ ?_
    congr 1
    rw [map_uz_apply P_XZ W y z, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top (P_XZ.apply_ne_top _) ((W _).apply_ne_top _)]
    exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul.symm
  have h2 :
      (∑ xzy : (X × Z) × X, Real.negMulLog ((P_XZ xzy.1).toReal * (W xzy.1 xzy.2).toReal)) =
      ∑ xzy : (X × Z) × X, Real.negMulLog (channelJointPMF P_XZ W xzy).toReal :=
    Finset.sum_congr rfl fun ⟨xz, y⟩ _ ↦ by rw [channelJointPMF_apply, ENNReal.toReal_mul]
  rw [h1, h2]

private lemma kernelOutputTVFun_eq [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z))
    (W : X × Z → PMF X) :
    kernelOutputTVFun P_XZ (fun xzy ↦ (W xzy.1 xzy.2).toReal) =
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W) := by
  rw [kernelOutputTVFun, pmfTVDist_eq_half_sum_abs]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 2; rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply]

private lemma exists_pmf_of_mem_simplex [Fintype X]
    {w : (X × Z) × X → ℝ} (hw : w ∈ channelKernelSimplex X Z) :
    ∃ W : X × Z → PMF X, ∀ xz y, (W xz y).toReal = w (xz, y) :=
  ⟨fun xz ↦ PMF.ofFintype (fun y ↦ ENNReal.ofReal (w (xz, y))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hw.1 (xz, y), hw.2 xz, ENNReal.ofReal_one]),
    fun xz y ↦ ENNReal.toReal_ofReal (hw.1 (xz, y))⟩

private lemma exists_min_channelKernelSimplex [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (S : Set ((X × Z) × X → ℝ)) (hS_closed : IsClosed S)
    (hS_ne : (channelKernelSimplex X Z ∩ S).Nonempty) :
    ∃ W_Y₀ : X × Z → PMF X,
      (fun xzy : (X × Z) × X ↦ (W_Y₀ xzy.1 xzy.2).toReal) ∈ S ∧
      ∀ W : X × Z → PMF X, (fun xzy : (X × Z) × X ↦ (W xzy.1 xzy.2).toReal) ∈ S →
        singleLetterCondMutualInfo P_XZ W_Y₀ ≤ singleLetterCondMutualInfo P_XZ W := by
  have hK_comp : IsCompact (channelKernelSimplex X Z ∩ S) :=
    (isCompact_channelKernelSimplex X Z).inter_right hS_closed
  obtain ⟨w₀, ⟨hw₀_simp, hw₀_S⟩, hw₀_min⟩ :=
    hK_comp.exists_isMinOn hS_ne (continuous_kernelCondMutualInfoFun P_XZ).continuousOn
  obtain ⟨W_Y₀, hW₀_toReal⟩ := exists_pmf_of_mem_simplex hw₀_simp
  have hW₀_fn : (fun xzy : (X × Z) × X ↦ (W_Y₀ xzy.1 xzy.2).toReal) = w₀ :=
    funext fun ⟨xz, y⟩ ↦ hW₀_toReal xz y
  refine ⟨W_Y₀, hW₀_fn ▸ hw₀_S, fun W hWS ↦ ?_⟩
  have hmem : (fun xzy : (X × Z) × X ↦ (W xzy.1 xzy.2).toReal) ∈ channelKernelSimplex X Z ∩ S :=
    ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W xz).sum_toReal_eq_one⟩, hWS⟩
  have hle : kernelCondMutualInfoFun P_XZ w₀ ≤
      kernelCondMutualInfoFun P_XZ (fun xzy ↦ (W xzy.1 xzy.2).toReal) := hw₀_min hmem
  rwa [← hW₀_fn, kernelCondMutualInfoFun_eq P_XZ W_Y₀, kernelCondMutualInfoFun_eq P_XZ W] at hle

/-- Compactness attainment of `condRateDistortion P_XZ D Δ`: whenever the distortion-feasible set
`{W_Y : X × Z → PMF X | singleLetterDistortion P_XZ D W_Y ≤ Δ}` is nonempty, it contains a test
channel `W_Y₀` attaining `singleLetterCondMutualInfo P_XZ W_Y₀ = condRateDistortion P_XZ D Δ`. -/
theorem exists_min_singleLetterCondMutualInfo [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ : ℝ}
    (hne : ∃ W_Y : X × Z → PMF X, singleLetterDistortion P_XZ D W_Y ≤ Δ) :
    ∃ W_Y₀ : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y₀ ≤ Δ ∧
      singleLetterCondMutualInfo P_XZ W_Y₀ = condRateDistortion P_XZ D Δ := by
  rcases hne with ⟨W₁, hW₁⟩
  let S : Set ((X × Z) × X → ℝ) := {w | kernelDistortionFun P_XZ D w ≤ Δ}
  obtain ⟨W_Y₀, hw₀_dist, hmin⟩ := exists_min_channelKernelSimplex P_XZ S
    (isClosed_le (continuous_kernelDistortionFun P_XZ D) continuous_const)
    ⟨fun xzy ↦ (W₁ xzy.1 xzy.2).toReal,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W₁ xz).sum_toReal_eq_one⟩,
      by simpa [S, kernelDistortionFun, singleLetterDistortion_def] using hW₁⟩
  have hW₀_dist : singleLetterDistortion P_XZ D W_Y₀ ≤ Δ := by
    simpa [S, kernelDistortionFun, singleLetterDistortion_def] using hw₀_dist
  refine ⟨W_Y₀, hW₀_dist, ?_⟩
  rw [condRateDistortion_def]
  refine le_antisymm
    (le_csInf ⟨singleLetterCondMutualInfo P_XZ W_Y₀, W_Y₀, hW₀_dist, rfl⟩ ?_)
    (csInf_le ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_Y₀, hW₀_dist, rfl⟩)
  rintro _ ⟨W, hW, rfl⟩
  exact hmin W (by simpa [S, kernelDistortionFun, singleLetterDistortion_def] using hW)

/-- Compactness attainment of `infoEmpiricalRDP P_XZ D Δ Π`: whenever the empirical feasible set
is nonempty, it contains a test channel `W_Y₀` attaining `infoEmpiricalRDP P_XZ D Δ Π`. -/
theorem exists_min_infoEmpiricalRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ «Π» : ℝ}
    (hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π») :
    ∃ W_Y₀ : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y₀ ≤ Δ ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y₀) ≤ «Π» ∧
      singleLetterCondMutualInfo P_XZ W_Y₀ = infoEmpiricalRDP P_XZ D Δ «Π» := by
  rcases hne with ⟨W₁, hΔ₁, hPi₁⟩
  let S : Set ((X × Z) × X → ℝ) :=
    {w | kernelDistortionFun P_XZ D w ≤ Δ} ∩ {w | kernelOutputTVFun P_XZ w ≤ «Π»}
  obtain ⟨W_Y₀, ⟨hw₀_dist, hw₀_tv⟩, hmin⟩ := exists_min_channelKernelSimplex P_XZ S
    ((isClosed_le (continuous_kernelDistortionFun P_XZ D) continuous_const).inter
      (isClosed_le (continuous_kernelOutputTVFun P_XZ) continuous_const))
    ⟨fun xzy ↦ (W₁ xzy.1 xzy.2).toReal,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W₁ xz).sum_toReal_eq_one⟩,
      ⟨by simpa [kernelDistortionFun, singleLetterDistortion_def] using hΔ₁,
        by change kernelOutputTVFun P_XZ _ ≤ «Π»; rwa [kernelOutputTVFun_eq]⟩⟩
  have hW₀_dist : singleLetterDistortion P_XZ D W_Y₀ ≤ Δ := by
    simpa [kernelDistortionFun, singleLetterDistortion_def] using hw₀_dist
  have hW₀_tv : pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y₀) ≤ «Π» := by
    rw [← kernelOutputTVFun_eq]; exact hw₀_tv
  refine ⟨W_Y₀, hW₀_dist, hW₀_tv, ?_⟩
  rw [infoEmpiricalRDP_def]
  refine le_antisymm
    (le_csInf ⟨singleLetterCondMutualInfo P_XZ W_Y₀, W_Y₀, hW₀_dist, hW₀_tv, rfl⟩ ?_)
    (csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_Y₀, hW₀_dist, hW₀_tv, rfl⟩)
  rintro _ ⟨W, hΔW, hPiW, rfl⟩
  exact hmin W ⟨by simpa [kernelDistortionFun, singleLetterDistortion_def] using hΔW,
    by change kernelOutputTVFun P_XZ _ ≤ «Π»; rwa [kernelOutputTVFun_eq]⟩

/-- Compactness attainment of `infoStrongRDP P_XZ D Δ Π`: whenever the strong feasible set is
nonempty, it contains a test channel `W_Y₀` attaining `infoStrongRDP P_XZ D Δ Π`. -/
theorem exists_min_infoStrongRDP [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {Δ «Π» : ℝ}
    (hne : ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π») :
    ∃ W_Y₀ : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y₀ ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y₀) ≤ «Π» ∧
      singleLetterCondMutualInfo P_XZ W_Y₀ = infoStrongRDP P_XZ D Δ «Π» := by
  rcases hne with ⟨W₁, hΔ₁, hPi₁⟩
  by_cases h1 : 1 ≤ «Π»
  · obtain ⟨W_Y₀, hΔ₀, hI₀⟩ := exists_min_singleLetterCondMutualInfo P_XZ D ⟨W₁, hΔ₁⟩
    refine ⟨W_Y₀, hΔ₀, (asympProductTV_le_one _ _).trans h1, ?_⟩
    rw [hI₀, infoStrongRDP_def, condRateDistortion_def]
    congr 1; ext r
    change (∃ W_Y, singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        singleLetterCondMutualInfo P_XZ W_Y = r) ↔
      (∃ W_Y, singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r)
    exact ⟨fun ⟨W, hΔW, hr⟩ ↦ ⟨W, hΔW, (asympProductTV_le_one _ _).trans h1, hr⟩,
      fun ⟨W, hΔW, _, hr⟩ ↦ ⟨W, hΔW, hr⟩⟩
  · push Not at h1
    have hout₁ : singleLetterOutputPMF P_XZ W₁ = P_XZ.map Prod.fst := by
      by_contra hne_out
      have htv1 := asympProductTV_eq_one_of_ne (Ne.symm hne_out)
      linarith
    let S : Set ((X × Z) × X → ℝ) :=
      {w | kernelDistortionFun P_XZ D w ≤ Δ} ∩ {w | kernelOutputTVFun P_XZ w ≤ 0}
    obtain ⟨W_Y₀, ⟨hw₀_dist, hw₀_tv⟩, hmin⟩ := exists_min_channelKernelSimplex P_XZ S
      ((isClosed_le (continuous_kernelDistortionFun P_XZ D) continuous_const).inter
        (isClosed_le (continuous_kernelOutputTVFun P_XZ) continuous_const))
      ⟨fun xzy ↦ (W₁ xzy.1 xzy.2).toReal,
        ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W₁ xz).sum_toReal_eq_one⟩,
        ⟨by simpa [kernelDistortionFun, singleLetterDistortion_def] using hΔ₁,
          by change kernelOutputTVFun P_XZ _ ≤ 0; rw [kernelOutputTVFun_eq, hout₁, pmfTVDist_self]⟩⟩
    have hW₀_dist : singleLetterDistortion P_XZ D W_Y₀ ≤ Δ := by
      simpa [kernelDistortionFun, singleLetterDistortion_def] using hw₀_dist
    have hout₀ : singleLetterOutputPMF P_XZ W_Y₀ = P_XZ.map Prod.fst := by
      change kernelOutputTVFun P_XZ _ ≤ 0 at hw₀_tv
      rw [kernelOutputTVFun_eq] at hw₀_tv
      exact (pmfTVDist_eq_zero_iff.mp (le_antisymm hw₀_tv (pmfTVDist_nonneg _ _))).symm
    have hPi0 : 0 ≤ «Π» :=
      (pmfTVDist_nonneg _ _).trans ((pmfTVDist_le_asympProductTV _ _).trans hPi₁)
    refine ⟨W_Y₀, hW₀_dist, by rw [hout₀, asympProductTV_self]; exact hPi0, ?_⟩
    rw [infoStrongRDP_def]
    refine le_antisymm
      (le_csInf ⟨singleLetterCondMutualInfo P_XZ W_Y₀, W_Y₀, hW₀_dist,
        by rw [hout₀, asympProductTV_self]; exact hPi0, rfl⟩ ?_)
      (csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
        ⟨W_Y₀, hW₀_dist, by rw [hout₀, asympProductTV_self]; exact hPi0, rfl⟩)
    rintro _ ⟨W, hΔW, hPiW, rfl⟩
    have houtW : singleLetterOutputPMF P_XZ W = P_XZ.map Prod.fst := by
      by_contra hne_out
      have htv1 := asympProductTV_eq_one_of_ne (Ne.symm hne_out)
      linarith
    exact hmin W ⟨by simpa [kernelDistortionFun, singleLetterDistortion_def] using hΔW,
      by change kernelOutputTVFun P_XZ _ ≤ 0; rw [kernelOutputTVFun_eq, houtW, pmfTVDist_self]⟩

/-- Sequential lower semicontinuity of `infoEmpiricalRDP`: if for every `ε > 0` there exists a
test channel `W_Y` with distortion `≤ Δ + ε`, empirical perception `≤ Π + ε`, and conditional
mutual information `≤ R + ε`, then `infoEmpiricalRDP P_XZ D Δ Π ≤ R`. -/
theorem infoEmpiricalRDP_le_of_tendsto [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {R Δ «Π» : ℝ}
    (h : ∀ ε > 0, ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ + ε ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» + ε ∧
      singleLetterCondMutualInfo P_XZ W_Y ≤ R + ε) :
    infoEmpiricalRDP P_XZ D Δ «Π» ≤ R := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  choose W hWΔ hWPi hWI using fun m : ℕ ↦ h (ε m) (hε_pos m)
  let wSeq : ℕ → ((X × Z) × X → ℝ) := fun m xzy ↦ (W m xzy.1 xzy.2).toReal
  have hw_mem : ∀ m, wSeq m ∈ channelKernelSimplex X Z := fun m ↦
    ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W m xz).sum_toReal_eq_one⟩
  obtain ⟨wLim, hwLim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_channelKernelSimplex X Z).tendsto_subseq hw_mem
  obtain ⟨WLim, hWLim_toReal⟩ := exists_pmf_of_mem_simplex hwLim_mem
  have hWLim_fn : (fun xzy : (X × Z) × X ↦ (WLim xzy.1 xzy.2).toReal) = wLim :=
    funext fun ⟨xz, y⟩ ↦ hWLim_toReal xz y
  have hε_sub : Tendsto (ε ∘ φ) atTop (nhds 0) := hε_tendsto.comp hφ_mono.tendsto_atTop
  have hΔLim : singleLetterDistortion P_XZ D WLim ≤ Δ := by
    have ht1 : Tendsto (fun m ↦ kernelDistortionFun P_XZ D (wSeq (φ m))) atTop
        (nhds (kernelDistortionFun P_XZ D wLim)) :=
      ((continuous_kernelDistortionFun P_XZ D).tendsto wLim).comp hφ_tendsto
    have ht2 : Tendsto (fun m ↦ Δ + ε (φ m)) atTop (nhds Δ) := by
      simpa using (tendsto_const_nhds (x := Δ)).add hε_sub
    have hle_lim := le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun m ↦ by
        simpa [kernelDistortionFun, singleLetterDistortion_def, wSeq] using hWΔ (φ m))
    rwa [← hWLim_fn, show kernelDistortionFun P_XZ D (fun xzy ↦ (WLim xzy.1 xzy.2).toReal) =
      singleLetterDistortion P_XZ D WLim from
        (singleLetterDistortion_def P_XZ D WLim).symm] at hle_lim
  have hPiLim : pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ WLim) ≤ «Π» := by
    have ht1 : Tendsto (fun m ↦ kernelOutputTVFun P_XZ (wSeq (φ m))) atTop
        (nhds (kernelOutputTVFun P_XZ wLim)) :=
      ((continuous_kernelOutputTVFun P_XZ).tendsto wLim).comp hφ_tendsto
    have ht2 : Tendsto (fun m ↦ «Π» + ε (φ m)) atTop (nhds «Π») := by
      simpa using (tendsto_const_nhds (x := «Π»)).add hε_sub
    have hle_lim := le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun m ↦ by
        dsimp [wSeq]; rw [kernelOutputTVFun_eq]; exact hWPi (φ m))
    rwa [← hWLim_fn, kernelOutputTVFun_eq] at hle_lim
  have hILim : singleLetterCondMutualInfo P_XZ WLim ≤ R := by
    have ht1 : Tendsto (fun m ↦ kernelCondMutualInfoFun P_XZ (wSeq (φ m))) atTop
        (nhds (kernelCondMutualInfoFun P_XZ wLim)) :=
      ((continuous_kernelCondMutualInfoFun P_XZ).tendsto wLim).comp hφ_tendsto
    have ht2 : Tendsto (fun m ↦ R + ε (φ m)) atTop (nhds R) := by
      simpa using (tendsto_const_nhds (x := R)).add hε_sub
    have hle_lim := le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun m ↦ by
        dsimp [wSeq]; rw [kernelCondMutualInfoFun_eq]; exact hWI (φ m))
    rwa [← hWLim_fn, kernelCondMutualInfoFun_eq] at hle_lim
  have hle_inf : infoEmpiricalRDP P_XZ D Δ «Π» ≤ singleLetterCondMutualInfo P_XZ WLim := by
    rw [infoEmpiricalRDP_def]
    exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨WLim, hΔLim, hPiLim, rfl⟩
  exact hle_inf.trans hILim

/-- Sequential lower semicontinuity of `infoStrongRDP` for `0 ≤ Π`: if for every `ε > 0` there
exists a test channel `W_Y` with distortion `≤ Δ + ε`, asymptotic product perception `≤ Π + ε`,
and conditional mutual information `≤ R + ε`, then `infoStrongRDP P_XZ D Δ Π ≤ R`. -/
theorem infoStrongRDP_le_of_tendsto [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {R Δ «Π» : ℝ} (hPi0 : 0 ≤ «Π»)
    (h : ∀ ε > 0, ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ + ε ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» + ε ∧
      singleLetterCondMutualInfo P_XZ W_Y ≤ R + ε) :
    infoStrongRDP P_XZ D Δ «Π» ≤ R := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m + 1 : ℕ) : ℝ)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ by positivity
  have hε_tendsto : Tendsto ε atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  choose W hWΔ hWPi hWI using fun m : ℕ ↦ h (ε m) (hε_pos m)
  let wSeq : ℕ → ((X × Z) × X → ℝ) := fun m xzy ↦ (W m xzy.1 xzy.2).toReal
  have hw_mem : ∀ m, wSeq m ∈ channelKernelSimplex X Z := fun m ↦
    ⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W m xz).sum_toReal_eq_one⟩
  obtain ⟨wLim, hwLim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_channelKernelSimplex X Z).tendsto_subseq hw_mem
  obtain ⟨WLim, hWLim_toReal⟩ := exists_pmf_of_mem_simplex hwLim_mem
  have hWLim_fn : (fun xzy : (X × Z) × X ↦ (WLim xzy.1 xzy.2).toReal) = wLim :=
    funext fun ⟨xz, y⟩ ↦ hWLim_toReal xz y
  have hε_sub : Tendsto (ε ∘ φ) atTop (nhds 0) := hε_tendsto.comp hφ_mono.tendsto_atTop
  have hΔLim : singleLetterDistortion P_XZ D WLim ≤ Δ := by
    have ht1 : Tendsto (fun m ↦ kernelDistortionFun P_XZ D (wSeq (φ m))) atTop
        (nhds (kernelDistortionFun P_XZ D wLim)) :=
      ((continuous_kernelDistortionFun P_XZ D).tendsto wLim).comp hφ_tendsto
    have ht2 : Tendsto (fun m ↦ Δ + ε (φ m)) atTop (nhds Δ) := by
      simpa using (tendsto_const_nhds (x := Δ)).add hε_sub
    have hle_lim := le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun m ↦ by
        simpa [kernelDistortionFun, singleLetterDistortion_def, wSeq] using hWΔ (φ m))
    rwa [← hWLim_fn, show kernelDistortionFun P_XZ D (fun xzy ↦ (WLim xzy.1 xzy.2).toReal) =
      singleLetterDistortion P_XZ D WLim from
        (singleLetterDistortion_def P_XZ D WLim).symm] at hle_lim
  have hILim : singleLetterCondMutualInfo P_XZ WLim ≤ R := by
    have ht1 : Tendsto (fun m ↦ kernelCondMutualInfoFun P_XZ (wSeq (φ m))) atTop
        (nhds (kernelCondMutualInfoFun P_XZ wLim)) :=
      ((continuous_kernelCondMutualInfoFun P_XZ).tendsto wLim).comp hφ_tendsto
    have ht2 : Tendsto (fun m ↦ R + ε (φ m)) atTop (nhds R) := by
      simpa using (tendsto_const_nhds (x := R)).add hε_sub
    have hle_lim := le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun m ↦ by
        dsimp [wSeq]; rw [kernelCondMutualInfoFun_eq]; exact hWI (φ m))
    rwa [← hWLim_fn, kernelCondMutualInfoFun_eq] at hle_lim
  have hasympLim : asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ WLim) ≤ «Π» := by
    by_cases h1 : 1 ≤ «Π»
    · exact (asympProductTV_le_one _ _).trans h1
    · push Not at h1
      have hev_lt : ∀ᶠ m in atTop, «Π» + ε (φ m) < 1 := by
        have ht : Tendsto (fun m ↦ «Π» + ε (φ m)) atTop (nhds «Π») := by
          simpa using (tendsto_const_nhds (x := «Π»)).add hε_sub
        exact (tendsto_order.mp ht).2 1 h1
      have hev_eq : ∀ᶠ m in atTop,
          singleLetterOutputPMF P_XZ (W (φ m)) = P_XZ.map Prod.fst :=
        hev_lt.mono fun m hm ↦ by
          by_contra hne_out
          have htv1 := asympProductTV_eq_one_of_ne (Ne.symm hne_out)
          linarith [hWPi (φ m)]
      have ht_tv : Tendsto (fun m ↦ kernelOutputTVFun P_XZ (wSeq (φ m))) atTop
          (nhds (kernelOutputTVFun P_XZ wLim)) :=
        ((continuous_kernelOutputTVFun P_XZ).tendsto wLim).comp hφ_tendsto
      have hev_zero : ∀ᶠ m in atTop, kernelOutputTVFun P_XZ (wSeq (φ m)) = 0 :=
        hev_eq.mono fun m hm ↦ by
          dsimp [wSeq]; rw [kernelOutputTVFun_eq, hm, pmfTVDist_self]
      have htv0 : kernelOutputTVFun P_XZ wLim = 0 :=
        tendsto_nhds_unique ht_tv (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
      rw [← hWLim_fn, kernelOutputTVFun_eq, pmfTVDist_eq_zero_iff] at htv0
      rw [← htv0, asympProductTV_self]; exact hPi0
  have hle_inf : infoStrongRDP P_XZ D Δ «Π» ≤ singleLetterCondMutualInfo P_XZ WLim := by
    rw [infoStrongRDP_def]
    exact csInf_le ⟨0, fun _ ⟨W, _, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨WLim, hΔLim, hasympLim, rfl⟩
  exact hle_inf.trans hILim

/-- Inclusion $\mathcal{R}_\gamma^{(s)-} \subseteq \mathcal{R}_\gamma^{(s),\mathrm{full}}$. -/
theorem strongMinusRegionGamma_subset_strongFullRegionGamma [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    strongMinusRegionGamma P_XZ D γ ⊆ strongFullRegionGamma P_XZ D γ := by
  intro t ht
  rw [strongMinusRegionGamma_def] at ht
  rw [strongFullRegionGamma_def]
  rcases ht with ⟨k, W_U, W_Y, _, hR₀, hR, hRR₀, hΔ, hPi⟩
  exact ⟨k, W_U, W_Y, hR₀.le, hR, hRR₀, hΔ, hPi⟩

/-- Inclusion $\mathcal{R}_\gamma^{(s),\mathrm{full}} \subseteq \mathcal{R}_\gamma^{(e)}$
(Lemma 1). -/
theorem strongFullRegionGamma_subset_empiricalRegionGamma [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    strongFullRegionGamma P_XZ D γ ⊆ empiricalRegionGamma P_XZ D γ := by
  intro t ht
  rw [strongFullRegionGamma_def] at ht
  rw [empiricalRegionGamma_def]
  rcases ht with ⟨k, W_U, W_Y, hR₀, hR, _, hΔ, hPi⟩
  refine ⟨auxInducedChannel W_U W_Y, hR₀, ?_, hΔ,
    (pmfTVDist_le_asympProductTV _ _).trans hPi⟩
  linarith [singleLetterCondMutualInfo_auxInducedChannel_le P_XZ W_U W_Y]

/-- Inclusion $\mathcal{R}_\gamma^{(s)-} \subseteq \mathcal{R}_\gamma^{(e)}$ (first half of
Lemma 1). -/
theorem strongMinusRegionGamma_subset_empiricalRegionGamma [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    strongMinusRegionGamma P_XZ D γ ⊆ empiricalRegionGamma P_XZ D γ :=
  (strongMinusRegionGamma_subset_strongFullRegionGamma P_XZ D γ).trans
    (strongFullRegionGamma_subset_empiricalRegionGamma P_XZ D γ)

/-- Inclusion $\mathcal{R}_\gamma^{(s)+} \subseteq \mathcal{R}_\gamma^{(e)}$ (second half of
Lemma 1). -/
theorem strongPlusRegionGamma_subset_empiricalRegionGamma [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    strongPlusRegionGamma P_XZ D γ ⊆ empiricalRegionGamma P_XZ D γ := by
  intro t ht
  rw [strongPlusRegionGamma_def] at ht
  rw [empiricalRegionGamma_def]
  rcases ht with ⟨W_Y, hPi, hR₀, hR, hΔ⟩
  have hRD_le : condRateDistortion P_XZ D t.2.2.1 ≤ singleLetterCondMutualInfo P_XZ W_Y := by
    rw [condRateDistortion_def]
    exact csInf_le ⟨0, fun _ ⟨W, _, hr⟩ ↦ hr ▸ singleLetterCondMutualInfo_nonneg P_XZ W⟩
      ⟨W_Y, hΔ, rfl⟩
  by_cases hex : ∃ W_Y' : X × Z → PMF X,
      singleLetterCondMutualInfo P_XZ W_Y' ≤ condRateDistortion P_XZ D t.2.2.1 ∧
      singleLetterDistortion P_XZ D W_Y' ≤ t.2.2.1 ∧
      singleLetterOutputPMF P_XZ W_Y' = P_XZ.map Prod.fst
  · rcases hex with ⟨W_Y', hI', hΔ', hout'⟩
    have hf_nn : 0 ≤ perceptionThreshold P_XZ D t.2.2.1 := by
      rw [perceptionThreshold_def, perceptionThresholdAux_def]
      exact le_csInf
        ⟨0, W_Y', hI', hΔ', by rw [hout', asympProductTV_self]⟩
        fun _ ⟨W, _, _, hp⟩ ↦ hp ▸ (pmfTVDist_nonneg _ _).trans (pmfTVDist_le_asympProductTV _ _)
    refine ⟨W_Y', hR₀, by linarith, hΔ', ?_⟩
    rw [hout', pmfTVDist_self]; linarith
  · obtain ⟨W_Y₀, hΔ₀, hI₀⟩ := exists_min_singleLetterCondMutualInfo P_XZ D ⟨W_Y, hΔ⟩
    have hf_ge_one : 1 ≤ perceptionThreshold P_XZ D t.2.2.1 := by
      rw [perceptionThreshold_def, perceptionThresholdAux_def]
      refine le_csInf
        ⟨asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y₀),
          W_Y₀, hI₀.le, hΔ₀, rfl⟩ ?_
      rintro _ ⟨W, hIW, hΔW, rfl⟩
      have hne : P_XZ.map Prod.fst ≠ singleLetterOutputPMF P_XZ W := fun heq ↦
        hex ⟨W, hIW, hΔW, heq.symm⟩
      rw [asympProductTV_eq_one_of_ne hne]
    exact ⟨W_Y, hR₀, hR, hΔ, (pmfTVDist_le_one _ _).trans (hf_ge_one.trans hPi)⟩

/-- **Lemma 1 ($\gamma$-fixed form)**: $\mathcal{R}_\gamma^{(s)} \subseteq \mathcal{R}_\gamma^{(e)}$
(Section II, line 308). -/
theorem strongRegionGamma_subset_empiricalRegionGamma [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    strongRegionGamma P_XZ D γ ⊆ empiricalRegionGamma P_XZ D γ := by
  rw [strongRegionGamma_def]
  exact Set.union_subset (strongMinusRegionGamma_subset_empiricalRegionGamma P_XZ D γ)
    (strongPlusRegionGamma_subset_empiricalRegionGamma P_XZ D γ)

/-- **Lemma 1 (Section II, line 308)**: $\mathcal{R}^{(s)} \subseteq \mathcal{R}^{(e)}$. -/
theorem strongRegion_subset_empiricalRegion [Fintype X] [Fintype Z]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    strongRegion P_XZ D ⊆ empiricalRegion P_XZ D := by
  rw [strongRegion_def, empiricalRegion_def]
  exact Set.iUnion₂_mono fun γ _ ↦ strongRegionGamma_subset_empiricalRegionGamma P_XZ D γ

/-- Every tuple in `strongFullRegionGamma P_XZ D γ` with strictly positive common randomness rate
`0 < R₀` belongs to `strongRegionGamma P_XZ D γ`. -/
theorem mem_strongRegionGamma_of_mem_strongFullRegionGamma [Fintype X] [Fintype Z]
    {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {γ : ℝ} {t : ℝ × ℝ × ℝ × ℝ}
    (ht : t ∈ strongFullRegionGamma P_XZ D γ) (hR₀ : 0 < t.2.1) :
    t ∈ strongRegionGamma P_XZ D γ := by
  rw [strongFullRegionGamma_def] at ht
  rcases ht with ⟨k, W_U, W_Y, _, hR, hRR₀, hΔ, hPi⟩
  rw [strongRegionGamma_def, strongMinusRegionGamma_def, strongPlusRegionGamma_def]
  rcases lt_or_ge t.2.2.2 (perceptionThreshold P_XZ D t.2.2.1) with hlt | hge
  · exact Or.inl ⟨k, W_U, W_Y, hlt, hR₀, hR, hRR₀, hΔ, hPi⟩
  · refine Or.inr ⟨auxInducedChannel W_U W_Y, hge, hR₀.le, ?_, hΔ⟩
    linarith [singleLetterCondMutualInfo_auxInducedChannel_le P_XZ W_U W_Y]

end DataProcessingCompactnessAndLemma1

end Papers.arxiv_2305_09318
end
