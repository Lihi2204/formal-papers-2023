module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2303_07348.AnalyticFn
public import Papers.arxiv_2303_07348.GenProcess
public import Papers.arxiv_2303_07348.WickAlgebra

/-!
# Wick-Analytic Composition `Φ^◊(u)` and Higher-Order Remainders `r_{α,Φ}`

Formalization of the Wick-analytic power series expansion `Φ^◊(u) = ∑_{n≥0} a_n u^{◊n}`
(`\eqref{WPn}`, `\eqref{ostatak}`) and closedness in `X ⊗ (FS)'` (`main.tex:382-386`) of
Levajković, Pilipović, Seleši, and Žigić, *Stochastic evolution equations with Wick-analytic
nonlinearities* (`arXiv:2303.07348`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set Topology
open scoped NNReal

section RealAux

private lemma sum_cube_le_pred_cube_add_one {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) :
    ∑ i : Fin k, a i ^ 3 ≤ (∑ i : Fin k, a i - 1) ^ 3 + 1 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let s' : Finset (Fin k) := Finset.univ.erase i₀
  have hs'_ne : s'.Nonempty := by
    refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have hv := congrArg Fin.val h
    exact absurd hv (by simp [i₀])
  obtain ⟨j₀, hj₀⟩ := hs'_ne
  have hsum_s'_pos : 1 ≤ ∑ i ∈ s', a i :=
    (ha j₀).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)
  have hcube_s' : ∑ i ∈ s', a i ^ 3 ≤ (∑ i ∈ s', a i) ^ 3 := by
    induction s' using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have : (a i + ∑ j ∈ t, a j) ^ 3 = a i ^ 3 + (∑ j ∈ t, a j) ^ 3 +
          (3 * a i ^ 2 * ∑ j ∈ t, a j + 3 * a i * (∑ j ∈ t, a j) ^ 2) := by ring
      omega
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ a i ^ 3) (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)]
  exact (Nat.add_le_add_left hcube_s' _).trans
    (nat_cube_sum_le_pred_cube_add_one (ha i₀) hsum_s'_pos)

private lemma gamma_prod_orderedDecomp_le {r : ℝ} (hr : 2 ≤ r) {α : ℕ →₀ ℕ} {k : ℕ}
    (hk : 2 ≤ k) {δ : Fin k → ℕ →₀ ℕ} (hδ : δ ∈ orderedDecomp α k) :
    ∏ i : Fin k, Real.Gamma (r ^ (miLen (δ i) ^ 3) + 1) ≤
      Real.Gamma (r ^ ((miLen α - 1) ^ 3 + 1) + 1) := by
  rw [mem_orderedDecomp] at hδ
  have hprod : ∀ s : Finset (Fin k),
      ∏ i ∈ s, Real.Gamma (r ^ (miLen (δ i) ^ 3) + 1) ≤
        Real.Gamma (r ^ (∑ i ∈ s, miLen (δ i) ^ 3) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [show (1 : ℝ) + 1 = 2 by norm_num]
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      rcases t.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
      · simp
      · refine (mul_le_mul_of_nonneg_left ih
          (Real.Gamma_pos_of_pos (by positivity)).le).trans ?_
        have hadd := gamma_add_one_mul_le
          (x := r ^ (miLen (δ i) ^ 3)) (y := r ^ (∑ j ∈ t, miLen (δ j) ^ 3))
          (by positivity) (by positivity)
        refine hadd.trans (gamma_add_one_mono
          (le_add_of_le_of_nonneg (one_le_pow₀ (by linarith)) (by positivity)) ?_)
        have h1 : 2 ≤ r ^ (miLen (δ i) ^ 3) :=
          hr.trans (le_self_pow₀ (by linarith)
            (Nat.pow_pos (miLen_pos_iff.mpr (hδ.2 i))).ne')
        have hpos_t : 1 ≤ ∑ j ∈ t, miLen (δ j) ^ 3 :=
          (Nat.pow_pos (miLen_pos_iff.mpr (hδ.2 j₀))).trans_le
            (Finset.single_le_sum (f := fun j ↦ miLen (δ j) ^ 3)
              (fun _ _ ↦ Nat.zero_le _) hj₀)
        have h2 : 2 ≤ r ^ (∑ j ∈ t, miLen (δ j) ^ 3) :=
          hr.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hpos_t))
        rw [pow_add]
        nlinarith
  refine (hprod Finset.univ).trans (gamma_add_one_mono (one_le_pow₀ (by linarith)) ?_)
  refine pow_le_pow_right₀ (by linarith) ?_
  have hlen : ∑ i : Fin k, miLen (δ i) = miLen α := by rw [← miLen_sum, hδ.1]
  rw [← hlen]
  exact sum_cube_le_pred_cube_add_one hk (fun i ↦ miLen (δ i))
    fun i ↦ Nat.succ_le_of_lt (miLen_pos_iff.mpr (hδ.2 i))

private lemma self_le_gamma_add_one {x : ℝ} (hx : 2 ≤ x) : x ≤ Real.Gamma (x + 1) := by
  rw [Real.Gamma_add_one (by linarith)]
  have h1 : 1 ≤ Real.Gamma x :=
    Real.Gamma_two ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num) hx hx
  nlinarith

end RealAux

section WickAnalytic

/-- Chaos coefficients `(Φ^◊(u))_α = ∑' n, a n * (u^◇n)_α` of the Wick-analytic composition. -/
noncomputable def wickAnalyticCoeff {X : Type*} [NormedCommRing X] (a : ℕ → X)
    (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) : X :=
  ∑' n : ℕ, a n * wickPow u n α

theorem wickAnalyticCoeff_def {X : Type*} [NormedCommRing X] :
    wickAnalyticCoeff (X := X) = fun a u α ↦ ∑' n : ℕ, a n * wickPow u n α := (rfl)

theorem wickAnalyticCoeff_apply {X : Type*} [NormedCommRing X] (a : ℕ → X)
    (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) :
    wickAnalyticCoeff a u α = ∑' n : ℕ, a n * wickPow u n α := (rfl)

/-- Higher-order Wick remainder `r_{α,Φ}` (`\eqref{ostatak}`) involving only `u_β` with `β < α`. -/
noncomputable def wickRemainder {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]
    (a : ℕ → X) (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) : X :=
  ∑ k ∈ Finset.Icc 2 (miLen α),
    entireEval (divFactDerivCoeff a k) (u 0) *
      ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i)

theorem wickRemainder_def {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X] :
    wickRemainder (X := X) = fun a u α ↦
      ∑ k ∈ Finset.Icc 2 (miLen α),
        entireEval (divFactDerivCoeff a k) (u 0) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) := (rfl)

theorem wickRemainder_apply {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]
    (a : ℕ → X) (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) :
    wickRemainder a u α =
      ∑ k ∈ Finset.Icc 2 (miLen α),
        entireEval (divFactDerivCoeff a k) (u 0) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) := (rfl)

theorem wickRemainder_eq_zero_of_miLen_eq_one {X : Type*} [NormedCommRing X]
    [NormedAlgebra ℝ X] (a : ℕ → X) (u : (ℕ →₀ ℕ) → X) {α : ℕ →₀ ℕ} (hα : miLen α = 1) :
    wickRemainder a u α = 0 := by
  simp [wickRemainder_apply, hα]

/-- Nested-chain representation (`\eqref{ostatak}`) of `wickRemainder`. -/
theorem wickRemainder_eq_nestedChains {X : Type*} [NormedCommRing X] [NormedAlgebra ℝ X]
    (a : ℕ → X) (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) :
    wickRemainder a u α =
      ∑ k ∈ Finset.Icc 2 (miLen α),
        entireEval (divFactDerivCoeff a k) (u 0) *
          ∑ l ∈ nestedChains α k, ∏ i : Fin k, u ((chainDiffs α l)[i.1]?.getD 0) := by
  rw [wickRemainder_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [sum_orderedDecomp_eq_sum_nestedChains α (by omega)]

private lemma wickAnalytic_summable_and_eq_of_ne_zero {X : Type*} [NormedCommRing X]
    [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) (u : (ℕ →₀ ℕ) → X) {α : ℕ →₀ ℕ} (hα : α ≠ 0) :
    Summable (fun n : ℕ ↦ a n * wickPow u n α) ∧
      wickAnalyticCoeff a u α =
        ∑ k ∈ Finset.Icc 1 (miLen α),
          entireEval (divFactDerivCoeff a k) (u 0) *
            ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i) := by
  let S : ℕ → X := fun k ↦ ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, u (δ i)
  let term : ℕ → ℕ → X := fun k n ↦
    if k ≤ n then (divFactDerivCoeff a k (n - k) * u 0 ^ (n - k)) * S k else 0
  have h_decomp : ∀ n : ℕ, a n * wickPow u n α = ∑ k ∈ Finset.Icc 1 (miLen α), term k n := by
    intro n
    rw [wickPow_eq_sum_orderedDecomp u n hα, Finset.mul_sum]
    have h_inner : ∀ k ∈ Finset.Icc 1 (min n (miLen α)),
        a n * (Nat.choose n k • (u 0 ^ (n - k) * S k)) = term k n := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hkn : k ≤ n := hk.2.trans (min_le_left _ _)
      dsimp [term]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), divFactDerivCoeff_apply,
        Nat.sub_add_cancel hkn, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_assoc,
        Nat.cast_smul_eq_nsmul ℝ]
    rw [Finset.sum_congr rfl h_inner]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hk.2.trans (min_le_right _ _)⟩
    · rw [Finset.mem_Icc] at hk hnot
      have hgt : n < k := by omega
      dsimp [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt))]
  have h_each : ∀ k ∈ Finset.Icc 1 (miLen α),
      Summable (term k) ∧ ∑' n : ℕ, term k n = entireEval (divFactDerivCoeff a k) (u 0) * S k := by
    intro k _
    have hs0 : Summable (fun m : ℕ ↦ (divFactDerivCoeff a k m * u 0 ^ m) * S k) :=
      ((ha.divFactDerivCoeff k).summable_mul_pow (u 0)).mul_right (S k)
    have hs : Summable (term k) := by
      rw [← summable_nat_add_iff k]
      refine hs0.congr fun m ↦ ?_
      dsimp [term]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left k m) h), Nat.add_sub_cancel]
    refine ⟨hs, ?_⟩
    rw [← hs.sum_add_tsum_nat_add k]
    have hzero : ∑ i ∈ Finset.range k, term k i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : ¬ k ≤ i := not_le_of_gt (Finset.mem_range.mp hi)
      dsimp [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    rw [hzero, zero_add]
    have hshift : (fun m : ℕ ↦ term k (m + k)) =
        fun m : ℕ ↦ (divFactDerivCoeff a k m * u 0 ^ m) * S k := by
      ext m; dsimp [term]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left k m) h), Nat.add_sub_cancel]
    rw [hshift, ((ha.divFactDerivCoeff k).summable_mul_pow (u 0)).tsum_mul_right (S k),
      entireEval_apply]
  have hsum : Summable (fun n : ℕ ↦ a n * wickPow u n α) := by
    simp_rw [h_decomp]
    exact summable_sum fun k hk ↦ (h_each k hk).1
  refine ⟨hsum, ?_⟩
  rw [wickAnalyticCoeff_apply]
  simp_rw [h_decomp]
  rw [Summable.tsum_finsetSum fun k hk ↦ (h_each k hk).1]
  exact Finset.sum_congr rfl fun k hk ↦ (h_each k hk).2

/-- Termwise summability of `(Φ^◊(u))_α = ∑' n, a n * (u^◇n)_α` for every entire coefficient
sequence `a`, arbitrary coefficient family `u`, and multi-index `α`. -/
theorem summable_wickAnalyticCoeff {X : Type*} [NormedCommRing X] [NormOneClass X]
    [NormedAlgebra ℝ X] [CompleteSpace X] {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) :
    Summable (fun n : ℕ ↦ a n * wickPow u n α) := by
  by_cases hα : α = 0
  · subst hα
    simpa [wickPow_zero_idx] using ha.summable_mul_pow (u 0)
  · exact (wickAnalytic_summable_and_eq_of_ne_zero ha u hα).1

@[simp]
theorem wickAnalyticCoeff_zero {X : Type*} [NormedCommRing X] (a : ℕ → X)
    (u : (ℕ →₀ ℕ) → X) : wickAnalyticCoeff a u 0 = entireEval a (u 0) := by
  simp [wickAnalyticCoeff_apply, entireEval_apply]

/-- Chaos decomposition of `Φ^◊(u)` at `α ≠ 0` (`main.tex:453`):
`(Φ^◊(u))_α = Φ'(u_0) * u_α + r_{α,Φ}`. -/
theorem wickAnalyticCoeff_eq_deriv_add_remainder {X : Type*} [NormedCommRing X]
    [NormOneClass X] [NormedAlgebra ℝ X] [CompleteSpace X] {a : ℕ → X}
    (ha : IsEntireCoeffSeq a) (u : (ℕ →₀ ℕ) → X) {α : ℕ →₀ ℕ} (hα : α ≠ 0) :
    wickAnalyticCoeff a u α = entireDeriv a 1 (u 0) * u α + wickRemainder a u α := by
  rw [(wickAnalytic_summable_and_eq_of_ne_zero ha u hα).2, wickRemainder_apply]
  have hlen : 1 ≤ miLen α := Nat.succ_le_of_lt (miLen_pos_iff.mpr hα)
  have h_one : entireEval (divFactDerivCoeff a 1) (u 0) *
      ∑ δ ∈ orderedDecomp α 1, ∏ i : Fin 1, u (δ i) = entireDeriv a 1 (u 0) * u α := by
    have hd1 : divFactDerivCoeff a 1 = derivCoeff a 1 := by
      ext n; simp [divFactDerivCoeff_apply, derivCoeff_apply]
    rw [hd1, ← entireDeriv_apply, orderedDecomp_one hα, Finset.sum_singleton, Fin.prod_univ_one]
  have h_split : Finset.Icc 1 (miLen α) = insert 1 (Finset.Icc 2 (miLen α)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h_split, Finset.sum_insert (by simp), h_one]

/-- Majorant norm bound on the Wick remainder `r_{α,Φ}` (`main.tex:586-589`). -/
theorem norm_wickRemainder_le {X : Type*} [NormedCommRing X] [NormOneClass X]
    [NormedAlgebra ℝ X] {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    (u : (ℕ →₀ ℕ) → X) (α : ℕ →₀ ℕ) :
    ‖wickRemainder a u α‖ ≤
      ∑ k ∈ Finset.Icc 2 (miLen α),
        (majorantDeriv a k ‖u 0‖ / (Nat.factorial k : ℝ)) *
          ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i)‖ := by
  rw [wickRemainder_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (norm_mul_le _ _).trans (mul_le_mul (norm_entireEval_divFactDerivCoeff_le ha k (u 0))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦
      Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun i s hi ih ↦ by
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))))
    (norm_nonneg _) (div_nonneg (majorantDeriv_nonneg a k (norm_nonneg _)) (Nat.cast_nonneg _)))

/-- **Wick-analytic closure (`main.tex:386`)**: if `Φ` is entire (`IsEntireCoeffSeq a`) and
`u ∈ X ⊗ (FS)_{-r, -p}` (`2 ≤ r`, `0 ≤ p`), then `Φ^◊(u) ∈ X ⊗ (FS)_{-s, -q}` for some
`s ≥ r` and `q > p`. -/
theorem wickAnalyticCoeff_inBanachHidaDist {X : Type*} [NormedCommRing X] [NormOneClass X]
    [NormedAlgebra ℝ X] [CompleteSpace X] {a : ℕ → X} (ha : IsEntireCoeffSeq a)
    {r p : ℝ} (hr : 2 ≤ r) (_hp : 0 ≤ p) {u : (ℕ →₀ ℕ) → X} (hu : InBanachHidaDist r p u) :
    ∃ s ≥ r, ∃ q > p, InBanachHidaDist s q (wickAnalyticCoeff a u) := by
  obtain ⟨C, hC, hC_bound⟩ :=
    exists_bound_majorantDeriv_div_factorial_compact ha (isCompact_Icc (a := (0 : ℝ)) (b := ‖u 0‖))
  let B : ℝ := banachHidaDistNorm r p u
  let M : ℝ := max (C * B) 1
  let B₀ : ℝ := max (2 * M) 4
  let s : ℝ := max (2 * r) (2 * B₀ ^ 3)
  let q : ℝ := p + 2
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by positivity
  have hCB : C * B ≤ M := le_max_left _ _
  have hB₀4 : 4 ≤ B₀ := le_max_right _ _
  have hM_B₀ : M ≤ B₀ := (by linarith : M ≤ 2 * M).trans (le_max_left _ _)
  have hrs : r ≤ s := (by linarith : r ≤ 2 * r).trans (le_max_left _ _)
  have hs : 2 ≤ s := hr.trans hrs
  have h2r_s : 2 * r ≤ s := le_max_left _ _
  have h2B₀_s : 2 * B₀ ^ 3 ≤ s := le_max_right _ _
  have hpq : p < q := by dsimp [q]; linarith
  refine ⟨s, hrs, q, hpq, ?_⟩
  have hu_coord : ∀ β : ℕ →₀ ℕ,
      ‖u β‖ ^ 2 ≤ B ^ 2 * Real.Gamma (r ^ (miLen β ^ 3) + 1) * (twoN β : ℝ) ^ p /
        (miFact β : ℝ) := by
    intro β
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_inBanachHidaDist hr hu β) 2
    rw [div_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr β), hidaDualWeight_apply] at h1
    have hΓ_ne : Real.Gamma (r ^ (miLen β ^ 3) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hf_ne : (miFact β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (miFact_ne_zero β)
    have hN_ne : (twoN β : ℝ) ^ (-p) ≠ 0 := (twoN_rpow_pos β (-p)).ne'
    refine h1.trans_eq ?_
    have hN_inv : ((twoN β : ℝ) ^ (-p))⁻¹ = (twoN β : ℝ) ^ p := by
      rw [← Real.rpow_neg (Nat.cast_nonneg _), neg_neg]
    field_simp [hΓ_ne, hf_ne, hN_ne]
    dsimp [B]
    rw [mul_comm _ (banachHidaDistNorm r p u ^ 2), mul_assoc, ← twoN_rpow_add_exp,
      neg_add_cancel, Real.rpow_zero, mul_one]
  have hrem_bound : ∀ α : ℕ →₀ ℕ, 2 ≤ miLen α →
      ‖wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α ≤ (twoN α : ℝ) ^ (-2 : ℝ) := by
    intro α hlen
    have hα : α ≠ 0 := miLen_pos_iff.mp (by omega)
    let N : ℕ := miLen α
    have hN2 : 2 ≤ N := hlen
    have hterm_k : ∀ k ∈ Finset.Icc 2 N,
        (majorantDeriv a k ‖u 0‖ / (Nat.factorial k : ℝ)) *
          (∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i)‖) ≤
        M ^ N * (2 ^ (N ^ 2) : ℝ) *
          Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
            (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hCk : majorantDeriv a k ‖u 0‖ / (Nat.factorial k : ℝ) ≤ C ^ k := by
        have h := hC_bound k (by omega) ‖u 0‖ ⟨norm_nonneg _, le_rfl⟩
        rwa [abs_of_nonneg (majorantDeriv_nonneg a k (norm_nonneg _))] at h
      have hprod_δ : ∀ δ ∈ orderedDecomp α k,
          ∏ i : Fin k, ‖u (δ i)‖ ≤
            B ^ k * Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
              (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
        intro δ hδ
        have hδ' := mem_orderedDecomp.mp hδ
        have hsq_prod : (∏ i : Fin k, ‖u (δ i)‖) ^ 2 ≤
            (B ^ k) ^ 2 * (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
              (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
          rw [← Finset.prod_pow]
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _)
            (fun i _ ↦ hu_coord (δ i))).trans ?_
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have htwoN_prod : ∏ i : Fin k, (twoN (δ i) : ℝ) ^ p = (twoN α : ℝ) ^ p := by
            rw [← twoN_rpow_sum, hδ'.1]
          have hΓ_prod := gamma_prod_orderedDecomp_le hr hk.1 hδ
          have hf_num : (miFact α : ℝ) ≤ ((N).factorial : ℝ) := by
            exact_mod_cast miFact_le_miLen_factorial α
          have hf_den : (1 : ℝ) ≤ ∏ i : Fin k, (miFact (δ i) : ℝ) := by
            exact_mod_cast Finset.one_le_prod (s := Finset.univ)
              (f := fun i : Fin k ↦ miFact (δ i)) fun i _ ↦ one_le_miFact (δ i)
          rw [htwoN_prod]
          have hnum : (B ^ 2) ^ k * (∏ i : Fin k, Real.Gamma (r ^ (miLen (δ i) ^ 3) + 1)) *
              (twoN α : ℝ) ^ p ≤
              (B ^ 2) ^ k * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) * (twoN α : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΓ_prod (by positivity)) (twoN_rpow_pos α p).le
          have hdiv : (B ^ 2) ^ k * (∏ i : Fin k, Real.Gamma (r ^ (miLen (δ i) ^ 3) + 1)) *
              (twoN α : ℝ) ^ p / (∏ i : Fin k, (miFact (δ i) : ℝ)) ≤
              (B ^ 2) ^ k * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) * (twoN α : ℝ) ^ p / 1 :=
            div_le_div₀ (by positivity) hnum zero_lt_one hf_den
          rw [div_one] at hdiv
          refine hdiv.trans ?_
          have hfac : (1 : ℝ) ≤ ((N).factorial : ℝ) / (miFact α : ℝ) :=
            (one_le_div (Nat.cast_pos.mpr (miFact_pos α))).mpr hf_num
          calc (B ^ 2) ^ k * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) * (twoN α : ℝ) ^ p
              ≤ ((B ^ 2) ^ k * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) * (twoN α : ℝ) ^ p) *
                  (((N).factorial : ℝ) / (miFact α : ℝ)) :=
                le_mul_of_one_le_right (by positivity) hfac
            _ = (B ^ k) ^ 2 * (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
                  (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
                rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
        have hsqrt_eq : Real.sqrt ((B ^ k) ^ 2 * (((N).factorial : ℝ) *
            Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) * (twoN α : ℝ) ^ p / (miFact α : ℝ))) =
            B ^ k * Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
              (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (pow_nonneg (banachHidaDistNorm_nonneg r p u) k)]
        rw [← hsqrt_eq]
        exact Real.le_sqrt_of_sq_le hsq_prod
      have hsum_δ : ∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i)‖ ≤
          (2 ^ (N ^ 2) : ℝ) * B ^ k *
            Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
              (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
        refine (Finset.sum_le_sum hprod_δ).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hcard : ((orderedDecomp α k).card : ℝ) ≤ (2 ^ (N ^ 2) : ℝ) := by
          have hc1 := orderedDecomp_card_le hα (by omega) hk.2
          have hc2 : k * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right N hk.2
          exact_mod_cast hc1.trans (Nat.pow_le_pow_right (by norm_num) hc2)
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (banachHidaDistNorm_nonneg r p u) k)
      calc (majorantDeriv a k ‖u 0‖ / (Nat.factorial k : ℝ)) *
            (∑ δ ∈ orderedDecomp α k, ∏ i : Fin k, ‖u (δ i)‖)
          ≤ C ^ k * ((2 ^ (N ^ 2) : ℝ) * B ^ k *
              Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
                (twoN α : ℝ) ^ p / (miFact α : ℝ))) :=
            mul_le_mul hCk hsum_δ
              (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (pow_nonneg hC.le k)
        _ = (2 ^ (N ^ 2) : ℝ) * (C * B) ^ k *
              Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
                (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by rw [mul_pow]; ring
        _ ≤ M ^ N * (2 ^ (N ^ 2) : ℝ) *
              Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
                (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
            have hCBk : (C * B) ^ k ≤ M ^ N :=
              (pow_le_pow_left₀ (mul_nonneg hC.le (banachHidaDistNorm_nonneg r p u)) hCB k).trans
                (pow_le_pow_right₀ hM1 hk.2)
            rw [mul_comm (M ^ N)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCBk (by positivity)) (Real.sqrt_nonneg _)
    have hrem_norm : ‖wickRemainder a u α‖ ≤
        (N : ℝ) * M ^ N * (2 ^ (N ^ 2) : ℝ) *
          Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
            (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by
      refine (norm_wickRemainder_le ha u α).trans ((Finset.sum_le_sum hterm_k).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcardN : ((N + 1 - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 2 ≤ N)
      have h_rhs_nonneg : 0 ≤ M ^ N * (2 ^ (N ^ 2) : ℝ) *
          Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
            (twoN α : ℝ) ^ p / (miFact α : ℝ)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hM0 _) (pow_nonneg (by positivity) _))
          (Real.sqrt_nonneg _)
      calc ((N + 1 - 2 : ℕ) : ℝ) * _ ≤ (N : ℝ) * _ := mul_le_mul_of_nonneg_right hcardN h_rhs_nonneg
        _ = (N : ℝ) * M ^ N * (2 ^ (N ^ 2) : ℝ) *
              Real.sqrt (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
                (twoN α : ℝ) ^ p / (miFact α : ℝ)) := by ring
    have hrem_sq := pow_le_pow_left₀ (norm_nonneg _) hrem_norm 2
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm N 2,
      Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.Gamma_pos_of_pos (by positivity)).le) (twoN_rpow_pos _ _).le)
        (Nat.cast_nonneg _))] at hrem_sq
    have h_num_le : (N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ) ≤
        (s / 2) ^ (N ^ 3) := by
      have hN_pow : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (N ^ 2) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N ^ 2)).le
      have hfac_pow : ((N).factorial : ℝ) ≤ (2 : ℝ) ^ (N ^ 3) := by
        exact_mod_cast nat_factorial_le_two_pow_cube N
      have h4N2_le : 4 * N ^ 2 ≤ 2 * N ^ 3 := by
        calc 4 * N ^ 2 = (2 * 2) * N ^ 2 := by ring
          _ ≤ (2 * N) * N ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * N ^ 3 := by ring
      have h2N_le : 2 * N ≤ N ^ 2 := by nlinarith [hN2]
      have hexp_sum : N ^ 2 + 2 * N + 2 * N ^ 2 + N ^ 3 ≤ 3 * N ^ 3 := by omega
      calc (N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ)
          ≤ (2 : ℝ) ^ (N ^ 2) * B₀ ^ (2 * N) * ((2 : ℝ) ^ (N ^ 2)) ^ 2 * (2 : ℝ) ^ (N ^ 3) := by
            gcongr
        _ ≤ B₀ ^ (N ^ 2) * B₀ ^ (2 * N) * B₀ ^ (2 * N ^ 2) * B₀ ^ (N ^ 3) := by
            rw [← pow_mul, mul_comm (N ^ 2) 2]
            have h2B : (2 : ℝ) ≤ B₀ := by linarith
            gcongr
        _ = B₀ ^ (N ^ 2 + 2 * N + 2 * N ^ 2 + N ^ 3) := by
            rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ B₀ ^ (3 * N ^ 3) := pow_le_pow_right₀ (by linarith) hexp_sum
        _ = (B₀ ^ 3) ^ (N ^ 3) := by rw [← pow_mul, mul_comm 3 (N ^ 3)]
        _ ≤ (s / 2) ^ (N ^ 3) := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h_gamma_le :
        (s / 2) ^ (N ^ 3) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) ≤
          Real.Gamma (s ^ (N ^ 3) + 1) := by
      have hs2_ge2 : 2 ≤ s / 2 := by linarith
      have hN3_ge1 : 1 ≤ N ^ 3 := Nat.pow_pos (by omega)
      have hs2_pow2 : 2 ≤ (s / 2) ^ (N ^ 3) :=
        hs2_ge2.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hN3_ge1))
      have hexp_n : (N - 1) ^ 3 + 1 ≤ N ^ 3 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
        rw [hm, Nat.add_sub_cancel]
        have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
        omega
      have hr_s2 : r ^ ((N - 1) ^ 3 + 1) ≤ (s / 2) ^ (N ^ 3) :=
        (pow_le_pow_left₀ (by linarith) (by linarith : r ≤ s / 2) _).trans
          (pow_le_pow_right₀ (by linarith) hexp_n)
      have hG1 : Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) ≤ Real.Gamma ((s / 2) ^ (N ^ 3) + 1) :=
        gamma_add_one_mono (one_le_pow₀ (by linarith)) hr_s2
      have hG2 : (s / 2) ^ (N ^ 3) ≤ Real.Gamma ((s / 2) ^ (N ^ 3) + 1) :=
        self_le_gamma_add_one hs2_pow2
      refine (mul_le_mul hG2 hG1 (Real.Gamma_pos_of_pos (by positivity)).le
        (by positivity)).trans ?_
      refine (gamma_add_one_mul_le (by positivity) (by positivity)).trans
        (gamma_add_one_mono (by linarith) ?_)
      have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (N ^ 3) :=
        le_self_pow₀ (by norm_num) (Nat.ne_of_gt hN3_ge1)
      have hs_eq : (s / 2) ^ (N ^ 3) * (2 : ℝ) ^ (N ^ 3) = s ^ (N ^ 3) := by
        rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
      nlinarith [pow_pos (by positivity : 0 < s / 2) (N ^ 3)]
    have h_ratio_le :
        (N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ) *
          (Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) / Real.Gamma (s ^ (N ^ 3) + 1)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (Real.Gamma_pos_of_pos (by positivity))]
      exact (mul_le_mul_of_nonneg_right h_num_le
        (Real.Gamma_pos_of_pos (by positivity)).le).trans h_gamma_le
    refine (mul_le_mul_of_nonneg_right hrem_sq (hidaDualWeight_nonneg hs α)).trans ?_
    rw [hidaDualWeight_apply]
    have hf_ne : (miFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (miFact_ne_zero α)
    have hN_exp : (twoN α : ℝ) ^ p * (twoN α : ℝ) ^ (-q) = (twoN α : ℝ) ^ (-2 : ℝ) := by
      rw [← twoN_rpow_add_exp]; congr 1; dsimp [q]; ring
    have heq_lhs :
        ((N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 *
          (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
            (twoN α : ℝ) ^ p / (miFact α : ℝ))) *
          ((miFact α : ℝ) * (Real.Gamma (s ^ (N ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-q)) =
        ((N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ) *
          (Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) / Real.Gamma (s ^ (N ^ 3) + 1))) *
          (twoN α : ℝ) ^ (-2 : ℝ) := by
      calc ((N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 *
            (((N).factorial : ℝ) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) *
              (twoN α : ℝ) ^ p / (miFact α : ℝ))) *
            ((miFact α : ℝ) * (Real.Gamma (s ^ (N ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-q))
          = (N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ) *
              (Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) / Real.Gamma (s ^ (N ^ 3) + 1)) *
              ((twoN α : ℝ) ^ p * (twoN α : ℝ) ^ (-q)) *
              ((miFact α : ℝ) / (miFact α : ℝ)) := by ring
        _ = ((N : ℝ) ^ 2 * M ^ (2 * N) * (2 ^ (N ^ 2) : ℝ) ^ 2 * ((N).factorial : ℝ) *
              (Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) / Real.Gamma (s ^ (N ^ 3) + 1))) *
              (twoN α : ℝ) ^ (-2 : ℝ) := by rw [hN_exp, div_self hf_ne, mul_one]
    dsimp [N] at heq_lhs
    rw [heq_lhs]
    exact mul_le_of_le_one_left (twoN_rpow_pos α (-2)).le h_ratio_le
  -- Combine α = 0, |α| = 1, and |α| ≥ 2
  let c₀ : ℝ := ‖entireEval a (u 0)‖ ^ 2
  let c₁ : ℝ := 2 * ‖entireDeriv a 1 (u 0)‖ ^ 2
  have hsum_c₀ : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then c₀ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by
      simp [Finset.mem_singleton.not.mp hα]
  have hdom_sum : Summable (fun α : ℕ →₀ ℕ ↦
      (if α = 0 then c₀ else 0) +
        c₁ * (‖u α‖ ^ 2 * hidaDualWeight r p α) +
        2 * (twoN α : ℝ) ^ (-2 : ℝ)) :=
    (hsum_c₀.add ((inBanachHidaDist_iff.mp hu).mul_left c₁)).add
      ((summable_twoN_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 2)
  refine inBanachHidaDist_iff.mpr <| hdom_sum.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs α)) fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα
    rw [wickAnalyticCoeff_zero, hidaDualWeight_zero, mul_one]
    simp only [↓reduceIte]
    have h0 : 0 ≤ c₁ * (‖u 0‖ ^ 2 * hidaDualWeight r p 0) :=
      mul_nonneg (by dsimp [c₁]; positivity)
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr 0))
    have h2 : 0 ≤ 2 * (twoN (0 : ℕ →₀ ℕ) : ℝ) ^ (-2 : ℝ) := by positivity
    dsimp [c₀]; linarith
  · rw [wickAnalyticCoeff_eq_deriv_add_remainder ha u hα]
    have h_tri_sq : ‖entireDeriv a 1 (u 0) * u α + wickRemainder a u α‖ ^ 2 ≤
        2 * (‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) + 2 * ‖wickRemainder a u α‖ ^ 2 := by
      have h1 : ‖entireDeriv a 1 (u 0) * u α + wickRemainder a u α‖ ≤
          ‖entireDeriv a 1 (u 0)‖ * ‖u α‖ + ‖wickRemainder a u α‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖entireDeriv a 1 (u 0)‖ * ‖u α‖ + ‖wickRemainder a u α‖) ^ 2 ≤
          2 * (‖entireDeriv a 1 (u 0)‖ * ‖u α‖) ^ 2 + 2 * ‖wickRemainder a u α‖ ^ 2 := by
        nlinarith [sq_nonneg (‖entireDeriv a 1 (u 0)‖ * ‖u α‖ - ‖wickRemainder a u α‖)]
      exact h2.trans (h3.trans_eq (by rw [mul_pow]))
    have h_term1 :
        2 * (‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) * hidaDualWeight s q α ≤
          c₁ * (‖u α‖ ^ 2 * hidaDualWeight r p α) := by
      have hw := hidaDualWeight_anti hr hrs hpq.le α
      have hnonneg : 0 ≤ 2 * ‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2 := by positivity
      calc 2 * (‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) * hidaDualWeight s q α
          = (2 * ‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) * hidaDualWeight s q α := by ring
        _ ≤ (2 * ‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) * hidaDualWeight r p α :=
            mul_le_mul_of_nonneg_left hw hnonneg
        _ = c₁ * (‖u α‖ ^ 2 * hidaDualWeight r p α) := by dsimp [c₁]; ring
    have h_term2 : 2 * ‖wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α ≤
        2 * (twoN α : ℝ) ^ (-2 : ℝ) := by
      rcases lt_or_ge (miLen α) 2 with hlt | hge
      · have hlen1 : miLen α = 1 := by
          have := miLen_pos_iff.mpr hα; omega
        rw [wickRemainder_eq_zero_of_miLen_eq_one a u hlen1]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul]
        positivity
      · calc 2 * ‖wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α
            = 2 * (‖wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α) := by ring
          _ ≤ 2 * (twoN α : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_left (hrem_bound α hge) (by norm_num)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hα), zero_add]
    calc ‖entireDeriv a 1 (u 0) * u α + wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α
        ≤ (2 * (‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) + 2 * ‖wickRemainder a u α‖ ^ 2) *
            hidaDualWeight s q α :=
          mul_le_mul_of_nonneg_right h_tri_sq (hidaDualWeight_nonneg hs α)
      _ = 2 * (‖entireDeriv a 1 (u 0)‖ ^ 2 * ‖u α‖ ^ 2) * hidaDualWeight s q α +
            2 * ‖wickRemainder a u α‖ ^ 2 * hidaDualWeight s q α := by ring
      _ ≤ c₁ * (‖u α‖ ^ 2 * hidaDualWeight r p α) + 2 * (twoN α : ℝ) ^ (-2 : ℝ) :=
          add_le_add h_term1 h_term2

end WickAnalytic

end Papers.arxiv_2303_07348
