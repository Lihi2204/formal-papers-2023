module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.CantorIntervalBounds

/-!
# Repaired Lemma 5.14: Ball Measure Bounds, Disproofs, and Cantor Lower Bound

This module formalizes Lemma 5.14 (`r₀` ball-measure estimate) from Section 5.2.4 of
Brown-Sarre, González Robert, and Hussain (`arXiv:2306.06886v1`), proves counterexamples refuting
both the literal linear exponent $r$ and the critical exponent $r^s$, establishes the repaired bound
$\mu(B(x; r)) \le C'' r^{s'}$ for every $s' \in (0, s)$, and deduces $\dim_{\mathrm{H}} E \ge
s_M(B)$ via the Mass Distribution Principle, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.cantorMinGap1`,
  `Papers.arxiv_2306_06886.cantorMinGap1_pos`: minimum level-$1$ fundamental gap $r_0 =
  \min \{G_1(d) : 2 \le d \le M\}$ and its positivity.
* `Papers.arxiv_2306_06886.exists_cantorMeasure_ball_le_rpow_aux`,
  `Papers.arxiv_2306_06886.exists_cantorMeasure_ball_le_rpow`: repaired Lemma 5.14 giving
  $\mu((x - r, x + r)) \le C'' r^{s'}$ for all $x \in E$ and $r \in (0, r_0)$ when $s' \in (0, s)$.
* `Papers.arxiv_2306_06886.not_cantorMeasure_ball_le_rpow_self`,
  `Papers.arxiv_2306_06886.not_cantorMeasure_ball_le_linear`: refutations of both the critical
  exponent $r^s$ and the literal printed linear exponent $r$ in Lemma 5.14.
* `Papers.arxiv_2306_06886.le_dimH_cantorSet_of_aux`,
  `Papers.arxiv_2306_06886.truncPairDimRoot_le_dimH_cantorSet`: Mass Distribution Principle
  lower bound $\dim_{\mathrm{H}} E \ge s$ and $\dim_{\mathrm{H}} E \ge s_M(B)$ in Case 2.

## Source correspondence

* Section 5.2.4 (lines 1840–1961): `cantorMinGap1`, `exists_cantorMeasure_ball_le_rpow`,
  `le_dimH_cantorSet_of_aux`, `truncPairDimRoot_le_dimH_cantorSet`.

## Formalization Notes

* Lemma 5.14 (lines 1845–1852 of `arXiv:2306.06886v1`) prints $\mu(B(x; r)) \le C'' r$ instead of
  a power $r^{s'}$, and its proof (lines 1935, 1953) drops $\alpha_0^{n_k}$ in the numerator before
  invoking Lemma 5.13 at exponent $s$. Both $\mu(B(x; r)) \le C'' r$
  (`not_cantorMeasure_ball_le_linear`) and $\mu(B(x; r)) \le C'' r^s$
  (`not_cantorMeasure_ball_le_rpow_self`) fail; for every $s' \in (0, s)$, cancelling the common
  $\alpha_0^{n_k}$ factor in the jump interval estimate yields $\mu(B(x; r)) \le C'' r^{s'}$, which
  implies $\dim_{\mathrm{H}} E \ge s$ as $s' \uparrow s$.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Minimum Level-1 Gap and Ball-to-Interval Covering Lemmas -/

/-- Minimum level-$1$ fundamental gap $r_0 = \min \{G_1(d) : 2 \le d \le M\}$. -/
noncomputable def cantorMinGap1 (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) : ℝ :=
  (Finset.Icc 2 (max 2 M)).inf' (Finset.nonempty_Icc.2 (le_max_left 2 M))
    fun a ↦ fundamentalGap α₀ α₁ M nSeq (![a] : Fin 1 → ℕ)

theorem cantorMinGap1_def (α₀ α₁ : ℝ) (M : ℕ) (nSeq : ℕ → ℕ) :
    cantorMinGap1 α₀ α₁ M nSeq =
      (Finset.Icc 2 (max 2 M)).inf' (Finset.nonempty_Icc.2 (le_max_left 2 M))
        fun a ↦ fundamentalGap α₀ α₁ M nSeq (![a] : Fin 1 → ℕ) := by rfl

/-- Positivity of $r_0 = \mathrm{cantorMinGap1}$ for $M \ge 5$ and an admissible jump sequence. -/
theorem cantorMinGap1_pos {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) :
    0 < cantorMinGap1 α₀ α₁ M nSeq := by
  rw [cantorMinGap1_def, Finset.lt_inf'_iff]
  intro a ha
  have hmax : max 2 M = M := Nat.max_eq_right (by omega)
  have h3 := three_mul_le_admissibleJumpSeq hn le_rfl
  have hnorm := normal_before_first_jump hn (m := 1) (by omega)
  have hd : (![a] : Fin 1 → ℕ) ∈ cantorPrefixSet α₀ α₁ M nSeq 1 :=
    mem_cantorPrefixSet_iff.2 fun j ↦ by
      fin_cases j
      rw [cantorDigitFinset_normal M hnorm.1 hnorm.2, ← hmax]
      simpa using ha
  have hL := lurothCylinderLength_pos (two_le_of_mem_cantorPrefixSet hn hd)
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  exact lt_of_lt_of_le (by positivity) (fundamentalGap_ge hn hM le_rfl hd)

private lemma cantorMinGap1_le {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {d : Fin 1 → ℕ}
    (hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq 1) :
    cantorMinGap1 α₀ α₁ M nSeq ≤ fundamentalGap α₀ α₁ M nSeq d := by
  have hd_eq : d = ![d 0] := by ext j; fin_cases j; rfl
  have hmax : max 2 M = M := Nat.max_eq_right (by omega)
  have h3 := three_mul_le_admissibleJumpSeq hn le_rfl
  have hnorm := normal_before_first_jump hn (m := 1) (by omega)
  have hmem : d 0 ∈ Finset.Icc 2 (max 2 M) := by
    have h := mem_cantorPrefixSet_iff.1 hd 0
    rwa [Fin.val_zero, zero_add, cantorDigitFinset_normal M hnorm.1 hnorm.2, ← hmax] at h
  rw [hd_eq, cantorMinGap1_def]
  exact Finset.inf'_le (fun a ↦ fundamentalGap α₀ α₁ M nSeq (![a] : Fin 1 → ℕ)) hmem

private lemma cantorSet_inter_ball_subset_fundamentalInterval {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {ω : ℕ → LurothDigit}
    (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) {n : ℕ} (hn1 : 1 ≤ n) {r : ℝ}
    (hr : r < fundamentalGap α₀ α₁ M nSeq (fun j : Fin n ↦ (ω j.1).1)) :
    cantorSet α₀ α₁ M nSeq ∩ Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r) ⊆
      fundamentalInterval α₀ α₁ M nSeq (fun j : Fin n ↦ (ω j.1).1) := by
  let d : Fin n → ℕ := fun j ↦ (ω j.1).1
  have hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n :=
    mem_cantorPrefixSet_iff.2 fun j ↦ mem_cantorSymSet_iff_zero_idx.1 hω j.1
  have hx : lurothSeries ω ∈ fundamentalInterval α₀ α₁ M nSeq d :=
    (lurothSeries_mem_fundamentalInterval_iff hn hM hω hn1 hd).2 fun _ ↦ rfl
  rintro y ⟨hyE, hyB⟩
  rw [cantorSet_eq_iInter_biUnion_fundamentalInterval hn hM] at hyE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hym := Set.mem_iInter.1 hyE m
  simp only [Set.mem_iUnion, exists_prop] at hym
  obtain ⟨e, he, hye⟩ := hym
  by_cases hed : e = d
  · change y ∈ fundamentalInterval α₀ α₁ M nSeq d; rw [← hed]; exact hye
  · have hgap := fundamentalGap_le_abs_sub hed he hx hye
    have hdist : |lurothSeries ω - y| < r :=
      abs_sub_lt_iff.2 ⟨by linarith [hyB.1, hyB.2], by linarith [hyB.1, hyB.2]⟩
    exact absurd (hgap.trans_lt hdist) (not_lt.2 hr.le)

private lemma cantorSet_inter_ball_subset_biUnion_snoc {α₀ α₁ : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) {ω : ℕ → LurothDigit}
    (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) {n : ℕ} (hn1 : 1 ≤ n) {r : ℝ}
    (hr : r < fundamentalGap α₀ α₁ M nSeq (fun j : Fin n ↦ (ω j.1).1)) :
    let d : Fin n → ℕ := fun j ↦ (ω j.1).1
    let T : Set ℕ := {a : ℕ | a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) ∧
      (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) ∩
        Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r)).Nonempty}
    cantorSet α₀ α₁ M nSeq ∩ Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r) ⊆
      ⋃ a ∈ T, fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) := by
  intro d T y ⟨hyE, hyB⟩
  have hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n :=
    mem_cantorPrefixSet_iff.2 fun j ↦ mem_cantorSymSet_iff_zero_idx.1 hω j.1
  have hyd : y ∈ fundamentalInterval α₀ α₁ M nSeq d :=
    cantorSet_inter_ball_subset_fundamentalInterval hn hM hω hn1 hr ⟨hyE, hyB⟩
  have hyE' := hyE
  rw [cantorSet_eq_iInter_biUnion_fundamentalInterval hn hM] at hyE'
  have hyn := Set.mem_iInter.1 hyE' n
  simp only [Set.mem_iUnion, exists_prop] at hyn
  obtain ⟨e, he, hye⟩ := hyn
  have hinit_mem := init_mem_cantorPrefixSet he
  have hyinit : y ∈ fundamentalInterval α₀ α₁ M nSeq (Fin.init e) := by
    have ha_mem : e (Fin.last n) ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := by
      simpa [Fin.val_last] using mem_cantorPrefixSet_iff.1 he (Fin.last n)
    exact fundamentalInterval_snoc_subset hn hM (two_le_of_mem_cantorPrefixSet hn hinit_mem)
      ha_mem ((Fin.snoc_init_self e).symm ▸ hye)
  have hinit_eq : Fin.init e = d := by
    by_contra hne
    exact Set.disjoint_left.1
      (disjoint_fundamentalInterval hn hM hn1 hinit_mem hd hne) hyinit hyd
  let a : ℕ := e (Fin.last n)
  have ha_mem : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := by
    simpa [a, Fin.val_last] using mem_cantorPrefixSet_iff.1 he (Fin.last n)
  have hye_snoc : y ∈ fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) := by
    rwa [← hinit_eq, Fin.snoc_init_self]
  exact Set.mem_iUnion₂.2 ⟨a, ⟨ha_mem, ⟨y, hye_snoc, hyB⟩⟩, hye_snoc⟩

private lemma measure_biUnion_finset_le' {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (F : Finset ℕ) (f : ℕ → Set α) :
    μ (⋃ a ∈ F, f a) ≤ ∑ a ∈ F, μ (f a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.measure_union_le _ _).trans (by gcongr)

private lemma sum_measure_disjoint_finset {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (F : Finset ℕ) (f : ℕ → Set α)
    (hmeas : ∀ a, MeasurableSet (f a))
    (hdisj : Pairwise fun a b ↦ Disjoint (f a) (f b)) :
    (∑ a ∈ F, μ (f a)) = μ (⋃ a ∈ F, f a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih,
      MeasureTheory.measure_union _ (Finset.measurableSet_biUnion s fun _ _ ↦ hmeas _)]
    exact Set.disjoint_iUnion₂_right.2 fun b hb ↦ hdisj (ne_of_mem_of_not_mem hb ha).symm

private lemma measureReal_ball_le_of_cantorSet_inter_subset {α₀ α₁ s : ℝ} {M : ℕ}
    {nSeq : ℕ → ℕ} (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    {x r : ℝ} {A : Set ℝ}
    (hsub : cantorSet α₀ α₁ M nSeq ∩ Set.Ioo (x - r) (x + r) ⊆ A) :
    (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) ≤
      (cantorMeasure α₀ α₁ s M nSeq).real A := by
  classical
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  let μ := cantorMeasure α₀ α₁ s M nSeq
  let E := cantorSet α₀ α₁ M nSeq
  have hnull : μ Eᶜ = 0 := by
    rw [MeasureTheory.prob_compl_eq_one_sub (measurableSet_cantorSet hn hM),
      cantorMeasure_cantorSet hn hM hsum, tsub_self]
  have hcov : Set.Ioo (x - r) (x + r) ⊆ A ∪ Eᶜ := fun y hy ↦
    if hyE : y ∈ E then Or.inl (hsub ⟨hyE, hy⟩) else Or.inr hyE
  have hle : μ (Set.Ioo (x - r) (x + r)) ≤ μ A :=
    (MeasureTheory.measure_mono hcov).trans ((MeasureTheory.measure_union_le _ _).trans
      (by rw [hnull, add_zero]))
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ A) hle

private lemma min_one_le_rpow {a s' : ℝ} (ha : 0 ≤ a) (hs' : s' ∈ Set.Ioo 0 1) :
    min 1 a ≤ a ^ s' := by
  rcases le_total a 1 with ha1 | h1a
  · rw [min_eq_right ha1]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow hs'.1.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hs'.2.le
  · rw [min_eq_left h1a]
    exact Real.one_le_rpow h1a hs'.1.le

private lemma rpow_mul_le_mul_rpow_of_one_le {K r s' : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hs' : s' ∈ Set.Ioo 0 1) : (K * r) ^ s' ≤ K * r ^ s' := by
  rw [Real.mul_rpow (by linarith) hr]
  have hKs : K ^ s' ≤ K := by simpa using Real.rpow_le_rpow_of_exponent_le hK hs'.2.le
  exact mul_le_mul_of_nonneg_right hKs (Real.rpow_nonneg hr s')

/-! ### 2. Jump-Level Ball Counting Estimate and Repaired Lemma 5.14 -/

private lemma measureReal_ball_le_of_jump {α₀ α₁ s s' C y : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (hs' : s' ∈ Set.Ioo 0 s) (hC : 0 < C)
    (hmeas_le : ∀ m ≥ 1, ∀ e ∈ cantorPrefixSet α₀ α₁ M nSeq m,
      (cantorMeasure α₀ α₁ s M nSeq).real (fundamentalInterval α₀ α₁ M nSeq e) ≤
        C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq e)) ^ s')
    {ω : ℕ → LurothDigit} (hω : ω ∈ cantorSymSet α₀ α₁ M nSeq) {k n : ℕ} (hk : 1 ≤ k)
    (hnk : n + 1 = nSeq k ∨ n + 1 = nSeq k + 1)
    (hy4 : 4 ≤ y)
    (hS : cantorDigitFinset α₀ α₁ M nSeq (n + 1) = Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊)
    {r : ℝ} (hr0 : 0 < r)
    (hr_lt : r < fundamentalGap α₀ α₁ M nSeq (fun j : Fin n ↦ (ω j.1).1))
    (hr_ge : fundamentalGap α₀ α₁ M nSeq (fun j : Fin (n + 1) ↦ (ω j.1).1) ≤ r)
    (hJ_lt : Metric.diam (fundamentalInterval α₀ α₁ M nSeq (fun j : Fin n ↦ (ω j.1).1)) <
      lurothCylinderLength (fun j : Fin n ↦ (ω j.1).1) / y) :
    (cantorMeasure α₀ α₁ s M nSeq).real
        (Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r)) ≤
      48 * (M : ℝ) * C * r ^ s' := by
  classical
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  have hn1 : 1 ≤ n := by have := three_mul_le_admissibleJumpSeq hn hk; omega
  have hs'01 : s' ∈ Set.Ioo 0 1 := ⟨hs'.1, hs'.2.trans hs.2⟩
  let μ := cantorMeasure α₀ α₁ s M nSeq
  let x : ℝ := lurothSeries ω
  let d : Fin n → ℕ := fun j ↦ (ω j.1).1
  let aNext : ℕ := (ω n).1
  let d' : Fin (n + 1) → ℕ := fun j ↦ (ω j.1).1
  have hω0 := mem_cantorSymSet_iff_zero_idx.1 hω
  have hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n := mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
  have hd' : d' ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) :=
    mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
  have hd2 := two_le_of_mem_cantorPrefixSet hn hd
  have hd'2 := two_le_of_mem_cantorPrefixSet hn hd'
  have haNext_mem : aNext ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := hω0 n
  have hd'_eq : d' = Fin.snoc d aNext := by
    ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;> simp [d, d', aNext]
  let T : Finset ℕ := (cantorDigitFinset α₀ α₁ M nSeq (n + 1)).filter fun a ↦
    (fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) ∩ Set.Ioo (x - r) (x + r)).Nonempty
  let T_in : Finset ℕ := T.filter fun a ↦ lurothCylinder (Fin.snoc d a) ⊆ Set.Ioo (x - r) (x + r)
  let T_bd : Finset ℕ :=
    T.filter fun a ↦ ¬ (lurothCylinder (Fin.snoc d a) ⊆ Set.Ioo (x - r) (x + r))
  have hT_sub : ∀ a ∈ T, a ∈ Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊ := fun a ha ↦
    hS ▸ (Finset.mem_filter.1 ha).1
  have hT_bd_le2 : T_bd.card ≤ 2 := by
    let T_L := T_bd.filter fun a ↦ x - r ∈ lurothCylinder (Fin.snoc d a)
    let T_R := T_bd.filter fun a ↦ x + r ∈ lurothCylinder (Fin.snoc d a)
    have hsub_LR : T_bd ⊆ T_L ∪ T_R := fun a ha ↦ by
      have haT := (Finset.mem_filter.1 ha).1
      have hnot := (Finset.mem_filter.1 ha).2
      have ha_dig : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := (Finset.mem_filter.1 haT).1
      have hsnoc_mem : Fin.snoc d a ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) :=
        mem_cantorPrefixSet_snoc_iff.2 ⟨hd, ha_dig⟩
      have hsnoc2 := two_le_of_mem_cantorPrefixSet hn hsnoc_mem
      have hJ_sub := fundamentalInterval_subset_lurothCylinder hn hM (Nat.succ_pos n) hsnoc2
      obtain ⟨u, huJ, huB⟩ := (Finset.mem_filter.1 haT).2
      have hu_cyl := hJ_sub huJ
      rw [Set.not_subset] at hnot
      obtain ⟨v, hv_cyl, hvB⟩ := hnot
      rw [lurothCylinder_eq_Ioc (Nat.succ_pos n) hsnoc2, Set.mem_Ioc] at hu_cyl hv_cyl
      rw [Set.mem_Ioo] at huB hvB
      rw [Finset.mem_union]
      rcases not_and_or.1 hvB with hv_le | hv_ge
      · exact Or.inl (Finset.mem_filter.2 ⟨ha, by
          rw [lurothCylinder_eq_Ioc (Nat.succ_pos n) hsnoc2, Set.mem_Ioc]
          exact ⟨lt_of_lt_of_le hv_cyl.1 (not_lt.1 hv_le), huB.1.le.trans hu_cyl.2⟩⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨ha, by
          rw [lurothCylinder_eq_Ioc (Nat.succ_pos n) hsnoc2, Set.mem_Ioc]
          exact ⟨hu_cyl.1.trans huB.2, le_trans (not_lt.1 hv_ge) hv_cyl.2⟩⟩)
    have hL1 : T_L.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      have ha_cyl := (mem_lurothCylinder_iff.1 (Finset.mem_filter.1 ha).2).2 (Fin.last n)
      have hb_cyl := (mem_lurothCylinder_iff.1 (Finset.mem_filter.1 hb).2).2 (Fin.last n)
      simp only [Fin.snoc_last, Fin.val_last] at ha_cyl hb_cyl
      exact ha_cyl.symm.trans hb_cyl
    have hR1 : T_R.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb ↦ by
      have ha_cyl := (mem_lurothCylinder_iff.1 (Finset.mem_filter.1 ha).2).2 (Fin.last n)
      have hb_cyl := (mem_lurothCylinder_iff.1 (Finset.mem_filter.1 hb).2).2 (Fin.last n)
      simp only [Fin.snoc_last, Fin.val_last] at ha_cyl hb_cyl
      exact ha_cyl.symm.trans hb_cyl
    exact ((Finset.card_le_card hsub_LR).trans (Finset.card_union_le T_L T_R)).trans (by omega)
  let L : ℝ := lurothCylinderLength d
  have hL_pos : 0 < L := lurothCylinderLength_pos hd2
  have hy_pos : 0 < y := by linarith
  have hT_in_bound : (T_in.card : ℝ) * (L / (4 * y ^ 2)) ≤ 2 * r := by
    have hdisj : Pairwise fun a b : ℕ ↦
        Disjoint (lurothCylinder (Fin.snoc d a)) (lurothCylinder (Fin.snoc d b)) := fun a b hab ↦
      disjoint_lurothCylinder fun h ↦ hab (by simpa using congr_fun h (Fin.last n))
    have hsum_eq := sum_measure_disjoint_finset MeasureTheory.volume T_in
      (fun a ↦ lurothCylinder (Fin.snoc d a)) (fun _ ↦ measurableSet_lurothCylinder _) hdisj
    have hvol_le : (∑ a ∈ T_in, MeasureTheory.volume (lurothCylinder (Fin.snoc d a))) ≤
        MeasureTheory.volume (Set.Ioo (x - r) (x + r)) := by
      rw [hsum_eq]
      exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun a ha ↦ (Finset.mem_filter.1 ha).2)
    have hterm_le : ∀ a ∈ T_in, ENNReal.ofReal (L / (4 * y ^ 2)) ≤
        MeasureTheory.volume (lurothCylinder (Fin.snoc d a)) := fun a ha ↦ by
      have haT := (Finset.mem_filter.1 ha).1
      have ha_dig : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := (Finset.mem_filter.1 haT).1
      have hsnoc2 := two_le_of_mem_cantorPrefixSet hn (mem_cantorPrefixSet_snoc_iff.2 ⟨hd, ha_dig⟩)
      rw [volume_lurothCylinder (Nat.succ_pos n) hsnoc2, lurothCylinderLength_snoc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hprod := jumpIcc_digit_prod_bounds hy4 (hT_sub a haT)
      rw [← mul_one_div L]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hprod.1) hprod.2.le) hL_pos.le
    have henn_le : ENNReal.ofReal ((T_in.card : ℝ) * (L / (4 * y ^ 2))) ≤
        ENNReal.ofReal (2 * r) := by
      calc ENNReal.ofReal ((T_in.card : ℝ) * (L / (4 * y ^ 2)))
          = ∑ _a ∈ T_in, ENNReal.ofReal (L / (4 * y ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ∑ a ∈ T_in, MeasureTheory.volume (lurothCylinder (Fin.snoc d a)) :=
            Finset.sum_le_sum hterm_le
        _ ≤ MeasureTheory.volume (Set.Ioo (x - r) (x + r)) := hvol_le
        _ = ENNReal.ofReal (2 * r) := by
            rw [Real.volume_Ioo, show x + r - (x - r) = 2 * r by ring]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 henn_le
  have hT_le_sum : T.card ≤ T_in.card + T_bd.card := by
    have hsplit : T = T_in ∪ T_bd := by
      ext a; simp only [T_in, T_bd, Finset.mem_union, Finset.mem_filter]; tauto
    exact (congrArg Finset.card hsplit).le.trans (Finset.card_union_le T_in T_bd)
  have hball_sib : μ.real (Set.Ioo (x - r) (x + r)) ≤
      (T.card : ℝ) * μ.real (fundamentalInterval α₀ α₁ M nSeq d') := by
    have hsub : cantorSet α₀ α₁ M nSeq ∩ Set.Ioo (x - r) (x + r) ⊆
        ⋃ a ∈ T, fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a) := fun y hy ↦ by
      have hy' := cantorSet_inter_ball_subset_biUnion_snoc hn hM hω hn1 hr_lt hy
      rcases Set.mem_iUnion₂.1 hy' with ⟨a, ha, hya⟩
      exact Set.mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ha, hya⟩
    have hball1 := measureReal_ball_le_of_cantorSet_inter_subset hn hM hsum hsub
    have hmeas_union : μ (⋃ a ∈ T, fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a)) ≤
        (T.card : ℝ≥0∞) * μ (fundamentalInterval α₀ α₁ M nSeq d') := by
      refine (measure_biUnion_finset_le' μ T _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have ha_dig : a ∈ cantorDigitFinset α₀ α₁ M nSeq (n + 1) := (Finset.mem_filter.1 ha).1
      rw [hd'_eq]
      exact (cantorMeasure_fundamentalInterval_jump_sibling_eq hn hM hsum hk hnk hd ha_dig
        haNext_mem).le
    have hne_top : (T.card : ℝ≥0∞) * μ (fundamentalInterval α₀ α₁ M nSeq d') ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (MeasureTheory.measure_ne_top μ _)
    have hreal_union : μ.real (⋃ a ∈ T, fundamentalInterval α₀ α₁ M nSeq (Fin.snoc d a)) ≤
        (T.card : ℝ) * μ.real (fundamentalInterval α₀ α₁ M nSeq d') := by
      simpa [MeasureTheory.measureReal_def, ENNReal.toReal_mul] using
        ENNReal.toReal_mono hne_top hmeas_union
    exact hball1.trans hreal_union
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  by_cases hcase_r : r < L / (8 * y ^ 2)
  · have hTin0 : T_in.card = 0 := by
      by_contra hpos
      have h1 : (1 : ℝ) ≤ (T_in.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
      have hmul1 : L / (4 * y ^ 2) ≤ (T_in.card : ℝ) * (L / (4 * y ^ 2)) :=
        le_mul_of_one_le_left (by positivity) h1
      have h2r : 2 * r < L / (4 * y ^ 2) := by
        have heq : 2 * (L / (8 * y ^ 2)) = L / (4 * y ^ 2) := by ring
        linarith
      linarith
    have hT_le2 : (T.card : ℝ) ≤ 2 := by exact_mod_cast (hT_le_sum.trans (by omega) : T.card ≤ 2)
    have hJ'_le_Mr : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d') ≤ (M : ℝ) * r := by
      have h1 := diam_fundamentalInterval_le_lurothCylinderLength hn hM hd'2
      have h2 := fundamentalGap_ge hn hM (Nat.succ_pos n) hd'
      have h3 : lurothCylinderLength d' ≤ (M : ℝ) * fundamentalGap α₀ α₁ M nSeq d' := by
        linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (M : ℝ)),
          show (M : ℝ) * (1 / (M : ℝ) * lurothCylinderLength d') =
            lurothCylinderLength d' by field_simp]
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left hr_ge (by positivity)))
    have hJrpow : (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d')) ^ s' ≤ (M : ℝ) * r ^ s' :=
      (Real.rpow_le_rpow Metric.diam_nonneg hJ'_le_Mr hs'.1.le).trans
        (rpow_mul_le_mul_rpow_of_one_le hM1 hr0.le hs'01)
    have hmeas_d' := hmeas_le (n + 1) (Nat.succ_pos n) d' hd'
    have h1 : μ.real (Set.Ioo (x - r) (x + r)) ≤
        2 * (C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d')) ^ s') :=
      hball_sib.trans (mul_le_mul hT_le2 hmeas_d' (by positivity) (by norm_num))
    calc μ.real (Set.Ioo (x - r) (x + r))
        ≤ 2 * (C * ((M : ℝ) * r ^ s')) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJrpow hC.le)
            (by norm_num))
      _ = 2 * (M : ℝ) * C * r ^ s' := by ring
      _ ≤ 48 * (M : ℝ) * C * r ^ s' := by
          gcongr; norm_num
  · push Not at hcase_r
    have hT_bound : (T.card : ℝ) ≤ 24 * r * y ^ 2 / L := by
      have hTin_div : (T_in.card : ℝ) ≤ 8 * r * y ^ 2 / L := by
        rw [le_div_iff₀ hL_pos]
        have h := mul_le_mul_of_nonneg_right hT_in_bound (by positivity : (0 : ℝ) ≤ 4 * y ^ 2)
        have heq1 : (T_in.card : ℝ) * (L / (4 * y ^ 2)) * (4 * y ^ 2) = (T_in.card : ℝ) * L := by
          field_simp
        linarith
      have h2_le : (2 : ℝ) ≤ 16 * r * y ^ 2 / L := by
        rw [le_div_iff₀ hL_pos]
        have h := mul_le_mul_of_nonneg_right hcase_r (by positivity : (0 : ℝ) ≤ 8 * y ^ 2)
        have heq : L / (8 * y ^ 2) * (8 * y ^ 2) = L := by field_simp
        linarith
      have hT_real : (T.card : ℝ) ≤ (T_in.card : ℝ) + 2 := by
        have : (T_bd.card : ℝ) ≤ 2 := by exact_mod_cast hT_bd_le2
        have hle : (T.card : ℝ) ≤ (T_in.card : ℝ) + (T_bd.card : ℝ) := by exact_mod_cast hT_le_sum
        linarith
      have hsum24 : 8 * r * y ^ 2 / L + 16 * r * y ^ 2 / L = 24 * r * y ^ 2 / L := by ring
      linarith
    have hmeas_step : μ.real (fundamentalInterval α₀ α₁ M nSeq d') <
        (2 / y) * μ.real (fundamentalInterval α₀ α₁ M nSeq d) := by
      have hinit_d' : Fin.init d' = d := by rw [hd'_eq, Fin.init_snoc]
      have hw : cantorCoordWeightReal α₀ α₁ s M nSeq (n + 1) aNext =
          1 / ((Finset.Icc ⌈y⌉₊ ⌊2 * y⌋₊).card : ℝ) := by
        rcases hnk with h1 | h2
        · have h := cantorCoordWeightReal_jump_first s hk (h1 ▸ haNext_mem)
          rw [← h1] at h
          rwa [hS] at h
        · have h := cantorCoordWeightReal_jump_second s hk (h2 ▸ haNext_mem)
          rw [← h2] at h
          rwa [hS] at h
      have hsnoc_m := cantorMeasureReal_fundamentalInterval_snoc hn hM hsum hn1 hd haNext_mem
      rw [← hd'_eq, hw] at hsnoc_m
      have hm_pos := cantorMeasureReal_fundamentalInterval_pos hn hM hsum hn1 hd
      rw [hsnoc_m, mul_comm (μ.real _)]
      exact mul_lt_mul_of_pos_right (inv_card_jumpIcc_lt_two_div hy4) hm_pos
    have hball_T : μ.real (Set.Ioo (x - r) (x + r)) ≤
        48 * r * y / L * μ.real (fundamentalInterval α₀ α₁ M nSeq d) := by
      have h1 : (T.card : ℝ) * μ.real (fundamentalInterval α₀ α₁ M nSeq d') ≤
          (24 * r * y ^ 2 / L) * ((2 / y) * μ.real (fundamentalInterval α₀ α₁ M nSeq d)) :=
        mul_le_mul hT_bound hmeas_step.le (by positivity) (by positivity)
      have heq : (24 * r * y ^ 2 / L) * ((2 / y) * μ.real (fundamentalInterval α₀ α₁ M nSeq d)) =
          48 * r * y / L * μ.real (fundamentalInterval α₀ α₁ M nSeq d) := by
        field_simp; ring
      exact hball_sib.trans (h1.trans_eq heq)
    have hball_J : μ.real (Set.Ioo (x - r) (x + r)) ≤
        μ.real (fundamentalInterval α₀ α₁ M nSeq d) :=
      measureReal_ball_le_of_cantorSet_inter_subset hn hM hsum
        (cantorSet_inter_ball_subset_fundamentalInterval hn hM hω hn1 hr_lt)
    have hmin_le : μ.real (Set.Ioo (x - r) (x + r)) ≤
        μ.real (fundamentalInterval α₀ α₁ M nSeq d) * (48 * r * y / L) ^ s' := by
      have hmin1 : μ.real (Set.Ioo (x - r) (x + r)) ≤
          μ.real (fundamentalInterval α₀ α₁ M nSeq d) * min 1 (48 * r * y / L) := by
        rw [mul_min_of_nonneg _ _ (MeasureTheory.measureReal_nonneg)]
        exact le_min (by simpa using hball_J) (by simpa [mul_comm] using hball_T)
      exact hmin1.trans (mul_le_mul_of_nonneg_left
        (min_one_le_rpow (by positivity) hs'01) MeasureTheory.measureReal_nonneg)
    have hJ_rpow : (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' ≤ (L / y) ^ s' :=
      Real.rpow_le_rpow Metric.diam_nonneg hJ_lt.le hs'.1.le
    have hmeas_d_y : μ.real (fundamentalInterval α₀ α₁ M nSeq d) ≤ C * (L / y) ^ s' :=
      (hmeas_le n hn1 d hd).trans (mul_le_mul_of_nonneg_left hJ_rpow hC.le)
    have h48s : (48 : ℝ) ^ s' ≤ 48 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 48) hs'01.2.le
    have hcomb : (L / y) ^ s' * (48 * r * y / L) ^ s' = (48 : ℝ) ^ s' * r ^ s' := by
      calc (L / y) ^ s' * (48 * r * y / L) ^ s'
          = (L / y * (48 * r * y / L)) ^ s' :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ = (48 * r) ^ s' := by congr 1; field_simp
        _ = (48 : ℝ) ^ s' * r ^ s' := Real.mul_rpow (by norm_num) hr0.le
    calc μ.real (Set.Ioo (x - r) (x + r))
        ≤ (C * (L / y) ^ s') * (48 * r * y / L) ^ s' :=
          hmin_le.trans (mul_le_mul_of_nonneg_right hmeas_d_y (by positivity))
      _ = C * ((L / y) ^ s' * (48 * r * y / L) ^ s') := by ring
      _ = C * ((48 : ℝ) ^ s' * r ^ s') := by rw [hcomb]
      _ ≤ C * (48 * r ^ s') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h48s (by positivity)) hC.le
      _ ≤ 48 * (M : ℝ) * C * r ^ s' := by
          have : 1 * (48 * C * r ^ s') ≤ (M : ℝ) * (48 * C * r ^ s') :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
          linarith

/-- Auxiliary parameter-level repaired Lemma 5.14: for every $s' \in (0, s)$, there exists
$C'' > 0$ such that $\mu((x - r, x + r)) \le C'' r^{s'}$ for all $x \in E$ and $r \in (0, r_0)$,
where $r_0 = \mathrm{cantorMinGap1}$. -/
theorem exists_cantorMeasure_ball_le_rpow_aux {α₀ α₁ s s' : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid1 : 1 / α₀ = (1 / (α₀ * α₁)) ^ s) (hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s)
    (hs' : s' ∈ Set.Ioo 0 s) :
    ∃ C'' > 0, ∀ x ∈ cantorSet α₀ α₁ M nSeq, ∀ r ∈ Set.Ioo 0 (cantorMinGap1 α₀ α₁ M nSeq),
      (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) ≤ C'' * r ^ s' := by
  obtain ⟨C, hC, hmeas_le⟩ :=
    exists_cantorMeasure_fundamentalInterval_le_rpow_aux hn hM hs hsum hid1 hid2 hs'
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hs'01 : s' ∈ Set.Ioo 0 1 := ⟨hs'.1, hs'.2.trans hs.2⟩
  refine ⟨48 * (M : ℝ) ^ 3 * C, by positivity, fun x hx r hr ↦ ?_⟩
  rw [cantorSet_def] at hx
  obtain ⟨ω, hω, rfl⟩ := hx
  let dPrefix : (m : ℕ) → Fin m → ℕ := fun m j ↦ (ω j.1).1
  have hex : ∃ m : ℕ, 1 ≤ m ∧ fundamentalGap α₀ α₁ M nSeq (dPrefix m) ≤ r := by
    obtain ⟨m, hm⟩ := ((tendsto_fundamentalGap_atTop hn hM hω).eventually
      (gt_mem_nhds hr.1)).exists
    exact ⟨m + 1, Nat.succ_pos m, hm.le⟩
  classical
  let N : ℕ := Nat.find hex
  have hN_spec : 1 ≤ N ∧ fundamentalGap α₀ α₁ M nSeq (dPrefix N) ≤ r := Nat.find_spec hex
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by omega
    have hω0 := mem_cantorSymSet_iff_zero_idx.1 hω
    have hd1 : dPrefix 1 ∈ cantorPrefixSet α₀ α₁ M nSeq 1 :=
      mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
    have hgap1 : cantorMinGap1 α₀ α₁ M nSeq ≤ fundamentalGap α₀ α₁ M nSeq (dPrefix 1) :=
      cantorMinGap1_le hn hM hd1
    have hgapN := hN1 ▸ hN_spec.2
    linarith [hr.2]
  let n : ℕ := N - 1
  have hn1 : 1 ≤ n := by omega
  have hn_succ : n + 1 = N := by omega
  have hr_lt : r < fundamentalGap α₀ α₁ M nSeq (dPrefix n) := by
    by_contra hle
    exact Nat.find_min hex (show n < N by omega) ⟨hn1, not_lt.1 hle⟩
  have hr_ge : fundamentalGap α₀ α₁ M nSeq (dPrefix (n + 1)) ≤ r := by
    have h : ∀ {a b : ℕ}, a = b →
        fundamentalGap α₀ α₁ M nSeq (dPrefix a) = fundamentalGap α₀ α₁ M nSeq (dPrefix b) := by
      rintro a _ rfl; rfl
    exact (h hn_succ).trans_le hN_spec.2
  have hω0 := mem_cantorSymSet_iff_zero_idx.1 hω
  let d : Fin n → ℕ := dPrefix n
  let d' : Fin (n + 1) → ℕ := dPrefix (n + 1)
  have hd : d ∈ cantorPrefixSet α₀ α₁ M nSeq n := mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
  have hd' : d' ∈ cantorPrefixSet α₀ α₁ M nSeq (n + 1) := mem_cantorPrefixSet_iff.2 fun j ↦ hω0 j.1
  have hd2 := two_le_of_mem_cantorPrefixSet hn hd
  have hd'2 := two_le_of_mem_cantorPrefixSet hn hd'
  have h48M : 48 * (M : ℝ) * C * r ^ s' ≤ 48 * (M : ℝ) ^ 3 * C * r ^ s' := by
    have hMM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hMM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := by nlinarith
    have hr_nn : 0 ≤ r ^ s' := Real.rpow_nonneg hr.1.le s'
    calc 48 * (M : ℝ) * C * r ^ s'
        = (48 * C * r ^ s') * (M : ℝ) := by ring
      _ ≤ (48 * C * r ^ s') * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hMM3 (by positivity)
      _ = 48 * (M : ℝ) ^ 3 * C * r ^ s' := by ring
  by_cases h1 : ∃ k ≥ 1, n + 1 = nSeq k
  · obtain ⟨k, hk, hnk⟩ := h1
    have h40 := (four_le_pow_admissibleJumpSeq hn hk).1
    have hS : cantorDigitFinset α₀ α₁ M nSeq (n + 1) =
        Finset.Icc ⌈α₀ ^ (nSeq k)⌉₊ ⌊2 * α₀ ^ (nSeq k)⌋₊ :=
      hnk ▸ cantorDigitFinset_jump_first M hn hk
    have hn_eq : n = nSeq k - 1 := by omega
    have hJ_lt : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) <
        lurothCylinderLength d / α₀ ^ (nSeq k) := by
      have hgen : ∀ {m : ℕ} (_ : m = nSeq k - 1) (e : Fin m → ℕ), (∀ j, 2 ≤ e j) →
          Metric.diam (fundamentalInterval α₀ α₁ M nSeq e) <
            lurothCylinderLength e / α₀ ^ (nSeq k) := by
        rintro _ rfl e he
        exact (diam_fundamentalInterval_pred_jump_bounds hn hM hk he).2.trans_eq (by ring)
      exact hgen hn_eq d hd2
    exact (measureReal_ball_le_of_jump hn hM hs hsum hs' hC hmeas_le hω hk (Or.inl hnk)
      h40 hS hr.1 hr_lt hr_ge hJ_lt).trans h48M
  · by_cases h2 : ∃ k ≥ 1, n + 1 = nSeq k + 1
    · obtain ⟨k, hk, hnk⟩ := h2
      have h41 := (four_le_pow_admissibleJumpSeq hn hk).2
      have hS : cantorDigitFinset α₀ α₁ M nSeq (n + 1) =
          Finset.Icc ⌈α₁ ^ (nSeq k)⌉₊ ⌊2 * α₁ ^ (nSeq k)⌋₊ :=
        hnk ▸ cantorDigitFinset_jump_second M hn hk
      have hn_eq : n = nSeq k := by omega
      have hJ_lt : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) <
          lurothCylinderLength d / α₁ ^ (nSeq k) := by
        have hgen : ∀ {m : ℕ} (_ : m = nSeq k) (e : Fin m → ℕ), (∀ j, 2 ≤ e j) →
            Metric.diam (fundamentalInterval α₀ α₁ M nSeq e) <
              lurothCylinderLength e / α₁ ^ (nSeq k) := by
          rintro _ rfl e he
          exact (diam_fundamentalInterval_jump_bounds hn hM hk he).2.trans_eq (by ring)
        exact hgen hn_eq d hd2
      exact (measureReal_ball_le_of_jump hn hM hs hsum hs' hC hmeas_le hω hk (Or.inr hnk)
        h41 hS hr.1 hr_lt hr_ge hJ_lt).trans h48M
    · have hnorm1 : ∀ k ≥ 1, n + 1 ≠ nSeq k := fun k hk h ↦ h1 ⟨k, hk, h⟩
      have hnorm2 : ∀ k ≥ 1, n + 1 ≠ nSeq k + 1 := fun k hk h ↦ h2 ⟨k, hk, h⟩
      have ha_mem : (ω n).1 ∈ Finset.Icc 2 M := by
        have h := hω0 n
        rwa [cantorDigitFinset_normal M hnorm1 hnorm2] at h
      have ha_leM : ((ω n).1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha_mem).2
      have ha2 : (2 : ℝ) ≤ ((ω n).1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha_mem).1
      have hd'_eq : d' = Fin.snoc d (ω n).1 := by
        ext j; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;> simp [d, d', dPrefix]
      have hL_eq : lurothCylinderLength d =
          ((ω n).1 : ℝ) * (((ω n).1 : ℝ) - 1) * lurothCylinderLength d' := by
        rw [hd'_eq, lurothCylinderLength_snoc]
        have hne1 : ((ω n).1 : ℝ) ≠ 0 := by linarith
        have hne2 : ((ω n).1 : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      have hL'_le : lurothCylinderLength d' ≤ (M : ℝ) * r := by
        have hgap := fundamentalGap_ge hn hM (Nat.succ_pos n) hd'
        have h1 : lurothCylinderLength d' ≤ (M : ℝ) * fundamentalGap α₀ α₁ M nSeq d' := by
          linarith [mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ (M : ℝ)),
            show (M : ℝ) * (1 / (M : ℝ) * lurothCylinderLength d') =
              lurothCylinderLength d' by field_simp]
        exact h1.trans (mul_le_mul_of_nonneg_left hr_ge (by positivity))
      have hJ_le : Metric.diam (fundamentalInterval α₀ α₁ M nSeq d) ≤ (M : ℝ) ^ 3 * r := by
        have h1 := diam_fundamentalInterval_le_lurothCylinderLength hn hM hd2
        have ha_prod : ((ω n).1 : ℝ) * (((ω n).1 : ℝ) - 1) ≤ (M : ℝ) ^ 2 := by nlinarith
        have hL'_nn : 0 ≤ lurothCylinderLength d' := (lurothCylinderLength_pos hd'2).le
        have h2 : lurothCylinderLength d ≤ (M : ℝ) ^ 2 * ((M : ℝ) * r) := by
          rw [hL_eq]; exact mul_le_mul ha_prod hL'_le hL'_nn (by positivity)
        exact h1.trans (h2.trans_eq (by ring))
      have hJrpow : (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' ≤
          (M : ℝ) ^ 3 * r ^ s' :=
        (Real.rpow_le_rpow Metric.diam_nonneg hJ_le hs'.1.le).trans
          (rpow_mul_le_mul_rpow_of_one_le (one_le_pow₀ hM1) hr.1.le hs'01)
      have hball := measureReal_ball_le_of_cantorSet_inter_subset hn hM hsum
        (cantorSet_inter_ball_subset_fundamentalInterval hn hM hω hn1 hr_lt)
      have hmeas_d := hmeas_le n hn1 d hd
      calc (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r))
          ≤ C * (Metric.diam (fundamentalInterval α₀ α₁ M nSeq d)) ^ s' := hball.trans hmeas_d
        _ ≤ C * ((M : ℝ) ^ 3 * r ^ s') := mul_le_mul_of_nonneg_left hJrpow hC.le
        _ ≤ 48 * (M : ℝ) ^ 3 * C * r ^ s' := by
            have hr_nn : 0 ≤ r ^ s' := Real.rpow_nonneg hr.1.le s'
            have : 1 * ((M : ℝ) ^ 3 * C * r ^ s') ≤ 48 * ((M : ℝ) ^ 3 * C * r ^ s') :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            linarith

/-- Repaired Lemma 5.14: for every $s' \in (0, s)$, there exists $C'' > 0$ such that
$\mu((x - r, x + r)) \le C'' r^{s'}$ for all $x \in E$ and $r \in (0, r_0)$. -/
theorem exists_cantorMeasure_ball_le_rpow {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B s : ℝ} (hB : 1 < B) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hcase : 0 < s / t 1 - (2 * s - 1) / t 0) {M : ℕ} (hM : 5 ≤ M)
    (hpress : finitePressure t B M s = 1) {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq ((balanceBase t B s) ^ (1 / t 0))
      ((B / balanceBase t B s) ^ (1 / t 1)) nSeq)
    {s' : ℝ} (hs' : s' ∈ Set.Ioo 0 s) :
    let α₀ := (balanceBase t B s) ^ (1 / t 0)
    let α₁ := (B / balanceBase t B s) ^ (1 / t 1)
    ∃ C'' > 0, ∀ x ∈ cantorSet α₀ α₁ M nSeq,
      ∀ r ∈ Set.Ioo 0 (cantorMinGap1 α₀ α₁ M nSeq),
        (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) ≤ C'' * r ^ s' :=
  have ⟨_, _, hid1, hid2⟩ := cantorBase_bounds_and_identities ht hB hs hcase
  exists_cantorMeasure_ball_le_rpow_aux hn hM hs
    ((sum_normalWeight_eq_finitePressure ht hB hs M).trans hpress) hid1 hid2 hs'

/-! ### 3. Disproofs of Literal Lemma 5.14 at Exponents $s$ and $1$ -/

private lemma exists_ball_cantorMeasure_gt_mul_rpow_self {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (C'' : ℝ) :
    ∃ x ∈ cantorSet α₀ α₁ M nSeq, ∃ r ∈ Set.Ioo 0 (min 1 (cantorMinGap1 α₀ α₁ M nSeq)),
      C'' * r ^ s < (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) := by
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  obtain ⟨ω, hω⟩ := cantorSymSet_nonempty hn hM
  have hr₀_pos : 0 < min 1 (cantorMinGap1 α₀ α₁ M nSeq) :=
    lt_min zero_lt_one (cantorMinGap1_pos hn hM)
  obtain ⟨k₀, hk₀⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).eventually
      (gt_mem_nhds (by positivity : 0 < min 1 (cantorMinGap1 α₀ α₁ M nSeq) / 2))).exists
  let C : ℝ := max 1 C'' * 2 ^ s
  obtain ⟨k, hk_ge, hd, hgt⟩ :=
    exists_pred_jump_cantorMeasure_gt_mul_diam_rpow hn hM hs hsum hω C (k₀ + 1)
  have hk1 : 1 ≤ k := (le_max_left 1 (k₀ + 1)).trans hk_ge
  have hk₀_le : k₀ + 1 ≤ k := (le_max_right 1 (k₀ + 1)).trans hk_ge
  have h3k := three_mul_le_admissibleJumpSeq hn hk1
  let d : Fin (nSeq k - 1) → ℕ := fun j ↦ (ω j.1).1
  have hd2 := two_le_of_mem_cantorPrefixSet hn hd
  let J := fundamentalInterval α₀ α₁ M nSeq d
  have hα₀ : 0 < α₀ := zero_lt_one.trans ((IsAdmissibleJumpSeq_def α₀ α₁ nSeq).mp hn).1
  have hL_pos := lurothCylinderLength_pos hd2
  have hJ_pos : 0 < Metric.diam J :=
    lt_trans (by positivity) (diam_fundamentalInterval_pred_jump_bounds hn hM hk1 hd2).1
  have hJ_le_pow : Metric.diam J ≤ (1 / 2 : ℝ) ^ k₀ := by
    have h1 := diam_fundamentalInterval_le_lurothCylinderLength hn hM hd2
    have h2 := lurothCylinderLength_le_half_pow hd2
    have hk_sub : k₀ ≤ nSeq k - 1 := by omega
    have h3 : (1 / 2 : ℝ) ^ (nSeq k - 1) ≤ (1 / 2 : ℝ) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_sub
    exact h1.trans (h2.trans h3)
  let r : ℝ := 2 * Metric.diam J
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_min : r < min 1 (cantorMinGap1 α₀ α₁ M nSeq) := by dsimp [r]; linarith
  have hx_mem_E : lurothSeries ω ∈ cantorSet α₀ α₁ M nSeq := by
    rw [cantorSet_def]; exact ⟨ω, hω, rfl⟩
  have hx_mem_J : lurothSeries ω ∈ J :=
    (lurothSeries_mem_fundamentalInterval_iff hn hM hω (by omega) hd).2 fun _ ↦ rfl
  have hJ_sub_ball : J ⊆ Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r) := fun y hy ↦ by
    have hbdd : Bornology.IsBounded J := by
      change Bornology.IsBounded (fundamentalInterval α₀ α₁ M nSeq d)
      rw [fundamentalInterval_eq_Icc hn hM hd2]
      exact Metric.isBounded_Icc _ _
    have hdist : dist y (lurothSeries ω) ≤ Metric.diam J :=
      Metric.dist_le_diam_of_mem hbdd hy hx_mem_J
    rw [Real.dist_eq] at hdist
    have habs : |y - lurothSeries ω| < r := hdist.trans_lt (by dsimp [r]; linarith)
    rw [abs_sub_lt_iff] at habs
    exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  have hmeas_mono : (cantorMeasure α₀ α₁ s M nSeq).real J ≤
      (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (lurothSeries ω - r) (lurothSeries ω + r)) :=
    MeasureTheory.measureReal_mono hJ_sub_ball (MeasureTheory.measure_ne_top _ _)
  have hC_ge : C'' * r ^ s ≤ C * (Metric.diam J) ^ s := by
    dsimp [C, r]
    rw [Real.mul_rpow (by norm_num) hJ_pos.le]
    calc C'' * (2 ^ s * (Metric.diam J) ^ s)
        ≤ max 1 C'' * (2 ^ s * (Metric.diam J) ^ s) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C'') (by positivity)
      _ = max 1 C'' * 2 ^ s * (Metric.diam J) ^ s := by ring
  exact ⟨lurothSeries ω, hx_mem_E, r, ⟨hr_pos, hr_lt_min⟩, hC_ge.trans_lt (hgt.trans_le hmeas_mono)⟩

/-- Refutation of Lemma 5.14 at the critical exponent $r^s$: no constant $C'' > 0$ satisfies
$\mu((x - r, x + r)) \le C'' r^s$ uniformly over $x \in E$ and $r \in (0, r_0)$. -/
theorem not_cantorMeasure_ball_le_rpow_self {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    ¬ ∃ C'' > 0, ∀ x ∈ cantorSet α₀ α₁ M nSeq, ∀ r ∈ Set.Ioo 0 (cantorMinGap1 α₀ α₁ M nSeq),
      (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) ≤ C'' * r ^ s := by
  rintro ⟨C'', _, hbound⟩
  obtain ⟨x, hx, r, hr, hgt⟩ := exists_ball_cantorMeasure_gt_mul_rpow_self hn hM hs hsum C''
  exact hgt.not_ge (hbound x hx r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩)

/-- Refutation of literal Lemma 5.14 (lines 1845–1852 of `arXiv:2306.06886v1`): no constant
$C'' > 0$ satisfies $\mu((x - r, x + r)) \le C'' r$ uniformly over $x \in E$ and
$r \in (0, r_0)$. -/
theorem not_cantorMeasure_ball_le_linear {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1) :
    ¬ ∃ C'' > 0, ∀ x ∈ cantorSet α₀ α₁ M nSeq, ∀ r ∈ Set.Ioo 0 (cantorMinGap1 α₀ α₁ M nSeq),
      (cantorMeasure α₀ α₁ s M nSeq).real (Set.Ioo (x - r) (x + r)) ≤ C'' * r := by
  rintro ⟨C'', hC'', hbound⟩
  obtain ⟨x, hx, r, hr, hgt⟩ := exists_ball_cantorMeasure_gt_mul_rpow_self hn hM hs hsum C''
  have hr_le_rpow : r ≤ r ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.trans_le (min_le_left _ _)).le hs.2.le
  have hlin : C'' * r ≤ C'' * r ^ s := mul_le_mul_of_nonneg_left hr_le_rpow hC''.le
  exact (hlin.trans_lt hgt).not_ge (hbound x hx r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩)

/-! ### 4. Mass Distribution Principle Lower Bound on the Cantor Set -/

/-- Auxiliary parameter-level Hausdorff dimension lower bound $s \le \dim_{\mathrm{H}} E$ via
the Mass Distribution Principle (`mass_distribution_principle_real`) and $s' \uparrow s$. -/
theorem le_dimH_cantorSet_of_aux {α₀ α₁ s : ℝ} {M : ℕ} {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq α₀ α₁ nSeq) (hM : 5 ≤ M) (hs : s ∈ Set.Ioo (1 / 2) 1)
    (hsum : (∑ d ∈ Finset.Icc 2 M, 1 / (((d : ℝ) * ((d : ℝ) - 1) * α₀) ^ s)) = 1)
    (hid1 : 1 / α₀ = (1 / (α₀ * α₁)) ^ s) (hid2 : 1 / (α₀ * α₁) ≤ (1 / (α₀ * α₁ ^ 2)) ^ s) :
    ENNReal.ofReal s ≤ dimH (cantorSet α₀ α₁ M nSeq) := by
  have := isProbabilityMeasure_cantorMeasure hn hM hsum
  have hr₀_pos : 0 < cantorMinGap1 α₀ α₁ M nSeq := cantorMinGap1_pos hn hM
  have hE_ne : (cantorSet α₀ α₁ M nSeq).Nonempty := cantorSet_nonempty hn hM
  have hμE : 0 < cantorMeasure α₀ α₁ s M nSeq (cantorSet α₀ α₁ M nSeq) := by
    rw [cantorMeasure_cantorSet hn hM hsum]; exact zero_lt_one
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hy_nt : y ≠ ⊤ := (lt_trans hy ENNReal.ofReal_lt_top).ne
  let s' : ℝ := max (s / 2) y.toReal
  have hs'_gt0 : 0 < s' := lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _)
  have hs'_lt_s : s' < s :=
    max_lt (by linarith [hs.1]) ((ENNReal.lt_ofReal_iff_toReal_lt hy_nt).1 hy)
  obtain ⟨C'', hC'', hball⟩ :=
    exists_cantorMeasure_ball_le_rpow_aux hn hM hs hsum hid1 hid2 ⟨hs'_gt0, hs'_lt_s⟩
  have hdim_s' : ENNReal.ofReal s' ≤ dimH (cantorSet α₀ α₁ M nSeq) :=
    mass_distribution_principle_real hE_ne (cantorMeasure α₀ α₁ s M nSeq) hμE hC'' hr₀_pos
      hs'_gt0.le hball
  exact (by rw [← ENNReal.ofReal_toReal hy_nt]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _) :
    y ≤ ENNReal.ofReal s').trans hdim_s'

/-- In Case 2 ($0 < \frac{s}{t_1} - \frac{2 s - 1}{t_0}$), the Cantor set $E$ constructed at
truncated root $s = s_M(B) \in (1/2, 1)$ satisfies $\dim_{\mathrm{H}} E \ge s_M(B)$. -/
theorem truncPairDimRoot_le_dimH_cantorSet {t : Fin 2 → ℝ} (ht : ∀ i, 0 < t i)
    {B : ℝ} (hB : 1 < B) {M : ℕ} (hM : 5 ≤ M)
    (hs_half : 1 / 2 < truncPairDimRoot t B M)
    (hcase : 0 < truncPairDimRoot t B M / t 1 - (2 * truncPairDimRoot t B M - 1) / t 0)
    {nSeq : ℕ → ℕ}
    (hn : IsAdmissibleJumpSeq
      ((balanceBase t B (truncPairDimRoot t B M)) ^ (1 / t 0))
      ((B / balanceBase t B (truncPairDimRoot t B M)) ^ (1 / t 1)) nSeq) :
    ENNReal.ofReal (truncPairDimRoot t B M) ≤
      dimH (cantorSet
        ((balanceBase t B (truncPairDimRoot t B M)) ^ (1 / t 0))
        ((B / balanceBase t B (truncPairDimRoot t B M)) ^ (1 / t 1)) M nSeq) := by
  let s : ℝ := truncPairDimRoot t B M
  have hlt := truncPairDimRoot_strictMono_and_lt ht hB (by omega : 3 ≤ M) (lt_add_one M)
  have hs_lt1 : s < 1 :=
    (hlt.1.trans hlt.2).trans (half_lt_pairDimRoot_and_lt_one ht hB).2
  have hpress : finitePressure t B M s = 1 :=
    finitePressure_truncPairDimRoot ht hB (by omega : 3 ≤ M)
  have ⟨_, _, hid1, hid2⟩ := cantorBase_bounds_and_identities ht hB ⟨hs_half, hs_lt1⟩ hcase
  exact le_dimH_cantorSet_of_aux hn hM ⟨hs_half, hs_lt1⟩
    ((sum_normalWeight_eq_finitePressure ht hB ⟨hs_half, hs_lt1⟩ M).trans hpress) hid1 hid2

end Papers.arxiv_2306_06886
end
