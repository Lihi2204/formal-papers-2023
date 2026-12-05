module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04604.TypicalityCoding

/-!
# Operational RDPF Deterministic Achievability and Theorem 1 Assembly

Formalization of deterministic achievability and the repaired operational coding theorem
(Section II, Theorem 1) of Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris, *Computation
of Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints*
(`arXiv:2305.04604v1`), proved entirely under standard Lean axioms:

1. **Two-half cyclic-shift combination** (`exists_shift_combined_code`): combining the uniform
   shift extractor and typical rate-distortion code across two block halves so every coordinate
   output marginal approximates `inducedMarginal p Q₀` uniformly in $\ell_\infty$.
2. **Upper semicontinuity of $f$-divergences** (`IsUpperSemicontAt`,
   `pmfCsiszarFDiv_isUpperSemicontAt_of_pos`): every Csiszár $f$-divergence with convex `f` on
   $(0, \infty)$, `f 1 = 0`, and right-continuous at `0` is upper-semicontinuous at every strictly
   positive marginal.
3. **Repaired Theorem 1** (`isAchievableRate_of_feasible_continuous`, `operationalRDPF_eq_rdpf`,
   `operationalRDPF_fDiv_eq_fRdpf`): under positive source entropy `HasPositiveEntropy p`,
   non-negative distortion, and interior feasibility with `0 < P`, the operational
   deterministic-coding RDPF equals the single-letter information-theoretic RDPF.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Two-half cyclic-shift combination -/

section ShiftCombination

private def splitVec {X : Type*} {n L₁ L₂ : ℕ} (hL : L₁ + L₂ = n) :
    (Fin n → X) ≃ (Fin L₁ → X) × (Fin L₂ → X) where
  toFun ω := (fun j ↦ ω ⟨j.1, by omega⟩, fun j ↦ ω ⟨L₁ + j.1, by omega⟩)
  invFun p i := if h : i.1 < L₁ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - L₁, by omega⟩
  left_inv ω := by
    funext i; by_cases h : i.1 < L₁
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨ω₁, ω₂⟩
    ext j
    · simp [j.2]
    · have h : ¬ (L₁ + j.1 < L₁) := by omega
      simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega

private lemma toReal_pi_splitVec {X : Type*} {n L₁ L₂ : ℕ} (hL : L₁ + L₂ = n) (p : PMF X)
    (ω₁ : Fin L₁ → X) (ω₂ : Fin L₂ → X) :
    ((PMF.pi fun _ : Fin n ↦ p) ((splitVec hL).symm (ω₁, ω₂))).toReal =
      ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal * ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal := by
  subst hL
  rw [toReal_pi_apply, toReal_pi_apply, toReal_pi_apply, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [splitVec, j.2]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h : ¬ (L₁ + j.1 < L₁) := by omega
    simp [splitVec, h]

private def rotEquiv {X : Type*} {L : ℕ} [NeZero L] (r : Fin L) : (Fin L → X) ≃ (Fin L → X) where
  toFun v j := v (j + r)
  invFun v j := v (j - r)
  left_inv v := by funext j; simp
  right_inv v := by funext j; simp

private lemma toReal_pi_rotEquiv {X : Type*} {L : ℕ} [NeZero L] (p : PMF X) (r : Fin L)
    (v : Fin L → X) :
    ((PMF.pi fun _ : Fin L ↦ p) (rotEquiv r v)).toReal =
      ((PMF.pi fun _ : Fin L ↦ p) v).toReal := by
  rw [toReal_pi_apply, toReal_pi_apply]
  exact Equiv.prod_comp (Equiv.addRight r) (fun j ↦ (p (v j)).toReal)

/-- Two-half cyclic-shift achievability code: under positive source entropy `HasPositiveEntropy p`
and non-negative distortion `d`, for any test channel `Q₀` and tolerances `ε, δ > 0`, for all
sufficiently large blocklengths `n` there exists a deterministic block code achieving rate at most
`mutualInfo p Q₀ + ε`, distortion at most `expectedDistortion p Q₀ d + ε`, and every coordinate
marginal within `δ` of `inducedMarginal p Q₀` in $\ell_\infty$ norm. -/
theorem exists_shift_combined_code {X : Type*} [Fintype X] (p : PMF X) (Q₀ : X → PMF X)
    (hp : HasPositiveEntropy p) {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N ≥ 1, ∀ n ≥ N, ∃ M ≥ 1, ∃ code : DeterministicCode X n M,
      (M : ℝ) ≤ Real.exp ((n : ℝ) * (mutualInfo p Q₀ + ε)) ∧
      codeDistortion p d code ≤ expectedDistortion p Q₀ d + ε ∧
      ∀ (i : Fin n) (a : X),
        |(coordMarginal p code i a).toReal - (inducedMarginal p Q₀ a).toReal| ≤ δ := by
  classical
  obtain ⟨pMax, hpMax_lt, hpMax_le⟩ := (hasPositiveEntropy_iff_exists_max_lt_one p).mp hp
  have hpMax_nn : 0 ≤ pMax := by
    obtain ⟨x, _⟩ := p.support_nonempty; exact ENNReal.toReal_nonneg.trans (hpMax_le x)
  set η : ℝ := min (ε / 2) (δ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨L₀, hL₀, hcodeL⟩ := exists_typical_rd_code p Q₀ hd hη
  have htend : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * pMax ^ m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hpMax_nn hpMax_lt
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 hpMax_nn hpMax_lt
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_one, pow_zero, add_zero] using
      h1.add h0
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K₁, hK₁⟩ := htend (δ / 2) (by linarith)
  set N : ℕ := max (2 * max L₀ K₁) (max 2 ⌈216 / ε ^ 3⌉₊)
  refine ⟨N, by omega, fun n hn ↦ ?_⟩
  set L₁ : ℕ := n / 2
  set L₂ : ℕ := n - n / 2
  have hL : L₁ + L₂ = n := by omega
  have hL₁_ge : L₀ ≤ L₁ := by omega
  have hL₂_ge : L₀ ≤ L₂ := by omega
  have hL₁_K : K₁ ≤ L₁ := by omega
  have hL₁_pos : 0 < L₁ := by omega
  have hL₂_pos : 0 < L₂ := by omega
  have : NeZero L₁ := ⟨hL₁_pos.ne'⟩
  have : NeZero L₂ := ⟨hL₂_pos.ne'⟩
  have htail : ((L₁ + 1 : ℕ) : ℝ) * pMax ^ L₁ ≤ δ / 2 := by
    have h := hK₁ L₁ hL₁_K
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  obtain ⟨M₁, hM₁, code₁, hrate₁, hdist₁, htyp₁⟩ := hcodeL L₁ hL₁_ge
  obtain ⟨M₂, hM₂, code₂, hrate₂, hdist₂, htyp₂⟩ := hcodeL L₂ hL₂_ge
  obtain ⟨s₁, hs₁⟩ := exists_uniform_extractor p hpMax_nn hpMax_le (k := L₂) hL₁_pos
  obtain ⟨s₂, hs₂⟩ := exists_uniform_extractor p hpMax_nn hpMax_le (k := L₁) hL₂_pos
  set M : ℕ := (L₁ * M₁) * (L₂ * M₂)
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ L₁ * M₁ := Nat.mul_pos hL₁_pos (by omega)
    have h2 : 1 ≤ L₂ * M₂ := Nat.mul_pos hL₂_pos (by omega)
    exact Nat.mul_pos h1 h2
  let eIdx : (Fin L₁ × Fin M₁) × (Fin L₂ × Fin M₂) ≃ Fin M :=
    (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv
  let enc : (Fin n → X) → Fin M := fun ω ↦
    let pω := splitVec hL ω
    let r₁ := s₁ pω.2
    let r₂ := s₂ pω.1
    eIdx ((r₁, code₁.enc (rotEquiv r₁ pω.1)), (r₂, code₂.enc (rotEquiv r₂ pω.2)))
  let dec : Fin M → (Fin n → X) := fun m ↦
    let idx := eIdx.symm m
    (splitVec hL).symm
      ((rotEquiv idx.1.1).symm (code₁.dec idx.1.2),
       (rotEquiv idx.2.1).symm (code₂.dec idx.2.2))
  let code : DeterministicCode X n M := ⟨enc, dec⟩
  refine ⟨M, hM1, code, ?_, ?_, ?_⟩
  · -- (i) Rate bound
    have hM_eq : (M : ℝ) = (L₁ : ℝ) * (L₂ : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
      simp only [M]; push_cast; ring
    have hL₁L₂ : (L₁ : ℝ) * (L₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (L₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : L₁ ≤ n)
      have h2 : (L₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : L₂ ≤ n)
      nlinarith
    have hpoly_exp : (n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) * (ε / 2)) := by
      have hn_ge : 216 / ε ^ 3 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _)
          ((le_max_right _ _).trans hn)))
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hbase : (n : ℝ) * (ε / 6) ≤ Real.exp ((n : ℝ) * (ε / 6)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * (ε / 6))]
      have hcube : ((n : ℝ) * (ε / 6)) ^ 3 ≤ Real.exp ((n : ℝ) * (ε / 2)) := by
        calc ((n : ℝ) * (ε / 6)) ^ 3
            ≤ (Real.exp ((n : ℝ) * (ε / 6))) ^ 3 := pow_le_pow_left₀ (by positivity) hbase 3
          _ = Real.exp (3 * ((n : ℝ) * (ε / 6))) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp ((n : ℝ) * (ε / 2)) := by congr 1; ring
      have h216 : (n : ℝ) ^ 2 ≤ ((n : ℝ) * (ε / 6)) ^ 3 := by
        rw [div_le_iff₀ (pow_pos hε 3)] at hn_ge
        have hrew : ((n : ℝ) * (ε / 6)) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) * ε ^ 3 / 216) := by ring
        rw [hrew]
        exact le_mul_of_one_le_right (sq_nonneg _) (by rw [one_le_div (by norm_num)]; linarith)
      exact h216.trans hcube
    have hM12 : (M₁ : ℝ) * (M₂ : ℝ) ≤ Real.exp ((n : ℝ) * (mutualInfo p Q₀ + η)) := by
      calc (M₁ : ℝ) * (M₂ : ℝ)
          ≤ Real.exp ((L₁ : ℝ) * (mutualInfo p Q₀ + η)) *
              Real.exp ((L₂ : ℝ) * (mutualInfo p Q₀ + η)) :=
            mul_le_mul hrate₁ hrate₂ (Nat.cast_nonneg M₂) (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * (mutualInfo p Q₀ + η)) := by
            rw [← Real.exp_add]; congr 1
            have : (L₁ : ℝ) + (L₂ : ℝ) = (n : ℝ) := by exact_mod_cast hL
            rw [← add_mul, this]
    rw [hM_eq]
    calc (L₁ : ℝ) * (L₂ : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ))
        ≤ Real.exp ((n : ℝ) * (ε / 2)) * Real.exp ((n : ℝ) * (mutualInfo p Q₀ + η)) :=
          mul_le_mul (hL₁L₂.trans hpoly_exp) hM12 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (mutualInfo p Q₀ + η + ε / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((n : ℝ) * (mutualInfo p Q₀ + ε)) := by
          apply Real.exp_le_exp.mpr
          have hη_le : η ≤ ε / 2 := min_le_left _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · -- (ii) Distortion bound via shift invariance of i.i.d. product measure
    have hsplit_dist : codeDistortion p d code =
        ((L₁ : ℝ) / (n : ℝ)) * codeDistortion p d code₁ +
          ((L₂ : ℝ) / (n : ℝ)) * codeDistortion p d code₂ := by
      rw [codeDistortion_def, ← (splitVec hL).symm.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (ω₁ : Fin L₁ → X) (ω₂ : Fin L₂ → X),
          ∑ i : Fin n, d (((splitVec hL).symm (ω₁, ω₂)) i)
              (code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) i) =
          (∑ j : Fin L₁, d (rotEquiv (s₁ ω₂) ω₁ j)
              (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁)) j)) +
          (∑ j : Fin L₂, d (rotEquiv (s₂ ω₁) ω₂ j)
              (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) j)) := fun ω₁ ω₂ ↦ by
        have hdec : code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) =
            (splitVec hL).symm
              ((rotEquiv (s₁ ω₂)).symm (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁))),
               (rotEquiv (s₂ ω₁)).symm (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)))) := by
          simp only [code, enc, dec, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        rw [hdec]
        let eFin : Fin (L₁ + L₂) ≃ Fin n := finCongr hL
        rw [← eFin.sum_comp, Fin.sum_univ_add]
        congr 1
        · have h1 : ∀ j : Fin L₁,
              d (((splitVec hL).symm (ω₁, ω₂)) (eFin (Fin.castAdd L₂ j)))
                (((splitVec hL).symm
                  ((rotEquiv (s₁ ω₂)).symm (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁))),
                   (rotEquiv (s₂ ω₁)).symm (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)))))
                  (eFin (Fin.castAdd L₂ j))) =
              d (ω₁ j) (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁)) (j - s₁ ω₂)) := fun j ↦ by
            simp [eFin, splitVec, j.2, rotEquiv]
          simp_rw [h1]
          exact (Equiv.sum_comp (Equiv.addRight (s₁ ω₂)) fun j ↦
            d (ω₁ j) (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁)) (j - s₁ ω₂))).symm.trans (by
            refine Finset.sum_congr rfl fun j _ ↦ by simp [rotEquiv])
        · have h2 : ∀ j : Fin L₂,
              d (((splitVec hL).symm (ω₁, ω₂)) (eFin (Fin.natAdd L₁ j)))
                (((splitVec hL).symm
                  ((rotEquiv (s₁ ω₂)).symm (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁))),
                   (rotEquiv (s₂ ω₁)).symm (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)))))
                  (eFin (Fin.natAdd L₁ j))) =
              d (ω₂ j) (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) (j - s₂ ω₁)) := fun j ↦ by
            have hnot : ¬ (L₁ + j.1 < L₁) := by omega
            simp [eFin, splitVec, hnot, rotEquiv]
          simp_rw [h2]
          exact (Equiv.sum_comp (Equiv.addRight (s₂ ω₁)) fun j ↦
            d (ω₂ j) (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) (j - s₂ ω₁))).symm.trans (by
            refine Finset.sum_congr rfl fun j _ ↦ by simp [rotEquiv])
      simp_rw [toReal_pi_splitVec, hterm, add_div, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        have hinner : ∀ ω₂ : Fin L₂ → X,
            ∑ ω₁ : Fin L₁ → X,
              ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal * ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal *
                ((∑ j : Fin L₁, d (rotEquiv (s₁ ω₂) ω₁ j)
                    (code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁)) j)) / (n : ℝ)) =
              ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal *
                (((L₁ : ℝ) / (n : ℝ)) * codeDistortion p d code₁) := fun ω₂ ↦ by
          conv_rhs =>
            rw [codeDistortion_def, Finset.mul_sum, Finset.mul_sum,
              ← (rotEquiv (s₁ ω₂)).sum_comp]
          refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
          rw [toReal_pi_rotEquiv]
          have hL₁ne : (L₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₁_pos.ne'
          field_simp [hL₁ne]
        simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      · have hinner : ∀ ω₁ : Fin L₁ → X,
            ∑ ω₂ : Fin L₂ → X,
              ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal * ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal *
                ((∑ j : Fin L₂, d (rotEquiv (s₂ ω₁) ω₂ j)
                    (code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) j)) / (n : ℝ)) =
              ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal *
                (((L₂ : ℝ) / (n : ℝ)) * codeDistortion p d code₂) := fun ω₁ ↦ by
          conv_rhs =>
            rw [codeDistortion_def, Finset.mul_sum, Finset.mul_sum,
              ← (rotEquiv (s₂ ω₁)).sum_comp]
          refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
          rw [toReal_pi_rotEquiv]
          have hL₂ne : (L₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL₂_pos.ne'
          field_simp [hL₂ne]
        simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsplit_dist]
    have hfrac : (L₁ : ℝ) / (n : ℝ) + (L₂ : ℝ) / (n : ℝ) = 1 := by
      rw [← add_div, ← Nat.cast_add, hL, div_self (Nat.cast_ne_zero.mpr (by omega))]
    have hη_le : η ≤ ε := (min_le_left _ _).trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hdist₁
      (div_nonneg (Nat.cast_nonneg L₁) (Nat.cast_nonneg n))
    have h2 := mul_le_mul_of_nonneg_left hdist₂
      (div_nonneg (Nat.cast_nonneg L₂) (Nat.cast_nonneg n))
    calc ((L₁ : ℝ) / (n : ℝ)) * codeDistortion p d code₁ +
            ((L₂ : ℝ) / (n : ℝ)) * codeDistortion p d code₂
        ≤ ((L₁ : ℝ) / (n : ℝ)) * (expectedDistortion p Q₀ d + η) +
            ((L₂ : ℝ) / (n : ℝ)) * (expectedDistortion p Q₀ d + η) := add_le_add h1 h2
      _ = expectedDistortion p Q₀ d + η := by
        linear_combination (expectedDistortion p Q₀ d + η) * hfrac
      _ ≤ expectedDistortion p Q₀ d + ε := by linarith
  · -- (iii) Per-coordinate marginal proximity to q₀ = inducedMarginal p Q₀
    intro i a
    have hcm_sum : (coordMarginal p code i a).toReal =
        ∑ ω₁ : Fin L₁ → X, ∑ ω₂ : Fin L₂ → X,
          ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal * ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal *
            (if code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) i = a then (1 : ℝ) else 0) := by
      rw [coordMarginal_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun ω _ ↦ by
          split_ifs
          · exact (PMF.pi fun _ : Fin n ↦ p).apply_ne_top ω
          · exact ENNReal.zero_ne_top,
        ← (splitVec hL).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω₁ _ ↦ Finset.sum_congr rfl fun ω₂ _ ↦ ?_
      rw [← toReal_pi_splitVec hL p ω₁ ω₂]
      by_cases h : code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) i = a
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hcm_sum]
    have hshift_bound : ∀ {L K M' : ℕ} [NeZero L] (code' : DeterministicCode X L M')
        (s' : (Fin K → X) → Fin L) (j : Fin L)
        (hs' : ∀ r : Fin L,
          |(∑ τ : Fin K → X, if s' τ = r then ((PMF.pi fun _ : Fin K ↦ p) τ).toReal else 0) -
            1 / (L : ℝ)| ≤ pMax ^ K)
        (htyp' : ∀ m : Fin M',
          |((Finset.univ.filter fun k : Fin L ↦ code'.dec m k = a).card : ℝ) / (L : ℝ) -
            (inducedMarginal p Q₀ a).toReal| ≤ η),
        |(∑ ω : Fin L → X, ∑ τ : Fin K → X,
            ((PMF.pi fun _ : Fin L ↦ p) ω).toReal * ((PMF.pi fun _ : Fin K ↦ p) τ).toReal *
              (if code'.dec (code'.enc (rotEquiv (s' τ) ω)) (j - s' τ) = a then (1 : ℝ) else 0)) -
          (inducedMarginal p Q₀ a).toReal| ≤ η + (L : ℝ) * pMax ^ K := by
      intro L K M' _ code' s' j hs' htyp'
      let A : Fin L → ℝ := fun r ↦ ∑ ω : Fin L → X,
        ((PMF.pi fun _ : Fin L ↦ p) ω).toReal *
          (if code'.dec (code'.enc ω) (j - r) = a then (1 : ℝ) else 0)
      let Ps : Fin L → ℝ := fun r ↦
        ∑ τ : Fin K → X, if s' τ = r then ((PMF.pi fun _ : Fin K ↦ p) τ).toReal else 0
      have hA_nn : ∀ r, 0 ≤ A r := fun r ↦
        Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hA_le1 : ∀ r, A r ≤ 1 := fun r ↦ by
        calc A r ≤ ∑ ω : Fin L → X, ((PMF.pi fun _ : Fin L ↦ p) ω).toReal :=
              Finset.sum_le_sum fun ω _ ↦ by
                split_ifs
                · simp
                · rw [mul_zero]; exact ENNReal.toReal_nonneg
          _ = 1 := PMF.sum_toReal_eq_one _
      have hrewrite : (∑ ω : Fin L → X, ∑ τ : Fin K → X,
            ((PMF.pi fun _ : Fin L ↦ p) ω).toReal * ((PMF.pi fun _ : Fin K ↦ p) τ).toReal *
              (if code'.dec (code'.enc (rotEquiv (s' τ) ω)) (j - s' τ) = a then (1 : ℝ) else 0)) =
          ∑ r : Fin L, Ps r * A r := by
        rw [Finset.sum_comm]
        have hinner : ∀ τ : Fin K → X,
            ∑ ω : Fin L → X,
              ((PMF.pi fun _ : Fin L ↦ p) ω).toReal * ((PMF.pi fun _ : Fin K ↦ p) τ).toReal *
                (if code'.dec (code'.enc (rotEquiv (s' τ) ω)) (j - s' τ) = a then (1 : ℝ) else 0) =
              ((PMF.pi fun _ : Fin K ↦ p) τ).toReal * A (s' τ) := fun τ ↦ by
          conv_rhs =>
            simp only [A, Finset.mul_sum]
            rw [← (rotEquiv (s' τ)).sum_comp]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [toReal_pi_rotEquiv]; ring
        simp_rw [hinner]
        simp only [Ps, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ by simp
      have havgA : |(1 / (L : ℝ)) * (∑ r : Fin L, A r) - (inducedMarginal p Q₀ a).toReal| ≤ η := by
        have hsumA : (1 / (L : ℝ)) * ∑ r : Fin L, A r =
            ∑ ω : Fin L → X, ((PMF.pi fun _ : Fin L ↦ p) ω).toReal *
              (((Finset.univ.filter fun k : Fin L ↦ code'.dec (code'.enc ω) k = a).card : ℝ) /
                (L : ℝ)) := by
          simp only [A]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [← Finset.mul_sum]
          have hbij : (∑ r : Fin L,
                if code'.dec (code'.enc ω) (j - r) = a then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun k : Fin L ↦ code'.dec (code'.enc ω) k = a).card : ℝ) := by
            rw [← Finset.sum_boole]
            exact Equiv.sum_comp (Equiv.subLeft j)
              (fun k ↦ if code'.dec (code'.enc ω) k = a then (1 : ℝ) else 0)
          rw [hbij]; ring
        rw [hsumA, show (inducedMarginal p Q₀ a).toReal =
            ∑ ω : Fin L → X, ((PMF.pi fun _ : Fin L ↦ p) ω).toReal *
              (inducedMarginal p Q₀ a).toReal by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul],
          ← Finset.sum_sub_distrib]
        calc |∑ ω : Fin L → X, (((PMF.pi fun _ : Fin L ↦ p) ω).toReal *
                (((Finset.univ.filter fun k : Fin L ↦ code'.dec (code'.enc ω) k = a).card : ℝ) /
                  (L : ℝ)) -
              ((PMF.pi fun _ : Fin L ↦ p) ω).toReal * (inducedMarginal p Q₀ a).toReal)|
            ≤ ∑ ω : Fin L → X, |((PMF.pi fun _ : Fin L ↦ p) ω).toReal *
                ((((Finset.univ.filter fun k : Fin L ↦ code'.dec (code'.enc ω) k = a).card : ℝ) /
                  (L : ℝ)) - (inducedMarginal p Q₀ a).toReal)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun ω _ ↦ by ring_nf
          _ ≤ ∑ ω : Fin L → X, ((PMF.pi fun _ : Fin L ↦ p) ω).toReal * η := by
              refine Finset.sum_le_sum fun ω _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (htyp' (code'.enc ω)) ENNReal.toReal_nonneg
          _ = η := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have herr : |(∑ r : Fin L, Ps r * A r) - (1 / (L : ℝ)) * ∑ r : Fin L, A r| ≤
          (L : ℝ) * pMax ^ K := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc |∑ r : Fin L, (Ps r * A r - 1 / (L : ℝ) * A r)|
            ≤ ∑ r : Fin L, |(Ps r - 1 / (L : ℝ)) * A r| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun r _ ↦ by ring_nf
          _ ≤ ∑ _r : Fin L, pMax ^ K := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hA_nn r)]
              calc |Ps r - 1 / (L : ℝ)| * A r
                  ≤ pMax ^ K * 1 := mul_le_mul (hs' r) (hA_le1 r) (hA_nn r) (pow_nonneg hpMax_nn K)
                _ = pMax ^ K := mul_one _
          _ = (L : ℝ) * pMax ^ K := by simp
      rw [hrewrite]
      have htri := abs_add_le ((∑ r : Fin L, Ps r * A r) - (1 / (L : ℝ)) * ∑ r : Fin L, A r)
        ((1 / (L : ℝ)) * ∑ r : Fin L, A r - (inducedMarginal p Q₀ a).toReal)
      have heq_sub : ((∑ r : Fin L, Ps r * A r) - (1 / (L : ℝ)) * ∑ r : Fin L, A r) +
          ((1 / (L : ℝ)) * ∑ r : Fin L, A r - (inducedMarginal p Q₀ a).toReal) =
          (∑ r : Fin L, Ps r * A r) - (inducedMarginal p Q₀ a).toReal := by ring
      rw [heq_sub] at htri
      linarith
    by_cases hi : i.1 < L₁
    · have hdec_i : ∀ (ω₁ : Fin L₁ → X) (ω₂ : Fin L₂ → X),
          code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) i =
            code₁.dec (code₁.enc (rotEquiv (s₁ ω₂) ω₁)) (⟨i.1, hi⟩ - s₁ ω₂) := fun ω₁ ω₂ ↦ by
        dsimp only [code, enc, dec]
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        simp only [splitVec, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte, rotEquiv]
      simp_rw [hdec_i]
      have hb := hshift_bound code₁ s₁ ⟨i.1, hi⟩ hs₁ (fun m ↦ htyp₁ m a)
      have htail1 : (L₁ : ℝ) * pMax ^ L₂ ≤ ((L₁ + 1 : ℕ) : ℝ) * pMax ^ L₁ := by
        have hpow : pMax ^ L₂ ≤ pMax ^ L₁ := pow_le_pow_of_le_one hpMax_nn hpMax_lt.le (by omega)
        have hL1_le : (L₁ : ℝ) ≤ ((L₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ L₁
        exact mul_le_mul hL1_le hpow (pow_nonneg hpMax_nn L₂) (Nat.cast_nonneg _)
      have hη_le : η ≤ δ / 2 := min_le_right _ _
      linarith
    · have hdec_i : ∀ (ω₁ : Fin L₁ → X) (ω₂ : Fin L₂ → X),
          code.dec (code.enc ((splitVec hL).symm (ω₁, ω₂))) i =
            code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) (⟨i.1 - L₁, by omega⟩ - s₂ ω₁) :=
        fun ω₁ ω₂ ↦ by
          dsimp only [code, enc, dec]
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          simp only [splitVec, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte, rotEquiv]
      simp_rw [hdec_i]
      rw [Finset.sum_comm]
      have hswap : ∀ (ω₂ : Fin L₂ → X) (ω₁ : Fin L₁ → X),
          ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal * ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal *
            (if code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) (⟨i.1 - L₁, by omega⟩ - s₂ ω₁) = a
              then (1 : ℝ) else 0) =
          ((PMF.pi fun _ : Fin L₂ ↦ p) ω₂).toReal * ((PMF.pi fun _ : Fin L₁ ↦ p) ω₁).toReal *
            (if code₂.dec (code₂.enc (rotEquiv (s₂ ω₁) ω₂)) (⟨i.1 - L₁, by omega⟩ - s₂ ω₁) = a
              then (1 : ℝ) else 0) := fun _ _ ↦ by ring
      simp_rw [hswap]
      have hb := hshift_bound code₂ s₂ ⟨i.1 - L₁, by omega⟩ hs₂ (fun m ↦ htyp₂ m a)
      have htail2 : (L₂ : ℝ) * pMax ^ L₁ ≤ ((L₁ + 1 : ℕ) : ℝ) * pMax ^ L₁ := by
        have hL2_le : (L₂ : ℝ) ≤ ((L₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L₂ ≤ L₁ + 1)
        exact mul_le_mul_of_nonneg_right hL2_le (pow_nonneg hpMax_nn L₁)
      have hη_le : η ≤ δ / 2 := min_le_right _ _
      linarith

end ShiftCombination

/-! ### Section 2: Continuity of `D_div p ·` and full Theorem 1 assembly -/

section Theorem1Assembly

/-- Upper semicontinuity of `D_div p ·` at `q₀` in the $\ell_\infty$ metric on `PMF X`. -/
def IsUpperSemicontAt {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p q₀ : PMF X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ q : PMF X,
    (∀ a : X, |(q a).toReal - (q₀ a).toReal| ≤ δ) →
    D_div p q ≤ D_div p q₀ + ENNReal.ofReal ε

theorem isUpperSemicontAt_def {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p q₀ : PMF X) :
    IsUpperSemicontAt D_div p q₀ =
      ∀ ε > 0, ∃ δ > 0, ∀ q : PMF X,
        (∀ a : X, |(q a).toReal - (q₀ a).toReal| ≤ δ) →
        D_div p q ≤ D_div p q₀ + ENNReal.ofReal ε := by rfl

@[simp]
theorem isUpperSemicontAt_iff {X : Type*} (D_div : PMF X → PMF X → ℝ≥0∞) (p q₀ : PMF X) :
    IsUpperSemicontAt D_div p q₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ q : PMF X,
        (∀ a : X, |(q a).toReal - (q₀ a).toReal| ≤ δ) →
        D_div p q ≤ D_div p q₀ + ENNReal.ofReal ε := by rfl

/-- Any Csiszár $f$-divergence with `f` convex on $(0, \infty)$, `f 1 = 0`, and right-continuous at
`0` is automatically upper-semicontinuous at every strictly positive marginal `q₀`. -/
theorem pmfCsiszarFDiv_isUpperSemicontAt_of_pos {X : Type*} [Finite X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (p q₀ : PMF X) (hq₀ : IsStrictlyPositive q₀) :
    IsUpperSemicontAt (pmfCsiszarFDiv f) p q₀ := by
  have : Fintype X := Fintype.ofFinite X
  have hXne : Nonempty X := ⟨p.support_nonempty.choose⟩
  have hKpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_cont : ContinuousOn f (Set.Ioi 0) := hf.continuousOn isOpen_Ioi
  rw [isUpperSemicontAt_iff]
  intro ε hε
  have hterm_cont : ∀ a : X, ContinuousAt (fun t : ℝ ↦ t * f ((p a).toReal / t)) (q₀ a).toReal := by
    intro a
    have hq_pos : 0 < (q₀ a).toReal := hq₀.toReal_pos a
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p a)) with hp0 | hp_pos
    · have hconst : (fun t : ℝ ↦ t * f ((p a).toReal / t)) = fun t ↦ t * f 0 := by
        funext t; rw [← hp0, zero_div]
      rw [hconst]; exact continuousAt_id.mul continuousAt_const
    · have hdiv_cont : ContinuousAt (fun t : ℝ ↦ (p a).toReal / t) (q₀ a).toReal :=
        continuousAt_const.div continuousAt_id hq_pos.ne'
      have hf_at : ContinuousAt f ((p a).toReal / (q₀ a).toReal) :=
        hf_cont.continuousAt (isOpen_Ioi.mem_nhds (div_pos hp_pos hq_pos))
      exact continuousAt_id.mul (hf_at.comp hdiv_cont)
  have hδ_each : ∀ a : X, ∃ δ > 0, δ ≤ (q₀ a).toReal / 2 ∧
      ∀ t : ℝ, |t - (q₀ a).toReal| ≤ δ →
        |t * f ((p a).toReal / t) - (q₀ a).toReal * f ((p a).toReal / (q₀ a).toReal)| ≤
          ε / (Fintype.card X : ℝ) := by
    intro a
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hterm_cont a)
      (ε / (Fintype.card X : ℝ)) (div_pos hε hKpos)
    refine ⟨min (δ₁ / 2) ((q₀ a).toReal / 2), lt_min (by linarith) (by linarith [hq₀.toReal_pos a]),
      min_le_right _ _, fun t ht ↦ ?_⟩
    have hlt : dist t (q₀ a).toReal < δ₁ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
    exact (Real.dist_eq _ _ ▸ hδ₁ hlt).le
  choose δa hδa_pos hδa_half hδa_bound using hδ_each
  set δ := Finset.univ.inf' ⟨Classical.arbitrary X, Finset.mem_univ _⟩ δa
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδa_pos a
  refine ⟨δ, hδ_pos, fun q hq ↦ ?_⟩
  have hq_pos : IsStrictlyPositive q := by
    rw [isStrictlyPositive_iff]
    intro a
    have hle_half : |(q a).toReal - (q₀ a).toReal| ≤ (q₀ a).toReal / 2 :=
      (hq a).trans ((Finset.inf'_le δa (Finset.mem_univ a)).trans (hδa_half a))
    have hposR : 0 < (q a).toReal := by linarith [(abs_le.mp hle_half).1, hq₀.toReal_pos a]
    by_contra h0; push Not at h0
    have : q a = 0 := le_antisymm h0 bot_le
    simp [this] at hposR
  have hfin_q := pmfCsiszarFDiv_ne_top_of_pos hf hf1 hcont0 (p := p) hq_pos
  have hfin_q₀ := pmfCsiszarFDiv_ne_top_of_pos hf hf1 hcont0 (p := p) hq₀
  rw [← ENNReal.ofReal_toReal hfin_q, ← ENNReal.ofReal_toReal hfin_q₀,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hε.le),
    toReal_pmfCsiszarFDiv_of_pos hf hf1 hcont0 hq_pos,
    toReal_pmfCsiszarFDiv_of_pos hf hf1 hcont0 hq₀]
  have hsum_le : ∑ a : X, ((q a).toReal * f ((p a).toReal / (q a).toReal) -
        (q₀ a).toReal * f ((p a).toReal / (q₀ a).toReal)) ≤ ε := by
    calc ∑ a : X, ((q a).toReal * f ((p a).toReal / (q a).toReal) -
            (q₀ a).toReal * f ((p a).toReal / (q₀ a).toReal))
        ≤ ∑ a : X, |(q a).toReal * f ((p a).toReal / (q a).toReal) -
            (q₀ a).toReal * f ((p a).toReal / (q₀ a).toReal)| :=
          Finset.sum_le_sum fun a _ ↦ le_abs_self _
      _ ≤ ∑ _a : X, ε / (Fintype.card X : ℝ) :=
          Finset.sum_le_sum fun a _ ↦
            hδa_bound a (q a).toReal ((hq a).trans (Finset.inf'_le δa (Finset.mem_univ a)))
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hKpos.ne']
  rw [Finset.sum_sub_distrib] at hsum_le; linarith

/-- **Deterministic achievability at any feasible continuous channel**: under `HasPositiveEntropy p`
and non-negative distortion `d`, the mutual information of any `(D, P)`-feasible channel `Q₀` at
whose induced marginal `D_div p ·` is upper-semicontinuous is `(D, P)`-achievable. -/
theorem isAchievableRate_of_feasible_continuous {X : Type*} [Fintype X] {p : PMF X}
    {d : X → X → ℝ} {D_div : PMF X → PMF X → ℝ≥0∞} {D P : ℝ} (hP_nn : 0 ≤ P)
    (hp : HasPositiveEntropy p) (hd : ∀ x y, 0 ≤ d x y) {Q₀ : X → PMF X}
    (hQ₀ : Q₀ ∈ feasibleSet p d D_div D P)
    (hcont : IsUpperSemicontAt D_div p (inducedMarginal p Q₀)) :
    IsAchievableRate p d D_div D P (mutualInfo p Q₀) := by
  rw [mem_feasibleSet_iff] at hQ₀
  rw [isUpperSemicontAt_iff] at hcont
  rw [isAchievableRate_def]
  intro ε hε
  obtain ⟨δ, hδ, hdiv_close⟩ := hcont ε hε
  obtain ⟨N, hN, hcode⟩ := exists_shift_combined_code p Q₀ hp hd hε hδ
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  obtain ⟨M, hM, code, hrate, hdist, hmarg⟩ := hcode n hn
  refine ⟨M, hM, code, hrate, by linarith [hQ₀.1], ?_⟩
  rw [codeDivergence_def]
  have hsum_le : ∑ i : Fin n, D_div p (coordMarginal p code i) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal (P + ε) := by
    calc ∑ i : Fin n, D_div p (coordMarginal p code i)
        ≤ ∑ _i : Fin n, (D_div p (inducedMarginal p Q₀) + ENNReal.ofReal ε) :=
          Finset.sum_le_sum fun i _ ↦ hdiv_close (coordMarginal p code i) (hmarg i)
      _ ≤ ∑ _i : Fin n, (ENNReal.ofReal P + ENNReal.ofReal ε) :=
          Finset.sum_le_sum fun _ _ ↦ add_le_add_left hQ₀.2 _
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (P + ε) := by
          rw [← ENNReal.ofReal_add hP_nn hε.le, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  calc (∑ i : Fin n, D_div p (coordMarginal p code i)) / (n : ℝ≥0∞)
      ≤ ((n : ℝ≥0∞) * ENNReal.ofReal (P + ε)) / (n : ℝ≥0∞) :=
        ENNReal.div_le_div_right hsum_le _
    _ = ENNReal.ofReal (P + ε) := by
        rw [div_eq_mul_inv, mul_comm, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n),
          one_mul]

/-- **Repaired Theorem 1 (general divergence)**: under positive source entropy ($H(p_x) > 0$),
non-negative distortion, convexity of `D_div p ·`, interior feasibility with `0 < P`, and
upper semicontinuity of `D_div p ·` on feasible marginals, the operational deterministic-coding
RDPF equals the single-letter information-theoretic RDPF. -/
theorem operationalRDPF_eq_rdpf {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {D_div : PMF X → PMF X → ℝ≥0∞} (hp : HasPositiveEntropy p) (hd : ∀ x y, 0 ≤ d x y)
    (hconv : IsConvexInSecondArg D_div p) {D₀ P₀ D P : ℝ}
    (hne₀ : (feasibleSet p d D_div D₀ P₀).Nonempty) (hD : D₀ < D) (hP : P₀ < P) (hPpos : 0 < P)
    (hcont : ∀ Q ∈ feasibleSet p d D_div D P, IsUpperSemicontAt D_div p (inducedMarginal p Q)) :
    operationalRDPF p d D_div D P = rdpf p d D_div D P := by
  have hneDP : (feasibleSet p d D_div D P).Nonempty :=
    hne₀.mono (feasibleSet_mono hD.le hP.le)
  have hne_ach : ({R | IsAchievableRate p d D_div D P R}).Nonempty := by
    obtain ⟨Q, hQ⟩ := hneDP
    exact ⟨mutualInfo p Q, isAchievableRate_of_feasible_continuous hPpos.le hp hd hQ (hcont Q hQ)⟩
  refine le_antisymm ?_ (rdpf_le_operationalRDPF hconv hne₀ hD hP hPpos hne_ach)
  rw [rdpf_def]
  refine le_csInf (hneDP.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  rw [operationalRDPF_def]
  exact csInf_le ⟨0, fun _ h ↦ nonneg_of_isAchievableRate h⟩
    (isAchievableRate_of_feasible_continuous hPpos.le hp hd hQ (hcont Q hQ))

/-- **Repaired Theorem 1 ($f$-divergence specialization, Chen et al. 2022 Theorem 2)**: for any
Csiszár $f$-divergence with `f` convex on $(0, \infty)$, `f 1 = 0`, and right-continuous at `0`,
under positive source entropy ($H(p_x) > 0$), non-negative distortion, and interior feasibility with
`0 < P`, the operational deterministic-coding RDPF equals `fRdpf p d f D P` without any extra
continuity or strict-positivity assumption on optimal channels. -/
theorem operationalRDPF_fDiv_eq_fRdpf {X : Type*} [Fintype X] {p : PMF X} {d : X → X → ℝ}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (hp : HasPositiveEntropy p)
    (hd : ∀ x y, 0 ≤ d x y) {D₀ P₀ D P : ℝ}
    (hne₀ : (fFeasibleSet p d f D₀ P₀).Nonempty) (hD : D₀ < D) (hP : P₀ < P) (hPpos : 0 < P) :
    operationalRDPF p d (pmfCsiszarFDiv f) D P = fRdpf p d f D P := by
  have hconv : IsConvexInSecondArg (pmfCsiszarFDiv f) p :=
    pmfCsiszarFDiv_isConvexInSecondArg hf hf1 p
  have hXne : Nonempty X := ⟨p.support_nonempty.choose⟩
  have hKpos : 0 < Fintype.card X := Fintype.card_pos
  let qUnif : PMF X := PMF.ofFintype (fun _ : X ↦ ((Fintype.card X : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hKpos.ne') (ENNReal.natCast_ne_top _))
  have hqUnif_pos : IsStrictlyPositive qUnif := by
    rw [isStrictlyPositive_iff]
    intro x
    simp only [qUnif, PMF.ofFintype_apply, ENNReal.inv_pos]
    exact ENNReal.natCast_ne_top _
  let QUnif : X → PMF X := fun _ ↦ qUnif
  have hdiv_unif_fin : pmfCsiszarFDiv f p qUnif ≠ ⊤ :=
    pmfCsiszarFDiv_ne_top_of_pos hf hf1 hcont0 hqUnif_pos
  set Du : ℝ := expectedDistortion p QUnif d
  set Pu : ℝ := (pmfCsiszarFDiv f p qUnif).toReal
  have hPu_nn : 0 ≤ Pu := ENNReal.toReal_nonneg
  have hdiv_unif_eq : pmfCsiszarFDiv f p qUnif = ENNReal.ofReal Pu :=
    (ENNReal.ofReal_toReal hdiv_unif_fin).symm
  -- Normalize P₀ to P₀' = max 0 P₀ < P
  set P₀' : ℝ := max 0 P₀
  have hP₀'_nn : 0 ≤ P₀' := le_max_left 0 P₀
  have hP₀'_lt : P₀' < P := max_lt hPpos hP
  have hofReal_eq : ENNReal.ofReal P₀' = ENNReal.ofReal P₀ := by
    rcases le_or_gt P₀ 0 with hle | hgt
    · rw [show P₀' = 0 from max_eq_left hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
    · rw [show P₀' = P₀ from max_eq_right hgt.le]
  obtain ⟨Q₀, hQ₀⟩ := hne₀
  have hQ₀' : Q₀ ∈ feasibleSet p d (pmfCsiszarFDiv f) D₀ P₀' := by
    simpa [fFeasibleSet_def, feasibleSet_def, hofReal_eq] using hQ₀
  -- Every Q ∈ fFeasibleSet p d f D P has strictly-positive perturbations achieving ≤ I(p, Q) + ε
  have hpert : ∀ Q ∈ feasibleSet p d (pmfCsiszarFDiv f) D P, ∀ ε > 0,
      ∃ Q₂ ∈ feasibleSet p d (pmfCsiszarFDiv f) D P,
        IsStrictlyPositive (inducedMarginal p Q₂) ∧ mutualInfo p Q₂ ≤ mutualInfo p Q + ε := by
    intro Q hQ ε hε
    set τR : ℝ := min (1 / 2) (ε / (mutualInfo p Q₀ + 1))
    have hτ_pos : 0 < τR := lt_min (by norm_num) (div_pos hε (by linarith [mutualInfo_nonneg p Q₀]))
    have hτ_lt1 : τR < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set a₁ : ℝ≥0 := ⟨1 - τR, by linarith⟩
    set b₁ : ℝ≥0 := ⟨τR, hτ_pos.le⟩
    have hab₁ : a₁ + b₁ = 1 := NNReal.eq (by change (1 - τR) + τR = 1; ring)
    let Q₁ := channelMix hab₁ Q Q₀
    have hQ₁ := mix_mem_feasibleSet hconv hPpos.le hP₀'_nn hab₁ hQ hQ₀'
    set D₁ : ℝ := (a₁ : ℝ) * D + (b₁ : ℝ) * D₀
    set P₁ : ℝ := (a₁ : ℝ) * P + (b₁ : ℝ) * P₀'
    have hD₁_lt : D₁ < D := by
      have : D₁ = D - τR * (D - D₀) := by change (1 - τR) * D + τR * D₀ = D - τR * (D - D₀); ring
      rw [this]; nlinarith
    have hP₁_lt : P₁ < P := by
      have : P₁ = P - τR * (P - P₀') := by
        change (1 - τR) * P + τR * P₀' = P - τR * (P - P₀'); ring
      rw [this]; nlinarith
    have hP₁_nn : 0 ≤ P₁ := add_nonneg (mul_nonneg a₁.coe_nonneg hPpos.le)
      (mul_nonneg b₁.coe_nonneg hP₀'_nn)
    set slackD : ℝ := D - D₁
    set slackP : ℝ := P - P₁
    have hslackD : 0 < slackD := sub_pos.mpr hD₁_lt
    have hslackP : 0 < slackP := sub_pos.mpr hP₁_lt
    set lamR : ℝ := min (1 / 2) (min (slackD / (|Du - D₁| + 1)) (slackP / (|Pu - P₁| + 1)))
    have hlam_pos : 0 < lamR :=
      lt_min (by norm_num)
        (lt_min (div_pos hslackD (by positivity)) (div_pos hslackP (by positivity)))
    have hlam_lt1 : lamR < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set a₂ : ℝ≥0 := ⟨1 - lamR, by linarith⟩
    set b₂ : ℝ≥0 := ⟨lamR, hlam_pos.le⟩
    have hab₂ : a₂ + b₂ = 1 := NNReal.eq (by change (1 - lamR) + lamR = 1; ring)
    let Q₂ := channelMix hab₂ Q₁ QUnif
    have hQUnif_feas : QUnif ∈ feasibleSet p d (pmfCsiszarFDiv f) Du Pu := by
      rw [mem_feasibleSet_iff, inducedMarginal_constChannel, hdiv_unif_eq]; exact ⟨le_rfl, le_rfl⟩
    have hQ₂_mix := mix_mem_feasibleSet hconv hP₁_nn hPu_nn hab₂ hQ₁ hQUnif_feas
    have hD₂_le : (a₂ : ℝ) * D₁ + (b₂ : ℝ) * Du ≤ D := by
      have hlamD : lamR ≤ slackD / (|Du - D₁| + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have hmul : lamR * (|Du - D₁| + 1) ≤ slackD := (le_div_iff₀ (by positivity)).mp hlamD
      have hrew : (a₂ : ℝ) * D₁ + (b₂ : ℝ) * Du = D₁ + lamR * (Du - D₁) := by
        change (1 - lamR) * D₁ + lamR * Du = D₁ + lamR * (Du - D₁); ring
      rw [hrew]; nlinarith [le_abs_self (Du - D₁)]
    have hP₂_le : (a₂ : ℝ) * P₁ + (b₂ : ℝ) * Pu ≤ P := by
      have hlamP : lamR ≤ slackP / (|Pu - P₁| + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hmul : lamR * (|Pu - P₁| + 1) ≤ slackP := (le_div_iff₀ (by positivity)).mp hlamP
      have hrew : (a₂ : ℝ) * P₁ + (b₂ : ℝ) * Pu = P₁ + lamR * (Pu - P₁) := by
        change (1 - lamR) * P₁ + lamR * Pu = P₁ + lamR * (Pu - P₁); ring
      rw [hrew]; nlinarith [le_abs_self (Pu - P₁)]
    have hQ₂_feas : Q₂ ∈ feasibleSet p d (pmfCsiszarFDiv f) D P :=
      feasibleSet_mono hD₂_le hP₂_le hQ₂_mix
    have hQ₂_pos : IsStrictlyPositive (inducedMarginal p Q₂) := by
      rw [isStrictlyPositive_iff]
      intro x
      rw [inducedMarginal_channelMix, inducedMarginal_constChannel, PMF.mix_apply]
      have hb_pos : (0 : ℝ≥0∞) < (b₂ : ℝ≥0∞) := by
        rw [ENNReal.coe_pos]; exact NNReal.coe_pos.mp hlam_pos
      exact lt_of_lt_of_le (ENNReal.mul_pos hb_pos.ne' (hqUnif_pos.ne_zero x)) le_add_self
    have hMI₂ : mutualInfo p Q₂ ≤ mutualInfo p Q + ε := by
      have h1 : mutualInfo p Q₂ ≤ (a₂ : ℝ) * mutualInfo p Q₁ + (b₂ : ℝ) * mutualInfo p QUnif :=
        mutualInfo_channelMix_le hab₂ p Q₁ QUnif
      rw [mutualInfo_constChannel, mul_zero, add_zero] at h1
      have h2 : mutualInfo p Q₁ ≤ (a₁ : ℝ) * mutualInfo p Q + (b₁ : ℝ) * mutualInfo p Q₀ :=
        mutualInfo_channelMix_le hab₁ p Q Q₀
      have ha₂1 : (a₂ : ℝ) ≤ 1 := by change 1 - lamR ≤ 1; linarith
      have ha₁1 : (a₁ : ℝ) ≤ 1 := by change 1 - τR ≤ 1; linarith
      have hb₁_bound : (b₁ : ℝ) * mutualInfo p Q₀ ≤ ε := by
        have hτe : τR ≤ ε / (mutualInfo p Q₀ + 1) := min_le_right _ _
        have hmul := (le_div_iff₀ (by linarith [mutualInfo_nonneg p Q₀])).mp hτe
        change τR * mutualInfo p Q₀ ≤ ε
        nlinarith [mutualInfo_nonneg p Q₀]
      have hMI₁_nn : 0 ≤ mutualInfo p Q₁ := mutualInfo_nonneg p Q₁
      have hMI_nn : 0 ≤ mutualInfo p Q := mutualInfo_nonneg p Q
      nlinarith
    exact ⟨Q₂, hQ₂_feas, hQ₂_pos, hMI₂⟩
  have hneDP : (feasibleSet p d (pmfCsiszarFDiv f) D P).Nonempty :=
    ⟨Q₀, feasibleSet_mono hD.le hP₀'_lt.le hQ₀'⟩
  have hne_ach : ({R | IsAchievableRate p d (pmfCsiszarFDiv f) D P R}).Nonempty := by
    obtain ⟨Q, hQ⟩ := hneDP
    obtain ⟨Q₂, hQ₂_feas, hQ₂_pos, _⟩ := hpert Q hQ 1 zero_lt_one
    exact ⟨mutualInfo p Q₂, isAchievableRate_of_feasible_continuous hPpos.le hp hd hQ₂_feas
      (pmfCsiszarFDiv_isUpperSemicontAt_of_pos hf hf1 hcont0 p _ hQ₂_pos)⟩
  rw [fRdpf_def]
  refine le_antisymm ?_
    (rdpf_le_operationalRDPF hconv ⟨Q₀, hQ₀'⟩ hD hP₀'_lt hPpos hne_ach)
  rw [rdpf_def]
  refine le_csInf (hneDP.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Q₂, hQ₂_feas, hQ₂_pos, hMI₂⟩ := hpert Q hQ ε hε
  have hach := isAchievableRate_of_feasible_continuous hPpos.le hp hd hQ₂_feas
    (pmfCsiszarFDiv_isUpperSemicontAt_of_pos hf hf1 hcont0 p _ hQ₂_pos)
  have hle : operationalRDPF p d (pmfCsiszarFDiv f) D P ≤ mutualInfo p Q₂ := by
    rw [operationalRDPF_def]
    exact csInf_le ⟨0, fun _ h ↦ nonneg_of_isAchievableRate h⟩ hach
  linarith

end Theorem1Assembly

end Papers.arxiv_2305_04604
end
