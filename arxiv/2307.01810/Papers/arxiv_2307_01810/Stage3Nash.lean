module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2307_01810.Lemma3ModelB
public import Papers.arxiv_2307_01810.Theorem1

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Symmetric LBT Model: Stage 3 Nash Equilibrium, Independence Contrasts, and Recurrences

This module completes the game-theoretic and probabilistic structure of Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`, Sections 1–4 and 6):

- **Stage 3 Zero-Sum Saddle Point & Nash Equilibrium (`main.tex:427-433, 440, 537-541, 686`)**:
  - Permutation action `permAlloc` on bomb allocations and the permutation-covariant randomized
    $d(x)$-UAP strategy `symMixedUAPStrategy`.
  - Equal-damage invariance across all lock placements $\gamma \in \Gamma_{n,k}$ and all DF priors
    $\pi \in \mathrm{PMF}(\Gamma_{n,k})$ (`mixedExpectedDamage_symMixedUAPStrategy_eq_symValue`).
  - Saddle-point optimality (`symGame_isSaddlePoint`), `GameTheory.IsNashEquilibrium` on
    `GameTheory.zeroSumPayoff` (`symGame_isNashEquilibrium`), equality of `GameTheory.maximinValue`
    and `GameTheory.minimaxValue` with $v(m)$ (`symGame_minimax_and_maximin_eq_symValue`), and
    pure-response minimax optimality of $\pi_*$ (`symGame_exists_pure_response_ge_symValue`).
- **Independence and Binomial Contrasts (`\label{Rem1}`, `main.tex:405-412, 647-656`)**:
  - Marginal binomial laws and independence of $N_1$ and $N_2$ under any prior $\pi$
    (`prop5_prob_falseMinuses`, `prop5_prob_correctMinuses`,
    `prop5_indep_falseMinuses_correctMinuses`) and binomial collapse when $b = 1 - a$
    (`poissonBinomProb_eq_binomProb_of_add_eq_one`).
  - $n$-box Model $B(n, \lambda)$ product law `modelBJointPMF`, mutual independence of signals in
    Model $B$ (`rem1_modelB_signals_independent`), non-independence of signals in Model $A(2, 1)$
    whenever $a + b \neq 1$ (`rem1_modelA_signals_not_independent`), and perfect lock deduction in
    $A(3, 1)$ when $a = 1$ (`rem1_A31_perfect_lock_deduction`).
- **Advantage-Level Asymptotics and Remark 4 Recurrences (`\label{Rem4}`, `main.tex:1123-1125,
  1343`)**:
  - $d(x) = 1$ at $p = 1$ (`advLevel_eq_one_of_p_eq_one`) and $d(x) \to \infty$ as $p \to 0^+$
    (`tendsto_advLevel_atTop`).
  - Exact one-bomb marginal recurrences in $m$ for $v(x, m)$ and $v(m)$
    (`rem4_symCondValue_succ_zero_or_n`, `rem4_symCondValue_succ_interior`, `rem4_symValue_succ`).

## Main declarations

- `Papers.arxiv_2307_01810.permAlloc`, `Papers.arxiv_2307_01810.symMixedUAPStrategy`,
  `Papers.arxiv_2307_01810.symGameKernel`.
- `Papers.arxiv_2307_01810.symGame_isSaddlePoint`,
  `Papers.arxiv_2307_01810.symGame_isNashEquilibrium`,
  `Papers.arxiv_2307_01810.symGame_minimax_and_maximin_eq_symValue`,
  `Papers.arxiv_2307_01810.symGame_exists_pure_response_ge_symValue`.
- `Papers.arxiv_2307_01810.prop5_indep_falseMinuses_correctMinuses`,
  `Papers.arxiv_2307_01810.poissonBinomProb_eq_binomProb_of_add_eq_one`,
  `Papers.arxiv_2307_01810.modelBJointPMF`,
  `Papers.arxiv_2307_01810.rem1_modelB_signals_independent`,
  `Papers.arxiv_2307_01810.rem1_modelA_signals_not_independent`.
- `Papers.arxiv_2307_01810.advLevel_eq_one_of_p_eq_one`,
  `Papers.arxiv_2307_01810.tendsto_advLevel_atTop`,
  `Papers.arxiv_2307_01810.rem4_symCondValue_succ_zero_or_n`,
  `Papers.arxiv_2307_01810.rem4_symCondValue_succ_interior`,
  `Papers.arxiv_2307_01810.rem4_symValue_succ`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Sections 1.2–1.3 & Stage 3 (`main.tex:427-440, 537-541, 686`): `symMixedUAPStrategy`,
  `symGameKernel`, `symGame_isSaddlePoint`, `symGame_isNashEquilibrium`,
  `symGame_minimax_and_maximin_eq_symValue`, `symGame_exists_pure_response_ge_symValue`.
- Remark 1 (`\label{Rem1}`, `main.tex:405-412`) & Section 3.1 (`main.tex:647-656`):
  `prop5_prob_falseMinuses`, `prop5_prob_correctMinuses`,
  `prop5_indep_falseMinuses_correctMinuses`, `poissonBinomProb_eq_binomProb_of_add_eq_one`,
  `modelBJointPMF`, `rem1_modelB_signals_independent`, `rem1_modelA_signals_not_independent`,
  `rem1_A31_perfect_lock_deduction`.
- Section 4 & Remark 4 (`\label{Rem4}`, `main.tex:1011, 1123-1125, 1343`):
  `advLevel_eq_one_of_p_eq_one`, `tendsto_advLevel_atTop`, `rem4_symCondValue_succ_zero_or_n`,
  `rem4_symCondValue_succ_interior`, `rem4_symValue_succ`.

## Formalization Notes

None for the results in this module.
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section Stage3NashEquilibrium

/-- Coordinate permutation acting on bomb allocations `Alloc n m`. -/
def permAlloc {n m : ℕ} (τ : Equiv.Perm (Fin n)) (u : Alloc n m) : Alloc n m :=
  ⟨fun i ↦ u.1 (τ.symm i), by
    rw [Fintype.sum_equiv τ.symm _ (fun j ↦ (u.1 j : ℕ)) fun _ ↦ rfl, u.2]⟩

lemma permAlloc_def {n m : ℕ} (τ : Equiv.Perm (Fin n)) (u : Alloc n m) :
    permAlloc τ u = ⟨fun i ↦ u.1 (τ.symm i), by
      rw [Fintype.sum_equiv τ.symm _ (fun j ↦ (u.1 j : ℕ)) fun _ ↦ rfl, u.2]⟩ := by
  rw [permAlloc]

@[simp]
lemma permAlloc_apply {n m : ℕ} (τ : Equiv.Perm (Fin n)) (u : Alloc n m) (i : Fin n) :
    ((permAlloc τ u).1 i : ℕ) = (u.1 (τ.symm i) : ℕ) := by
  rw [permAlloc]

@[simp]
lemma permAlloc_one {n m : ℕ} (u : Alloc n m) : permAlloc 1 u = u := by
  ext i; simp [Equiv.Perm.one_def]

@[simp]
lemma permAlloc_mul {n m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (u : Alloc n m) :
    permAlloc (τ₁ * τ₂) u = permAlloc τ₁ (permAlloc τ₂ u) := by
  ext i
  change (u.1 ((τ₁ * τ₂)⁻¹ i) : ℕ) = (u.1 (τ₂⁻¹ (τ₁⁻¹ i)) : ℕ)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Uniform `PMF` on the symmetric group `Equiv.Perm (Fin n)`. -/
noncomputable def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ : Equiv.Perm (Fin n) ↦ (Nat.factorial n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
        (ENNReal.natCast_ne_top _)])

lemma uniformPermPMF_def (n : ℕ) :
    uniformPermPMF n =
      PMF.ofFintype (fun _ : Equiv.Perm (Fin n) ↦ (Nat.factorial n : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
            (ENNReal.natCast_ne_top _)]) := by
  rw [uniformPermPMF]

@[simp]
lemma uniformPermPMF_apply (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    uniformPermPMF n τ = (Nat.factorial n : ℝ≥0∞)⁻¹ := by
  rw [uniformPermPMF_def]
  exact PMF.ofFintype_apply _ τ

lemma uniformPermPMF_toReal (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (uniformPermPMF n τ).toReal = (Nat.factorial n : ℝ)⁻¹ := by
  simp [ENNReal.toReal_inv]

/-- Permutation-covariant randomized $d(x)$-UAP strategy $\varphi_*$ (`main.tex:427-432, 462`),
breaking ties symmetrically across coordinates via a uniform permutation $\tau \in S_n$. -/
noncomputable def symMixedUAPStrategy (n k : ℕ) (hn : 0 < n) (a b p : ℝ) (m : ℕ)
    (s : Signal n) : PMF (Alloc n m) :=
  (uniformPermPMF n).map fun τ ↦
    permAlloc τ⁻¹ (uapStrategy n k hn a b p m (permSignal τ s))

lemma symMixedUAPStrategy_def (n k : ℕ) (hn : 0 < n) (a b p : ℝ) (m : ℕ) (s : Signal n) :
    symMixedUAPStrategy n k hn a b p m s =
      (uniformPermPMF n).map fun τ ↦
        permAlloc τ⁻¹ (uapStrategy n k hn a b p m (permSignal τ s)) := by
  rw [symMixedUAPStrategy]

private lemma pmf_fintype_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ x : α, (μ x).toReal = 1 := by
  have htsum : ∑' x : α, μ x = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun x _ ↦ μ.apply_ne_top x), htsum, ENNReal.toReal_one]

private lemma sum_pmf_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (h : β → ℝ) :
    ∑ y : β, ((μ.map g) y).toReal * h y = ∑ x : α, (μ x).toReal * h (g x) := by
  classical
  have hval : ∀ y : β, ((μ.map g) y).toReal =
      ∑ x : α, if y = g x then (μ x).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by
      split_ifs <;> [exact μ.apply_ne_top x; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [ite_mul]

private def permLockEquiv' {n k : ℕ} (τ : Equiv.Perm (Fin n)) :
    LockConfig n k ≃ LockConfig n k where
  toFun := permLock τ
  invFun := permLock τ⁻¹
  left_inv γ := by rw [← permLock_mul, inv_mul_cancel, permLock_one]
  right_inv γ := by rw [← permLock_mul, mul_inv_cancel, permLock_one]

private def permSignalEquiv' {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Signal n ≃ Signal n where
  toFun := permSignal τ
  invFun := permSignal τ⁻¹
  left_inv s := by rw [← permSignal_mul, inv_mul_cancel, permSignal_one]
  right_inv s := by rw [← permSignal_mul, mul_inv_cancel, permSignal_one]

private lemma signalDamage_uniform_one {n k : ℕ} (hk : k ≤ n) (a b p : ℝ)
    (s : Signal n) (u : Fin n → ℕ) :
    signalDamage (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s u =
      symSignalDamage hk a b p s u := by
  simp [signalDamage_def, symSignalDamage_def]

private lemma posteriorUnlocked_uniform_perm_signal {n k : ℕ} (hk : k ≤ n) (a b : ℝ)
    (τ : Equiv.Perm (Fin n)) (s : Signal n) (i : Fin n) :
    posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (τ i) (permSignal τ s) =
      posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s := by
  rw [posteriorUnlocked_def, posteriorUnlocked_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (permLockEquiv' τ⁻¹) _ _ fun γ ↦ ?_
  dsimp [permLockEquiv']
  have hcond : γ.1 (τ i) = false ↔ (permLock τ⁻¹ γ).1 i = false := by
    simp [Equiv.Perm.inv_def]
  by_cases h1 : γ.1 (τ i) = false
  · have h2 : (permLock τ⁻¹ γ).1 i = false := hcond.mp h1
    simp only [h1, h2, ↓reduceIte, posteriorLock_def, uniformPrior_toReal,
      priorSignalProb_uniform_perm]
    congr 2
    have h := signalProbReal_perm a b τ⁻¹ γ (permSignal τ s)
    have hs : permSignal τ⁻¹ (permSignal τ s) = s := by
      rw [← permSignal_mul, inv_mul_cancel, permSignal_one]
    rw [hs] at h
    exact h.symm
  · have h2 : ¬ ((permLock τ⁻¹ γ).1 i = false) := fun h ↦ h1 (hcond.mpr h)
    rw [ite_eq_right h1, ite_eq_right h2]

private lemma symSignalDamage_perm {n k : ℕ} (hk : k ≤ n) (a b p : ℝ)
    (τ : Equiv.Perm (Fin n)) (s : Signal n) (u : Fin n → ℕ) :
    symSignalDamage hk a b p s (fun i ↦ u (τ i)) =
      symSignalDamage hk a b p (permSignal τ s) u := by
  rw [symSignalDamage_def, symSignalDamage_def]
  refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
  rw [posteriorUnlocked_uniform_perm_signal hk a b τ s i]

/-- Under uniform lock prior $\pi_*$, the randomized $d(x)$-UAP strategy `symMixedUAPStrategy`
attains expected destruction `symValue n k a b p m`. -/
theorem symMixedUAPStrategy_uniformPrior_eq_symValue {n k m : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) :
    mixedExpectedDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p
        (symMixedUAPStrategy n k hk.pos a b p m) =
      symValue n k a b p m := by
  rw [← thm1_c_value hk ha hb p, mixedExpectedDamage_def, expectedDamage_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [symMixedUAPStrategy_def, sum_pmf_map_toReal_mul]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
        (fun i ↦ ((permAlloc τ⁻¹
          (uapStrategy n k hk.pos a b p m (permSignal τ s))).1 i : ℕ)) =
      signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
        (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) := by
    intro τ
    rw [signalDamage_uniform_one, signalDamage_uniform_one]
    have happ : (fun i : Fin n ↦
          ((permAlloc τ⁻¹ (uapStrategy n k hk.pos a b p m (permSignal τ s))).1 i : ℕ)) =
        fun i ↦ ((uapStrategy n k hk.pos a b p m (permSignal τ s)).1 (τ i) : ℕ) := by
      ext i; simp [Equiv.Perm.inv_def]
    rw [happ, symSignalDamage_perm hk.le a b p τ s
      (fun j ↦ ((uapStrategy n k hk.pos a b p m (permSignal τ s)).1 j : ℕ))]
    have hval : ∀ s' : Signal n,
        symSignalDamage hk.le a b p s'
          (fun i ↦ ((uapStrategy n k hk.pos a b p m s').1 i : ℕ)) =
          symCondValue n k a b p (minusCount s') m := by
      intro s'
      by_cases h0 : minusCount s' = 0
      · exact thm1_a_value hk.pos hk.le ha hb s' (Or.inl h0)
      · by_cases hn_eq : minusCount s' = n
        · exact thm1_a_value hk.pos hk.le ha hb s' (Or.inr hn_eq)
        · exact thm1_b_value hk ha hb p s' (Nat.pos_of_ne_zero h0)
            (lt_of_le_of_ne (minusCount_le s') hn_eq)
    rw [hval (permSignal τ s), hval s, minusCount_permSignal]
  simp_rw [hterm, ← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

/-- Against uniform prior $\pi_*$, no randomized AT strategy can achieve strictly greater expected
damage than `symValue n k a b p m`. -/
theorem mixedExpectedDamage_uniformPrior_le_symValue {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ψ : Signal n → PMF (Alloc n m)) :
    mixedExpectedDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p ψ ≤
      symValue n k a b p m := by
  rw [← thm1_c_value hk ha hb p, mixedExpectedDamage_def, expectedDamage_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (priorSignalProb_uniform_pos hk.le ha hb s).le
  have hopt : IsOptimalAt hk.le a b p s (uapStrategy n k hk.pos a b p m s) := by
    by_cases h0 : minusCount s = 0
    · exact thm1_a_optimal hk.pos hk.le ha hb hp0.le hp1 s (Or.inl h0)
    · by_cases hn_eq : minusCount s = n
      · exact thm1_a_optimal hk.pos hk.le ha hb hp0.le hp1 s (Or.inr hn_eq)
      · exact thm1_b_optimal hk ha hb hab hp0 hp1 s (Nat.pos_of_ne_zero h0)
          (lt_of_le_of_ne (minusCount_le s) hn_eq)
  rw [isOptimalAt_def] at hopt
  calc ∑ u : Alloc n m, (ψ s u).toReal *
          signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
            (fun i ↦ (u.1 i : ℕ))
      ≤ ∑ u : Alloc n m, (ψ s u).toReal *
          signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
            (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (by rw [signalDamage_uniform_one, signalDamage_uniform_one]; exact hopt u)
          ENNReal.toReal_nonneg
    _ = signalDamage (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s
          (fun i ↦ ((uapStrategy n k hk.pos a b p m s).1 i : ℕ)) := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

/-- Ex-ante expected destruction given a fixed lock configuration $\gamma \in \Gamma_{n,k}$ and
randomized AT strategy $\varphi$. -/
noncomputable def lockMixedDamage {n k m : ℕ} (a b p : ℝ) (γ : LockConfig n k)
    (φ : Signal n → PMF (Alloc n m)) : ℝ :=
  ∑ s : Signal n, signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
    ∑ u : Alloc n m, (φ s u).toReal *
      ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)

lemma lockMixedDamage_def {n k m : ℕ} (a b p : ℝ) (γ : LockConfig n k)
    (φ : Signal n → PMF (Alloc n m)) :
    lockMixedDamage a b p γ φ =
      ∑ s : Signal n, signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
        ∑ u : Alloc n m, (φ s u).toReal *
          ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ) := by
  rw [lockMixedDamage]

private lemma priorSignalProb_pos_of_Ioo {n k : ℕ} (π : PMF (LockConfig n k)) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n) :
    0 < priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s := by
  have hsum := pmf_fintype_sum_toReal π
  have hex : ∃ γ : LockConfig n k, 0 < (π γ).toReal := by
    by_contra hno
    push Not at hno
    have hz : ∑ γ : LockConfig n k, (π γ).toReal = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ le_antisymm (hno γ) ENNReal.toReal_nonneg
    linarith
  obtain ⟨γ₀, hγ₀⟩ := hex
  rw [priorSignalProb_def]
  refine Finset.sum_pos' (fun γ _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (signalProbReal_nonneg (fun _ ↦ ⟨ha.1.le, ha.2.le⟩) (fun _ ↦ ⟨hb.1.le, hb.2.le⟩) γ s))
    ⟨γ₀, Finset.mem_univ γ₀, mul_pos hγ₀ ?_⟩
  rw [signalProbReal_mem_cellG a b (mem_cellG_iff.mpr ⟨rfl, rfl⟩)]
  exact symSignalWeight_pos n k ha hb _ _

/-- Linearity of `mixedExpectedDamage` in the DF lock prior $\pi \in \mathrm{PMF}(\Gamma_{n,k})$. -/
theorem mixedExpectedDamage_eq_sum_lockMixedDamage {n k m : ℕ} (π : PMF (LockConfig n k))
    {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ)
    (φ : Signal n → PMF (Alloc n m)) :
    mixedExpectedDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p φ =
      ∑ γ : LockConfig n k, (π γ).toReal * lockMixedDamage a b p γ φ := by
  rw [mixedExpectedDamage_def]
  have hs_term : ∀ s : Signal n,
      priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
        ∑ u : Alloc n m, (φ s u).toReal *
          signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ)) =
      ∑ γ : LockConfig n k, (π γ).toReal *
        (signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
          ∑ u : Alloc n m, (φ s u).toReal *
            ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)) := by
    intro s
    have hps_ne : priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s ≠ 0 :=
      (priorSignalProb_pos_of_Ioo π ha hb s).ne'
    have hsig_u : ∀ u : Alloc n m,
        priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
          signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ)) =
        ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
          ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ) := by
      intro u
      rw [signalDamage_def, Finset.mul_sum]
      have hi_eq : ∀ i : Fin n,
          priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
            (1 * posteriorUnlocked π (fun _ ↦ a) (fun _ ↦ b) i s *
              explosionProb p (u.1 i : ℕ)) =
          ∑ γ : LockConfig n k,
            if γ.1 i = false then
              (π γ).toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
                explosionProb p (u.1 i : ℕ)
            else 0 := by
        intro i
        rw [one_mul, ← mul_assoc, posteriorUnlocked_def, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        split_ifs with hgi
        · rw [posteriorLock_def, mul_div_cancel₀ _ hps_ne]
        · rfl
      simp_rw [hi_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.mul_sum]
    have hu_eq : ∀ u : Alloc n m,
        priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
          ((φ s u).toReal *
            signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ))) =
        ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
          ((φ s u).toReal * ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)) := by
      intro u
      calc priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
              ((φ s u).toReal *
                signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ)))
          = (φ s u).toReal * (priorSignalProb π (fun _ ↦ a) (fun _ ↦ b) s *
              signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ))) := by
            ring
        _ = (φ s u).toReal * ∑ γ : LockConfig n k,
              (π γ).toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
                ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ) := by rw [hsig_u]
        _ = ∑ γ : LockConfig n k, (π γ).toReal * signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
              ((φ s u).toReal *
                ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun γ _ ↦ by ring
    simp_rw [hu_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Finset.mul_sum, mul_assoc]
  simp_rw [hs_term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.mul_sum, lockMixedDamage_def]

private lemma lockMixedDamage_symMixedUAPStrategy_perm {n k m : ℕ} (hk : k < n) (a b p : ℝ)
    (σ : Equiv.Perm (Fin n)) (γ : LockConfig n k) :
    lockMixedDamage a b p (permLock σ γ) (symMixedUAPStrategy n k hk.pos a b p m) =
      lockMixedDamage a b p γ (symMixedUAPStrategy n k hk.pos a b p m) := by
  rw [lockMixedDamage_def, lockMixedDamage_def]
  refine Fintype.sum_equiv (permSignalEquiv' σ⁻¹) _ _ fun s ↦ ?_
  dsimp [permSignalEquiv']
  have hs_inv : permSignal σ (permSignal σ⁻¹ s) = s := by
    rw [← permSignal_mul, mul_inv_cancel, permSignal_one]
  have hprob : signalProbReal (fun _ ↦ a) (fun _ ↦ b) (permLock σ γ) s =
      signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ (permSignal σ⁻¹ s) := by
    conv_lhs => rw [← hs_inv]
    exact signalProbReal_perm a b σ γ (permSignal σ⁻¹ s)
  rw [hprob]
  congr 1
  rw [symMixedUAPStrategy_def, symMixedUAPStrategy_def,
    sum_pmf_map_toReal_mul, sum_pmf_map_toReal_mul]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ ↦ ?_
  simp only [uniformPermPMF_toReal, Equiv.coe_mulRight]
  congr 1
  have hps : permSignal (τ * σ) (permSignal σ⁻¹ s) = permSignal τ s := by
    rw [← permSignal_mul, mul_assoc, mul_inv_cancel, mul_one]
  rw [hps]
  let u' := uapStrategy n k hk.pos a b p m (permSignal τ s)
  simp_rw [Finset.sum_filter]
  refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
  have hgi : (permLock σ γ).1 i = γ.1 (σ.symm i) := permLock_apply σ γ i
  have hui : ((permAlloc (τ * σ)⁻¹ u').1 (σ.symm i) : ℕ) = ((permAlloc τ⁻¹ u').1 i : ℕ) := by
    simp [permAlloc_apply, Equiv.Perm.inv_def]
  rw [hgi, hui]

/-- Equalizer property of `symMixedUAPStrategy`: for **every** DF lock prior $\pi$, total expected
destruction equals the game value `symValue n k a b p m`. -/
theorem mixedExpectedDamage_symMixedUAPStrategy_eq_symValue {n k m : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (π : PMF (LockConfig n k)) :
    mixedExpectedDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p
        (symMixedUAPStrategy n k hk.pos a b p m) =
      symValue n k a b p m := by
  obtain ⟨γ₀⟩ := nonempty_lockConfig hk.le
  have hconst : ∀ γ : LockConfig n k,
      lockMixedDamage a b p γ (symMixedUAPStrategy n k hk.pos a b p m) =
        lockMixedDamage a b p γ₀ (symMixedUAPStrategy n k hk.pos a b p m) := by
    intro γ
    obtain ⟨σ, rfl⟩ := exists_permLock_eq γ₀ γ
    exact lockMixedDamage_symMixedUAPStrategy_perm hk a b p σ γ₀
  have hunif := symMixedUAPStrategy_uniformPrior_eq_symValue (m := m) hk ha hb p
  rw [mixedExpectedDamage_eq_sum_lockMixedDamage (uniformPrior hk.le) ha hb p] at hunif
  simp_rw [hconst, ← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul] at hunif
  rw [mixedExpectedDamage_eq_sum_lockMixedDamage π ha hb p]
  simp_rw [hconst, hunif, ← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

/-- Zero-sum S-LBT payoff kernel $f(\pi, \varphi) = v(\pi, \varphi)$ (`main.tex:428-433`), which
Defender (player $0$) minimizes and Attacker (player $1$) maximizes. -/
noncomputable def symGameKernel {n k : ℕ} (_hk : k < n) (a b p : ℝ) (m : ℕ)
    (π : PMF (LockConfig n k)) (φ : Signal n → PMF (Alloc n m)) : ℝ :=
  mixedExpectedDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p φ

lemma symGameKernel_def {n k : ℕ} (hk : k < n) (a b p : ℝ) (m : ℕ)
    (π : PMF (LockConfig n k)) (φ : Signal n → PMF (Alloc n m)) :
    symGameKernel hk a b p m π φ =
      mixedExpectedDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p φ := by
  rw [symGameKernel]

lemma symGameKernel_bounds {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : PMF (LockConfig n k)) (φ : Signal n → PMF (Alloc n m)) :
    0 ≤ symGameKernel hk a b p m π φ ∧ symGameKernel hk a b p m π φ ≤ n := by
  rw [symGameKernel_def, mixedExpectedDamage_eq_sum_lockMixedDamage π ha hb p]
  have ha0 : ∀ i : Fin n, (fun _ ↦ a) i ∈ Set.Icc 0 1 := fun _ ↦ ⟨ha.1.le, ha.2.le⟩
  have hb0 : ∀ i : Fin n, (fun _ ↦ b) i ∈ Set.Icc 0 1 := fun _ ↦ ⟨hb.1.le, hb.2.le⟩
  have hlock_nn : ∀ γ : LockConfig n k, 0 ≤ lockMixedDamage a b p γ φ := fun γ ↦ by
    rw [lockMixedDamage_def]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (signalProbReal_nonneg ha0 hb0 γ s)
      (Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun i _ ↦ explosionProb_nonneg hp0 hp1 _))
  have hlock_le : ∀ γ : LockConfig n k, lockMixedDamage a b p γ φ ≤ n := fun γ ↦ by
    rw [lockMixedDamage_def]
    have hu_le : ∀ (s : Signal n) (u : Alloc n m),
        (∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)) ≤ n := fun s u ↦ by
      calc ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)
          ≤ ∑ _i ∈ (Finset.univ.filter fun i : Fin n ↦ γ.1 i = false), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ explosionProb_le_one hp1 _
        _ = ((Finset.univ.filter fun i : Fin n ↦ γ.1 i = false).card : ℝ) := by simp
        _ ≤ n := by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    have hs_le : ∀ s : Signal n,
        (∑ u : Alloc n m, (φ s u).toReal *
          ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)) ≤ n := fun s ↦ by
      calc ∑ u : Alloc n m, (φ s u).toReal *
              ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)
          ≤ ∑ u : Alloc n m, (φ s u).toReal * (n : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hu_le s u) ENNReal.toReal_nonneg
        _ = n := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]
    calc ∑ s : Signal n, signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s *
            ∑ u : Alloc n m, (φ s u).toReal *
              ∑ i : Fin n with γ.1 i = false, explosionProb p (u.1 i : ℕ)
        ≤ ∑ s : Signal n, signalProbReal (fun _ ↦ a) (fun _ ↦ b) γ s * (n : ℝ) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hs_le s) (signalProbReal_nonneg ha0 hb0 γ s)
      _ = n := by rw [← Finset.sum_mul, sum_signalProbReal, one_mul]
  refine ⟨Finset.sum_nonneg fun γ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlock_nn γ), ?_⟩
  calc ∑ γ : LockConfig n k, (π γ).toReal * lockMixedDamage a b p γ φ
      ≤ ∑ γ : LockConfig n k, (π γ).toReal * (n : ℝ) :=
        Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hlock_le γ) ENNReal.toReal_nonneg
    _ = n := by rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

/-- **Stage 3 Saddle-Point Theorem** (`main.tex:430-433, 440, 537-540, 686`):
$(\pi_*, \varphi_*)$ = (`uniformPrior`, `symMixedUAPStrategy`) is a global saddle point of the
S-LBT zero-sum game on `PMF (LockConfig n k) × (Signal n → PMF (Alloc n m))`. -/
theorem symGame_isSaddlePoint {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsSaddlePointOn Set.univ Set.univ (symGameKernel hk a b p m)
      (uniformPrior hk.le) (symMixedUAPStrategy n k hk.pos a b p m) := by
  intro π _ φ _
  rw [symGameKernel_def, symGameKernel_def,
    mixedExpectedDamage_symMixedUAPStrategy_eq_symValue hk ha hb p π]
  exact mixedExpectedDamage_uniformPrior_le_symValue hk ha hb hab hp0 hp1 φ

/-- **Stage 3 Nash Equilibrium Theorem** (`main.tex:431, 539-540`):
the strategy profile $(\pi_*, \varphi_*)$ forms a Nash equilibrium (`GameTheory.IsNashEquilibrium`)
of the two-player zero-sum S-LBT game `GameTheory.zeroSumPayoff (symGameKernel hk a b p m)`. -/
theorem symGame_isNashEquilibrium {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff (symGameKernel hk a b p m))
      (GameTheory.twoPlayerProfile (uniformPrior hk.le)
        (symMixedUAPStrategy n k hk.pos a b p m)) :=
  GameTheory.isNashEquilibrium_zeroSumPayoff_iff.mpr
    (symGame_isSaddlePoint hk ha hb hab hp0 hp1)

/-- **Stage 3 Minimax Game Value** (`main.tex:431-433, 540`):
both the maximin value and minimax value of `symGameKernel` equal $v_* = v(m)$ (`symValue`). -/
theorem symGame_minimax_and_maximin_eq_symValue {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    GameTheory.maximinValue Set.univ Set.univ (symGameKernel hk a b p m) =
        symValue n k a b p m ∧
      GameTheory.minimaxValue Set.univ Set.univ (symGameKernel hk a b p m) =
        symValue n k a b p m := by
  have hsaddle := symGame_isSaddlePoint (m := m) hk ha hb hab hp0 hp1
  have hval : symGameKernel hk a b p m (uniformPrior hk.le)
      (symMixedUAPStrategy n k hk.pos a b p m) = symValue n k a b p m :=
    symMixedUAPStrategy_uniformPrior_eq_symValue hk ha hb p
  have hbdd_below : ∀ φ ∈ (Set.univ : Set (Signal n → PMF (Alloc n m))),
      BddBelow ((fun π ↦ symGameKernel hk a b p m π φ) '' Set.univ) := by
    intro φ _
    refine ⟨0, ?_⟩
    rintro _ ⟨π, _, rfl⟩
    exact (symGameKernel_bounds hk ha hb hp0.le hp1 π φ).1
  have hbdd_above : ∀ π ∈ (Set.univ : Set (PMF (LockConfig n k))),
      BddAbove ((fun φ ↦ symGameKernel hk a b p m π φ) '' Set.univ) := by
    intro π _
    refine ⟨n, ?_⟩
    rintro _ ⟨φ, _, rfl⟩
    exact (symGameKernel_bounds hk ha hb hp0.le hp1 π φ).2
  exact ⟨(GameTheory.maximinValue_eq_of_isSaddlePointOn (Set.mem_univ _) (Set.mem_univ _)
      hsaddle hbdd_below).trans hval,
    (GameTheory.minimaxValue_eq_of_isSaddlePointOn (Set.mem_univ _) (Set.mem_univ _)
      hsaddle hbdd_above).trans hval⟩

/-- **Stage 3 Pure-Response Minimax Optimality of $\pi_*$** (`main.tex:428-433, 440, 537-540`):
against **any** DF lock prior $\pi$, there exists a deterministic AT response $\psi$ achieving
expected damage at least $v_* = v(m)$; thus no deviation from $\pi_*$ can lower DF's worst-case
expected damage below $v(m)$. -/
theorem symGame_exists_pure_response_ge_symValue {n k m : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (π : PMF (LockConfig n k)) :
    ∃ ψ : Signal n → Alloc n m,
      symValue n k a b p m ≤
        expectedDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p ψ := by
  have hne : ∀ s : Signal n, (Finset.univ : Finset (Alloc n m)).Nonempty :=
    fun s ↦ ⟨uapAlloc (d := 1) hk.pos s, Finset.mem_univ _⟩
  choose ψ _ hψ_max using fun s : Signal n ↦
    Finset.exists_max_image Finset.univ
      (fun u : Alloc n m ↦
        signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ)))
      (hne s)
  refine ⟨ψ, ?_⟩
  rw [← mixedExpectedDamage_symMixedUAPStrategy_eq_symValue (m := m) hk ha hb p π,
    mixedExpectedDamage_def, expectedDamage_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (priorSignalProb_pos_of_Ioo π ha hb s).le
  calc ∑ u : Alloc n m, (symMixedUAPStrategy n k hk.pos a b p m s u).toReal *
          signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ (u.1 i : ℕ))
      ≤ ∑ u : Alloc n m, (symMixedUAPStrategy n k hk.pos a b p m s u).toReal *
          signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ ((ψ s).1 i : ℕ)) :=
        Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hψ_max s u (Finset.mem_univ u)) ENNReal.toReal_nonneg
    _ = signalDamage π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s (fun i ↦ ((ψ s).1 i : ℕ)) := by
        rw [← Finset.sum_mul, pmf_fintype_sum_toReal, one_mul]

end Stage3NashEquilibrium

section Section3AndRemark1Independence

/-- Joint law $P_\pi(N_1 = t, N_2 = j) = p_1(t) p_2(j)$ for **any** prior $\pi$ (`main.tex:662`). -/
theorem prop5_prob_falseMinuses_correctMinuses {n k : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (t j : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        {ω | falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j} =
      binomProb k (1 - a) t * binomProb (n - k) b j := by
  have hev : ({ω : LockConfig n k × Signal n |
        falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j}) = cellG n k t (t + j) := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, mem_cellG_iff]
    have hsum := falseMinuses_add_correctMinuses γ s
    exact ⟨fun ⟨ht, hj⟩ ↦ ⟨ht, by omega⟩, fun ⟨ht, hx⟩ ↦ ⟨ht, by omega⟩⟩
  rw [hev, prop5_prob_cellG, jointN1NProb_of_le a b (Nat.le_add_right t j), Nat.add_sub_cancel_left]

/-- Marginal law $P_\pi(N_1 = t) = \binom{k}{t}(1 - a)^t a^{k - t}$ (`main.tex:647, 651`). -/
theorem prop5_prob_falseMinuses {n k : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (t : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        {ω | falseMinuses ω.1 ω.2 = t} =
      binomProb k (1 - a) t := by
  have hunion : ({ω : LockConfig n k × Signal n | falseMinuses ω.1 ω.2 = t}) =
      ⋃ j ∈ Finset.range (n - k + 1),
        {ω | falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j} := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    have hle := Nat.le.intro (correctMinuses_add_falsePluses γ s)
    exact ⟨fun ht ↦ ⟨correctMinuses γ s, by omega, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
  have hdisj : (Finset.range (n - k + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ {ω : LockConfig n k × Signal n |
        falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j}) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [prop5_prob_falseMinuses_correctMinuses π a b ha hb t, ← Finset.mul_sum,
    sum_binomProb_eq_one (n - k) b, mul_one]

/-- Marginal law $P_\pi(N_2 = j) = \binom{n - k}{j} b^j (1 - b)^{n - k - j}$ (`main.tex:647`). -/
theorem prop5_prob_correctMinuses {n k : ℕ} (π : PMF (LockConfig n k)) (a b : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (j : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        {ω | correctMinuses ω.1 ω.2 = j} =
      binomProb (n - k) b j := by
  have hunion : ({ω : LockConfig n k × Signal n | correctMinuses ω.1 ω.2 = j}) =
      ⋃ t ∈ Finset.range (k + 1),
        {ω | falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j} := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    have hle := Nat.le.intro (falseMinuses_add_correctPluses γ s)
    exact ⟨fun hj ↦ ⟨falseMinuses γ s, by omega, rfl, hj⟩, fun ⟨_, _, _, hj⟩ ↦ hj⟩
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
      (fun t ↦ {ω : LockConfig n k × Signal n |
        falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j}) := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [prop5_prob_falseMinuses_correctMinuses π a b ha hb _ j, ← Finset.sum_mul,
    sum_binomProb_eq_one k (1 - a), one_mul]

/-- Independence of $N_1$ and $N_2$ under **any** prior $\pi$ (`main.tex:647-648`). -/
theorem prop5_indep_falseMinuses_correctMinuses {n k : ℕ}
    (π : PMF (LockConfig n k)) (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (t j : ℕ) :
    (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
        {ω | falseMinuses ω.1 ω.2 = t ∧ correctMinuses ω.1 ω.2 = j} =
      (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
          {ω | falseMinuses ω.1 ω.2 = t} *
        (jointPMF π (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ ha) (fun _ ↦ hb)).toMeasure.real
          {ω | correctMinuses ω.1 ω.2 = j} := by
  rw [prop5_prob_falseMinuses_correctMinuses, prop5_prob_falseMinuses,
    prop5_prob_correctMinuses]

/-- Uninformative boundary $b = 1 - a$: $g_{n,k}(x)$ collapses to $\mathrm{Bin}(n, b)$
(`main.tex:648`). -/
theorem poissonBinomProb_eq_binomProb_of_add_eq_one {n k x : ℕ} (hk : k ≤ n) {a b : ℝ}
    (hab : b = 1 - a) :
    poissonBinomProb n k a b x = binomProb n b x := by
  by_cases hxn : x ≤ n
  · rw [poissonBinomProb_def]
    have hterm : ∀ t ∈ Finset.range (x + 1),
        jointN1NProb n k a b t x =
          (k.choose t * (n - k).choose (x - t) : ℝ) * (b ^ x * (1 - b) ^ (n - x)) := by
      intro t ht
      have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [jointN1NProb_of_le a b htx, ← hab, binomProb_def, binomProb_def]
      by_cases hcond : t ≤ k ∧ x - t ≤ n - k
      · have h1 : b ^ t * b ^ (x - t) = b ^ x := by
          rw [← pow_add, Nat.add_sub_of_le htx]
        have h2 : (1 - b) ^ (k - t) * (1 - b) ^ (n - k - (x - t)) = (1 - b) ^ (n - x) := by
          rw [← pow_add]
          congr 1
          omega
        calc ((k.choose t : ℝ) * b ^ t * (1 - b) ^ (k - t)) *
              (((n - k).choose (x - t) : ℝ) * b ^ (x - t) * (1 - b) ^ (n - k - (x - t)))
            = (k.choose t * (n - k).choose (x - t) : ℝ) *
                ((b ^ t * b ^ (x - t)) * ((1 - b) ^ (k - t) * (1 - b) ^ (n - k - (x - t)))) := by
              ring
          _ = (k.choose t * (n - k).choose (x - t) : ℝ) * (b ^ x * (1 - b) ^ (n - x)) := by
              rw [h1, h2]
      · rw [not_and_or] at hcond
        rcases hcond with htk | hsub
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge htk), Nat.cast_zero]; ring
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsub), Nat.cast_zero]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hvand : (∑ t ∈ Finset.range (x + 1), k.choose t * (n - k).choose (x - t)) =
        n.choose x := by
      have h := Nat.add_choose_eq k (n - k) x
      rw [Nat.add_sub_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ k.choose i * (n - k).choose j) x] at h
      exact h.symm
    have hvandR : (∑ t ∈ Finset.range (x + 1), (k.choose t * (n - k).choose (x - t) : ℝ)) =
        (n.choose x : ℝ) := by exact_mod_cast hvand
    rw [hvandR, binomProb_def]
    ring
  · rw [poissonBinomProb_eq_zero_of_lt hk (Nat.lt_of_not_ge hxn),
      binomProb_eq_zero_of_lt b (Nat.lt_of_not_ge hxn)]

private def prodSignalEquiv (n : ℕ) :
    ((Fin n → Bool) × Signal n) ≃ (Fin n → Bool × Bool) where
  toFun ω i := (ω.1 i, ω.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Product `PMF` for $n$-site Model $B(n, \lambda)$ (`\label{Rem1}`, `main.tex:383-385, 406-412`):
each site $i$ independently has a lock with probability $\lambda$ and produces signal $S_i$. -/
noncomputable def modelBJointPMF (n : ℕ) (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : PMF ((Fin n → Bool) × Signal n) :=
  PMF.ofFintype
    (fun ω ↦ ENNReal.ofReal
      (∏ i : Fin n, (if ω.1 i then lam else 1 - lam) * siteSignalWeight a b (ω.1 i) (ω.2 i)))
    (by
      let w : Bool × Bool → ℝ :=
        fun p ↦ (if p.1 then lam else 1 - lam) * siteSignalWeight a b p.1 p.2
      have hw_nn : ∀ p : Bool × Bool, 0 ≤ w p := fun p ↦ by
        dsimp [w]
        refine mul_nonneg ?_ (siteSignalWeight_nonneg ha hb p.1 p.2)
        cases p.1 <;> simp <;> linarith [hlam.1, hlam.2]
      have hw_sum : ∑ p : Bool × Bool, w p = 1 := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ t : Bool, ∑ s : Bool, w (t, s) = if t then lam else 1 - lam := fun t ↦ by
          rw [Fintype.sum_bool]
          dsimp [w]
          rw [← mul_add, add_comm (siteSignalWeight a b t true), siteSignalWeight_sum_bool, mul_one]
        simp_rw [h1, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      have hprod_nn : ∀ ω : (Fin n → Bool) × Signal n, 0 ≤ ∏ i : Fin n, w (ω.1 i, ω.2 i) :=
        fun ω ↦ Finset.prod_nonneg fun i _ ↦ hw_nn (ω.1 i, ω.2 i)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hprod_nn ω)]
      have hbij : (∑ ω : (Fin n → Bool) × Signal n, ∏ i : Fin n, w (ω.1 i, ω.2 i)) =
          ∑ f : Fin n → Bool × Bool, ∏ i : Fin n, w (f i) :=
        Fintype.sum_equiv (prodSignalEquiv n) _ _ fun _ ↦ rfl
      rw [hbij, ← Fintype.prod_sum (fun (_ : Fin n) p ↦ w p),
        Finset.prod_eq_one (fun _ _ ↦ hw_sum), ENNReal.ofReal_one])

/-- **Remark 1, Model $B$ signal independence** (`\label{Rem1}`, `main.tex:407-408`):
in Model $B(n, \lambda)$, the testing signals $(S_1, \dots, S_n)$ are mutually independent across
any subset of boxes $J \subseteq \{1, \dots, n\}$. -/
theorem rem1_modelB_signals_independent (n : ℕ) (lam a b : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (J : Finset (Fin n)) (s₀ : Signal n) :
    (modelBJointPMF n lam a b hlam ha hb).toMeasure.real {ω | ∀ i ∈ J, ω.2 i = s₀ i} =
      ∏ i ∈ J, (modelBJointPMF n lam a b hlam ha hb).toMeasure.real {ω | ω.2 i = s₀ i} := by
  let w : Bool × Bool → ℝ :=
    fun p ↦ (if p.1 then lam else 1 - lam) * siteSignalWeight a b p.1 p.2
  have hw_nn : ∀ p : Bool × Bool, 0 ≤ w p := fun p ↦ by
    dsimp [w]
    refine mul_nonneg ?_ (siteSignalWeight_nonneg ha hb p.1 p.2)
    cases p.1 <;> simp <;> linarith [hlam.1, hlam.2]
  have hw_sum : ∑ p : Bool × Bool, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t : Bool, ∑ s : Bool, w (t, s) = if t then lam else 1 - lam := fun t ↦ by
      rw [Fintype.sum_bool]
      dsimp [w]
      rw [← mul_add, add_comm (siteSignalWeight a b t true), siteSignalWeight_sum_bool, mul_one]
    simp_rw [h1, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  have hsub_eval : ∀ K : Finset (Fin n),
      (modelBJointPMF n lam a b hlam ha hb).toMeasure.real {ω | ∀ i ∈ K, ω.2 i = s₀ i} =
        ∏ i ∈ K, (∑ t : Bool, w (t, s₀ i)) := by
    intro K
    classical
    let FK : Finset ((Fin n → Bool) × Signal n) :=
      Finset.univ.filter fun ω ↦ ∀ i ∈ K, ω.2 i = s₀ i
    have hset : ({ω : (Fin n → Bool) × Signal n | ∀ i ∈ K, ω.2 i = s₀ i}) = (FK : Set _) := by
      ext ω; simp [FK]
    rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun ω _ ↦ (modelBJointPMF n lam a b hlam ha hb).apply_ne_top ω)]
    have hterm : ∀ ω : (Fin n → Bool) × Signal n,
        (modelBJointPMF n lam a b hlam ha hb ω).toReal = ∏ i : Fin n, w (ω.1 i, ω.2 i) := by
      intro ω
      change (ENNReal.ofReal (∏ i : Fin n, w (ω.1 i, ω.2 i))).toReal = _
      exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hw_nn _)
    simp_rw [hterm]
    rw [Finset.sum_filter]
    let g : Fin n → Bool × Bool → ℝ := fun i p ↦
      if i ∈ K then (if p.2 = s₀ i then w p else 0) else w p
    have hprod_eq : (∑ ω : (Fin n → Bool) × Signal n,
          if ∀ i ∈ K, ω.2 i = s₀ i then ∏ i : Fin n, w (ω.1 i, ω.2 i) else 0) =
        ∑ f : Fin n → Bool × Bool, ∏ i : Fin n, g i (f i) := by
      refine Fintype.sum_equiv (prodSignalEquiv n) _ _ fun ω ↦ ?_
      dsimp [prodSignalEquiv]
      by_cases hK : ∀ i ∈ K, ω.2 i = s₀ i
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [g]
        split_ifs with hiK hs
        · rfl
        · exact absurd (hK i hiK) hs
        · rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK]
        push Not at hK
        obtain ⟨i₀, hi₀K, hne⟩ := hK
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀K, hne])
    rw [hprod_eq, ← Fintype.prod_sum g]
    have hfac : ∀ i : Fin n,
        (∑ p : Bool × Bool, g i p) = if i ∈ K then ∑ t : Bool, w (t, s₀ i) else 1 := by
      intro i
      dsimp [g]
      by_cases hiK : i ∈ K
      · simp only [hiK, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.sum_bool]
        cases s₀ i <;> simp
      · simp only [hiK, ↓reduceIte, hw_sum]
    simp_rw [hfac]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i ∈ K)]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ∈ K) = K := by ext i; simp
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ K),
          if i ∈ K then ∑ t : Bool, w (t, s₀ i) else 1) =
        ∏ i ∈ K, ∑ t : Bool, w (t, s₀ i) := by
      rw [hfilt]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i ∈ K),
          if i ∈ K then ∑ t : Bool, w (t, s₀ i) else 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
    rw [h1, h2, mul_one]
  rw [hsub_eval J]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsng := hsub_eval {i}
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at hsng
  exact hsng.symm

/-- **Remark 1, Model $A$ signal non-independence** (`\label{Rem1}`, `main.tex:406-407`):
in Model $A(2, 1)$ under $\pi_*$, signals $S_0$ and $S_1$ are strictly negatively correlated
whenever $a + b \neq 1$:
$P(S_0 = 0) P(S_1 = 0) - P(S_0 = 0, S_1 = 0) = \frac{1}{4}(a + b - 1)^2 > 0$. -/
theorem rem1_modelA_signals_not_independent {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a + b ≠ 1) :
    (symJointPMF (by omega : 1 ≤ 2) a b ha hb).toMeasure.real
        {ω | signalInd 0 ω = false ∧ signalInd 1 ω = false} ≠
      (symJointPMF (by omega : 1 ≤ 2) a b ha hb).toMeasure.real {ω | signalInd 0 ω = false} *
        (symJointPMF (by omega : 1 ≤ 2) a b ha hb).toMeasure.real {ω | signalInd 1 ω = false} := by
  have hm0 := symMarginalSignal_false (by omega : 1 ≤ 2) a b ha hb 0
  have hm1 := symMarginalSignal_false (by omega : 1 ≤ 2) a b ha hb 1
  have hev : ({ω : LockConfig 2 1 × Signal 2 |
      signalInd 0 ω = false ∧ signalInd 1 ω = false}) = {ω | minusCount ω.2 = 2} := by
    ext ⟨γ, s⟩
    simp only [Set.mem_ofPred_eq, signalInd_apply, minusCount_def]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.filter_insert, Finset.filter_singleton]
    rcases Bool.dichotomy (s 0) with hs0 | hs0 <;> rcases Bool.dichotomy (s 1) with hs1 | hs1
    · rw [hs0, hs1]; decide
    · rw [hs0, hs1]; decide
    · rw [hs0, hs1]; decide
    · rw [hs0, hs1]; decide
  have hjnt : (symJointPMF (by omega : 1 ≤ 2) a b ha hb).toMeasure.real
      {ω | signalInd 0 ω = false ∧ signalInd 1 ω = false} = (1 - a) * b := by
    rw [hev, symJointPMF_def, prop5_prob_minusCount, poissonBinomProb_def]
    simp [Finset.sum_range_succ, jointN1NProb_def, binomProb_def]
  rw [hjnt, hm0, hm1]
  norm_num
  intro heq
  have hsq : (a + b - 1) ^ 2 = 0 := by linarith
  have h0 : a + b - 1 = 0 := sq_eq_zero_iff.mp hsq
  exact hab (by linarith)

/-- **Remark 1, exact $A(3, 1)$ deduction example** (`\label{Rem1}`, `main.tex:411`):
when locked boxes never produce false negatives ($a = 1$) and $b > 0$, observing minus signals in
boxes $0$ and $1$ of $A(3, 1)$ forces box $2$ to be locked with conditional probability $1$. -/
theorem rem1_A31_perfect_lock_deduction {b : ℝ} (hb : b ∈ Set.Ioc 0 1) :
    posteriorUnlocked (uniformPrior (by omega : 1 ≤ 3)) (fun _ ↦ 1) (fun _ ↦ b)
      2 ![false, false, true] = 0 ∧
    ((symJointPMF (by omega : 1 ≤ 3) 1 b ⟨zero_le_one, le_rfl⟩ ⟨hb.1.le, hb.2⟩).toMeasure)[|
        {ω | signalInd 0 ω = false ∧ signalInd 1 ω = false}].real
      {ω | lockInd 2 ω = true} = 1 := by
  have ha0 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2⟩
  have hzero_unlocked : ∀ (γ : LockConfig 3 1) (s : Signal 3),
      s 0 = false → s 1 = false → γ.1 2 = false →
        signalProbReal (fun _ ↦ 1) (fun _ ↦ b) γ s = 0 := by
    intro γ s hs0 hs1 hg2
    have hex : γ.1 0 = true ∨ γ.1 1 = true := by
      by_contra hno
      push Not at hno
      have hg0 : γ.1 0 = false := Bool.eq_false_iff.mpr hno.1
      have hg1 : γ.1 1 = false := Bool.eq_false_iff.mpr hno.2
      have hcard := γ.2
      have hempty : (Finset.univ.filter fun i : Fin 3 ↦ γ.1 i = true) = ∅ := by
        ext i; fin_cases i <;> simp [hg0, hg1, hg2]
      rw [hempty, Finset.card_empty] at hcard
      omega
    rw [signalProbReal_def]
    rcases hex with hg0 | hg1
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hs0, hg0])
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [hs1, hg1])
  have hpost0 : posteriorUnlocked (uniformPrior (by omega : 1 ≤ 3))
      (fun _ ↦ 1) (fun _ ↦ b) 2 ![false, false, true] = 0 := by
    rw [posteriorUnlocked_def]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    rw [Finset.mem_filter] at hγ
    rw [posteriorLock_def, hzero_unlocked γ ![false, false, true] rfl rfl hγ.2, mul_zero, zero_div]
  refine ⟨hpost0, ?_⟩
  let μ := (symJointPMF (by omega : 1 ≤ 3) 1 b ha0 hb0).toMeasure
  let E : Set (LockConfig 3 1 × Signal 3) :=
    {ω | signalInd 0 ω = false ∧ signalInd 1 ω = false}
  let A : Set (LockConfig 3 1 × Signal 3) := {ω | lockInd 2 ω = true}
  have heq_cond : (μ[|E]).real A = μ.real (E ∩ A) / μ.real E := by
    have h1 : (μ[|E]).real A = (μ[|E]).real (E ∩ A) := by
      rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
        ← Set.inter_assoc, Set.inter_self]
    rw [h1, ProbabilityTheory.cond_real_of_subset MeasurableSet.of_discrete Set.inter_subset_left]
  have hcompl_zero : μ.real (E ∩ Aᶜ) = 0 := by
    let F : Finset (LockConfig 3 1 × Signal 3) :=
      Finset.univ.filter fun ω ↦
        (signalInd 0 ω = false ∧ signalInd 1 ω = false) ∧ lockInd 2 ω = false
    have hset : E ∩ Aᶜ = (F : Set _) := by
      ext ω
      simp [E, A, F, Bool.not_eq_true]
    rw [MeasureTheory.Measure.real_def, hset, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun ω _ ↦ (symJointPMF _ _ _ _ _).apply_ne_top ω)]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    rcases ω with ⟨γ, s⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, signalInd_apply,
      lockInd_apply] at hω
    rw [symJointPMF_def, jointPMF_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (signalProbReal_nonneg (fun _ ↦ ha0) (fun _ ↦ hb0) γ s),
      hzero_unlocked γ s hω.1.1 hω.1.2 hω.2, mul_zero]
  have hsplit_E : μ.real (E ∩ A) + μ.real (E ∩ Aᶜ) = μ.real E := by
    rw [← Set.sdiff_eq]
    exact MeasureTheory.measureReal_inter_add_sdiff (μ := μ) (s := E)
      (MeasurableSet.of_discrete : MeasurableSet A) (MeasureTheory.measure_ne_top μ E)
  have hEA_eq : μ.real (E ∩ A) = μ.real E := by linarith
  let γ₂ : LockConfig 3 1 := ⟨![false, false, true], by decide⟩
  let s₂ : Signal 3 := ![false, false, true]
  have hsing_sub : ({(γ₂, s₂)} : Set (LockConfig 3 1 × Signal 3)) ⊆ E := by
    intro ω hω
    simp only [Set.mem_singleton_iff] at hω
    subst hω
    simp [E, γ₂, s₂]
  have hsing_pos : 0 < μ.real {(γ₂, s₂)} := by
    dsimp [μ]
    rw [symJointPMF_def, jointPMF_real_singleton, uniformPrior_toReal, signalProbReal_def,
      Fin.prod_univ_three]
    have hg2 : γ₂.1 0 = false ∧ γ₂.1 1 = false ∧ γ₂.1 2 = true := ⟨rfl, rfl, rfl⟩
    have hs2 : s₂ 0 = false ∧ s₂ 1 = false ∧ s₂ 2 = true := ⟨rfl, rfl, rfl⟩
    rw [hg2.1, hg2.2.1, hg2.2.2, hs2.1, hs2.2.1, hs2.2.2,
      siteSignalWeight_false_false, siteSignalWeight_true_true]
    have hch : ((Nat.choose 3 1 : ℝ))⁻¹ = (3 : ℝ)⁻¹ := by norm_num
    have hb_pos : 0 < b := hb.1
    rw [hch]
    positivity
  have hE_pos : 0 < μ.real E :=
    hsing_pos.trans_le (MeasureTheory.measureReal_mono hsing_sub)
  rw [heq_cond, hEA_eq, div_self hE_pos.ne']

end Section3AndRemark1Independence

section AdvantageLevelLimitsAndRemark4

/-- Boundary value $d(x) = 1$ when $p = 1$ (`main.tex:1011, 1343`). -/
theorem advLevel_eq_one_of_p_eq_one (n k : ℕ) (a b : ℝ) (x : ℕ) :
    advLevel n k a b 1 x = 1 := by
  have hmem : (1 : ℕ) ∈ {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - (1 : ℝ)) ^ i < 1} :=
    ⟨le_rfl, by norm_num⟩
  have hle : sInf {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - (1 : ℝ)) ^ i < 1} ≤ 1 :=
    Nat.sInf_le hmem
  rw [advLevel_def, max_eq_left hle]

/-- Asymptotic divergence $d(x) \to \infty$ as $p \to 0^+$ when $1 \le k < n$, $0 < x < n$, and
$a + b > 1$ (`main.tex:1343`). -/
theorem tendsto_advLevel_atTop {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b) :
    Filter.Tendsto (fun p ↦ advLevel n k a b p x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hr_gt1 : 1 < keyRatio n k a b x :=
    lem2_keyRatio_gt_one_of_add_gt_one hk1 hk hx0 hxn ha hb hab
  have hcont : Continuous (fun p : ℝ ↦ keyRatio n k a b x * (1 - p) ^ N) := by fun_prop
  have hopen : IsOpen {p : ℝ | 1 < keyRatio n k a b x * (1 - p) ^ N} :=
    isOpen_lt continuous_const hcont
  have hmem0 : (0 : ℝ) ∈ {p : ℝ | 1 < keyRatio n k a b x * (1 - p) ^ N} := by
    simp [hr_gt1]
  have hnhds1 : {p : ℝ | 1 < keyRatio n k a b x * (1 - p) ^ N} ∈ nhdsWithin 0 (Set.Ioi 0) :=
    nhdsWithin_le_nhds (hopen.mem_nhds hmem0)
  have hnhds2 : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))
  filter_upwards [hnhds1, hnhds2] with p hp_gt hp_Ioo
  by_contra hlt
  push Not at hlt
  have hd_le : advLevel n k a b p x ≤ N := hlt.le
  have hpow : (1 - p) ^ N ≤ (1 - p) ^ advLevel n k a b p x :=
    pow_le_pow_of_le_one (by linarith [hp_Ioo.2]) (by linarith [hp_Ioo.1]) hd_le
  have hlt1 := advLevel_mul_pow_lt_one (n := n) (k := k) (x := x) (a := a) (b := b)
    hp_Ioo.1 hp_Ioo.2.le
  have hge1 : 1 < keyRatio n k a b x * (1 - p) ^ advLevel n k a b p x :=
    hp_gt.trans_le (mul_le_mul_of_nonneg_left hpow (by linarith))
  linarith

private lemma div_mod_succ_linear {c : ℕ} (hc : 0 < c) (m : ℕ) (f : ℕ → ℝ) :
    (((m + 1) % c : ℕ) : ℝ) * f ((m + 1) / c + 1) +
        ((c - (m + 1) % c : ℕ) : ℝ) * f ((m + 1) / c) =
      ((m % c : ℕ) : ℝ) * f (m / c + 1) + ((c - m % c : ℕ) : ℝ) * f (m / c) +
        (f (m / c + 1) - f (m / c)) := by
  let q := m / c
  let r := m % c
  have hr_lt : r < c := Nat.mod_lt m hc
  have hdiv : c * q + r = m := Nat.div_add_mod m c
  by_cases hr1 : r + 1 < c
  · have hm1 : m + 1 = (r + 1) + c * q := by omega
    have hq1 : (m + 1) / c = q := by
      rw [hm1, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hr1, zero_add]
    have hmod1 : (m + 1) % c = r + 1 := by
      rw [hm1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
    have hc1 : ((c - (r + 1) : ℕ) : ℝ) = ((c - r : ℕ) : ℝ) - 1 := by
      have h : (c - (r + 1)) + 1 = c - r := by omega
      have hR : ((c - (r + 1) : ℕ) : ℝ) + 1 = ((c - r : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    have hc2 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hq1, hmod1, hc1, hc2]
    dsimp [q, r]
    ring
  · have hreq : r + 1 = c := by omega
    have hm1 : m + 1 = c * (q + 1) := by
      calc m + 1 = c * q + (r + 1) := by omega
        _ = c * q + c := by rw [hreq]
        _ = c * (q + 1) := by ring
    have hq1 : (m + 1) / c = q + 1 := by rw [hm1, Nat.mul_div_right _ hc]
    have hmod1 : (m + 1) % c = 0 := by rw [hm1, Nat.mul_mod_right]
    have hsub1 : c - r = 1 := by omega
    have hc_eq : (c : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hreq.symm
    rw [hq1, hmod1, Nat.sub_zero, show m % c = r from rfl, hsub1]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hc_eq]
    dsimp [q]
    ring

/-- **Remark 4, boundary $m$-recurrence** (`\label{Rem4}`, `main.tex:1123-1125`):
for $x = 0$ or $x = n$ (with $n > 0$),
$v(x, m + 1) = v(x, m) + \frac{n - k}{n} p (1 - p)^{\lfloor m / n \rfloor}$. -/
theorem rem4_symCondValue_succ_zero_or_n {n k x : ℕ} (hn : 0 < n) (a b p : ℝ)
    (hx : x = 0 ∨ x = n) (m : ℕ) :
    symCondValue n k a b p x (m + 1) =
      symCondValue n k a b p x m +
        ((n - k : ℕ) : ℝ) / n * (p * (1 - p) ^ (m / n)) := by
  rw [symCondValue_def, symCondValue_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    div_mod_succ_linear hn m (explosionProb p), explosionProb_diff]
  ring

private lemma uapTuple_of_ge_mul {n x d m : ℕ} (hx0 : 0 < x) (hxn : x < n) (hm : x * d ≤ m) :
    uapTuple n x d m =
      let r := m - x * d
      if r % n < n - x then ⟨d + r / n, 0, r / n, r % n⟩
      else ⟨d + r / n, r % n - (n - x), r / n + 1, 0⟩ := by
  have hnx : ¬ n ≤ x := not_le_of_gt hxn
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp only [uapTuple_def, hx0.ne', hnx, le_rfl, ↓reduceIte, Nat.sub_self,
      Nat.zero_mod, Nat.zero_div, add_zero]
    have h0lt : 0 < n - x := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0lt h, Nat.mul_div_right d hx0, Nat.mul_mod_right]
  · have hnot_le : ¬ m ≤ x * d := not_le_of_gt hlt
    simp [uapTuple_def, hx0.ne', hnx, hnot_le]

/-- **Remark 4, interior $m$-recurrence** (`\label{Rem4}`, `main.tex:1123-1125`):
for $0 < x < n$, $v(x, m + 1) - v(x, m)$ equals the marginal utility of the $(m + 1)$-st bomb in
the $d(x)$-UAP fill-and-switch order. -/
theorem rem4_symCondValue_succ_interior {n k x : ℕ} (hx0 : 0 < x) (hxn : x < n)
    (a b p : ℝ) (m : ℕ) :
    symCondValue n k a b p x (m + 1) =
      symCondValue n k a b p x m +
        let d := advLevel n k a b p x
        if m < x * d then pMinus n k a b x * (p * (1 - p) ^ (m / x))
        else
          let r := m - x * d
          if r % n < n - x then pPlus n k a b x * (p * (1 - p) ^ (r / n))
          else pMinus n k a b x * (p * (1 - p) ^ (d + r / n)) := by
  have hnot : ¬ (x = 0 ∨ x = n) := by omega
  have hn : 0 < n := by omega
  rw [symCondValue_def, symCondValue_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  set d := advLevel n k a b p x
  dsimp only
  by_cases hm : m < x * d
  · have hm_le : m ≤ x * d := hm.le
    have hm1_le : m + 1 ≤ x * d := hm
    have hnx : ¬ n ≤ x := not_le_of_gt hxn
    have hT0 : uapTuple n x d m = ⟨m / x, m % x, 0, 0⟩ := by
      simp [uapTuple_def, hx0.ne', hnx, hm_le]
    have hT1 : uapTuple n x d (m + 1) = ⟨(m + 1) / x, (m + 1) % x, 0, 0⟩ := by
      simp [uapTuple_def, hx0.ne', hnx, hm1_le]
    rw [hT0, hT1, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    dsimp only
    have hlin :
        ((x - (m + 1) % x : ℕ) : ℝ) * explosionProb p ((m + 1) / x) +
            (((m + 1) % x : ℕ) : ℝ) * explosionProb p ((m + 1) / x + 1) =
          ((x - m % x : ℕ) : ℝ) * explosionProb p (m / x) +
            ((m % x : ℕ) : ℝ) * explosionProb p (m / x + 1) +
            (explosionProb p (m / x + 1) - explosionProb p (m / x)) := by
      linarith [div_mod_succ_linear hx0 m (explosionProb p)]
    have hdiff : explosionProb p (m / x + 1) =
        explosionProb p (m / x) + p * (1 - p) ^ (m / x) := by
      linarith [explosionProb_diff p (m / x)]
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [hlin, hdiff]
    ring
  · have hm_ge : x * d ≤ m := Nat.le_of_not_lt hm
    have hm1_ge : x * d ≤ m + 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      uapTuple_of_ge_mul hx0 hxn hm_ge, uapTuple_of_ge_mul hx0 hxn hm1_ge]
    let r := m - x * d
    have hr1 : m + 1 - x * d = r + 1 := by omega
    rw [show m - x * d = r from rfl, hr1]
    dsimp only
    set q := r / n
    set rem := r % n
    have hrem_lt : rem < n := Nat.mod_lt r hn
    have hdiv : n * q + rem = r := Nat.div_add_mod r n
    by_cases hrem_nx : rem < n - x
    · simp only [hrem_nx, ↓reduceIte]
      by_cases hrem1_nx : rem + 1 < n - x
      · have hr1_lt : rem + 1 < n := by omega
        have hrr : r + 1 = (rem + 1) + n * q := by omega
        have hq1 : (r + 1) / n = q := by
          rw [hrr, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr1_lt, zero_add]
        have hmod1 : (r + 1) % n = rem + 1 := by
          rw [hrr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
        rw [hq1, hmod1]
        simp only [hrem1_nx, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
        have hc1 : ((n - x - (rem + 1) : ℕ) : ℝ) = ((n - x - rem : ℕ) : ℝ) - 1 := by
          have h : (n - x - (rem + 1)) + 1 = n - x - rem := by omega
          have hR : ((n - x - (rem + 1) : ℕ) : ℝ) + 1 = ((n - x - rem : ℕ) : ℝ) := by
            exact_mod_cast h
          linarith
        have hc2 : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; ring
        have hdiff : explosionProb p (q + 1) = explosionProb p q + p * (1 - p) ^ q := by
          linarith [explosionProb_diff p q]
        rw [hc1, hc2, hdiff]
        ring
      · have hrem_eq : rem + 1 = n - x := by omega
        have hr1_lt : rem + 1 < n := by omega
        have hrr : r + 1 = (rem + 1) + n * q := by omega
        have hq1 : (r + 1) / n = q := by
          rw [hrr, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr1_lt, zero_add]
        have hmod1 : (r + 1) % n = n - x := by
          rw [hrr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt, hrem_eq]
        rw [hq1, hmod1]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.sub_zero, Nat.cast_zero,
          zero_mul, add_zero]
        have hsub1 : n - x - rem = 1 := by omega
        have hnx_cast : ((n - x : ℕ) : ℝ) = (rem : ℝ) + 1 := by exact_mod_cast hrem_eq.symm
        have hdiff : explosionProb p (q + 1) = explosionProb p q + p * (1 - p) ^ q := by
          linarith [explosionProb_diff p q]
        rw [hsub1, Nat.cast_one, one_mul, hnx_cast, hdiff]
        ring
    · simp only [hrem_nx, ↓reduceIte]
      have hrem_ge : n - x ≤ rem := Nat.le_of_not_lt hrem_nx
      by_cases hr1_lt : rem + 1 < n
      · have hrr : r + 1 = (rem + 1) + n * q := by omega
        have hq1 : (r + 1) / n = q := by
          rw [hrr, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr1_lt, zero_add]
        have hmod1 : (r + 1) % n = rem + 1 := by
          rw [hrr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
        have hnlt : ¬ rem + 1 < n - x := by omega
        rw [hq1, hmod1]
        simp only [hnlt, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
        have he_succ : rem + 1 - (n - x) = (rem - (n - x)) + 1 := by omega
        have hc1 : ((x - ((rem - (n - x)) + 1) : ℕ) : ℝ) =
            ((x - (rem - (n - x)) : ℕ) : ℝ) - 1 := by
          have h : (x - ((rem - (n - x)) + 1)) + 1 = x - (rem - (n - x)) := by omega
          have hR : ((x - ((rem - (n - x)) + 1) : ℕ) : ℝ) + 1 =
              ((x - (rem - (n - x)) : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        have hc2 : (((rem - (n - x)) + 1 : ℕ) : ℝ) = ((rem - (n - x) : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have hdiff : explosionProb p (d + q + 1) =
            explosionProb p (d + q) + p * (1 - p) ^ (d + q) := by
          linarith [explosionProb_diff p (d + q)]
        rw [he_succ, hc1, hc2, hdiff]
        ring
      · have hrem_eq : rem + 1 = n := by omega
        have hrr : r + 1 = n * (q + 1) := by
          calc r + 1 = n * q + (rem + 1) := by omega
            _ = n * q + n := by rw [hrem_eq]
            _ = n * (q + 1) := by ring
        have hq1 : (r + 1) / n = q + 1 := by rw [hrr, Nat.mul_div_right _ hn]
        have hmod1 : (r + 1) % n = 0 := by rw [hrr, Nat.mul_mod_right]
        have h0lt : 0 < n - x := by omega
        rw [hq1, hmod1]
        simp only [h0lt, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
        have he_old : rem - (n - x) = x - 1 := by omega
        have hx_sub : x - (x - 1) = 1 := by omega
        have hx_cast : (x : ℝ) = ((x - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show (x - 1) + 1 = x by omega).symm
        have hdiff : explosionProb p (d + q + 1) =
            explosionProb p (d + q) + p * (1 - p) ^ (d + q) := by
          linarith [explosionProb_diff p (d + q)]
        rw [he_old, hx_sub, Nat.cast_one, one_mul, show d + (q + 1) = d + q + 1 by omega,
          hx_cast, hdiff]
        ring

/-- **Remark 4, global $m$-recurrence** (`\label{Rem4}`, `main.tex:1123-1125`):
$v(m + 1) = v(m) + \sum_{x=0}^n g_{n,k}(x) (v(x, m + 1) - v(x, m))$. -/
theorem rem4_symValue_succ (n k : ℕ) (a b p : ℝ) (m : ℕ) :
    symValue n k a b p (m + 1) =
      symValue n k a b p m +
        ∑ x ∈ Finset.range (n + 1),
          poissonBinomProb n k a b x *
            (symCondValue n k a b p x (m + 1) - symCondValue n k a b p x m) := by
  rw [symValue_def, symValue_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

end AdvantageLevelLimitsAndRemark4

end Papers.arxiv_2307_01810
