module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds

/-!
# Cucker--Smale Model with Attractive--Repulsive Interaction: Velocity Preliminaries

Preliminary velocity estimates (Section 7) for the Cucker--Smale flocking model with
time-switching attractive--repulsive interaction on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`),
proved under standard Lean axioms.

## Main declarations

* **Velocity alignment bridges**:
  `cs_posAlignment_good`, `cs_negAlignment_bad`.
* **Preliminary velocity estimates**:
  `cs_good_vel_inner_bounds`, `cs_good_vel_norm_sub_le_diam`, `cs_good_vel_diam_le`,
  `cs_bad_vel_inner_bounds`, `cs_bad_vel_norm_sub_le_diam`, `cs_bad_vel_diam_ge`,
  `cs_good_vel_norm_le_stepMaxNorm`, `cs_uniform_vel_norm_bound_repaired`,
  `cs_good_vel_inner_sub_decay`, `cs_bad_vel_diam_growth`, `cs_vel_diam_le_distDiamBound`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Sections 6--7
  (`lines 716--849`):
  - Lemma 7.1 (`\label{L1cs}`, `\eqref{scalprcs}`): `cs_good_vel_inner_bounds`.
  - Lemma 7.2 (`\label{L2cs}`, `\eqref{distcs}`): `cs_good_vel_norm_sub_le_diam`.
  - Remark 7.3 (`\eqref{deccs}`): `cs_good_vel_diam_le`.
  - Lemma 7.4 (`\label{L1-1cs}`, `\eqref{scalpr-1cs}`): `cs_bad_vel_inner_bounds`.
  - Lemma 7.5 (`\label{L2-1cs}`, `\eqref{dist-1cs}`): `cs_bad_vel_norm_sub_le_diam`.
  - Remark 7.6 (`\eqref{crecs}`): `cs_bad_vel_diam_ge`.
  - Lemma 7.7 (`\label{L3cs}`, `\eqref{boundsolcs}`): `cs_good_vel_norm_le_stepMaxNorm`.
  - Lemma 7.8 (`\eqref{unifboundsolcs}`, `\eqref{mocs}`): `cs_uniform_vel_norm_bound_repaired`.
  - Proposition 7.9 (`\label{L4cs}`, `\eqref{4cs}`): `cs_good_vel_inner_sub_decay`.
  - Lemma 7.10 (`\eqref{boundgrowthcs}`): `cs_bad_vel_diam_growth`.
  - Proposition 7.11 (`\eqref{veldiambound}`, `\eqref{boundunifcs}`):
    `cs_vel_diam_le_distDiamBound`.

## Formalization Notes

* Lemma 7.8 (`\eqref{unifboundsolcs}`, `\eqref{mocs}`, lines 808--812) states the uniform velocity
  norm bound with exponent $\tilde K \sum_{p=0}^\infty (t_{2p+2} - t_{2p+1})$;
  `cs_uniform_vel_norm_bound_repaired` establishes the bound with $2 \tilde K$ (companion
  counterexample witnesses live in `CuckerSmaleCounterexamples.lean`).
* Proposition 7.9 (`\eqref{4cs}`, line 819) writes $\langle v_i(\bar t) - x_j(\bar t), v \rangle$
  on the right-hand side instead of $\langle v_i(\bar t) - v_j(\bar t), v \rangle$;
  `cs_good_vel_inner_sub_decay` proves the velocity-difference inequality.
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Velocity Alignment Bridges -/

section AlignmentBridges

variable {N d : ℕ}

/-- Along any solution `(x, v)` of the attractive--repulsive Cucker--Smale system for a switching
sequence `t`, the velocity ensemble `v` satisfies positive pairwise alignment on every attractive
interval `[t (2 * n), t (2 * n + 1)]` with communication weights `ψ ‖x i s - x j s‖`. -/
theorem cs_posAlignment_good {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {ψ : ℝ → ℝ}
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) :
    IsPosAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) v (t (2 * n)) (t (2 * n + 1)) := by
  rw [isPosAlignmentOn_iff]
  refine ⟨fun i ↦ ((isCSSolution_iff.mp hsol i).2.1).mono
    fun s hs ↦ (ht.nonneg (2 * n)).trans hs.1, fun i s hs ↦ ?_⟩
  have hd := (isCSSolution_iff.mp hsol i).2.2.2.2.2 (2 * n) s hs
  rw [csVelRHS_apply] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [switchingWeight_of_mem_good ht hs, distRate_apply, one_mul]

/-- Along any solution `(x, v)` of the attractive--repulsive Cucker--Smale system for a switching
sequence `t`, the velocity ensemble `v` satisfies negative pairwise alignment on every repulsive
interval `[t (2 * n + 1), t (2 * n + 2)]` with communication weights `ψ ‖x i s - x j s‖`. -/
theorem cs_negAlignment_bad {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {ψ : ℝ → ℝ}
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) :
    IsNegAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) v (t (2 * n + 1)) (t (2 * n + 2)) := by
  rw [isNegAlignmentOn_iff]
  refine ⟨fun i ↦ ((isCSSolution_iff.mp hsol i).2.1).mono
    fun s hs ↦ (ht.nonneg (2 * n + 1)).trans hs.1, fun i s hs ↦ ?_⟩
  have hd := (isCSSolution_iff.mp hsol i).2.2.2.2.2 (2 * n + 1) s hs
  rw [csVelRHS_apply] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩, distRate_apply]
  congr 1
  ring

private lemma cs_weight_bounds {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (u : ℝ) :
    0 ≤ ψ ‖x i u - x j u‖ ∧ ψ ‖x i u - x j u‖ ≤ influenceSupNorm ψ :=
  ⟨(hpos _).le, le_influenceSupNorm hbdd _⟩

/-! ### 2. Preliminary Velocity Estimates -/

/-- On every attractive interval `[t (2 * n), t (2 * n + 1)]`, each agent's directional velocity
projection `⟪v i s, u⟫` lies between the minimum and maximum of `⟪v j (t (2 * n)), u⟫` across all
agents `j`. -/
theorem cs_good_vel_inner_bounds (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (u : EuclideanSpace ℝ (Fin d)) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i : Fin N) :
    sInf (Set.range fun j : Fin N ↦ inner ℝ (v j (t (2 * n))) u) ≤ inner ℝ (v i s) u ∧
      inner ℝ (v i s) u ≤ sSup (Set.range fun j : Fin N ↦ inner ℝ (v j (t (2 * n))) u) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  have hy := cs_posAlignment_good ht hsol n
  have hw := fun k l r (_ : r ∈ Set.Ioo (t (2 * n)) (t (2 * n + 1))) ↦
    cs_weight_bounds hpos hbdd x k l r
  exact ⟨posAlignment_le_inner hN hK hy hw u
      (fun j ↦ csInf_le (Set.finite_range _).bddBelow ⟨j, rfl⟩) hs i,
    posAlignment_inner_le hN hK hy hw u
      (fun j ↦ le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩) hs i⟩

/-- On every attractive interval `[t (2 * n), t (2 * n + 1)]`, the Euclidean velocity difference
`‖v i s₁ - v j s₂‖` at any two times `s₁, s₂` is bounded above by `ensembleDiam v (t (2 * n))`. -/
theorem cs_good_vel_norm_sub_le_diam (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (t (2 * n)) (t (2 * n + 1)))
    (hs₂ : s₂ ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i j : Fin N) :
    ‖v i s₁ - v j s₂‖ ≤ ensembleDiam v (t (2 * n)) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  simpa using posAlignment_norm_sub_le hN hK (cs_posAlignment_good ht hsol n)
    (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r) hs₁ hs₂ i j

/-- Over every attractive interval `[t (2 * n), t (2 * n + 1)]`, the velocity diameter is
nonincreasing: `ensembleDiam v (t (2 * n + 1)) ≤ ensembleDiam v (t (2 * n))`. -/
theorem cs_good_vel_diam_le (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) :
    ensembleDiam v (t (2 * n + 1)) ≤ ensembleDiam v (t (2 * n)) := by
  have hmem : t (2 * n + 1) ∈ Set.Icc (t (2 * n)) (t (2 * n + 1)) :=
    ⟨(ht.strictMono (by omega)).le, le_rfl⟩
  exact (ensembleDiam_le_iff (ensembleDiam_nonneg v (t (2 * n)))).mpr fun i j ↦
    cs_good_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hmem hmem i j

/-- On every repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, each agent's directional velocity
projection `⟪v i s, u⟫` lies between the minimum and maximum of `⟪v j (t (2 * n + 2)), u⟫` across
all agents `j`. -/
theorem cs_bad_vel_inner_bounds (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (u : EuclideanSpace ℝ (Fin d)) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) (i : Fin N) :
    sInf (Set.range fun j : Fin N ↦ inner ℝ (v j (t (2 * n + 2))) u) ≤ inner ℝ (v i s) u ∧
      inner ℝ (v i s) u ≤ sSup (Set.range fun j : Fin N ↦ inner ℝ (v j (t (2 * n + 2))) u) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  have hy := cs_negAlignment_bad ht hsol n
  have hw := fun k l r (_ : r ∈ Set.Ioo (t (2 * n + 1)) (t (2 * n + 2))) ↦
    cs_weight_bounds hpos hbdd x k l r
  exact ⟨negAlignment_le_inner hN hK hy hw u
      (fun j ↦ csInf_le (Set.finite_range _).bddBelow ⟨j, rfl⟩) hs i,
    negAlignment_inner_le hN hK hy hw u
      (fun j ↦ le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩) hs i⟩

/-- On every repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, the Euclidean velocity difference
`‖v i s₁ - v j s₂‖` at any two times `s₁, s₂` is bounded above by
`ensembleDiam v (t (2 * n + 2))`. -/
theorem cs_bad_vel_norm_sub_le_diam (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)))
    (hs₂ : s₂ ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) (i j : Fin N) :
    ‖v i s₁ - v j s₂‖ ≤ ensembleDiam v (t (2 * n + 2)) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  simpa using negAlignment_norm_sub_le hN hK (cs_negAlignment_bad ht hsol n)
    (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r) hs₁ hs₂ i j

/-- Over every repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, the velocity diameter is
nondecreasing: `ensembleDiam v (t (2 * n + 1)) ≤ ensembleDiam v (t (2 * n + 2))`. -/
theorem cs_bad_vel_diam_ge (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) :
    ensembleDiam v (t (2 * n + 1)) ≤ ensembleDiam v (t (2 * n + 2)) := by
  have hmem : t (2 * n + 1) ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)) :=
    ⟨le_rfl, (ht.strictMono (by omega)).le⟩
  exact (ensembleDiam_le_iff (ensembleDiam_nonneg v (t (2 * n + 2)))).mpr fun i j ↦
    cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hmem hmem i j

/-- On every attractive interval `[t (2 * n), t (2 * n + 1)]`, each agent's velocity norm `‖v i s‖`
is bounded above by `hkStepMaxNorm v t (2 * n)`. -/
theorem cs_good_vel_norm_le_stepMaxNorm (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i : Fin N) :
    ‖v i s‖ ≤ hkStepMaxNorm v t (2 * n) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  simpa using posAlignment_norm_le hN hK (cs_posAlignment_good ht hsol n)
    (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r) hs i

/-- Uniform velocity max-norm bound on `[0, ∞)`: when the repulsive interval lengths
`t (2 * p + 2) - t (2 * p + 1)` are summable, `ensembleMaxNorm v s` is bounded for all `s ≥ 0` by
`hkRadiusBound (2 * influenceSupNorm ψ) t v₀`. -/
theorem cs_uniform_vel_norm_bound_repaired (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hsum : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) {s : ℝ} (hs : 0 ≤ s) :
    ensembleMaxNorm v s ≤ hkRadiusBound (2 * influenceSupNorm ψ) t v₀ := by
  let K := influenceSupNorm ψ
  have hK : 0 ≤ K := (influenceSupNorm_pos hpos hbdd).le
  have hv0 : ensembleMaxNorm v 0 = configMaxNorm v₀ := by
    rw [← configMaxNorm_apply_eq]
    exact congrArg configMaxNorm (funext fun i ↦ (isCSSolution_iff.mp hsol i).2.2.2.1)
  have hbad_step : ∀ (p : ℕ) {u : ℝ}, u ∈ Set.Icc (t (2 * p + 1)) (t (2 * p + 2)) →
      ensembleMaxNorm v u ≤
        Real.exp ((2 * K) * (t (2 * p + 2) - t (2 * p + 1))) * ensembleMaxNorm v (t (2 * p)) := by
    intro p u hu
    have h1 : ensembleMaxNorm v u ≤
        Real.exp (2 * K * (t (2 * p + 2) - t (2 * p + 1))) *
          ensembleMaxNorm v (t (2 * p + 1)) := by
      rw [ensembleMaxNorm_le_iff (mul_nonneg (Real.exp_nonneg _) (ensembleMaxNorm_nonneg _ _))]
      intro i
      simpa using negAlignment_norm_le_exp_two hN hK (cs_negAlignment_bad ht hsol p)
        (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r) hu i
    have h2 : ensembleMaxNorm v (t (2 * p + 1)) ≤ ensembleMaxNorm v (t (2 * p)) := by
      rw [ensembleMaxNorm_le_iff (ensembleMaxNorm_nonneg _ _)]
      intro i
      simpa using cs_good_vel_norm_le_stepMaxNorm hN hpos hbdd ht hsol p
        ⟨(ht.strictMono (by omega)).le, le_rfl⟩ i
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
  have heven : ∀ n : ℕ, ensembleMaxNorm v (t (2 * n)) ≤
      Real.exp ((2 * K) * ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) *
        ensembleMaxNorm v 0 := by
    intro n
    induction n with
    | zero => simp [ht.zero]
    | succ n ih =>
      have hstep := hbad_step n ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      calc ensembleMaxNorm v (t (2 * (n + 1)))
        _ ≤ Real.exp ((2 * K) * (t (2 * n + 2) - t (2 * n + 1))) *
              (Real.exp ((2 * K) * ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) *
                ensembleMaxNorm v 0) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))
        _ = Real.exp ((2 * K) * ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1))) *
              ensembleMaxNorm v 0 := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
          congr 2
          ring
  have hle_bound : ∀ m : ℕ,
      Real.exp ((2 * K) * ∑ p ∈ Finset.range m, (t (2 * p + 2) - t (2 * p + 1))) *
          ensembleMaxNorm v 0 ≤
        hkRadiusBound (2 * K) t v₀ := by
    intro m
    rw [hkRadiusBound_def, ← configMaxNorm_def, ← hv0]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ensembleMaxNorm_nonneg _ _)
    exact mul_le_mul_of_nonneg_left
      (hsum.sum_le_tsum (Finset.range m) fun p _ ↦ (ht.bad_pos p).le) (by positivity)
  obtain ⟨n, htn, hs_lt⟩ := ht.exists_mem_Ico_even hs
  rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
  · have hgood : ensembleMaxNorm v s ≤ ensembleMaxNorm v (t (2 * n)) := by
      rw [ensembleMaxNorm_le_iff (ensembleMaxNorm_nonneg _ _)]
      intro i
      simpa using cs_good_vel_norm_le_stepMaxNorm hN hpos hbdd ht hsol n ⟨htn, hs_good⟩ i
    exact (hgood.trans (heven n)).trans (hle_bound n)
  · have hbad := hbad_step n ⟨hs_bad.le, hs_lt.le⟩
    have hcomb : ensembleMaxNorm v s ≤
        Real.exp ((2 * K) * ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1))) *
          ensembleMaxNorm v 0 := by
      calc ensembleMaxNorm v s
        _ ≤ Real.exp ((2 * K) * (t (2 * n + 2) - t (2 * n + 1))) *
              (Real.exp ((2 * K) * ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) *
                ensembleMaxNorm v 0) :=
          hbad.trans (mul_le_mul_of_nonneg_left (heven n) (Real.exp_nonneg _))
        _ = Real.exp ((2 * K) * ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1))) *
              ensembleMaxNorm v 0 := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
          congr 2
          ring
    exact hcomb.trans (hle_bound (n + 1))

/-- On every attractive interval `[t (2 * n), t (2 * n + 1)]`, for any unit vector `u` and ordered
times `t (2 * n) ≤ s₁ ≤ s₂ ≤ t (2 * n + 1)`, the directional velocity difference
`⟪v i s₂ - v j s₂, u⟫` decays exponentially toward `ensembleDiam v (t (2 * n))` at rate
`influenceSupNorm ψ`. -/
theorem cs_good_vel_inner_sub_decay (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (n : ℕ)
    {s₁ s₂ : ℝ} (hs₁ : t (2 * n) ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t (2 * n + 1)) (i j : Fin N) :
    inner ℝ (v i s₂ - v j s₂) u ≤
      Real.exp (-influenceSupNorm ψ * (s₂ - s₁)) * inner ℝ (v i s₁ - v j s₁) u +
        (1 - Real.exp (-influenceSupNorm ψ * (s₂ - s₁))) * ensembleDiam v (t (2 * n)) := by
  have hK : 0 ≤ influenceSupNorm ψ := (influenceSupNorm_pos hpos hbdd).le
  simpa using posAlignment_inner_sub_le hN hK (cs_posAlignment_good ht hsol n)
    (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r) hu hs₁ hs₁₂ hs₂ i j

/-- Repulsive-interval velocity diameter growth bound: when
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`, the velocity diameter over
`[t (2 * n + 1), t (2 * n + 2)]` grows by at most `badGrowthFactor (influenceSupNorm ψ) t n`. -/
theorem cs_bad_vel_diam_growth (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {n : ℕ}
    (htn : t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) :
    ensembleDiam v (t (2 * n + 2)) ≤
      badGrowthFactor (influenceSupNorm ψ) t n * ensembleDiam v (t (2 * n + 1)) := by
  have hK : 0 < influenceSupNorm ψ := influenceSupNorm_pos hpos hbdd
  rw [badGrowthFactor_def]
  simpa using negAlignment_diam_growth hN (ht.strictMono (by omega)).le hK htn
    (cs_negAlignment_bad ht hsol n) (fun k l r _ ↦ cs_weight_bounds hpos hbdd x k l r)

/-- Uniform velocity diameter bound on `[0, ∞)`: when every repulsive interval satisfies
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ` and
`Real.log (badGrowthFactor (influenceSupNorm ψ) t p)` is summable, `ensembleDiam v s` is bounded
above by `distDiamBound (influenceSupNorm ψ) t v₀` for all `s ≥ 0`. -/
theorem cs_vel_diam_le_distDiamBound (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) {s : ℝ} (hs : 0 ≤ s) :
    ensembleDiam v s ≤ distDiamBound (influenceSupNorm ψ) t v₀ := by
  let K := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hv0 : ensembleDiam v 0 = configDiam v₀ := by
    rw [← configDiam_apply_eq]
    exact congrArg configDiam (funext fun i ↦ (isCSSolution_iff.mp hsol i).2.2.2.1)
  have heven : ∀ n : ℕ, ensembleDiam v (t (2 * n)) ≤
      Real.exp (∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) * ensembleDiam v 0 := by
    intro n
    induction n with
    | zero => simp [ht.zero]
    | succ n ih =>
      have hB_pos : 0 < badGrowthFactor K t n := badGrowthFactor_pos hK ht (htn n)
      have hstep : ensembleDiam v (t (2 * (n + 1))) ≤
          badGrowthFactor K t n * ensembleDiam v (t (2 * n)) :=
        (cs_bad_vel_diam_growth hN hpos hbdd ht (htn n) hsol).trans
          (mul_le_mul_of_nonneg_left (cs_good_vel_diam_le hN hpos hbdd ht hsol n) hB_pos.le)
      calc ensembleDiam v (t (2 * (n + 1)))
        _ ≤ badGrowthFactor K t n *
              (Real.exp (∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) *
                ensembleDiam v 0) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih hB_pos.le)
        _ = Real.exp (∑ p ∈ Finset.range (n + 1), Real.log (badGrowthFactor K t p)) *
              ensembleDiam v 0 := by
          rw [← Real.exp_log hB_pos, ← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
  have hle_bound : ∀ m : ℕ,
      Real.exp (∑ p ∈ Finset.range m, Real.log (badGrowthFactor K t p)) * ensembleDiam v 0 ≤
        distDiamBound K t v₀ := by
    intro m
    rw [distDiamBound_def, ← configDiam_def, ← hv0]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ensembleDiam_nonneg _ _)
    exact hsum.sum_le_tsum (Finset.range m) fun p _ ↦
      Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs
  rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
  · have hgood : ensembleDiam v s ≤ ensembleDiam v (t (2 * n)) :=
      (ensembleDiam_le_iff (ensembleDiam_nonneg _ _)).mpr fun i j ↦
        cs_good_vel_norm_sub_le_diam hN hpos hbdd ht hsol n ⟨htn_le, hs_good⟩ ⟨htn_le, hs_good⟩ i j
    exact (hgood.trans (heven n)).trans (hle_bound n)
  · have hbad : ensembleDiam v s ≤ ensembleDiam v (t (2 * (n + 1))) :=
      (ensembleDiam_le_iff (ensembleDiam_nonneg _ _)).mpr fun i j ↦
        cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n
          ⟨hs_bad.le, hs_lt.le⟩ ⟨hs_bad.le, hs_lt.le⟩ i j
    exact (hbad.trans (heven (n + 1))).trans (hle_bound (n + 1))

end AlignmentBridges

end Papers.arxiv_2311_13238
