module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyhaneh Aghaei Saem, Ali Hamed Moosavian,
   "Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions",
   arXiv:2301.11420, https://arxiv.org/abs/2301.11420. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11420.LiebRobinson
public import Papers.arxiv_2301_11420.PauliChain
public import Papers.arxiv_2301_11420.Strips
public import Papers.arxiv_2301_11420.Trotter
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Part Error Decomposition and Theorem 1 (Section 2)

This module combines the Lieb-Robinson bound (`LiebRobinson`), Trotterization error bound
(`Trotter`), and strip factorization + BGM importance sampling (`Strips`) to prove:

* `Papers.arxiv_2301_11420.three_part_error_decomposition`: eq. (5) (`main.tex:101`),
  `‖μ̃ - μ‖ ≤ ε^{LR} + ε^{CS} + ε^{SSC}`.
* `Papers.arxiv_2301_11420.theorem_1_general`, `theorem_1_grid2D`,
  `theorem_1_grid2D_randomized`, `theorem_1_grid3D`: Theorem 1 (`main.tex:90-95`) and Algorithm 1
  correctness (`main.tex:106-138`) under standard Lean axioms.
* `Papers.arxiv_2301_11420.main_theorems_nonvacuity_witness`: unconditional non-degenerate
  2D `2 × 2` time-dependent non-commuting Hamiltonian witnessing joint satisfiability of all
  main-theorem hypotheses.
-/

public section

open Set Finset
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_11420

/-! ### Three-Part Error Decomposition and Theorem 1 (Section 2, `main.tex:90-104`) -/

section Theorem1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local derivative norm bound for a `LocalHamiltonian G` whose edge couplings have derivative
bounded by `g'` on `[0, T]`: `‖deriv (H.localTotal A L) t‖ ≤ |localEdges| * g'`. -/
private theorem localTotal_hasDerivAt_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : LocalHamiltonian G) {T g' : ℝ}
    {u' : Sym2 V → ℝ → ℝ}
    (hderiv : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hbound : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    (A : Finset V) (L : ℕ) :
    ∃ H' : ℝ → QubitOp V,
      (∀ t ∈ Icc 0 T, HasDerivAt (H.localTotal A L) (H' t) t) ∧
      (∀ t ∈ Icc 0 T, ‖H' t‖ ≤ (LocalHamiltonian.localEdges G A L).card * g') := by
  classical
  let H' : ℝ → QubitOp V := fun t ↦
    ∑ e ∈ LocalHamiltonian.localEdges G A L, (u' e t : ℂ) • embedOp e.toFinset (H.term e)
  refine ⟨H', fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hfun : H.localTotal A L = fun s ↦
        ∑ e ∈ LocalHamiltonian.localEdges G A L,
          (H.coeff e s : ℂ) • embedOp e.toFinset (H.term e) := by
      funext s
      rw [H.localTotal_eq_sum]
      exact Finset.sum_congr rfl fun e _ ↦ H.edgeOp_eq e s
    rw [hfun]
    refine HasDerivAt.fun_sum fun e he ↦ ?_
    have heG : e ∈ G.edgeFinset := (LocalHamiltonian.mem_localEdges_iff.mp he).1
    have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hderiv e heG t ht)
    exact hC.smul_const (embedOp e.toFinset (H.term e))
  · calc
      ‖H' t‖ ≤ ∑ e ∈ LocalHamiltonian.localEdges G A L,
          ‖(u' e t : ℂ) • embedOp e.toFinset (H.term e)‖ := norm_sum_le _ _
      _ ≤ ∑ _e ∈ LocalHamiltonian.localEdges G A L, g' := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heG : e ∈ G.edgeFinset := (LocalHamiltonian.mem_localEdges_iff.mp he).1
        simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_embedOp] using
          hbound e heG t ht
      _ = (LocalHamiltonian.localEdges G A L).card * g' := by simp

/-- **Three-part error decomposition (eq. (5), `main.tex:101`)**:
For any ordering `l` of `V` and any estimator `μ̃` within `εSSC` of the local-Trotterized mean
value `μ_Trot`, `‖μ̃ - μ‖ ≤ εLR + εCS + εSSC`. -/
theorem three_part_error_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g g' T εSSC : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (hT : 0 ≤ T)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {u' : Sym2 V → ℝ → ℝ}
    (hderiv : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hdbound : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1)
    (l : List V) (hl : l.Nodup) (hmem : ∀ v : V, v ∈ l)
    {μTilde : ℂ}
    (hSSC : ‖μTilde - expectationValue (zeroState V)
        (l.map (localTrotterHeisenberg H ℏ O T L N)).prod‖ ≤ εSSC) :
    ‖μTilde - H.meanValue ℏ O T‖ ≤
      (Fintype.card V : ℝ) * epsilonLR ℏ g T Δ L 1 1 +
      (Fintype.card V : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g')) +
      εSSC := by
  let A_loc : QubitOp V := (l.map fun v ↦
    star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) * H.localEvolution ℏ {v} L T).prod
  let A_trot : QubitOp V := (l.map (localTrotterHeisenberg H ℏ O T L N)).prod
  -- Part 1: Lieb-Robinson error.
  have hLR_op := global_to_local_product_error hΔ2 hΔ H hℏ hg hT hnorm hL O hO l hl hmem
  -- Part 2: Trotter classical-simulation error.
  have hCS_op : ‖A_loc - A_trot‖ ≤
      (Fintype.card V : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g')) := by
    have ha : ∀ v ∈ l, ‖star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
        H.localEvolution ℏ {v} L T‖ ≤ 1 := by
      intro v _
      have hVv : H.localEvolution ℏ {v} L T ∈ unitary (QubitOp V) := by
        rw [H.localEvolution_eq]
        exact dysonEvolution_mem_unitary ℏ (H.continuous_localTotal {v} L)
          (H.isSelfAdjoint_localTotal {v} L) T
      rw [CStarRing.norm_mul_mem_unitary _ hVv,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hVv), norm_embedSingle]
      exact hO v
    have hb : ∀ v ∈ l, ‖localTrotterHeisenberg H ℏ O T L N v‖ ≤ 1 := fun v _ ↦ by
      rw [norm_localTrotterHeisenberg_le]; exact hO v
    have htel := norm_list_prod_sub_le l
      (fun v ↦ star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) * H.localEvolution ℏ {v} L T)
      (localTrotterHeisenberg H ℏ O T L N) ha hb
    have hpt : ∀ v ∈ l,
        ‖star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) * H.localEvolution ℏ {v} L T -
            localTrotterHeisenberg H ℏ O T L N v‖ ≤
          T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g') := by
      intro v _
      obtain ⟨H', hH'd, hH'b⟩ := localTotal_hasDerivAt_bound H hderiv hdbound {v} L
      have hM' : ∀ t ∈ Icc 0 T, ‖H' t‖ ≤ (G.edgeFinset.card : ℝ) * g' := by
        intro t ht
        refine (hH'b t ht).trans ?_
        have hsub : (LocalHamiltonian.localEdges G {v} L).card ≤ G.edgeFinset.card :=
          Finset.card_le_card fun e he ↦ (LocalHamiltonian.mem_localEdges_iff.mp he).1
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hg'
      have ht2 := theorem_2_sharp hℏ hT hN
        (H.continuous_localTotal {v} L) (H.isSelfAdjoint_localTotal {v} L) hH'd hM'
        (embedSingle v (O v))
      rw [norm_sub_rev, ← H.localEvolution_eq ℏ {v} L T,
        ← localTrotterHeisenberg_eq H ℏ O T L N v] at ht2
      have hOv : ‖embedSingle v (O v)‖ ≤ 1 := by rw [norm_embedSingle]; exact hO v
      refine ht2.trans ?_
      calc
        T ^ 2 / ((N : ℝ) * ℏ) * ‖embedSingle v (O v)‖ * ((G.edgeFinset.card : ℝ) * g')
          ≤ T ^ 2 / ((N : ℝ) * ℏ) * 1 * ((G.edgeFinset.card : ℝ) * g') := by gcongr
        _ = T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g') := by ring
    have hsum_le :
        (l.map fun v ↦ ‖star (H.localEvolution ℏ {v} L T) * embedSingle v (O v) *
            H.localEvolution ℏ {v} L T - localTrotterHeisenberg H ℏ O T L N v‖).sum ≤
          (l.length : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g')) := by
      have hconst : (l.length : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g')) =
          (l.map fun _ ↦ T ^ 2 / ((N : ℝ) * ℏ) * ((G.edgeFinset.card : ℝ) * g')).sum := by
        simp [List.sum_replicate, nsmul_eq_mul]
      rw [hconst]
      clear hconst htel ha hb hl hmem hSSC hLR_op A_loc A_trot
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hpt v (by simp)) (ih fun w hw ↦ hpt w (List.mem_cons_of_mem _ hw))
    have hlen : l.length = Fintype.card V := by
      have hto : l.toFinset = Finset.univ := by ext v; simp [hmem v]
      rw [← List.toFinset_card_of_nodup hl, hto, Finset.card_univ]
    rw [hlen] at hsum_le
    exact htel.trans hsum_le
  -- Combine all three parts via the triangle inequality.
  have h1 : ‖expectationValue (zeroState V) A_trot - H.meanValue ℏ O T‖ ≤
      ‖A_trot - star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T‖ := by
    rw [H.meanValue_eq]
    exact norm_expectationValue_sub_le (norm_zeroState V) _ _
  have h2 : ‖A_trot - star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T‖ ≤
      ‖star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T - A_loc‖ +
        ‖A_loc - A_trot‖ := by
    rw [norm_sub_rev]
    calc
      ‖star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T - A_trot‖
        = ‖(star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T - A_loc) +
            (A_loc - A_trot)‖ := by congr 1; abel
      _ ≤ ‖star (H.globalEvolution ℏ T) * tensorObservable O * H.globalEvolution ℏ T - A_loc‖ +
            ‖A_loc - A_trot‖ := norm_add_le _ _
  have htri : ‖μTilde - H.meanValue ℏ O T‖ ≤
      ‖μTilde - expectationValue (zeroState V) A_trot‖ +
        ‖expectationValue (zeroState V) A_trot - H.meanValue ℏ O T‖ := by
    calc
      ‖μTilde - H.meanValue ℏ O T‖
        = ‖(μTilde - expectationValue (zeroState V) A_trot) +
            (expectationValue (zeroState V) A_trot - H.meanValue ℏ O T)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  linarith [htri, h1, h2, hLR_op, hCS_op, hSSC]

/-- Elementary explicit choice of lightcone radius `L ≥ 1` making
`n * epsilonLR ℏ g T Δ L 1 1 ≤ ε` (`L = O(T + log(n / ε))`). -/
theorem exists_lightcone_radius {ℏ g T ε : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hT : 0 ≤ T)
    (hε : 0 < ε) {Δ n : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ L : ℕ, 1 ≤ L ∧ (n : ℝ) * epsilonLR ℏ g T Δ L 1 1 ≤ ε := by
  set C : ℝ := 4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / ℏ
  have hC_nn : 0 ≤ C := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have : (0 : ℝ) ≤ (Δ : ℝ) - 1 := by linarith
    positivity
  -- Pick `L ≥ max (⌈2 C⌉ + 1) (⌈n / ε⌉ + 1)` so `C / L ≤ 1/2` and `(1/2)^L ≤ 1/L ≤ ε / n`.
  let L : ℕ := max (Nat.ceil (2 * C) + 1) (Nat.ceil ((n : ℝ) / ε) + 1)
  have hL1 : 1 ≤ L := by omega
  have hL_ge_2C : 2 * C ≤ (L : ℝ) := by
    have h1 : Nat.ceil (2 * C) ≤ L := le_trans (Nat.le_succ _) (le_max_left _ _)
    exact (Nat.le_ceil (2 * C)).trans (by exact_mod_cast h1)
  have hL_ge_n : (n : ℝ) / ε ≤ (L : ℝ) := by
    have h1 : Nat.ceil ((n : ℝ) / ε) ≤ L := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil ((n : ℝ) / ε)).trans (by exact_mod_cast h1)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have hbase_le : C / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hpow_le : (1 / 2 : ℝ) ^ L ≤ 1 / (L : ℝ) := by
    have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by
      have : L ≤ 2 ^ L := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    rw [one_div_pow]
    exact one_div_le_one_div_of_le hLpos h2L
  have hsqrt_le : Real.sqrt (2 / (Real.pi * (L : ℝ))) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    rw [div_le_one (by positivity)]
    nlinarith
  refine ⟨L, hL1, ?_⟩
  have hrew : 4 * Real.exp 1 * g * ((Δ : ℝ) - 1) * T / (ℏ * (L : ℝ)) = C / (L : ℝ) := by
    simp only [C]; ring
  calc
    (n : ℝ) * epsilonLR ℏ g T Δ L 1 1
      = (n : ℝ) * (Real.sqrt (2 / (Real.pi * (L : ℝ))) * (C / (L : ℝ)) ^ L) := by
        rw [epsilonLR_one_one, hrew]
    _ ≤ (n : ℝ) * (1 * (1 / 2 : ℝ) ^ L) := by
        have hpow : (C / (L : ℝ)) ^ L ≤ (1 / 2 : ℝ) ^ L :=
          pow_le_pow_left₀ (by positivity) hbase_le L
        gcongr
    _ ≤ (n : ℝ) * (1 / (L : ℝ)) := by rw [one_mul]; gcongr
    _ ≤ ε := by
        rw [mul_one_div, div_le_iff₀ hLpos]
        have hmul := (div_le_iff₀ hε).mp hL_ge_n
        linarith

/-- Elementary explicit choice of Trotter step count `N ≥ 1` making the classical simulation
error at most `ε`. -/
theorem exists_trotter_steps {ℏ T M ε : ℝ} (hℏ : 0 < ℏ) (hε : 0 < ε) (n : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ (n : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * M) ≤ ε := by
  let N : ℕ := Nat.ceil ((n : ℝ) * T ^ 2 * M / (ℏ * ε)) + 1
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge : (n : ℝ) * T ^ 2 * M / (ℏ * ε) ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((n : ℝ) * T ^ 2 * M / (ℏ * ε)) ≤ N := Nat.le_succ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  refine ⟨N, hN1, ?_⟩
  have h1 := (div_le_iff₀ (by positivity : 0 < ℏ * ε)).mp hN_ge
  have hrew : (n : ℝ) * (T ^ 2 / ((N : ℝ) * ℏ) * M) = (n : ℝ) * T ^ 2 * M / ((N : ℝ) * ℏ) := by
    ring
  rw [hrew, div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 1 (general bounded-degree lattice, `main.tex:90-95`)**:
For any bounded-norm `C¹` geometrically 2-local time-dependent Hermitian Hamiltonian on a finite
graph `G` of maximum degree at most `Δ ≥ 2`, any tensor-product observable `O = ⨂_v O_v` with
`‖O_v‖ ≤ 1`, and any additive error `δ > 0`, there exist explicit lightcone radius `L ≥ 1` and
Trotter step count `N ≥ 1` such that the local Trotterized estimator approximates `μ` within `δ`. -/
theorem theorem_1_general {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (H : LocalHamiltonian G) {ℏ g g' T δ : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (hT : 0 ≤ T) (hδ : 0 < δ)
    (hnorm : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {u' : Sym2 V → ℝ → ℝ}
    (hderiv : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hdbound : ∀ e ∈ G.edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    (O : V → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1) :
    ∃ L N : ℕ, 1 ≤ L ∧ 1 ≤ N ∧
      ‖expectationValue (zeroState V)
          ((Finset.univ : Finset V).toList.map (localTrotterHeisenberg H ℏ O T L N)).prod -
        H.meanValue ℏ O T‖ ≤ δ := by
  obtain ⟨L, hL, hLR⟩ := exists_lightcone_radius hℏ hg hT (by linarith : 0 < δ / 2)
    (n := Fintype.card V) hΔ2
  obtain ⟨N, hN, hCS⟩ := exists_trotter_steps (T := T) (M := (G.edgeFinset.card : ℝ) * g')
    hℏ (by linarith : 0 < δ / 2) (Fintype.card V)
  refine ⟨L, N, hL, hN, ?_⟩
  have hdec := three_part_error_decomposition hΔ2 hΔ H hℏ hg hg' hT hnorm hderiv hdbound hL hN
    O hO (Finset.univ : Finset V).toList (Finset.nodup_toList _)
    (fun v ↦ Finset.mem_toList.mpr (Finset.mem_univ v))
    (μTilde := expectationValue (zeroState V)
      ((Finset.univ : Finset V).toList.map (localTrotterHeisenberg H ℏ O T L N)).prod)
    (εSSC := 0) (by simp)
  linarith

/-- **Theorem 1 on the 2D `m × m` lattice (Algorithm 1 deterministic strip contraction,
`main.tex:90-95, 106-134`)**:
Explicitly computes the lightcone radius `L ≥ 1` and Trotter step count `N ≥ 1` such that the
Algorithm 1 inner product `⟨⨂_j Ψ_{B_j} | ⨂_i Ψ_{A_i}⟩` of the independently constructed
`4L`-wide strip states approximates `μ = ⟨0^n | U†(T) O U(T) | 0^n⟩` within additive error `δ`. -/
theorem theorem_1_grid2D (m : ℕ) (H : LocalHamiltonian (gridGraph2D m))
    {ℏ g g' T δ : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hg' : 0 ≤ g') (hT : 0 ≤ T) (hδ : 0 < δ)
    (hnorm : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {u' : Sym2 (Fin m × Fin m) → ℝ → ℝ}
    (hderiv : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hdbound : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    (O : Fin m × Fin m → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1) :
    ∃ (L N : ℕ) (hL : 1 ≤ L), 1 ≤ N ∧
      let partA := fun w : Fin m × Fin m ↦ stripAFin m L hL w.1
      let partB := fun w : Fin m × Fin m ↦ stripBFin m L hL w.1
      let A0 : Finset (Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
      let hA : ∀ v ∈ A0, graphBall (gridGraph2D m) L {v} ⊆ partFiber partA (partA v) :=
        fun v hv ↦ graphBall_subset_stripA_2D hL (Finset.mem_filter.mp hv).2
      let hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph2D m) L {v} ⊆ partFiber partB (partB v) :=
        fun v hv ↦ graphBall_subset_stripB_2D hL
          ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
      let ΨA := tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)
      let ΨB := tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB)
      ‖⟪ΨB, ΨA⟫_ℂ - H.meanValue ℏ O T‖ ≤ δ := by
  obtain ⟨L, hL, hLR⟩ := exists_lightcone_radius hℏ hg hT (by linarith : 0 < δ / 2)
    (n := Fintype.card (Fin m × Fin m)) (Δ := 4) (by omega)
  obtain ⟨N, hN, hCS⟩ := exists_trotter_steps (T := T)
    (M := ((gridGraph2D m).edgeFinset.card : ℝ) * g')
    hℏ (by linarith : 0 < δ / 2) (Fintype.card (Fin m × Fin m))
  refine ⟨L, N, hL, hN, ?_⟩
  dsimp only
  set partA := fun w : Fin m × Fin m ↦ stripAFin m L hL w.1
  set partB := fun w : Fin m × Fin m ↦ stripBFin m L hL w.1
  set A0 : Finset (Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
  have hA : ∀ v ∈ A0, graphBall (gridGraph2D m) L {v} ⊆ partFiber partA (partA v) :=
    fun v hv ↦ graphBall_subset_stripA_2D hL (Finset.mem_filter.mp hv).2
  have hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph2D m) L {v} ⊆ partFiber partB (partB v) :=
    fun v hv ↦ graphBall_subset_stripB_2D hL
      ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
  obtain ⟨hnodup, hmem, hfac⟩ :=
    strip_factorization_identity H ℏ O T L N partA partB A0 hA hB
  have hdec := three_part_error_decomposition (Δ := 4) (by omega) (degree_gridGraph2D_le m)
    H hℏ hg hg' hT hnorm hderiv hdbound hL hN O hO _ hnodup hmem
    (μTilde := ⟪tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB),
      tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)⟫_ℂ)
    (εSSC := 0) (by rw [hfac, sub_self, norm_zero])
  linarith

/-- **Theorem 1 on the 2D `m × m` lattice with BGM strip Monte Carlo sampling
(`main.tex:90-104, 131, 138`)**:
Splits `δ = δ/3 + δ/3 + δ/3` across `ε^{LR}`, `ε^{CS}`, and `ε^{SSC}`. For any failure
probability `η > 0`, constructs explicit `L ≥ 1`, `N ≥ 1`, and sample count `S = ⌈9 / (η δ²)⌉`
such that the `S`-sample BGM strip estimator `bgmSampleMean ΨA ΨB` satisfies
`‖bgmSampleMean ΨA ΨB xs - μ‖ ≤ δ` with probability at least `1 - η` (and deterministically when
`ΨA = 0`). -/
theorem theorem_1_grid2D_randomized (m : ℕ) (H : LocalHamiltonian (gridGraph2D m))
    {ℏ g g' T δ η : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hg' : 0 ≤ g') (hT : 0 ≤ T)
    (hδ : 0 < δ) (hη : 0 < η)
    (hnorm : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {u' : Sym2 (Fin m × Fin m) → ℝ → ℝ}
    (hderiv : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hdbound : ∀ e ∈ (gridGraph2D m).edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    (O : Fin m × Fin m → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1) :
    ∃ (L N S : ℕ) (hL : 1 ≤ L), 1 ≤ N ∧ 1 ≤ S ∧
      let partA := fun w : Fin m × Fin m ↦ stripAFin m L hL w.1
      let partB := fun w : Fin m × Fin m ↦ stripBFin m L hL w.1
      let A0 : Finset (Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
      let hA : ∀ v ∈ A0, graphBall (gridGraph2D m) L {v} ⊆ partFiber partA (partA v) :=
        fun v hv ↦ graphBall_subset_stripA_2D hL (Finset.mem_filter.mp hv).2
      let hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph2D m) L {v} ⊆ partFiber partB (partB v) :=
        fun v hv ↦ graphBall_subset_stripB_2D hL
          ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
      let ΨA := tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)
      let ΨB := tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB)
      (ΨA = 0 → ∀ xs : Fin S → (Fin m × Fin m → Bool),
        ‖bgmSampleMean ΨA ΨB xs - H.meanValue ℏ O T‖ ≤ δ) ∧
      (ΨA ≠ 0 →
        1 - η ≤ ∑ xs ∈ Finset.univ.filter (fun xs : Fin S → (Fin m × Fin m → Bool) ↦
          ‖bgmSampleMean ΨA ΨB xs - H.meanValue ℏ O T‖ ≤ δ), prodBornWeight ΨA xs) := by
  classical
  obtain ⟨L, hL, hLR⟩ := exists_lightcone_radius hℏ hg hT (by linarith : 0 < δ / 3)
    (n := Fintype.card (Fin m × Fin m)) (Δ := 4) (by omega)
  obtain ⟨N, hN, hCS⟩ := exists_trotter_steps (T := T)
    (M := ((gridGraph2D m).edgeFinset.card : ℝ) * g')
    hℏ (by linarith : 0 < δ / 3) (Fintype.card (Fin m × Fin m))
  let S : ℕ := Nat.ceil (9 / (η * δ ^ 2)) + 1
  have hS1 : 1 ≤ S := by omega
  refine ⟨L, N, S, hL, hN, hS1, ?_⟩
  dsimp only
  set partA := fun w : Fin m × Fin m ↦ stripAFin m L hL w.1
  set partB := fun w : Fin m × Fin m ↦ stripBFin m L hL w.1
  set A0 : Finset (Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
  have hA : ∀ v ∈ A0, graphBall (gridGraph2D m) L {v} ⊆ partFiber partA (partA v) :=
    fun v hv ↦ graphBall_subset_stripA_2D hL (Finset.mem_filter.mp hv).2
  have hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph2D m) L {v} ⊆ partFiber partB (partB v) :=
    fun v hv ↦ graphBall_subset_stripB_2D hL
      ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
  set ΨA := tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)
  set ΨB := tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB)
  obtain ⟨hnodup, hmem, hfac⟩ :=
    strip_factorization_identity H ℏ O T L N partA partB A0 hA hB
  constructor
  · intro h0 xs
    have hmu : bgmSampleMean ΨA ΨB xs = ⟪ΨB, ΨA⟫_ℂ := by
      rw [bgmSampleMean_of_eq_zero h0, h0, inner_zero_right]
    have hdec := three_part_error_decomposition (Δ := 4) (by omega) (degree_gridGraph2D_le m)
      H hℏ hg hg' hT hnorm hderiv hdbound hL hN O hO _ hnodup hmem
      (μTilde := bgmSampleMean ΨA ΨB xs) (εSSC := 0)
      (by rw [hmu, hfac, sub_self, norm_zero])
    linarith
  · intro hA_ne
    have hΨA_le : ‖ΨA‖ ≤ 1 := norm_tensorStripState_A_le_one H ℏ O hO T L N partA A0 hA
    have hΨB_le : ‖ΨB‖ ≤ 1 := norm_tensorStripState_B_le_one H ℏ O hO T L N partB A0ᶜ hB
    have hcheb := bgmSampleMean_chebyshev hA_ne hΨA_le hΨB_le hS1 (by linarith : 0 < δ / 3)
    have hbad_le_eta : 1 / ((S : ℝ) * (δ / 3) ^ 2) ≤ η := by
      have hS_ge : 9 / (η * δ ^ 2) ≤ (S : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h1 := (div_le_iff₀ (by positivity : 0 < η * δ ^ 2)).mp hS_ge
      rw [div_le_iff₀ (by positivity)]
      linarith
    set good := Finset.univ.filter fun xs : Fin S → (Fin m × Fin m → Bool) ↦
      ‖bgmSampleMean ΨA ΨB xs - H.meanValue ℏ O T‖ ≤ δ
    set bad := Finset.univ.filter fun xs : Fin S → (Fin m × Fin m → Bool) ↦
      δ / 3 < ‖bgmSampleMean ΨA ΨB xs - ⟪ΨB, ΨA⟫_ℂ‖
    have hcompl_sub : goodᶜ ⊆ bad := by
      intro xs hxs
      rw [Finset.mem_compl] at hxs
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hxs
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle
      push Not at hle
      have hdec := three_part_error_decomposition (Δ := 4) (by omega) (degree_gridGraph2D_le m)
        H hℏ hg hg' hT hnorm hderiv hdbound hL hN O hO _ hnodup hmem (εSSC := δ / 3)
        (by rwa [← hfac])
      linarith
    have hsum_good_bad :
        (∑ xs ∈ good, prodBornWeight ΨA xs) + ∑ xs ∈ goodᶜ, prodBornWeight ΨA xs = 1 := by
      rw [Finset.sum_add_sum_compl, sum_prodBornWeight hA_ne S]
    have hcompl_le : ∑ xs ∈ goodᶜ, prodBornWeight ΨA xs ≤ η :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcompl_sub
        fun xs _ _ ↦ prodBornWeight_nonneg ΨA xs).trans (hcheb.trans hbad_le_eta)
    linarith

/-- **Theorem 1 on the 3D `m × m × m` cubic lattice (`main.tex:70, 87, 90-95, 138`)**:
Constructs `L ≥ 1` and `N ≥ 1` such that the 3D slab-factorized inner product approximates `μ`
within additive error `δ`. -/
theorem theorem_1_grid3D (m : ℕ) (H : LocalHamiltonian (gridGraph3D m))
    {ℏ g g' T δ : ℝ} (hℏ : 0 < ℏ) (hg : 0 ≤ g) (hg' : 0 ≤ g') (hT : 0 ≤ T) (hδ : 0 < δ)
    (hnorm : ∀ e ∈ (gridGraph3D m).edgeFinset, ∀ t ∈ Icc 0 T, ‖H.edgeOp e t‖ ≤ g)
    {u' : Sym2 (Fin m × Fin m × Fin m) → ℝ → ℝ}
    (hderiv : ∀ e ∈ (gridGraph3D m).edgeFinset, ∀ t ∈ Icc 0 T, HasDerivAt (H.coeff e) (u' e t) t)
    (hdbound : ∀ e ∈ (gridGraph3D m).edgeFinset, ∀ t ∈ Icc 0 T, |u' e t| * ‖H.term e‖ ≤ g')
    (O : Fin m × Fin m × Fin m → SingleQubitOp) (hO : ∀ v, ‖O v‖ ≤ 1) :
    ∃ (L N : ℕ) (hL : 1 ≤ L), 1 ≤ N ∧
      let partA := fun w : Fin m × Fin m × Fin m ↦ stripAFin m L hL w.1
      let partB := fun w : Fin m × Fin m × Fin m ↦ stripBFin m L hL w.1
      let A0 : Finset (Fin m × Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
      let hA : ∀ v ∈ A0, graphBall (gridGraph3D m) L {v} ⊆ partFiber partA (partA v) :=
        fun v hv ↦ graphBall_subset_stripA_3D hL (Finset.mem_filter.mp hv).2
      let hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph3D m) L {v} ⊆ partFiber partB (partB v) :=
        fun v hv ↦ graphBall_subset_stripB_3D hL
          ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
      let ΨA := tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)
      let ΨB := tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB)
      ‖⟪ΨB, ΨA⟫_ℂ - H.meanValue ℏ O T‖ ≤ δ := by
  obtain ⟨L, hL, hLR⟩ := exists_lightcone_radius hℏ hg hT (by linarith : 0 < δ / 2)
    (n := Fintype.card (Fin m × Fin m × Fin m)) (Δ := 6) (by omega)
  obtain ⟨N, hN, hCS⟩ := exists_trotter_steps (T := T)
    (M := ((gridGraph3D m).edgeFinset.card : ℝ) * g')
    hℏ (by linarith : 0 < δ / 2) (Fintype.card (Fin m × Fin m × Fin m))
  refine ⟨L, N, hL, hN, ?_⟩
  dsimp only
  set partA := fun w : Fin m × Fin m × Fin m ↦ stripAFin m L hL w.1
  set partB := fun w : Fin m × Fin m × Fin m ↦ stripBFin m L hL w.1
  set A0 : Finset (Fin m × Fin m × Fin m) := Finset.univ.filter fun w ↦ isCentralA L w.1.val
  have hA : ∀ v ∈ A0, graphBall (gridGraph3D m) L {v} ⊆ partFiber partA (partA v) :=
    fun v hv ↦ graphBall_subset_stripA_3D hL (Finset.mem_filter.mp hv).2
  have hB : ∀ v ∈ A0ᶜ, graphBall (gridGraph3D m) L {v} ⊆ partFiber partB (partB v) :=
    fun v hv ↦ graphBall_subset_stripB_3D hL
      ((not_isCentralA_iff_isCentralB L v.1.val).mp (by simpa [A0] using hv))
  obtain ⟨hnodup, hmem, hfac⟩ :=
    strip_factorization_identity H ℏ O T L N partA partB A0 hA hB
  have hdec := three_part_error_decomposition (Δ := 6) (by omega) (degree_gridGraph3D_le m)
    H hℏ hg hg' hT hnorm hderiv hdbound hL hN O hO _ hnodup hmem
    (μTilde := ⟪tensorStripState partB (stripStateB H ℏ O T L N partB A0ᶜ hB),
      tensorStripState partA (stripStateA H ℏ O T L N partA A0 hA)⟫_ℂ)
    (εSSC := 0) (by rw [hfac, sub_self, norm_zero])
  linarith

end Theorem1

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witness -/

/-- Non-degenerate 2D `2 × 2` lattice time-dependent non-commuting 2-local Hamiltonian
(`cos t` on horizontal `X ⊗ X` bonds and `sin t` on vertical `Z ⊗ Z` bonds), witnessing that
all hypotheses of `theorem_1_grid2D`, `theorem_1_grid2D_randomized`, `lieb_robinson_bound`,
and `theorem_2` are jointly inhabited on an intended-domain multi-qubit system. -/
theorem main_theorems_nonvacuity_witness :
    ∃ (H : LocalHamiltonian (gridGraph2D 2)) (u' : Sym2 (Fin 2 × Fin 2) → ℝ → ℝ)
      (O : Fin 2 × Fin 2 → SingleQubitOp),
      (∀ e ∈ (gridGraph2D 2).edgeFinset, ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ), ‖H.edgeOp e t‖ ≤ 1) ∧
      (∀ e ∈ (gridGraph2D 2).edgeFinset, ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ),
        HasDerivAt (H.coeff e) (u' e t) t) ∧
      (∀ e ∈ (gridGraph2D 2).edgeFinset, ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ),
        |u' e t| * ‖H.term e‖ ≤ 1) ∧
      (∀ v, IsSelfAdjoint (O v) ∧ ‖O v‖ = 1) ∧
      H.total 0 ≠ H.total (1 / 4 : ℝ) := by
  classical
  let isHoriz (e : Sym2 (Fin 2 × Fin 2)) : Bool :=
    e.lift ⟨fun u v ↦ decide (u.1 = v.1), fun u v ↦ by simp [eq_comm]⟩
  let coeffFn (e : Sym2 (Fin 2 × Fin 2)) (t : ℝ) : ℝ :=
    if isHoriz e then Real.cos t else Real.sin t
  let derivFn (e : Sym2 (Fin 2 × Fin 2)) (t : ℝ) : ℝ :=
    if isHoriz e then -Real.sin t else Real.cos t
  let termFn (e : Sym2 (Fin 2 × Fin 2)) : QubitOp e.toFinset :=
    tensorObservable fun _ : e.toFinset ↦ if isHoriz e then pauliX else pauliZ
  have hterm_sa (e : Sym2 (Fin 2 × Fin 2)) : IsSelfAdjoint (termFn e) := by
    refine isSelfAdjoint_tensorObservable fun _ ↦ ?_
    split_ifs
    · exact pauliX_isSelfAdjoint
    · exact pauliZ_isSelfAdjoint
  have hterm_norm (e : Sym2 (Fin 2 × Fin 2)) : ‖termFn e‖ ≤ 1 := by
    obtain ⟨l, hl, hmem⟩ := Finset.exists_list_nodup_eq (Finset.univ : Finset e.toFinset)
    have hmem' : ∀ w : e.toFinset, w ∈ l := fun w ↦
      List.mem_toFinset.mp (by rw [hmem]; exact Finset.mem_univ w)
    dsimp only [termFn]
    rw [tensorObservable_eq_list_prod _ l hl hmem']
    clear hmem hmem' hl
    induction l with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.prod_cons]
      have hw : ‖embedSingle w (if isHoriz e then pauliX else pauliZ)‖ ≤ 1 := by
        rw [norm_embedSingle]; split_ifs <;> simp [norm_pauliX, norm_pauliZ]
      calc ‖_ * _‖ ≤ ‖_‖ * ‖_‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hw ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  let H : LocalHamiltonian (gridGraph2D 2) :=
    { coeff := coeffFn
      term := termFn
      hermitian := fun e _ ↦ hterm_sa e
      continuous_coeff := fun e _ ↦ by
        simp only [coeffFn]; split_ifs
        · exact Real.continuous_cos
        · exact Real.continuous_sin }
  let O : Fin 2 × Fin 2 → SingleQubitOp := fun v ↦ if v.1 = v.2 then pauliZ else pauliX
  refine ⟨H, derivFn, O, ?_, ?_, ?_, ?_, ?_⟩
  · intro e _ t _
    rw [H.norm_edgeOp]
    have hc : |coeffFn e t| ≤ 1 := by
      simp only [coeffFn]; split_ifs
      · exact Real.abs_cos_le_one t
      · exact Real.abs_sin_le_one t
    calc |coeffFn e t| * ‖termFn e‖ ≤ 1 * 1 :=
          mul_le_mul hc (hterm_norm e) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro e _ t _
    simp only [H, coeffFn, derivFn]; split_ifs
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  · intro e _ t _
    simp only [H, derivFn]
    have hd : |if isHoriz e then -Real.sin t else Real.cos t| ≤ 1 := by
      split_ifs
      · rw [abs_neg]; exact Real.abs_sin_le_one t
      · exact Real.abs_cos_le_one t
    calc |if isHoriz e then -Real.sin t else Real.cos t| * ‖termFn e‖ ≤ 1 * 1 :=
          mul_le_mul hd (hterm_norm e) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro v
    simp only [O]; split_ifs
    · exact ⟨pauliZ_isSelfAdjoint, norm_pauliZ⟩
    · exact ⟨pauliX_isSelfAdjoint, norm_pauliX⟩
  · -- Verify `H.total 0 ≠ H.total (1 / 4)` by evaluating the diagonal entry at `|0000⟩`!
    intro heq
    have hdiag := congrArg (fun M : QubitOp (Fin 2 × Fin 2) ↦ expectationValue (zeroState _) M) heq
    -- Action of any single-qubit operator on `|0000⟩` via `toMatrix_embedSingle`.
    have happly (w : Fin 2 × Fin 2) (A : SingleQubitOp) (y : Fin 2 × Fin 2 → Bool) :
        (embedSingle w A (zeroState (Fin 2 × Fin 2))).ofLp y =
          if ∀ z, z ≠ w → y z = false then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A (y w) false
          else 0 := by
      have h1 := congrFun (Matrix.ofLp_toEuclideanCLM
        ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (embedSingle w A))
        (zeroState (Fin 2 × Fin 2))) y
      simp only [StarAlgEquiv.apply_symm_apply, Matrix.mulVec, dotProduct] at h1
      rw [h1, Finset.sum_eq_single (fun _ ↦ false)]
      · rw [zeroState_ofLp, ite_eq_left rfl, mul_one, toMatrix_embedSingle]
      · intro z _ hz
        rw [zeroState_ofLp, ite_eq_right hz, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hZ_ket (w : Fin 2 × Fin 2) :
        embedSingle w pauliZ (zeroState (Fin 2 × Fin 2)) = zeroState (Fin 2 × Fin 2) := by
      ext y
      rw [happly, toMatrix_pauliZ, zeroState_ofLp]
      by_cases hy : y = fun _ ↦ false
      · subst hy; simp
      · rw [ite_eq_right hy]
        by_cases h1 : ∀ z, z ≠ w → y z = false
        · have hyw : y w = true := by
            by_contra hnt
            apply hy; ext z
            by_cases hzw : z = w
            · subst hzw; cases h : y z <;> simp_all
            · exact h1 z hzw
          simp [hyw]
        · rw [ite_eq_right h1]
    have hexp_edge (e : Sym2 (Fin 2 × Fin 2)) (he : e ∈ (gridGraph2D 2).edgeFinset) (t : ℝ) :
        expectationValue (zeroState _) (H.edgeOp e t) =
          if isHoriz e then 0 else (Real.sin t : ℂ) := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (gridGraph2D 2).Adj u v := by simpa using (gridGraph2D 2).mem_edgeFinset.mp he
        have hne : u ≠ v := (gridGraph2D 2).ne_of_adj huv
        have hval (A : SingleQubitOp) :
            embedOp (s(u, v) : Sym2 (Fin 2 × Fin 2)).toFinset
              (tensorObservable fun _ : (s(u, v) : Sym2 (Fin 2 × Fin 2)).toFinset ↦ A) =
              embedSingle u A * embedSingle v A := by
          let u' : (s(u, v) : Sym2 (Fin 2 × Fin 2)).toFinset := ⟨u, by simp [Sym2.mem_toFinset]⟩
          let v' : (s(u, v) : Sym2 (Fin 2 × Fin 2)).toFinset := ⟨v, by simp [Sym2.mem_toFinset]⟩
          have hu'v' : u' ≠ v' := fun h ↦ hne (congrArg Subtype.val h)
          have h1 := tensorObservable_eq_list_prod
            (fun _ : (s(u, v) : Sym2 (Fin 2 × Fin 2)).toFinset ↦ A) [u', v']
            (by simp [hu'v']) (fun w ↦ by
              have hc : w.1 = u ∨ w.1 = v := by
                simpa only [Sym2.mem_toFinset, Sym2.mem_iff] using w.2
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rcases hc with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (Subtype.ext h))
          rw [h1]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
            embedOp_embedSingle, u', v']
        rw [H.edgeOp_eq, expectationValue_smul]
        simp only [H, coeffFn, termFn]
        rw [hval]
        have hX_inner : expectationValue (zeroState (Fin 2 × Fin 2))
            (embedSingle u pauliX * embedSingle v pauliX) = 0 := by
          rw [expectationValue_eq_inner, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, ← map_star, pauliX_isSelfAdjoint.star_eq,
            PiLp.inner_apply]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          rw [RCLike.inner_apply, happly u, happly v, toMatrix_pauliX, toMatrix_pauliX]
          by_cases hyu : y u = false
          · simp [hyu]
          · have hnot : ¬∀ z, z ≠ v → y z = false := fun h ↦ hyu (h u hne)
            rw [ite_eq_right hnot, zero_mul]
        split_ifs
        · rw [hX_inner, mul_zero]
        · rw [expectationValue_eq_inner, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, hZ_ket v, hZ_ket u, inner_self_eq_norm_sq_to_K,
            norm_zeroState]
          simp
    have hsum_exp (t : ℝ) :
        expectationValue (zeroState _) (H.total t) =
          ∑ e ∈ (gridGraph2D 2).edgeFinset, if isHoriz e then (0 : ℂ) else (Real.sin t : ℂ) := by
      rw [H.total_eq_sum, expectationValue_sum]
      exact Finset.sum_congr rfl fun e he ↦ hexp_edge e he t
    rw [hsum_exp 0, hsum_exp (1 / 4 : ℝ)] at hdiag
    have hsin0 : Real.sin 0 = 0 := Real.sin_zero
    have hL0 : (∑ e ∈ (gridGraph2D 2).edgeFinset,
        if isHoriz e then (0 : ℂ) else (Real.sin 0 : ℂ)) = 0 := by
      simp [hsin0]
    rw [hL0] at hdiag
    -- Count vertical edges on `gridGraph2D 2`: `s((0, 0), (1, 0))` is a vertical edge!
    let eVert : Sym2 (Fin 2 × Fin 2) := s(((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (0 : Fin 2)))
    have heVert_mem : eVert ∈ (gridGraph2D 2).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      exact (gridGraph2D_adj 2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have heVert_notH : isHoriz eVert = false := by decide
    have hre := congrArg Complex.re hdiag
    rw [Complex.zero_re, Complex.re_sum] at hre
    have hpos_sum : 0 < ∑ e ∈ (gridGraph2D 2).edgeFinset,
        (if isHoriz e then (0 : ℂ) else (Real.sin (1 / 4 : ℝ) : ℂ)).re := by
      have hsin_pos : 0 < Real.sin (1 / 4 : ℝ) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨eVert, heVert_mem, ?_⟩
      · split_ifs
        · simp only [Complex.zero_re, le_refl]
        · simp only [Complex.ofReal_re]; exact le_of_lt hsin_pos
      · rw [heVert_notH]; simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_re]
        exact hsin_pos
    linarith

end Papers.arxiv_2301_11420
