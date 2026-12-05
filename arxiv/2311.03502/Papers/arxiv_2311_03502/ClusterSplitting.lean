module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Papers.arxiv_2311_03502.OneDimDynamics

/-!
# Game Splitting and Multi-Cluster Stability (`\label{lem: game splitting}`, Theorem 3.13)

This module formalizes the block-decoupling lemma and multi-cluster stability theorem of
Section 3.2 of Graber, Matter, Morales, and North (`arXiv:2311.03502v1`):

1. **Cluster decomposition and rescaled time steps**:
   For a partition of `Fin n` into `m` non-empty clusters of sizes `s : Fin m → ℕ` given by an
   index equivalence `e : Fin n ≃ Σ q : Fin m, Fin (s q)`, we define the cluster slice operator
   `clusterSlice e x q`, the inverse assembly map `assembleClusters e ys`, the rescaled cluster
   time step `clusterTime t n (s q) = t * s q / n`, and the Pythagorean norm identity
   `‖x‖ ^ 2 = ∑ q : Fin m, ‖clusterSlice e x q‖ ^ 2`.
2. **Lemma 3.12**:
   - **One-step block decoupling (`discreteEquilibrium1D_eq_assembleClusters_of_separated`)**:
     whenever the assembled independent cluster updates
     `y = assembleClusters e (fun q ↦ Ẽ_{s_q}^{t_q}(clusterSlice e x q))` keep distinct clusters
     separated by at least `r`, `Ẽ_n^t(x) = y`.
   - **Neighborhood splitting and iterate decoupling (`discreteEquilibrium1D_splits_near_spreadOut`,
     `iterate_discreteEquilibrium1D_splits_near_spreadOut`)**:
     for every `x` sufficiently close to a sufficiently spread-out multi-cluster equilibrium
     `x* = assembleClusters e (fun q ↦ c q • onesVec (s q))` (`r < |c p - c q|` for `p ≠ q`),
     every iterate `(Ẽ_n^t)^[k] x` decouples into independent cluster iterates
     `assembleClusters e (fun q ↦ (Ẽ_{s_q}^{t_q})^[k] (clusterSlice e x q))`.
3. **Main Theorem 3.13 (Multi-cluster asymptotic and Lyapunov stability)**:
   Combining iterate decoupling with the single-cluster stability results of `OneDimDynamics`, we
   prove:
   - local asymptotic stability of `x*` on the affine cluster-centered slice
     `{x | x - x* ∈ multiClusterZeroMeanSubspace e}`
     (`isDiscreteLocallyAsymptoticallyStableIn_multiCluster`),
   - Lyapunov stability of `x*` on all of `EuclideanSpace ℝ (Fin n)`
     (`isDiscreteLyapunovStable_multiCluster`),
   - local exponential convergence `(Ẽ_n^t)^[k] x → clusterMeanConfig e x` on
     `EuclideanSpace ℝ (Fin n)` (`exists_tendsto_multiCluster_shifted`), and
   - an explicit two-cluster non-vacuity witness on `bumpPotential`
     (`twoCluster_bumpPotential_stability_witness`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix ENNReal NNReal ContDiff

namespace Papers.arxiv_2311_03502

/-! ### 1. Cluster Decomposition, Rescaled Time Steps, and Orthogonal Norm Splitting -/

section ClusterDecomposition

lemma neZero_of_clusterEquiv {m n : ℕ} [NeZero m] {s : Fin m → ℕ}
    [∀ q : Fin m, NeZero (s q)] (e : Fin n ≃ Σ q : Fin m, Fin (s q)) :
    NeZero n where
  out hn0 := by
    subst hn0
    exact Fin.elim0 (e.symm ⟨0, 0⟩)

lemma clusterSize_le_total {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q)) (q : Fin m) :
    s q ≤ n := by
  have hcard : n = ∑ p : Fin m, s p := by
    simpa [Fintype.card_sigma] using Fintype.card_congr e
  rw [hcard]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)

/-- Rescaled time step `t_q = t * s_q / n` for a sub-cluster of size `s_q` inside a population of
size `n` (`\label{lem: game splitting}`, line 914). -/
def clusterTime (t : ℝ) (n sq : ℕ) : ℝ :=
  t * (sq : ℝ) / (n : ℝ)

lemma clusterTime_pos {t : ℝ} (ht_pos : 0 < t) {n sq : ℕ} [NeZero n] [NeZero sq] :
    0 < clusterTime t n sq := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_pos : (0 : ℝ) < sq := Nat.cast_pos.mpr (NeZero.pos sq)
  dsimp [clusterTime]
  positivity

lemma clusterTime_le {t : ℝ} (ht_pos : 0 < t) {n sq : ℕ} [NeZero n] (hsq : sq ≤ n) :
    clusterTime t n sq ≤ t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_le : (sq : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsq
  dsimp [clusterTime]
  rw [div_le_iff₀ hn_pos]
  exact mul_le_mul_of_nonneg_left hsq_le ht_pos.le

lemma clusterTime_div_size {t : ℝ} {n sq : ℕ} [NeZero sq] :
    clusterTime t n sq / (sq : ℝ) = t / (n : ℝ) := by
  have hsq_ne : (sq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne sq)
  dsimp [clusterTime]
  field_simp [hsq_ne]

/-- Restriction of `x : EuclideanSpace ℝ (Fin n)` to cluster `q : Fin m`. -/
def clusterSlice {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) (q : Fin m) : EuclideanSpace ℝ (Fin (s q)) :=
  WithLp.toLp 2 fun a : Fin (s q) ↦ x (e.symm ⟨q, a⟩)

/-- Assembly of cluster vectors `ys : ∀ q : Fin m, EuclideanSpace ℝ (Fin (s q))` into
`EuclideanSpace ℝ (Fin n)`. -/
def assembleClusters {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (ys : ∀ q : Fin m, EuclideanSpace ℝ (Fin (s q))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ ys (e j).1 (e j).2

@[simp] theorem clusterSlice_apply {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) (q : Fin m) (a : Fin (s q)) :
    clusterSlice e x q a = x (e.symm ⟨q, a⟩) := rfl

@[simp] theorem assembleClusters_apply {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (ys : ∀ q : Fin m, EuclideanSpace ℝ (Fin (s q))) (j : Fin n) :
    assembleClusters e ys j = ys (e j).1 (e j).2 := rfl

@[simp] theorem clusterSlice_assembleClusters {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (ys : ∀ q : Fin m, EuclideanSpace ℝ (Fin (s q))) (q : Fin m) :
    clusterSlice e (assembleClusters e ys) q = ys q := by
  ext a
  change (ys (e (e.symm ⟨q, a⟩)).1).ofLp (e (e.symm ⟨q, a⟩)).2 = (ys q).ofLp a
  have h : e (e.symm ⟨q, a⟩) = ⟨q, a⟩ := e.apply_symm_apply ⟨q, a⟩
  rw [h]

@[simp] theorem assembleClusters_clusterSlice {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) :
    assembleClusters e (clusterSlice e x) = x := by
  ext j
  simp

@[simp] theorem clusterSlice_zero {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q)) (q : Fin m) :
    clusterSlice e 0 q = 0 := rfl

@[simp] theorem clusterSlice_add {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x y : EuclideanSpace ℝ (Fin n)) (q : Fin m) :
    clusterSlice e (x + y) q = clusterSlice e x q + clusterSlice e y q := rfl

@[simp] theorem clusterSlice_sub {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x y : EuclideanSpace ℝ (Fin n)) (q : Fin m) :
    clusterSlice e (x - y) q = clusterSlice e x q - clusterSlice e y q := rfl

@[simp] theorem clusterSlice_smul {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (q : Fin m) :
    clusterSlice e (α • x) q = α • clusterSlice e x q := rfl

/-- Pythagorean squared-norm identity `‖x‖² = ∑ q, ‖clusterSlice e x q‖²`. -/
theorem norm_sq_eq_sum_norm_clusterSlice_sq {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ q : Fin m, ‖clusterSlice e x q‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [EuclideanSpace.real_norm_sq_eq, clusterSlice_apply]
  rw [← Fintype.sum_sigma']
  refine Equiv.sum_comp e.symm (fun j : Fin n ↦ x j ^ 2) |>.symm

theorem norm_clusterSlice_le {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) (q : Fin m) :
    ‖clusterSlice e x q‖ ≤ ‖x‖ := by
  have hsq : ‖clusterSlice e x q‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_clusterSlice_sq e x]
    exact Finset.single_le_sum (fun p _ ↦ sq_nonneg ‖clusterSlice e x p‖) (Finset.mem_univ q)
  by_contra! hlt
  have hsq2 : ‖x‖ ^ 2 < ‖clusterSlice e x q‖ ^ 2 :=
    pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide)
  linarith

end ClusterDecomposition

/-! ### 2. Game Splitting Lemma -/

section GameSplitting

/-- **Lemma 3.12 (`\label{lem: game splitting}`, exact decoupling criterion)**:
if the assembled independent cluster updates
`y = assembleClusters e (fun q ↦ Ẽ_{s_q}^{t_q}(clusterSlice e x q))` keep particles in distinct
clusters at distance at least `r`, then `Ẽ_n^t(x) = y`. -/
theorem discreteEquilibrium1D_eq_assembleClusters_of_separated {m n : ℕ} [NeZero n]
    {s : Fin m → ℕ} [hs_ne : ∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x : EuclideanSpace ℝ (Fin n))
    (hsep : ∀ j k : Fin n, (e j).1 ≠ (e k).1 →
      let y := assembleClusters e (fun q ↦
        discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)) (clusterSlice e x q))
      r ≤ |y j - y k|) :
    discreteEquilibrium1D (convolutionCost φ) t x =
      assembleClusters e (fun q ↦
        discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q))
          (clusterSlice e x q)) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := hφ.exists_abs_deriv_le
  let y := assembleClusters e (fun q ↦
    discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)) (clusterSlice e x q))
  rw [eq_comm, discreteEquilibrium1D_spec (hφ.contDiff.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht]
  intro j
  let q₀ : Fin m := (e j).1
  have : NeZero (s q₀) := hs_ne q₀
  let a₀ : Fin (s q₀) := (e j).2
  have hcluster_eq :
      discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q₀)) (clusterSlice e x q₀) a₀ +
        (clusterTime t n (s q₀) / (s q₀ : ℝ)) *
          ∑ b : Fin (s q₀), deriv φ
            (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q₀))
              (clusterSlice e x q₀) a₀ -
            discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q₀))
              (clusterSlice e x q₀) b) =
        clusterSlice e x q₀ a₀ := by
    have htq_pos : 0 < clusterTime t n (s q₀) := clusterTime_pos ht_pos
    have htq_le : clusterTime t n (s q₀) ≤ t :=
      clusterTime_le ht_pos (clusterSize_le_total e q₀)
    have htq : clusterTime t n (s q₀) * (hG.hypomonotoneConst + hG.lipConst) < 1 := by
      have hnonneg : 0 ≤ hG.hypomonotoneConst + hG.lipConst :=
        add_nonneg hG.hypomonotoneConst_nonneg hG.lipConst_nonneg
      exact (mul_le_mul_of_nonneg_right htq_le hnonneg).trans_lt ht
    exact (discreteEquilibrium1D_spec (hφ.contDiff.of_le (by decide)) hM₁0 hM₁ hG
      htq_pos htq (clusterSlice e x q₀) _).mp rfl a₀
  have hsum_split :
      ∑ k : Fin n, deriv φ (y j - y k) =
        ∑ b : Fin (s q₀), deriv φ (y j - y (e.symm ⟨q₀, b⟩)) := by
    rw [← Equiv.sum_comp e.symm (fun k : Fin n ↦ deriv φ (y j - y k)), Fintype.sum_sigma]
    refine Finset.sum_eq_single q₀ ?_ ?_
    · intro p _ hp
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hneq : (e j).1 ≠ (e (e.symm ⟨p, b⟩)).1 := by
        simpa [q₀] using hp.symm
      exact hφ.deriv_eq_zero_of_le_abs (hsep j (e.symm ⟨p, b⟩) hneq)
    · intro hmem
      exact absurd (Finset.mem_univ q₀) hmem
  have hyj : y j = discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q₀))
      (clusterSlice e x q₀) a₀ := rfl
  have hyb : ∀ b : Fin (s q₀), y (e.symm ⟨q₀, b⟩) =
      discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q₀))
        (clusterSlice e x q₀) b := by
    intro b
    have h : e (e.symm ⟨q₀, b⟩) = ⟨q₀, b⟩ := e.apply_symm_apply ⟨q₀, b⟩
    change (discreteEquilibrium1D (convolutionCost φ)
      (clusterTime t n (s (e (e.symm ⟨q₀, b⟩)).1))
      (clusterSlice e x (e (e.symm ⟨q₀, b⟩)).1)).ofLp (e (e.symm ⟨q₀, b⟩)).2 = _
    rw [h]
  have hxj : clusterSlice e x q₀ a₀ = x j := by
    simp [q₀, a₀]
  rw [hsum_split, hyj, ← clusterTime_div_size (sq := s q₀), ← hxj]
  simp_rw [hyb]
  exact hcluster_eq

private lemma clusterTime_step_bounds {m n : ℕ} [NeZero n] {s : Fin m → ℕ}
    [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {G : EuclideanSpace ℝ (Fin 1) → W1Space 1 → ℝ} (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (q : Fin m) :
    0 < clusterTime t n (s q) ∧ clusterTime t n (s q) ≤ t ∧
      clusterTime t n (s q) * (hG.hypomonotoneConst + hG.lipConst) < 1 := by
  have htq_pos : 0 < clusterTime t n (s q) := clusterTime_pos ht_pos
  have htq_le : clusterTime t n (s q) ≤ t := clusterTime_le ht_pos (clusterSize_le_total e q)
  refine ⟨htq_pos, htq_le, ?_⟩
  have hnonneg : 0 ≤ hG.hypomonotoneConst + hG.lipConst :=
    add_nonneg hG.hypomonotoneConst_nonneg hG.lipConst_nonneg
  exact (mul_le_mul_of_nonneg_right htq_le hnonneg).trans_lt ht

/-- **Lemma 3.12 (`\label{lem: game splitting}`, neighborhood splitting)**:
near a sufficiently spread-out multi-cluster equilibrium
`x* = assembleClusters e (fun q ↦ c q • onesVec (s q))` (`r < |c p - c q|` for `p ≠ q`),
there exists `δ > 0` such that `‖x - x*‖ < δ` implies
`Ẽ_n^t(x) = assembleClusters e (fun q ↦ Ẽ_{s_q}^{t_q}(clusterSlice e x q))`. -/
theorem discreteEquilibrium1D_splits_near_spreadOut {m n : ℕ} [NeZero m] [NeZero n]
    {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (c : Fin m → ℝ)
    (hspread : ∀ p q : Fin m, p ≠ q → r < |c p - c q|) :
    ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - assembleClusters e (fun q ↦ c q • onesVec (s q))‖ < δ →
        discreteEquilibrium1D (convolutionCost φ) t x =
          assembleClusters e (fun q ↦
            discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q))
              (clusterSlice e x q)) := by
  let xStar := assembleClusters e (fun q ↦ c q • onesVec (s q))
  have hcont : ∀ q : Fin m, ∃ δq > 0, ∀ w : EuclideanSpace ℝ (Fin (s q)),
      ‖w - c q • onesVec (s q)‖ < δq →
        ∀ p : Fin m, p ≠ q →
          ‖discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)) w -
            c q • onesVec (s q)‖ < (|c q - c p| - r) / 2 := by
    intro q
    obtain ⟨htq_pos, _, htq⟩ := clusterTime_step_bounds e hG ht_pos ht q
    obtain ⟨Kq, hKq⟩ :=
      lipschitzWith_discreteEquilibrium1D (n := s q) hG htq_pos htq
    have hfix_q : discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q))
        (c q • onesVec (s q)) = c q • onesVec (s q) :=
      (isFixedPt_discreteEquilibrium1D_iff hφ hG htq_pos htq _).mpr fun a b ↦
        Or.inl (by simp)
    let others := Finset.univ.erase q
    by_cases hne : others.Nonempty
    · let gap : ℝ := others.inf' hne fun p ↦ (|c q - c p| - r) / 2
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hqp : q ≠ p := (Finset.mem_erase.mp hp).1.symm
        linarith [hspread q p hqp]
      refine ⟨gap / ((Kq : ℝ) + 1), by positivity, fun w hw p hp ↦ ?_⟩
      have hmem : p ∈ others := Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
      have hgap_le : gap ≤ (|c q - c p| - r) / 2 := Finset.inf'_le _ hmem
      have hdist : ‖discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)) w -
          c q • onesVec (s q)‖ ≤ (Kq : ℝ) * ‖w - c q • onesVec (s q)‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        conv_lhs => rw [← hfix_q]
        exact hKq.dist_le_mul w (c q • onesVec (s q))
      have hmul_lt : (Kq : ℝ) * ‖w - c q • onesVec (s q)‖ < gap := by
        calc (Kq : ℝ) * ‖w - c q • onesVec (s q)‖
            ≤ (Kq : ℝ) * (gap / ((Kq : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hw.le Kq.coe_nonneg
          _ < ((Kq : ℝ) + 1) * (gap / ((Kq : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hgap_pos (by positivity))
          _ = gap := mul_div_cancel₀ _ (by positivity)
      exact hdist.trans_lt (hmul_lt.trans_le hgap_le)
    · refine ⟨1, zero_lt_one, fun _ _ p hp ↦ ?_⟩
      exact absurd (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩) (fun hm ↦ hne ⟨p, hm⟩)
  choose δq hδq_pos hδq_bound using hcont
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δq
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hδq_pos q
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  refine discreteEquilibrium1D_eq_assembleClusters_of_separated e hφ hG ht_pos ht x fun j k hjk ↦ ?_
  let y := assembleClusters e (fun q ↦
    discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)) (clusterSlice e x q))
  have hslice_lt : ∀ q : Fin m, ‖clusterSlice e x q - c q • onesVec (s q)‖ < δq q := by
    intro q
    have h1 : clusterSlice e x q - c q • onesVec (s q) = clusterSlice e (x - xStar) q := by
      ext a
      simp [xStar]
    rw [h1]
    exact (norm_clusterSlice_le e (x - xStar) q).trans_lt
      (hx.trans_le (Finset.inf'_le _ (Finset.mem_univ q)))
  have hyj_close : |y j - c (e j).1| < (|c (e j).1 - c (e k).1| - r) / 2 := by
    have hcoord : |y j - c (e j).1| ≤
        ‖discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s (e j).1))
          (clusterSlice e x (e j).1) - c (e j).1 • onesVec (s (e j).1)‖ := by
      have hval : y j - c (e j).1 =
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s (e j).1))
            (clusterSlice e x (e j).1) - c (e j).1 • onesVec (s (e j).1)) (e j).2 := by
        simp [y]
      rw [hval, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    exact hcoord.trans_lt (hδq_bound (e j).1 _ (hslice_lt (e j).1) (e k).1 hjk.symm)
  have hyk_close : |y k - c (e k).1| < (|c (e j).1 - c (e k).1| - r) / 2 := by
    have hcoord : |y k - c (e k).1| ≤
        ‖discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s (e k).1))
          (clusterSlice e x (e k).1) - c (e k).1 • onesVec (s (e k).1)‖ := by
      have hval : y k - c (e k).1 =
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s (e k).1))
            (clusterSlice e x (e k).1) - c (e k).1 • onesVec (s (e k).1)) (e k).2 := by
        simp [y]
      rw [hval, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    have hcomm : |c (e k).1 - c (e j).1| = |c (e j).1 - c (e k).1| := abs_sub_comm _ _
    have hb := hδq_bound (e k).1 _ (hslice_lt (e k).1) (e j).1 hjk
    rw [hcomm] at hb
    exact hcoord.trans_lt hb
  have htri : |c (e j).1 - c (e k).1| ≤ |y j - c (e j).1| + |y j - y k| + |y k - c (e k).1| := by
    calc |c (e j).1 - c (e k).1|
        = |(c (e j).1 - y j) + (y j - y k) + (y k - c (e k).1)| := by ring_nf
      _ ≤ |(c (e j).1 - y j) + (y j - y k)| + |y k - c (e k).1| := abs_add_le _ _
      _ ≤ |c (e j).1 - y j| + |y j - y k| + |y k - c (e k).1| := by
          linarith [abs_add_le (c (e j).1 - y j) (y j - y k)]
      _ = |y j - c (e j).1| + |y j - y k| + |y k - c (e k).1| := by
          rw [abs_sub_comm (c (e j).1) (y j)]
  linarith

/-- **Iterated game splitting**: near a sufficiently spread-out multi-cluster equilibrium `x*`,
the entire forward orbit `(Ẽ_n^t)^[k] x` decouples into independent cluster orbits for all
`k : ℕ`. -/
theorem iterate_discreteEquilibrium1D_splits_near_spreadOut {m n : ℕ} [NeZero m] [NeZero n]
    {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : Fin m → ℝ)
    (hspread : ∀ p q : Fin m, p ≠ q → r < |c p - c q|) :
    ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - assembleClusters e (fun q ↦ c q • onesVec (s q))‖ < δ →
        ∀ k : ℕ,
          (discreteEquilibrium1D (convolutionCost φ) t)^[k] x =
            assembleClusters e (fun q ↦
              (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
                (clusterSlice e x q)) := by
  let xStar := assembleClusters e (fun q ↦ c q • onesVec (s q))
  obtain ⟨δ₀, hδ₀_pos, hsplit₁⟩ :=
    discreteEquilibrium1D_splits_near_spreadOut e hφ hG ht_pos ht c hspread
  let epsCluster : ℝ := δ₀ / (Real.sqrt m + 1)
  have heps_pos : 0 < epsCluster := by positivity
  have hlyap : ∀ q : Fin m, ∃ δq > 0, ∀ w : EuclideanSpace ℝ (Fin (s q)),
      ‖w - c q • onesVec (s q)‖ < δq →
        ∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k] w -
          c q • onesVec (s q)‖ < epsCluster := by
    intro q
    obtain ⟨htq_pos, htq_le, htq⟩ := clusterTime_step_bounds e hG ht_pos ht q
    have htq_lam : clusterTime t n (s q) * lam₁ < 1 :=
      (mul_le_mul_of_nonneg_right htq_le hlam₁0).trans_lt ht_lam₁
    have hs := isDiscreteLyapunovStable_singleCluster (n := s q)
      hφ hlam₁0 hlam₁ hG htq_pos htq htq_lam (c q)
    rw [Dynamics.isDiscreteLyapunovStable_iff_norm] at hs
    exact hs epsCluster heps_pos
  choose δq hδq_pos hδq_orb using hlyap
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δq
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun q _ ↦ hδq_pos q
  refine ⟨δ, hδ_pos, fun x hx k ↦ ?_⟩
  have hslice_lt : ∀ q : Fin m, ‖clusterSlice e x q - c q • onesVec (s q)‖ < δq q := by
    intro q
    have h1 : clusterSlice e x q - c q • onesVec (s q) = clusterSlice e (x - xStar) q := by
      ext a
      simp [xStar]
    rw [h1]
    exact (norm_clusterSlice_le e (x - xStar) q).trans_lt
      (hx.trans_le (Finset.inf'_le _ (Finset.mem_univ q)))
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      let zk := assembleClusters e (fun q ↦
        (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
          (clusterSlice e x q))
      have hzk_eq : (discreteEquilibrium1D (convolutionCost φ) t)^[k] x = zk := ih
      have hzk_lt : ‖zk - xStar‖ < δ₀ := by
        have hsq : ‖zk - xStar‖ ^ 2 < δ₀ ^ 2 := by
          rw [norm_sq_eq_sum_norm_clusterSlice_sq e (zk - xStar)]
          have hterm : ∀ q : Fin m, ‖clusterSlice e (zk - xStar) q‖ ^ 2 ≤ epsCluster ^ 2 := by
            intro q
            have hq : clusterSlice e (zk - xStar) q =
                (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
                  (clusterSlice e x q) - c q • onesVec (s q) := by
              ext a
              simp [zk, xStar]
            rw [hq]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos heps_pos]
              exact (hδq_orb q _ (hslice_lt q) k).le)
          calc ∑ q : Fin m, ‖clusterSlice e (zk - xStar) q‖ ^ 2
              ≤ ∑ _q : Fin m, epsCluster ^ 2 := Finset.sum_le_sum fun q _ ↦ hterm q
            _ = (m : ℝ) * epsCluster ^ 2 := by simp
            _ < (Real.sqrt m + 1) ^ 2 * epsCluster ^ 2 := by
                have hm_lt : (m : ℝ) < (Real.sqrt m + 1) ^ 2 := by
                  have hsq_m : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
                  nlinarith [Real.sqrt_nonneg m]
                exact mul_lt_mul_of_pos_right hm_lt (sq_pos_of_pos heps_pos)
            _ = δ₀ ^ 2 := by
                dsimp [epsCluster]
                field_simp [(by positivity : Real.sqrt m + 1 ≠ 0)]
        nlinarith [norm_nonneg (zk - xStar)]
      rw [hzk_eq, hsplit₁ zk hzk_lt]
      ext j
      simp [zk, Function.iterate_succ_apply']

end GameSplitting

/-! ### 3. Main Theorem 3.13: Multi-Cluster Stability and Exponential Convergence -/

section MultiClusterStability

/-- Subspace of perturbations with zero mean inside every cluster (`\bigoplus_q W_{s_q}`). -/
def multiClusterZeroMeanSubspace {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {w : EuclideanSpace ℝ (Fin n) |
    ∀ q : Fin m, clusterSlice e w q ∈ zeroMeanSubspace (s q)}
  zero_mem' _ := zero_mem _
  add_mem' hx hy q := add_mem (hx q) (hy q)
  smul_mem' α _ hx q := Submodule.smul_mem _ α (hx q)

/-- Cluster-wise center-of-mass equilibrium `assembleClusters e (fun q ↦ meanCoord (x_q) • 1)`. -/
def clusterMeanConfig {m n : ℕ} {s : Fin m → ℕ}
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  assembleClusters e (fun q ↦ meanCoord (clusterSlice e x q) • onesVec (s q))

theorem clusterMeanConfig_eq_of_sub_mem {m n : ℕ} {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    (c : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x - assembleClusters e (fun q ↦ c q • onesVec (s q)) ∈ multiClusterZeroMeanSubspace e) :
    clusterMeanConfig e x = assembleClusters e (fun q ↦ c q • onesVec (s q)) := by
  ext j
  simp only [clusterMeanConfig, assembleClusters_apply, PiLp.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one]
  let q := (e j).1
  have hq : clusterSlice e x q - c q • onesVec (s q) ∈ zeroMeanSubspace (s q) := by
    have h1 := hx q
    have heq : clusterSlice e (x - assembleClusters e (fun p ↦ c p • onesVec (s p))) q =
        clusterSlice e x q - c q • onesVec (s q) := by
      ext a
      simp
    rwa [heq] at h1
  rw [mem_zeroMeanSubspace_iff] at hq
  have hsum : ∑ a : Fin (s q), clusterSlice e x q a = (s q : ℝ) * c q := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hq
    linarith
  have hsq_ne : (s q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (s q))
  dsimp only [q] at hsum hsq_ne
  simp only [meanCoord_def, hsum]
  exact mul_div_cancel_left₀ _ hsq_ne

/-- **Main Theorem 3.13 (Part 1 — Lyapunov stability on $\mathbb{R}^n$)**:
every sufficiently spread-out multi-cluster equilibrium
`x* = assembleClusters e (fun q ↦ c q • onesVec (s q))` is Lyapunov stable under
`discreteEquilibrium1D (convolutionCost φ) t` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isDiscreteLyapunovStable_multiCluster {m n : ℕ} [NeZero m] [NeZero n]
    {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : Fin m → ℝ)
    (hspread : ∀ p q : Fin m, p ≠ q → r < |c p - c q|) :
    Dynamics.IsDiscreteLyapunovStable (discreteEquilibrium1D (convolutionCost φ) t)
      (assembleClusters e (fun q ↦ c q • onesVec (s q))) := by
  let xStar := assembleClusters e (fun q ↦ c q • onesVec (s q))
  obtain ⟨δsplit, hδsplit_pos, hiter_split⟩ :=
    iterate_discreteEquilibrium1D_splits_near_spreadOut e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁
      c hspread
  rw [Dynamics.isDiscreteLyapunovStable_iff_norm]
  intro ε hε
  let epsCluster : ℝ := ε / (Real.sqrt m + 1)
  have heps_pos : 0 < epsCluster := by positivity
  have hlyap : ∀ q : Fin m, ∃ δq > 0, ∀ w : EuclideanSpace ℝ (Fin (s q)),
      ‖w - c q • onesVec (s q)‖ < δq →
        ∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k] w -
          c q • onesVec (s q)‖ < epsCluster := by
    intro q
    obtain ⟨htq_pos, htq_le, htq⟩ := clusterTime_step_bounds e hG ht_pos ht q
    have htq_lam : clusterTime t n (s q) * lam₁ < 1 :=
      (mul_le_mul_of_nonneg_right htq_le hlam₁0).trans_lt ht_lam₁
    have hs := isDiscreteLyapunovStable_singleCluster (n := s q)
      hφ hlam₁0 hlam₁ hG htq_pos htq htq_lam (c q)
    rw [Dynamics.isDiscreteLyapunovStable_iff_norm] at hs
    exact hs epsCluster heps_pos
  choose δq hδq_pos hδq_orb using hlyap
  let δ : ℝ := min δsplit (Finset.univ.inf' Finset.univ_nonempty δq)
  have hδ_pos : 0 < δ :=
    lt_min hδsplit_pos ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hδq_pos q)
  refine ⟨δ, hδ_pos, fun x hx k ↦ ?_⟩
  have hsplit_k := hiter_split x (hx.trans_le (min_le_left _ _)) k
  have hslice_lt : ∀ q : Fin m, ‖clusterSlice e x q - c q • onesVec (s q)‖ < δq q := by
    intro q
    have h1 : clusterSlice e x q - c q • onesVec (s q) = clusterSlice e (x - xStar) q := by
      ext a
      simp [xStar]
    rw [h1]
    exact (norm_clusterSlice_le e (x - xStar) q).trans_lt
      ((hx.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ q)))
  have hsq : ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x - xStar‖ ^ 2 < ε ^ 2 := by
    rw [hsplit_k, norm_sq_eq_sum_norm_clusterSlice_sq e]
    have hterm : ∀ q : Fin m,
        ‖clusterSlice e (assembleClusters e (fun p ↦
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s p)))^[k]
            (clusterSlice e x p)) - xStar) q‖ ^ 2 ≤ epsCluster ^ 2 := by
      intro q
      have hq : clusterSlice e (assembleClusters e (fun p ↦
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s p)))^[k]
            (clusterSlice e x p)) - xStar) q =
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
            (clusterSlice e x q) - c q • onesVec (s q) := by
        ext a
        simp [xStar]
      rw [hq]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos heps_pos]
        exact (hδq_orb q _ (hslice_lt q) k).le)
    calc ∑ q : Fin m, ‖clusterSlice e (assembleClusters e (fun p ↦
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s p)))^[k]
            (clusterSlice e x p)) - xStar) q‖ ^ 2
        ≤ ∑ _q : Fin m, epsCluster ^ 2 := Finset.sum_le_sum fun q _ ↦ hterm q
      _ = (m : ℝ) * epsCluster ^ 2 := by simp
      _ < (Real.sqrt m + 1) ^ 2 * epsCluster ^ 2 := by
          have hm_lt : (m : ℝ) < (Real.sqrt m + 1) ^ 2 := by
            have hsq_m : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
            nlinarith [Real.sqrt_nonneg m]
          exact mul_lt_mul_of_pos_right hm_lt (sq_pos_of_pos heps_pos)
      _ = ε ^ 2 := by
          dsimp [epsCluster]
          field_simp [(by positivity : Real.sqrt m + 1 ≠ 0)]
  nlinarith [norm_nonneg ((discreteEquilibrium1D (convolutionCost φ) t)^[k] x - xStar)]

/-- **Main Theorem 3.13 (Part 2 — exponential convergence to `clusterMeanConfig e x`)**:
for every `x` sufficiently close to a sufficiently spread-out multi-cluster equilibrium `x*`,
`(Ẽ_n^t)^[k] x` converges exponentially fast to the shifted multi-cluster equilibrium
`clusterMeanConfig e x`. -/
theorem exists_tendsto_multiCluster_shifted {m n : ℕ} [NeZero m] [NeZero n]
    {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : Fin m → ℝ)
    (hspread : ∀ p q : Fin m, p ≠ q → r < |c p - c q|) :
    ∃ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - assembleClusters e (fun q ↦ c q • onesVec (s q))‖ < δ →
        (∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x -
            clusterMeanConfig e x‖ ≤ γ ^ k * ‖x - clusterMeanConfig e x‖) ∧
        Tendsto (fun k : ℕ ↦ (discreteEquilibrium1D (convolutionCost φ) t)^[k] x)
          atTop (𝓝 (clusterMeanConfig e x)) := by
  let xStar := assembleClusters e (fun q ↦ c q • onesVec (s q))
  obtain ⟨δsplit, hδsplit_pos, hiter_split⟩ :=
    iterate_discreteEquilibrium1D_splits_near_spreadOut e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁
      c hspread
  have hcluster : ∀ q : Fin m, ∃ δq > 0, ∃ γq ∈ Set.Ioo (0 : ℝ) 1,
      ∀ w : EuclideanSpace ℝ (Fin (s q)), ‖w - c q • onesVec (s q)‖ < δq →
        (∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k] w -
            meanCoord w • onesVec (s q)‖ ≤ γq ^ k * ‖w - meanCoord w • onesVec (s q)‖) ∧
        Tendsto (fun k : ℕ ↦
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k] w)
          atTop (𝓝 (meanCoord w • onesVec (s q))) := by
    intro q
    obtain ⟨htq_pos, htq_le, htq⟩ := clusterTime_step_bounds e hG ht_pos ht q
    have htq_lam : clusterTime t n (s q) * lam₁ < 1 :=
      (mul_le_mul_of_nonneg_right htq_le hlam₁0).trans_lt ht_lam₁
    exact exists_tendsto_singleCluster_shifted (n := s q)
      hφ hlam₁0 hlam₁ hG htq_pos htq htq_lam (c q)
  choose δq hδq_pos γq hγq_mem hγq_bound using hcluster
  let δ : ℝ := min δsplit (Finset.univ.inf' Finset.univ_nonempty δq)
  have hδ_pos : 0 < δ :=
    lt_min hδsplit_pos ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hδq_pos q)
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty γq
  have hγ_pos : 0 < γ :=
    (hγq_mem 0).1.trans_le (Finset.le_sup' γq (Finset.mem_univ 0))
  have hγ_lt_one : γ < 1 :=
    (Finset.sup'_lt_iff _).mpr fun q _ ↦ (hγq_mem q).2
  refine ⟨δ, hδ_pos, γ, ⟨hγ_pos, hγ_lt_one⟩, fun x hx ↦ ?_⟩
  have hslice_lt : ∀ q : Fin m, ‖clusterSlice e x q - c q • onesVec (s q)‖ < δq q := by
    intro q
    have h1 : clusterSlice e x q - c q • onesVec (s q) = clusterSlice e (x - xStar) q := by
      ext a
      simp [xStar]
    rw [h1]
    exact (norm_clusterSlice_le e (x - xStar) q).trans_lt
      ((hx.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ q)))
  have hbound : ∀ k : ℕ, ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x -
      clusterMeanConfig e x‖ ≤ γ ^ k * ‖x - clusterMeanConfig e x‖ := by
    intro k
    have hsplit_k := hiter_split x (hx.trans_le (min_le_left _ _)) k
    have hsq : ‖(discreteEquilibrium1D (convolutionCost φ) t)^[k] x - clusterMeanConfig e x‖ ^ 2 ≤
        (γ ^ k * ‖x - clusterMeanConfig e x‖) ^ 2 := by
      rw [hsplit_k, norm_sq_eq_sum_norm_clusterSlice_sq e]
      conv_rhs =>
        rw [mul_pow, norm_sq_eq_sum_norm_clusterSlice_sq e (x - clusterMeanConfig e x),
          Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hq_lhs : clusterSlice e (assembleClusters e (fun p ↦
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s p)))^[k]
            (clusterSlice e x p)) - clusterMeanConfig e x) q =
          (discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
            (clusterSlice e x q) - meanCoord (clusterSlice e x q) • onesVec (s q) := by
        ext a
        simp [clusterMeanConfig]
      have hq_rhs : clusterSlice e (x - clusterMeanConfig e x) q =
          clusterSlice e x q - meanCoord (clusterSlice e x q) • onesVec (s q) := by
        ext a
        simp [clusterMeanConfig]
      rw [hq_lhs, hq_rhs]
      have hb1 := (hγq_bound q _ (hslice_lt q)).1 k
      have hγq_le : γq q ≤ γ := Finset.le_sup' γq (Finset.mem_univ q)
      have hb2 : γq q ^ k * ‖clusterSlice e x q - meanCoord (clusterSlice e x q) • onesVec (s q)‖ ≤
          γ ^ k * ‖clusterSlice e x q - meanCoord (clusterSlice e x q) • onesVec (s q)‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hγq_mem q).1.le hγq_le k) (norm_nonneg _)
      have h12 := hb1.trans hb2
      have hsq : |‖(discreteEquilibrium1D (convolutionCost φ) (clusterTime t n (s q)))^[k]
            (clusterSlice e x q) - meanCoord (clusterSlice e x q) • onesVec (s q)‖| ≤
          |γ ^ k * ‖clusterSlice e x q - meanCoord (clusterSlice e x q) • onesVec (s q)‖| := by
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (pow_nonneg hγ_pos.le k) (norm_nonneg _))]
      exact (sq_le_sq.mpr hsq).trans_eq (mul_pow _ _ _)
    nlinarith [norm_nonneg ((discreteEquilibrium1D (convolutionCost φ) t)^[k] x -
      clusterMeanConfig e x), mul_nonneg (pow_nonneg hγ_pos.le k)
      (norm_nonneg (x - clusterMeanConfig e x))]
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ ‖x - clusterMeanConfig e x‖ * γ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_pos.le hγ_lt_one).const_mul
      ‖x - clusterMeanConfig e x‖
  exact squeeze_zero
    (fun k ↦ norm_nonneg
      ((discreteEquilibrium1D (convolutionCost φ) t)^[k] x - clusterMeanConfig e x))
    (fun k ↦ (hbound k).trans_eq (mul_comm _ _)) hlim

/-- **Main Theorem 3.13 (Part 3 — local asymptotic stability on the cluster-centered slice)**:
every sufficiently spread-out multi-cluster equilibrium `x*` is locally asymptotically stable under
`discreteEquilibrium1D (convolutionCost φ) t` relative to
`{x | x - x* ∈ multiClusterZeroMeanSubspace e}`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_multiCluster {m n : ℕ} [NeZero m] [NeZero n]
    {s : Fin m → ℕ} [∀ q : Fin m, NeZero (s q)]
    (e : Fin n ≃ Σ q : Fin m, Fin (s q))
    {φ : ℝ → ℝ} {r : ℝ} (hφ : IsAttractiveClusterPotential φ r)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (c : Fin m → ℝ)
    (hspread : ∀ p q : Fin m, p ≠ q → r < |c p - c q|) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (discreteEquilibrium1D (convolutionCost φ) t)
      {x : EuclideanSpace ℝ (Fin n) |
        x - assembleClusters e (fun q ↦ c q • onesVec (s q)) ∈ multiClusterZeroMeanSubspace e}
      (assembleClusters e (fun q ↦ c q • onesVec (s q))) := by
  let xStar := assembleClusters e (fun q ↦ c q • onesVec (s q))
  have hlyap := (isDiscreteLyapunovStable_multiCluster e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁
    c hspread).mono
    (Set.subset_univ {x : EuclideanSpace ℝ (Fin n) | x - xStar ∈ multiClusterZeroMeanSubspace e})
  obtain ⟨δ, hδ_pos, _, _, hexp⟩ :=
    exists_tendsto_multiCluster_shifted e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ c hspread
  refine ⟨hlyap, Metric.ball xStar δ, Metric.ball_mem_nhds xStar hδ_pos,
    fun x hx_slice hx_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  have hmean : clusterMeanConfig e x = xStar :=
    clusterMeanConfig_eq_of_sub_mem e c hx_slice
  simpa [hmean] using (hexp x hx_ball).2

/-- **Non-vacuity witness for Main Theorem 3.13**: for `bumpPotential` (`r = 1`), `n = 4`
particles partitioned into `m = 2` clusters of size `2` at centers `c 0 = 0` and `c 1 = 2`,
`x* = !₂[0, 0, 2, 2]` satisfies all hypotheses of Theorem 3.13 and is Lyapunov stable on
`EuclideanSpace ℝ (Fin 4)` with local exponential convergence to `clusterMeanConfig`. -/
theorem twoCluster_bumpPotential_stability_witness :
    let e : Fin 4 ≃ Σ _ : Fin 2, Fin 2 :=
      (finProdFinEquiv (m := 2) (n := 2)).symm.trans
        (Equiv.sigmaEquivProd (Fin 2) (Fin 2)).symm
    let c : Fin 2 → ℝ := ![0, 2]
    let xStar : EuclideanSpace ℝ (Fin 4) := assembleClusters e (fun q ↦ c q • onesVec 2)
    ∃ (hG : HasRegularFinalCost (convolutionCost bumpPotential)) (t : ℝ),
      0 < t ∧ t * (hG.hypomonotoneConst + hG.lipConst) < 1 ∧
      discreteEquilibrium1D (convolutionCost bumpPotential) t xStar = xStar ∧
      Dynamics.IsDiscreteLyapunovStable (discreteEquilibrium1D (convolutionCost bumpPotential) t)
        xStar ∧
      ∃ δ > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 4),
        ‖x - xStar‖ < δ →
          Tendsto (fun k : ℕ ↦ (discreteEquilibrium1D (convolutionCost bumpPotential) t)^[k] x)
            atTop (𝓝 (clusterMeanConfig e x)) := by
  let e : Fin 4 ≃ Σ _ : Fin 2, Fin 2 :=
    (finProdFinEquiv (m := 2) (n := 2)).symm.trans
      (Equiv.sigmaEquivProd (Fin 2) (Fin 2)).symm
  let c : Fin 2 → ℝ := ![0, 2]
  let xStar : EuclideanSpace ℝ (Fin 4) := assembleClusters e (fun q ↦ c q • onesVec 2)
  have hφ := isAttractiveClusterPotential_bumpPotential
  let hG := hφ.hasRegularFinalCost
  obtain ⟨lam₁, hlam₁0, hlam₁_bound⟩ := exists_abs_deriv_deriv_bumpPotential_le
  have hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv bumpPotential) u := fun u ↦
    (abs_le.mp (hlam₁_bound u)).1
  let D : ℝ := hG.hypomonotoneConst + hG.lipConst + lam₁ + 1
  have hD_pos : 0 < D := by
    have := hG.hypomonotoneConst_nonneg
    have := hG.lipConst_nonneg
    positivity
  let t : ℝ := 1 / (2 * D)
  have ht_pos : 0 < t := by positivity
  have ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1 := by
    dsimp [t, D]
    have h1 : hG.hypomonotoneConst + hG.lipConst ≤
        hG.hypomonotoneConst + hG.lipConst + lam₁ + 1 := by
      have := hG.hypomonotoneConst_nonneg
      have := hG.lipConst_nonneg
      linarith
    have h2 : 1 / (2 * (hG.hypomonotoneConst + hG.lipConst + lam₁ + 1)) *
        (hG.hypomonotoneConst + hG.lipConst) ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have ht_lam₁ : t * lam₁ < 1 := by
    dsimp [t, D]
    have h1 : lam₁ ≤ hG.hypomonotoneConst + hG.lipConst + lam₁ + 1 := by
      have := hG.hypomonotoneConst_nonneg
      have := hG.lipConst_nonneg
      linarith
    have h2 : 1 / (2 * (hG.hypomonotoneConst + hG.lipConst + lam₁ + 1)) * lam₁ ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hspread : ∀ p q : Fin 2, p ≠ q → (1 : ℝ) < |c p - c q| := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [c]
  have hfix : discreteEquilibrium1D (convolutionCost bumpPotential) t xStar = xStar := by
    refine (isFixedPt_discreteEquilibrium1D_iff hφ hG ht_pos ht xStar).mpr fun j k ↦ ?_
    by_cases hq : (e j).1 = (e k).1
    · left
      simp [xStar, hq]
    · right
      have h1 := hspread (e j).1 (e k).1 hq
      have hj : xStar j = c (e j).1 := by simp [xStar]
      have hk : xStar k = c (e k).1 := by simp [xStar]
      rw [hj, hk]
      exact h1.le
  obtain ⟨δ, hδ_pos, γ, hγ_mem, hexp⟩ :=
    exists_tendsto_multiCluster_shifted (s := fun _ : Fin 2 ↦ 2)
      e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ c hspread
  refine ⟨hG, t, ht_pos, ht, hfix,
    isDiscreteLyapunovStable_multiCluster (s := fun _ : Fin 2 ↦ 2)
      e hφ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁ c hspread,
    δ, hδ_pos, γ, hγ_mem, fun x hx ↦ (hexp x hx).2⟩

end MultiClusterStability

end Papers.arxiv_2311_03502
