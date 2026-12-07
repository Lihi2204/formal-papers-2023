module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Appendix
public import Papers.arxiv_2303_00274.StationaryPoints
public import Papers.arxiv_2303_00274.EvenThreeSpectrum
public import Papers.arxiv_2303_00274.TwoValueOptimality

/-!
# Three-Valued Optimality, Complete Local Maximizer Classification, and Conjecture Bridge

This module completes Section 5.3 (`Even3.tex:116-124`) and Section 6 (`local.tex:595-598`) of
Lei Wang, *"Locally Optimal Eigenvectors of Regular Simplex Tensors"* (`arXiv:2303.00274v2`),
synthesizing the stationary-point classification and spectral analyses into complete
necessary-and-sufficient characterizations of all local maximizers of the regular simplex tensor
homogeneous form on the unit sphere:

- **Three-valued even-order optimality**:
  `isSaddlePointOn_threeBlockVec_of_even_two_le_q` proves that every three-valued stationary point
  with middle multiplicity `q ≥ 2` is a constrained saddle point of `reformulatedObj m` on
  `reformulatedFeasibleSet n`, `not_isLocalMaxOn_threeBlockVec_of_even` proves that no
  three-valued stationary point (including `q = 1`) is a local maximizer when `(n, m) ≠ (3, 4)`,
  and `isStrictLocalMinOn_three_six_q_one` exhibits a `(n, m) = (3, 6)` stationary point with
  `p = q = s = 1` that is a strict local minimizer rather than a saddle point.
- **Complete local-maximizer classification**: `isLocalMaxOn_reformulated_iff_odd`,
  `isStrictLocalMaxOn_reformulated_iff_odd`, `isLocalMaxOn_regularSimplexTensor_iff_odd`, and
  `isStrictLocalMaxOn_regularSimplexTensor_iff_odd` establish that for odd `m ≥ 3` and `n ≥ 3`,
  the local (and strict local) maximizers on `CubicTensor.l2UnitSphere (n - 1)` are precisely the
  columns `(W.frameCol j).ofLp`; `isLocalMaxOn_reformulated_iff_even`,
  `isStrictLocalMaxOn_reformulated_iff_even`, `isLocalMaxOn_regularSimplexTensor_iff_even`, and
  `isStrictLocalMaxOn_regularSimplexTensor_iff_even` establish that for even `m ≥ 4`, `n ≥ 3`,
  and `(n, m) ≠ (3, 4)`, the local (and strict local) maximizers are precisely
  `±(W.frameCol j).ofLp`.
- **Open robust-eigenvector conjecture bridge**:
  `isStrictLocalMaxOn_or_neg_regularSimplexTensor_iff`,
  `isRobustEigenvector_regularSimplexTensor_iff_of_conjecture`,
  `isRobustEigenvector_regularSimplexTensor_frameCol_of_conjecture`, and
  `isRobustEigenvector_iff_isStrictLocalMaxOn_of_conjecture` connect the
  open regular simplex robust eigenvector conjecture to the regular simplex tensor and its strict
  local maximizers up to sign.
- **Joint intended-domain non-vacuity**: `exists_tetrahedron_regularSimplexTensor_landscape`
  instantiates a four-vertex regular simplex frame in `ℝ³` simultaneously witnessing strict local
  maximizers, an odd-order two-valued saddle point, an even-order two-valued strict local
  minimizer, and an even-order three-valued saddle point.

## Main declarations

- `Papers.arxiv_2303_00274.isSaddlePointOn_threeBlockVec_of_even_two_le_q`,
  `Papers.arxiv_2303_00274.not_isLocalMaxOn_threeBlockVec_of_even`,
  `Papers.arxiv_2303_00274.isStrictLocalMinOn_three_six_q_one`: even-order three-valued saddle
  classification, non-maximality for all `q ≥ 1`, and `q = 1` strict-local-minimum sharpness.
- `Papers.arxiv_2303_00274.isLocalMaxOn_reformulated_iff_odd`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_reformulated_iff_odd`,
  `Papers.arxiv_2303_00274.isLocalMaxOn_regularSimplexTensor_iff_odd`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_regularSimplexTensor_iff_odd`: complete odd-order
  local maximizer characterizations.
- `Papers.arxiv_2303_00274.isLocalMaxOn_reformulated_iff_even`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_reformulated_iff_even`,
  `Papers.arxiv_2303_00274.isLocalMaxOn_regularSimplexTensor_iff_even`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_regularSimplexTensor_iff_even`: complete
  even-order local maximizer characterizations.
- `Papers.arxiv_2303_00274.isStrictLocalMaxOn_or_neg_regularSimplexTensor_iff`,
  `Papers.arxiv_2303_00274.isRobustEigenvector_regularSimplexTensor_iff_of_conjecture`,
  `Papers.arxiv_2303_00274.isRobustEigenvector_regularSimplexTensor_frameCol_of_conjecture`,
  `Papers.arxiv_2303_00274.isRobustEigenvector_iff_isStrictLocalMaxOn_of_conjecture`:
  projective strict-maximizer characterization and conditional robust-eigenvector bridge.
- `Papers.arxiv_2303_00274.exists_tetrahedron_regularSimplexTensor_landscape`: joint
  non-vacuity witness on the regular tetrahedron in `ℝ³`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00274

open Filter Topology
open scoped Matrix

/-! ### Even-order three-valued optimality and `q = 1` sharpness -/

/-- For even `m ≥ 4`, every stationary point of `reformulatedObj m` on `reformulatedFeasibleSet n`
having the permuted three-block form `π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e` with `p ≥ 1`,
`q ≥ 2`, `s ≥ 1`, `p + q + s = n`, and `e < d < c` is a constrained saddle point. -/
theorem isSaddlePointOn_threeBlockVec_of_even_two_le_q {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    {p q s : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hs : 1 ≤ s) (hpqs : p + q + s = n)
    {c d e : ℝ} (hed : e < d) (hdc : d < c) {π : Equiv.Perm (Fin n)}
    (hstat : IsReformulatedStationary m (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e)) :
    IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m _).mp hstat
  have hnm : (n, m) ≠ (3, 4) := fun h ↦ by
    have hn3 := congrArg Prod.fst h
    dsimp at hn3
    omega
  obtain ⟨wPos, hwPos_u, hwPos_one, _, hwPos⟩ :=
    exists_pos_tangent_quad_threeBlockVec heven hm hnm hp (by omega) hs hpqs hed hdc hkkt
  obtain ⟨wNeg, hwNeg_u, hwNeg_one, _, hwNeg⟩ :=
    exists_neg_tangent_quad_threeBlockVec_of_two_le_q heven hm hp hq hs hpqs hed hdc hkkt
  exact isSaddlePointOn_of_reformulatedHessian_indefinite (by omega) (by omega) hkkt
    hwPos_u hwPos_one hwPos hwNeg_u hwNeg_one hwNeg

/-- For even `m ≥ 4` with `(n, m) ≠ (3, 4)`, no stationary point of `reformulatedObj m` on
`reformulatedFeasibleSet n` having the permuted three-block form
`π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e` with `p ≥ 1`, `q ≥ 1`, `s ≥ 1`, `p + q + s = n`, and
`e < d < c` is a local maximizer. -/
theorem not_isLocalMaxOn_threeBlockVec_of_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hnm : (n, m) ≠ (3, 4)) {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hpqs : p + q + s = n) {c d e : ℝ} (hed : e < d) (hdc : d < c) {π : Equiv.Perm (Fin n)}
    (hstat : IsReformulatedStationary m (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e)) :
    ¬ IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n)
      (π.permMatrix ℝ *ᵥ threeBlockVec n p q c d e) := by
  obtain ⟨α, β, hkkt⟩ := (isReformulatedStationary_iff m _).mp hstat
  obtain ⟨w, hw_u, hw_one, _, hw⟩ :=
    exists_pos_tangent_quad_threeBlockVec heven hm hnm hp hq hs hpqs hed hdc hkkt
  exact not_isLocalMaxOn_of_exists_pos_reformulatedHessian (by omega) (by omega) hkkt
    hw_u hw_one hw

/-- At `(n, m) = (3, 6)`, the three-valued vector `![1 / √2, 0, -1 / √2]` has block sizes
`p = q = s = 1`, is a stationary point of `reformulatedObj 6` on `reformulatedFeasibleSet 3`, and
is a strict local minimizer rather than a constrained saddle point, demonstrating that the
hypothesis `q ≥ 2` in `isSaddlePointOn_threeBlockVec_of_even_two_le_q` cannot be relaxed to
`q ≥ 1`. -/
theorem isStrictLocalMinOn_three_six_q_one :
    ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2] =
        threeBlockVec 3 1 1 (1 / Real.sqrt 2) 0 (-1 / Real.sqrt 2) ∧
      IsReformulatedStationary 6 ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2] ∧
      Optimization.IsStrictLocalMinOn (reformulatedObj 6) (reformulatedFeasibleSet 3)
        ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2] ∧
      ¬ IsSaddlePointOn (reformulatedObj 6) (reformulatedFeasibleSet 3)
        ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2] := by
  set u : Fin 3 → ℝ := ![1 / Real.sqrt 2, 0, -1 / Real.sqrt 2]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow2_pos : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
  have hpow2_neg : (-1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, neg_sq, one_pow, hsq2]
  have hpow4_pos : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
    rw [show (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 by ring, hpow2_pos]; norm_num
  have hpow4_neg : (-1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
    rw [show (-1 / Real.sqrt 2) ^ 4 = ((-1 / Real.sqrt 2) ^ 2) ^ 2 by ring, hpow2_neg]; norm_num
  have hu_block : u = threeBlockVec 3 1 1 (1 / Real.sqrt 2) 0 (-1 / Real.sqrt 2) := by
    ext i; fin_cases i <;> simp [u, threeBlockVec_apply]
  have hu0 : u 0 = 1 / Real.sqrt 2 := by simp [hu_block, threeBlockVec_apply]
  have hu1 : u 1 = 0 := by simp [hu_block, threeBlockVec_apply]
  have hu2 : u 2 = -1 / Real.sqrt 2 := by simp [hu_block, threeBlockVec_apply]
  have hkkt : IsReformulatedKKT 6 u (1 / 4) 0 := by
    rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
    refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2]
      linear_combination hpow2_pos + hpow2_neg
    · simp only [dotProduct, Fin.sum_univ_three, onesVec_apply, hu0, hu1, hu2]; ring
    · fin_cases i
      · simp only [Fin.zero_eta, hu0]
        rw [show (1 / Real.sqrt 2) ^ 5 - 1 / 4 * (1 / Real.sqrt 2) - 0 =
          ((1 / Real.sqrt 2) ^ 4 - 1 / 4) * (1 / Real.sqrt 2) by ring, hpow4_pos]; ring
      · simp [hu1]
      · change u 2 ^ 5 - 1 / 4 * u 2 - 0 = 0
        rw [hu2, show (-1 / Real.sqrt 2) ^ 5 - 1 / 4 * (-1 / Real.sqrt 2) - 0 =
          ((-1 / Real.sqrt 2) ^ 4 - 1 / 4) * (-1 / Real.sqrt 2) by ring, hpow4_neg]; ring
  have hmin :
      Optimization.IsStrictLocalMinOn (reformulatedObj 6) (reformulatedFeasibleSet 3) u := by
    refine isStrictLocalMinOn_of_reformulatedHessian_pos (by decide) (by decide) hkkt
      fun w hwu hw1 hwne ↦ ?_
    have hwu_exp : 1 / Real.sqrt 2 * (w 0 - w 2) = 0 := by
      simp only [dotProduct, Fin.sum_univ_three, hu0, hu1, hu2] at hwu
      linear_combination hwu
    have hw2 : w 2 = w 0 := by
      have hsub := (mul_eq_zero.mp hwu_exp).resolve_left (div_ne_zero one_ne_zero hsqrt_ne)
      linarith
    have hw1_eq : w 1 = -2 * w 0 := by
      simp only [onesVec_apply, dotProduct, Fin.sum_univ_three, one_mul] at hw1
      linarith
    have hw0_ne : w 0 ≠ 0 := fun hw0 ↦ hwne <| by
      ext i
      fin_cases i <;> simp [hw0, hw1_eq, hw2]
    rw [reformulatedHessian_def]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
      dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0, hu1, hu2]
    have hquad :
        w 0 * (((6 : ℕ) - 1 : ℝ) * ((1 / Real.sqrt 2) ^ (6 - 2) * w 0) - 1 / 4 * w 0) +
          w 1 * (((6 : ℕ) - 1 : ℝ) * (0 ^ (6 - 2) * w 1) - 1 / 4 * w 1) +
          w 2 * (((6 : ℕ) - 1 : ℝ) * ((-1 / Real.sqrt 2) ^ (6 - 2) * w 2) - 1 / 4 * w 2) =
        w 0 ^ 2 := by
      change w 0 * (((6 : ℕ) - 1 : ℝ) * ((1 / Real.sqrt 2) ^ 4 * w 0) - 1 / 4 * w 0) +
          w 1 * (((6 : ℕ) - 1 : ℝ) * (0 ^ 4 * w 1) - 1 / 4 * w 1) +
          w 2 * (((6 : ℕ) - 1 : ℝ) * ((-1 / Real.sqrt 2) ^ 4 * w 2) - 1 / 4 * w 2) = w 0 ^ 2
      rw [hpow4_pos, hpow4_neg, hw1_eq, hw2]
      norm_num
      ring
    rw [hquad]
    exact sq_pos_of_ne_zero hw0_ne
  refine ⟨hu_block, (isReformulatedStationary_iff 6 u).mpr ⟨1 / 4, 0, hkkt⟩, hmin, fun hsad ↦ ?_⟩
  exact ((isSaddlePointOn_iff _ _ _).mp hsad).2.2 hmin.isLocalMinOn

/-! ### Complete necessary-and-sufficient classification of local maximizers -/

private lemma simplexCoordMap_neg {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (v : Fin (n - 1) → ℝ) :
    simplexCoordMap W (-v) = -simplexCoordMap W v := by
  ext j
  simp [simplexCoordMap_apply, Matrix.mulVec_neg]

private lemma simplexCoordInv_neg {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (u : Fin n → ℝ) :
    simplexCoordInv W (-u) = -simplexCoordInv W u := by
  ext i
  simp [simplexCoordInv_apply, Matrix.mulVec_neg]

private lemma frameCol_mem_l2UnitSphere {n : ℕ} (hn : 3 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) (j : Fin n) :
    (W.frameCol j).ofLp ∈ CubicTensor.l2UnitSphere (n - 1) :=
  CubicTensor.mem_l2UnitSphere_iff.mpr
    ((CubicTensor.isZEigenpair_iff _ _ _).mp
      (isZEigenpair_regularSimplexTensor_frameCol (m := 1) (le_refl 1) hn hW j)).1

private lemma isLocalMaxOn_reformulated_neg_of_even {m n : ℕ} (heven : Even m) {u : Fin n → ℝ}
    (h : IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (-u) := by
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at h ⊢
  have h' : ∀ᶠ y in 𝓝 (-(-u)),
      y ∈ reformulatedFeasibleSet n → reformulatedObj m y ≤ reformulatedObj m u := by
    simpa only [neg_neg] using h
  filter_upwards [continuous_neg.continuousAt.eventually h'] with z hz hzF
  have hle := hz (neg_mem_reformulatedFeasibleSet hzF)
  rwa [reformulatedObj_neg, heven.neg_one_pow, one_mul,
    ← one_mul (reformulatedObj m u), ← heven.neg_one_pow, ← reformulatedObj_neg] at hle

private lemma isStrictLocalMaxOn_reformulated_neg_of_even {m n : ℕ} (heven : Even m)
    {u : Fin n → ℝ}
    (h : IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (-u) := by
  obtain ⟨hu, hlt⟩ := (isStrictLocalMaxOn_iff _ _ _).mp h
  rw [isStrictLocalMaxOn_iff]
  refine ⟨neg_mem_reformulatedFeasibleSet hu, ?_⟩
  have h' : ∀ᶠ y in 𝓝 (-(-u)),
      y ∈ reformulatedFeasibleSet n → y ≠ u → reformulatedObj m y < reformulatedObj m u := by
    simpa only [neg_neg] using hlt
  filter_upwards [continuous_neg.continuousAt.eventually h'] with z hz hzF hzne
  have hlt' := hz (neg_mem_reformulatedFeasibleSet hzF)
    (fun hneg ↦ hzne (neg_eq_iff_eq_neg.mp hneg))
  rwa [reformulatedObj_neg, heven.neg_one_pow, one_mul,
    ← one_mul (reformulatedObj m u), ← heven.neg_one_pow, ← reformulatedObj_neg] at hlt'

/-- For odd `m ≥ 3` and `n ≥ 3`, a feasible vector `u ∈ reformulatedFeasibleSet n` is a local
maximizer of `reformulatedObj m` on `reformulatedFeasibleSet n` if and only if `u` is a
permutation of the `k = 1` canonical two-block vector. -/
theorem isLocalMaxOn_reformulated_iff_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 3 ≤ n)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u ↔
      ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨hkkt, _⟩ :=
      isReformulatedKKT_and_hessian_nonpos_of_isLocalMaxOn (by omega) (by omega) hu hmax
    have hstat : IsReformulatedStationary m u :=
      (isReformulatedStationary_iff m u).mpr ⟨_, _, hkkt⟩
    obtain ⟨k, hk1, hkn, π, rfl⟩ :=
      (isReformulatedStationary_iff_exists_twoBlockVec_of_odd hm hodd).mp hstat
    by_cases hk : k = 1
    · exact ⟨π, hk ▸ rfl⟩
    · exact False.elim
        (not_isLocalMaxOn_twoBlockVec_of_two_le_of_odd hm hodd (by omega) hkn π hmax)
  · rintro ⟨π, rfl⟩
    exact isLocalMaxOn_twoBlockVec_one_of_odd hm hodd hn π

/-- For odd `m ≥ 3` and `n ≥ 3`, a vector `u : Fin n → ℝ` is a strict local maximizer of
`reformulatedObj m` on `reformulatedFeasibleSet n` if and only if `u` is a permutation of the
`k = 1` canonical two-block vector. -/
theorem isStrictLocalMaxOn_reformulated_iff_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 3 ≤ n) (u : Fin n → ℝ) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u ↔
      ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (isLocalMaxOn_reformulated_iff_odd hm hodd hn
      ((isStrictLocalMaxOn_iff _ _ _).mp h).1).mp h.isLocalMaxOn
  · rintro ⟨π, rfl⟩
    exact isStrictLocalMaxOn_twoBlockVec_one_of_odd hm hodd hn π

/-- For odd `m ≥ 3`, `n ≥ 3`, and a regular simplex frame `W`, a unit vector
`v ∈ CubicTensor.l2UnitSphere (n - 1)` is a local maximizer of
`(regularSimplexTensor m W).homogForm` on `CubicTensor.l2UnitSphere (n - 1)` if and only if `v` is
one of the frame columns `(W.frameCol j).ofLp`. -/
theorem isLocalMaxOn_regularSimplexTensor_iff_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 3 ≤ n) {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    IsLocalMaxOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hu : simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
      simplexCoordMap_mem_reformulatedFeasibleSet (by omega) hW hv
    have hmax_u := (isLocalMaxOn_regularSimplexTensor_iff m (by omega) hW v).mp hmax
    obtain ⟨π, hπ⟩ := (isLocalMaxOn_reformulated_iff_odd hm hodd hn hu).mp hmax_u
    obtain ⟨j, _, hj_inv⟩ := exists_frameCol_of_permMatrix_twoBlockVec_one hn hW π
    refine ⟨j, ?_⟩
    calc v = simplexCoordInv W (simplexCoordMap W v) :=
          (simplexCoordInv_simplexCoordMap (by omega) hW v).symm
      _ = (W.frameCol j).ofLp := by rw [hπ, hj_inv]
  · rintro ⟨j, rfl⟩
    exact isLocalMaxOn_regularSimplexTensor_frameCol hn hm hW j

/-- For odd `m ≥ 3`, `n ≥ 3`, and a regular simplex frame `W`, a vector `v : Fin (n - 1) → ℝ` is a
strict local maximizer of `(regularSimplexTensor m W).homogForm` on
`CubicTensor.l2UnitSphere (n - 1)` if and only if `v` is one of the frame columns
`(W.frameCol j).ofLp`. -/
theorem isStrictLocalMaxOn_regularSimplexTensor_iff_odd {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 3 ≤ n) {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : Fin (n - 1) → ℝ) :
    IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
        (CubicTensor.l2UnitSphere (n - 1)) v ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (isLocalMaxOn_regularSimplexTensor_iff_odd hm hodd hn hW
      ((isStrictLocalMaxOn_iff _ _ _).mp h).1).mp h.isLocalMaxOn
  · rintro ⟨j, rfl⟩
    have hnm : (n, m) ≠ (3, 4) := fun h ↦ by
      have hm4 := congrArg Prod.snd h
      dsimp at hm4
      subst hm4
      exact (Nat.not_odd_iff_even.mpr ⟨2, rfl⟩) hodd
    exact isStrictLocalMaxOn_regularSimplexTensor_frameCol hn hm hnm hW j

/-- For even `m ≥ 4` and `n ≥ 3` with `(n, m) ≠ (3, 4)`, a feasible vector
`u ∈ reformulatedFeasibleSet n` is a local maximizer of `reformulatedObj m` on
`reformulatedFeasibleSet n` if and only if either `u` or `-u` is a permutation of the `k = 1`
canonical two-block vector. -/
theorem isLocalMaxOn_reformulated_iff_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m) (hn : 3 ≤ n)
    (hnm : (n, m) ≠ (3, 4)) {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) :
    IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u ↔
      ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) ∨
          u = -(π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · obtain ⟨hkkt, _⟩ :=
      isReformulatedKKT_and_hessian_nonpos_of_isLocalMaxOn (by omega) (by omega) hu hmax
    have hstat : IsReformulatedStationary m u :=
      (isReformulatedStationary_iff m u).mpr ⟨_, _, hkkt⟩
    have hmax_neg : IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (-u) :=
      isLocalMaxOn_reformulated_neg_of_even heven hmax
    have hstat_neg : IsReformulatedStationary m (-u) := hstat.neg (by omega)
    rcases isReformulatedStationary_even_projective_structure hm heven hstat with
      ⟨k, hk1, hhalf, π, hu_eq | hneg_eq⟩ |
      ⟨p, q, s, hp, hq, hs, hpqs, c, d, e, hed, hd0, hc0, π, hu_eq | hneg_eq⟩
    · by_cases hk : k = 1
      · subst hk
        exact ⟨π, Or.inl hu_eq⟩
      · exact False.elim (not_isLocalMaxOn_twoBlockVec_of_two_le_le_half_of_even
          hm heven (by omega) hhalf π (hu_eq ▸ hmax))
    · by_cases hk : k = 1
      · subst hk
        exact ⟨π, Or.inr (neg_eq_iff_eq_neg.mp hneg_eq)⟩
      · exact False.elim (not_isLocalMaxOn_twoBlockVec_of_two_le_le_half_of_even
          hm heven (by omega) hhalf π (hneg_eq ▸ hmax_neg))
    · exact False.elim (not_isLocalMaxOn_threeBlockVec_of_even hm heven hnm hp hq hs hpqs
        hed (by linarith) (hu_eq ▸ hstat) (hu_eq ▸ hmax))
    · exact False.elim (not_isLocalMaxOn_threeBlockVec_of_even hm heven hnm hp hq hs hpqs
        hed (by linarith) (hneg_eq ▸ hstat_neg) (hneg_eq ▸ hmax_neg))
  · rintro ⟨π, rfl | rfl⟩
    · exact isLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm π
    · exact isLocalMaxOn_reformulated_neg_of_even heven
        (isLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm π)

/-- For even `m ≥ 4` and `n ≥ 3` with `(n, m) ≠ (3, 4)`, a vector `u : Fin n → ℝ` is a strict
local maximizer of `reformulatedObj m` on `reformulatedFeasibleSet n` if and only if either `u` or
`-u` is a permutation of the `k = 1` canonical two-block vector. -/
theorem isStrictLocalMaxOn_reformulated_iff_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hn : 3 ≤ n) (hnm : (n, m) ≠ (3, 4)) (u : Fin n → ℝ) :
    IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) u ↔
      ∃ π : Equiv.Perm (Fin n),
        u = π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1) ∨
          u = -(π.permMatrix ℝ *ᵥ twoBlockVec n 1 (twoValPos n 1) (twoValNeg n 1)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (isLocalMaxOn_reformulated_iff_even hm heven hn hnm
      ((isStrictLocalMaxOn_iff _ _ _).mp h).1).mp h.isLocalMaxOn
  · rintro ⟨π, rfl | rfl⟩
    · exact isStrictLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm π
    · exact isStrictLocalMaxOn_reformulated_neg_of_even heven
        (isStrictLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm π)

/-- For even `m ≥ 4`, `n ≥ 3`, `(n, m) ≠ (3, 4)`, and a regular simplex frame `W`, a unit vector
`v ∈ CubicTensor.l2UnitSphere (n - 1)` is a local maximizer of
`(regularSimplexTensor m W).homogForm` on `CubicTensor.l2UnitSphere (n - 1)` if and only if `v`
equals `(W.frameCol j).ofLp` or `-(W.frameCol j).ofLp` for some `j : Fin n`. -/
theorem isLocalMaxOn_regularSimplexTensor_iff_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hn : 3 ≤ n) (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) {v : Fin (n - 1) → ℝ}
    (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    IsLocalMaxOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp ∨ v = -(W.frameCol j).ofLp := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · have hu : simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
      simplexCoordMap_mem_reformulatedFeasibleSet (by omega) hW hv
    have hmax_u := (isLocalMaxOn_regularSimplexTensor_iff m (by omega) hW v).mp hmax
    obtain ⟨π, hpos | hneg⟩ := (isLocalMaxOn_reformulated_iff_even hm heven hn hnm hu).mp hmax_u
    · obtain ⟨j, _, hj_inv⟩ := exists_frameCol_of_permMatrix_twoBlockVec_one hn hW π
      refine ⟨j, Or.inl ?_⟩
      calc v = simplexCoordInv W (simplexCoordMap W v) :=
            (simplexCoordInv_simplexCoordMap (by omega) hW v).symm
        _ = (W.frameCol j).ofLp := by rw [hpos, hj_inv]
    · obtain ⟨j, _, hj_inv⟩ := exists_frameCol_of_permMatrix_twoBlockVec_one hn hW π
      refine ⟨j, Or.inr ?_⟩
      calc v = simplexCoordInv W (simplexCoordMap W v) :=
            (simplexCoordInv_simplexCoordMap (by omega) hW v).symm
        _ = -(W.frameCol j).ofLp := by rw [hneg, simplexCoordInv_neg, hj_inv]
  · rintro ⟨j, rfl | rfl⟩
    · exact isLocalMaxOn_regularSimplexTensor_frameCol hn (by omega) hW j
    · rw [isLocalMaxOn_regularSimplexTensor_iff m (by omega) hW, simplexCoordMap_neg,
        simplexCoordMap_frameCol_eq hn hW j]
      exact isLocalMaxOn_reformulated_neg_of_even heven
        (isLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm _)

/-- For even `m ≥ 4`, `n ≥ 3`, `(n, m) ≠ (3, 4)`, and a regular simplex frame `W`, a vector
`v : Fin (n - 1) → ℝ` is a strict local maximizer of `(regularSimplexTensor m W).homogForm` on
`CubicTensor.l2UnitSphere (n - 1)` if and only if `v` equals `(W.frameCol j).ofLp` or
`-(W.frameCol j).ofLp` for some `j : Fin n`. -/
theorem isStrictLocalMaxOn_regularSimplexTensor_iff_even {m n : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hn : 3 ≤ n) (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (v : Fin (n - 1) → ℝ) :
    IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
        (CubicTensor.l2UnitSphere (n - 1)) v ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp ∨ v = -(W.frameCol j).ofLp := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · exact (isLocalMaxOn_regularSimplexTensor_iff_even hm heven hn hnm hW
      ((isStrictLocalMaxOn_iff _ _ _).mp h).1).mp h.isLocalMaxOn
  · rintro ⟨j, rfl | rfl⟩
    · exact isStrictLocalMaxOn_regularSimplexTensor_frameCol hn (by omega) hnm hW j
    · have hv_neg : -(W.frameCol j).ofLp ∈ CubicTensor.l2UnitSphere (n - 1) :=
        CubicTensor.neg_mem_l2UnitSphere (frameCol_mem_l2UnitSphere hn hW j)
      rw [isStrictLocalMaxOn_regularSimplexTensor_iff m (by omega) hW hv_neg,
        simplexCoordMap_neg, simplexCoordMap_frameCol_eq hn hW j]
      exact isStrictLocalMaxOn_reformulated_neg_of_even heven
        (isStrictLocalMaxOn_twoBlockVec_one_of_even hm heven hn hnm _)

/-! ### Projective local-maximizer unification and open robust-eigenvector conjecture bridge -/

/-- Unconditionally for every `n ≥ 3`, `m ≥ 3` with `(n, m) ≠ (3, 4)`, and every regular simplex
frame `W`, either `v` or `-v` is a strict local maximizer of
`(regularSimplexTensor m W).homogForm` on `CubicTensor.l2UnitSphere (n - 1)` if and only if `v`
equals `(W.frameCol j).ofLp` or `-(W.frameCol j).ofLp` for some `j : Fin n`. -/
theorem isStrictLocalMaxOn_or_neg_regularSimplexTensor_iff {m n : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (v : Fin (n - 1) → ℝ) :
    (IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
        (CubicTensor.l2UnitSphere (n - 1)) v ∨
      IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
        (CubicTensor.l2UnitSphere (n - 1)) (-v)) ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp ∨ v = -(W.frameCol j).ofLp := by
  rcases Nat.even_or_odd m with heven | hodd
  · have hm4 : 4 ≤ m := by obtain ⟨r, rfl⟩ := heven; omega
    rw [isStrictLocalMaxOn_regularSimplexTensor_iff_even hm4 heven hn hnm hW v,
      isStrictLocalMaxOn_regularSimplexTensor_iff_even hm4 heven hn hnm hW (-v)]
    constructor
    · rintro (⟨j, h⟩ | ⟨j, h | h⟩)
      · exact ⟨j, h⟩
      · exact ⟨j, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
      · exact ⟨j, Or.inl (neg_inj.mp h)⟩
    · exact Or.inl
  · rw [isStrictLocalMaxOn_regularSimplexTensor_iff_odd hm hodd hn hW v,
      isStrictLocalMaxOn_regularSimplexTensor_iff_odd hm hodd hn hW (-v)]
    constructor
    · rintro (⟨j, h⟩ | ⟨j, h⟩)
      · exact ⟨j, Or.inl h⟩
      · exact ⟨j, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · rintro ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, neg_neg _⟩

/-- Conditional on `CubicTensor.RegularSimplexRobustEigenvectorConjecture`, for `n ≥ 3`, `m ≥ 3`
with `(n, m) ≠ (3, 4)`, and a regular simplex frame `W`, every column `(W.frameCol j).ofLp` is a
robust eigenvector of `regularSimplexTensor m W`. -/
theorem isRobustEigenvector_regularSimplexTensor_frameCol_of_conjecture
    (hConj : CubicTensor.RegularSimplexRobustEigenvectorConjecture) {m n : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (j : Fin n) :
    (regularSimplexTensor m W).IsRobustEigenvector (W.frameCol j).ofLp := by
  rw [regularSimplexTensor_def]
  exact CubicTensor.isRobustEigenvector_frameCol_of_conjecture hConj hn hm hnm
    ((isRegularSimplexFrame_iff n W).mp hW) j

/-- Conditional on `CubicTensor.RegularSimplexRobustEigenvectorConjecture`, for `n ≥ 3`, `m ≥ 3`
with `(n, m) ≠ (3, 4)`, and a regular simplex frame `W`, the robust eigenvectors of
`regularSimplexTensor m W` are precisely `±(W.frameCol j).ofLp` for `j : Fin n`. -/
theorem isRobustEigenvector_regularSimplexTensor_iff_of_conjecture
    (hConj : CubicTensor.RegularSimplexRobustEigenvectorConjecture) {m n : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).IsRobustEigenvector v ↔
      ∃ j : Fin n, v = (W.frameCol j).ofLp ∨ v = -(W.frameCol j).ofLp := by
  have hETF := (isRegularSimplexFrame_iff n W).mp hW
  rw [regularSimplexTensor_def]
  refine ⟨fun hrob ↦ (CubicTensor.regularSimplexRobustEigenvectorConjecture_iff.mp hConj
    hn hm hnm W hETF v hrob.mem_l2UnitSphere).mp hrob, ?_⟩
  rintro ⟨j, rfl | rfl⟩
  · exact CubicTensor.isRobustEigenvector_frameCol_of_conjecture hConj hn hm hnm hETF j
  · exact (CubicTensor.isRobustEigenvector_frameCol_of_conjecture hConj hn hm hnm hETF j).neg
      (by omega)

/-- Conditional on `CubicTensor.RegularSimplexRobustEigenvectorConjecture`, for `n ≥ 3`, `m ≥ 3`
with `(n, m) ≠ (3, 4)`, and a regular simplex frame `W`, a vector `v : Fin (n - 1) → ℝ` is a
robust eigenvector of `regularSimplexTensor m W` if and only if either `v` or `-v` is a strict
local maximizer of `(regularSimplexTensor m W).homogForm` on
`CubicTensor.l2UnitSphere (n - 1)`. -/
theorem isRobustEigenvector_iff_isStrictLocalMaxOn_of_conjecture
    (hConj : CubicTensor.RegularSimplexRobustEigenvectorConjecture) {m n : ℕ} (hn : 3 ≤ n)
    (hm : 3 ≤ m) (hnm : (n, m) ≠ (3, 4)) {W : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hW : IsRegularSimplexFrame n W) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).IsRobustEigenvector v ↔
      (IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
          (CubicTensor.l2UnitSphere (n - 1)) v ∨
        IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm
          (CubicTensor.l2UnitSphere (n - 1)) (-v)) :=
  (isRobustEigenvector_regularSimplexTensor_iff_of_conjecture hConj hn hm hnm hW v).trans
    (isStrictLocalMaxOn_or_neg_regularSimplexTensor_iff hn hm hnm hW v).symm

/-! ### End-to-end tetrahedron landscape witness (`n = 4`) -/

private lemma injective_frameCol_of_isRegularSimplexFrame {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) :
    Function.Injective (fun j : Fin n ↦ (W.frameCol j).ofLp) := by
  intro j₁ j₂ hcol
  dsimp at hcol
  by_contra hne
  have hgram_eq : (Wᵀ * W) j₁ j₂ = (Wᵀ * W) j₁ j₁ := by
    have h1 : (Wᵀ * W) j₁ j₂ = (W.frameCol j₁).ofLp ⬝ᵥ (W.frameCol j₂).ofLp := by
      simp [Matrix.mul_apply, dotProduct, Matrix.frameCol_apply]
    have h2 : (Wᵀ * W) j₁ j₁ = (W.frameCol j₁).ofLp ⬝ᵥ (W.frameCol j₁).ofLp := by
      simp [Matrix.mul_apply, dotProduct, Matrix.frameCol_apply]
    rw [h1, h2, hcol]
  rw [gram_eq_regularSimplexFrame hn hW] at hgram_eq
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.one_apply_eq,
    Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one] at hgram_eq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdiv_ne : (n : ℝ) / ((n : ℝ) - 1) ≠ 0 := (div_pos hn_pos hn1_pos).ne'
  have hsub := mul_left_cancel₀ hdiv_ne hgram_eq
  linarith

/-- Concrete regular-tetrahedron (`n = 4`) instantiation in `ℝ³` exhibiting a regular simplex
frame `W : Matrix (Fin 3) (Fin 4) ℝ` with four distinct columns `(W.frameCol j).ofLp` that are
strict local maximizers for both `m = 3` and `m = 4`, together with a two-valued unit vector `v₂`
(`k = 2`) that is a constrained saddle point for `m = 3` and a strict local minimizer for `m = 4`,
and a three-valued unit vector `v₃` (`p = 1, q = 2, s = 1`) that is a constrained saddle point for
`m = 4`. -/
theorem exists_tetrahedron_regularSimplexTensor_landscape :
    ∃ (W : Matrix (Fin 3) (Fin 4) ℝ) (v₂ v₃ : Fin 3 → ℝ),
      IsRegularSimplexFrame 4 W ∧
      Function.Injective (fun j : Fin 4 ↦ (W.frameCol j).ofLp) ∧
      (∀ j : Fin 4,
        IsStrictLocalMaxOn (regularSimplexTensor 3 (n := 4) W).homogForm
            (CubicTensor.l2UnitSphere 3) (W.frameCol j).ofLp ∧
          IsStrictLocalMaxOn (regularSimplexTensor 4 (n := 4) W).homogForm
            (CubicTensor.l2UnitSphere 3) (W.frameCol j).ofLp) ∧
      (simplexCoordMap W v₂ = twoBlockVec 4 2 (twoValPos 4 2) (twoValNeg 4 2) ∧
        IsSaddlePointOn (regularSimplexTensor 3 (n := 4) W).homogForm
          (CubicTensor.l2UnitSphere 3) v₂ ∧
        Optimization.IsStrictLocalMinOn (regularSimplexTensor 4 (n := 4) W).homogForm
          (CubicTensor.l2UnitSphere 3) v₂) ∧
      (simplexCoordMap W v₃ = ![1 / Real.sqrt 2, 0, 0, -1 / Real.sqrt 2] ∧
        IsSaddlePointOn (regularSimplexTensor 4 (n := 4) W).homogForm
          (CubicTensor.l2UnitSphere 3) v₃) := by
  obtain ⟨W, hW⟩ := exists_isRegularSimplexFrame (n := 4) (by decide)
  set u₂ : Fin 4 → ℝ := twoBlockVec 4 2 (twoValPos 4 2) (twoValNeg 4 2)
  have hu₂_perm : (1 : Equiv.Perm (Fin 4)).permMatrix ℝ *ᵥ u₂ = u₂ := by simp
  have hstat_u₂ : IsReformulatedStationary 3 u₂ := by
    rw [← hu₂_perm]
    exact isReformulatedStationary_permMatrix_twoBlockVec 3 (by decide) (by decide) 1
  obtain ⟨α₂, β₂, hkkt_u₂⟩ := (isReformulatedStationary_iff 3 u₂).mp hstat_u₂
  have hu₂_feas : u₂ ∈ reformulatedFeasibleSet 4 :=
    ((isReformulatedKKT_iff 3 u₂ α₂ β₂).mp hkkt_u₂).1
  let v₂ : Fin 3 → ℝ := simplexCoordInv W u₂
  have hv₂_mem : v₂ ∈ CubicTensor.l2UnitSphere 3 :=
    simplexCoordInv_mem_l2UnitSphere (by decide) hW hu₂_feas
  have hv₂_map : simplexCoordMap W v₂ = u₂ :=
    simplexCoordMap_simplexCoordInv (by decide) hW (mem_reformulatedFeasibleSet_iff.mp hu₂_feas).2
  set u₃ : Fin 4 → ℝ := ![1 / Real.sqrt 2, 0, 0, -1 / Real.sqrt 2]
  have hu₃_block : (1 : Equiv.Perm (Fin 4)).permMatrix ℝ *ᵥ
      threeBlockVec 4 1 2 (1 / Real.sqrt 2) 0 (-1 / Real.sqrt 2) = u₃ := by
    ext i; fin_cases i <;> simp [u₃, threeBlockVec_apply]
  have hu₃0 : u₃ 0 = 1 / Real.sqrt 2 := by simp [← hu₃_block, threeBlockVec_apply]
  have hu₃1 : u₃ 1 = 0 := by simp [← hu₃_block, threeBlockVec_apply]
  have hu₃2 : u₃ 2 = 0 := by simp [← hu₃_block, threeBlockVec_apply]
  have hu₃3 : u₃ 3 = -1 / Real.sqrt 2 := by simp [← hu₃_block, threeBlockVec_apply]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow2_pos : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
  have hpow2_neg : (-1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, neg_sq, one_pow, hsq2]
  have hkkt_u₃ : IsReformulatedKKT 4 u₃ (1 / 2) 0 := by
    rw [isReformulatedKKT_iff, mem_reformulatedFeasibleSet_iff]
    refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
    · simp only [dotProduct, Fin.sum_univ_four, hu₃0, hu₃1, hu₃2, hu₃3]
      linear_combination hpow2_pos + hpow2_neg
    · simp only [dotProduct, Fin.sum_univ_four, onesVec_apply, hu₃0, hu₃1, hu₃2, hu₃3]; ring
    · fin_cases i
      · simp only [Fin.zero_eta, hu₃0]
        rw [show (1 / Real.sqrt 2) ^ 3 - 1 / 2 * (1 / Real.sqrt 2) - 0 =
          ((1 / Real.sqrt 2) ^ 2 - 1 / 2) * (1 / Real.sqrt 2) by ring, hpow2_pos]; ring
      · simp [hu₃1]
      · change u₃ 2 ^ 3 - 1 / 2 * u₃ 2 - 0 = 0; simp [hu₃2]
      · change u₃ 3 ^ 3 - 1 / 2 * u₃ 3 - 0 = 0
        rw [hu₃3, show (-1 / Real.sqrt 2) ^ 3 - 1 / 2 * (-1 / Real.sqrt 2) - 0 =
          ((-1 / Real.sqrt 2) ^ 2 - 1 / 2) * (-1 / Real.sqrt 2) by ring, hpow2_neg]; ring
  have hu₃_feas : u₃ ∈ reformulatedFeasibleSet 4 :=
    ((isReformulatedKKT_iff 4 u₃ (1 / 2) 0).mp hkkt_u₃).1
  let v₃ : Fin 3 → ℝ := simplexCoordInv W u₃
  have hv₃_mem : v₃ ∈ CubicTensor.l2UnitSphere 3 :=
    simplexCoordInv_mem_l2UnitSphere (by decide) hW hu₃_feas
  have hv₃_map : simplexCoordMap W v₃ = u₃ :=
    simplexCoordMap_simplexCoordInv (by decide) hW (mem_reformulatedFeasibleSet_iff.mp hu₃_feas).2
  refine ⟨W, v₂, v₃, hW, injective_frameCol_of_isRegularSimplexFrame (by decide) hW,
    fun j ↦ ⟨isStrictLocalMaxOn_regularSimplexTensor_frameCol (by decide) (by decide)
        (by decide) hW j,
      isStrictLocalMaxOn_regularSimplexTensor_frameCol (by decide) (by decide) (by decide) hW j⟩,
    ⟨hv₂_map, ?_, ?_⟩, ⟨hv₃_map, ?_⟩⟩
  · rw [isSaddlePointOn_regularSimplexTensor_iff 3 (by decide) hW hv₂_mem, hv₂_map, ← hu₂_perm]
    exact isSaddlePointOn_twoBlockVec_le_half_of_odd (by decide) ⟨1, rfl⟩ (by decide)
      (by decide) 1
  · rw [isStrictLocalMinOn_regularSimplexTensor_iff 4 (by decide) hW hv₂_mem, hv₂_map, ← hu₂_perm]
    exact isStrictLocalMinOn_twoBlockVec_of_even_pos (by decide) ⟨2, rfl⟩ (by decide)
      (by decide) evenSignPoly_four_four_two_pos 1
  · rw [isSaddlePointOn_regularSimplexTensor_iff 4 (by decide) hW hv₃_mem, hv₃_map, ← hu₃_block]
    have hpos : 0 < 1 / Real.sqrt 2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    have hneg : -1 / Real.sqrt 2 < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    exact isSaddlePointOn_threeBlockVec_of_even_two_le_q (s := 1) (by decide) ⟨2, rfl⟩
      (by decide) (by decide) (by decide) (by decide) hneg hpos
      (hu₃_block.symm ▸ (isReformulatedStationary_iff 4 u₃).mpr ⟨1 / 2, 0, hkkt_u₃⟩)

end Papers.arxiv_2303_00274
