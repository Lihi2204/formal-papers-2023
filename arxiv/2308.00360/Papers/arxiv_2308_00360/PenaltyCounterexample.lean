module

public import Papers.arxiv_2308_00360.PenaltyConvergence

/-!
# Counterexample to Tied-Argmax Subsequence Equality

Concrete unequal-block interacting computational protein design (CPD) instance (`l = ![2, 3]`,
`m = 5`, symmetric block-hollow nonzero `B`) with a geometric penalty schedule `σ k = 2 * 2 ^ k`
and an exact global penalty-minimizer sequence `x^k` converging to a fractional relaxation
optimum `z = (1/2, 1/2; 1, 0, 0)` that preserves an exact tie between the two rotamers in block
`0` for all `k`. This disproves the tied-argmax subsequence equality claim in Section 4 /
Appendix A of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v1`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`), while
confirming the sharp subset repair on the same instance.

## Main declarations

- `Papers.arxiv_2308_00360.penaltyCounterexampleCount`,
  `Papers.arxiv_2308_00360.penaltyCounterexampleSelfEnergy`,
  `Papers.arxiv_2308_00360.penaltyCounterexamplePairEnergy`,
  `Papers.arxiv_2308_00360.penaltyCounterexampleSigma`,
  `Papers.arxiv_2308_00360.penaltyCounterexampleLim`,
  `Papers.arxiv_2308_00360.penaltyCounterexampleSeq`.
- `Papers.arxiv_2308_00360.theorem3_iii_counterexample`: disproof of strict argmax-support
  equality `argmaxSupport (x k) = posSupport xStar` under all standing assumptions.
- `Papers.arxiv_2308_00360.theorem3_iii_counterexample_subset_repair`: verification of the
  sharp inclusion `posSupport xStar ⊆ argmaxSupport (x k)` on the same counterexample sequence.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v1`):

- Section 4, `\label{theorem3}`(iii) (lines 394–397) and Appendix A
  (`\label{appendixa}`, lines 886–896): `penaltyCounterexampleSeq`, `penaltyCounterexampleLim`,
  `theorem3_iii_counterexample`, `theorem3_iii_counterexample_subset_repair`.

## Formalization Notes

- In `\label{theorem3}`(iii) (`interactnlmsample.tex`, lines 394–397 and Appendix A,
  lines 886–896), when a fractional relaxation optimum `z` satisfies `‖z‖₀ > n` and
  `1 < |J_i(z)|` for some block `i`, the stated conclusion claims an infinite subsequence
  `K' ⊆ K` and a QSAP-optimal `x^*` with `J^k = Γ^*` for all `k ≥ k₀`, `k ∈ K'`. Even along an
  exact global penalty-minimizer sequence under a geometric penalty schedule, `x^k` can preserve
  a persistent blockwise tie (`|J_0^k| = 2 > 1`) for every `k`, refuting `J^k = Γ^*`
  (`Papers.arxiv_2308_00360.theorem3_iii_counterexample`), whereas the inclusion `Γ^* ⊆ J^k`
  (`Papers.arxiv_2308_00360.theorem3_iii_counterexample_subset_repair`) remains valid.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_2308_00360

/-! ### Counterexample to Tied-Argmax Subsequence Equality -/

section Counterexample

/-- Unequal rotamer counts `(2, 3)` for the tied-argmax counterexample (`m = 5`). -/
def penaltyCounterexampleCount : Fin 2 → ℕ := ![2, 3]

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexampleCount`. -/
theorem penaltyCounterexampleCount_def : penaltyCounterexampleCount = ![2, 3] := rfl

@[simp]
lemma penaltyCounterexampleCount_zero : penaltyCounterexampleCount 0 = 2 := rfl

@[simp]
lemma penaltyCounterexampleCount_one : penaltyCounterexampleCount 1 = 3 := rfl

/-- Every position in `penaltyCounterexampleCount` has at least one rotamer. -/
instance instNeZeroPenaltyCounterexampleCount (i : Fin 2) :
    NeZero (penaltyCounterexampleCount i) := by
  fin_cases i <;> exact ⟨by simp⟩

private lemma ce_fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private lemma ce_fin_zero_cases (r : Fin (penaltyCounterexampleCount 0)) : r = 0 ∨ r = 1 := by
  fin_cases r <;> [left; right] <;> ext <;> simp

private lemma ce_fin_one_cases (s : Fin (penaltyCounterexampleCount 1)) :
    s = 0 ∨ s = 1 ∨ s = 2 := by
  fin_cases s <;> [left; (right; left); (right; right)] <;> ext <;> simp

/-- Rotamer self-energies `u 0 = ![1, 1]`, `u 1 = ![1, 2, 5]` for the counterexample. -/
def penaltyCounterexampleSelfEnergy (i : Fin 2)
    (r : Fin (penaltyCounterexampleCount i)) : ℝ :=
  if i = 0 then 1 else if r.1 = 0 then 1 else if r.1 = 1 then 2 else 5

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexampleSelfEnergy`. -/
theorem penaltyCounterexampleSelfEnergy_def (i : Fin 2)
    (r : Fin (penaltyCounterexampleCount i)) :
    penaltyCounterexampleSelfEnergy i r =
      if i = 0 then (1 : ℝ) else if r.1 = 0 then 1 else if r.1 = 1 then 2 else 5 := rfl

private lemma ce_self_00 : penaltyCounterexampleSelfEnergy 0 0 = 1 := by
  rw [penaltyCounterexampleSelfEnergy_def]; simp
private lemma ce_self_01 : penaltyCounterexampleSelfEnergy 0 1 = 1 := by
  rw [penaltyCounterexampleSelfEnergy_def]; simp
private lemma ce_self_10 : penaltyCounterexampleSelfEnergy 1 0 = 1 := by
  rw [penaltyCounterexampleSelfEnergy_def]; simp
private lemma ce_self_11 : penaltyCounterexampleSelfEnergy 1 1 = 2 := by
  rw [penaltyCounterexampleSelfEnergy_def]; simp
private lemma ce_self_12 : penaltyCounterexampleSelfEnergy 1 2 = 5 := by
  rw [penaltyCounterexampleSelfEnergy_def]; simp

private lemma sum_ce_block_zero (g : Fin (penaltyCounterexampleCount 0) → ℝ) :
    ∑ r, g r = g 0 + g 1 := Fin.sum_univ_two g

private lemma sum_ce_block_one (g : Fin (penaltyCounterexampleCount 1) → ℝ) :
    ∑ r, g r = g 0 + g 1 + g 2 := Fin.sum_univ_three g

/-- Nonzero pairwise interaction energies `w` (`i < j`) with block
`B_{01} = [[1, 5, 6], [1, 5, 6]]`, producing a rank-1 interaction symmetric between the two
rotamers at position `0`. -/
def penaltyCounterexamplePairEnergy (i j : Fin 2) (_ : i < j)
    (_ : Fin (penaltyCounterexampleCount i)) (s : Fin (penaltyCounterexampleCount j)) : ℝ :=
  if s.1 = 0 then 1 else if s.1 = 1 then 5 else 6

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexamplePairEnergy`. -/
theorem penaltyCounterexamplePairEnergy_def (i j : Fin 2) (hij : i < j)
    (r : Fin (penaltyCounterexampleCount i)) (s : Fin (penaltyCounterexampleCount j)) :
    penaltyCounterexamplePairEnergy i j hij r s =
      if s.1 = 0 then (1 : ℝ) else if s.1 = 1 then 5 else 6 := rfl

private lemma ce_pair_r0 (h : (0 : Fin 2) < 1) (r : Fin (penaltyCounterexampleCount 0)) :
    penaltyCounterexamplePairEnergy 0 1 h r 0 = 1 := by
  rw [penaltyCounterexamplePairEnergy_def]; simp
private lemma ce_pair_r1 (h : (0 : Fin 2) < 1) (r : Fin (penaltyCounterexampleCount 0)) :
    penaltyCounterexamplePairEnergy 0 1 h r 1 = 5 := by
  rw [penaltyCounterexamplePairEnergy_def]; simp
private lemma ce_pair_r2 (h : (0 : Fin 2) < 1) (r : Fin (penaltyCounterexampleCount 0)) :
    penaltyCounterexamplePairEnergy 0 1 h r 2 = 6 := by
  rw [penaltyCounterexamplePairEnergy_def]; simp

private lemma qsapObj_ce_eq (x : (Σ i : Fin 2, Fin (penaltyCounterexampleCount i)) → ℝ) :
    qsapObj (cpdLinearVec penaltyCounterexampleSelfEnergy)
        (cpdInteractionMat penaltyCounterexamplePairEnergy) x =
      ((x ⟨0, 0⟩ + x ⟨0, 1⟩) + (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩) +
        (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + x ⟨1, 1⟩ + x ⟨1, 2⟩)) +
        (x ⟨1, 1⟩ + 4 * x ⟨1, 2⟩ +
          4 * (x ⟨0, 0⟩ + x ⟨0, 1⟩) * x ⟨1, 1⟩ +
          5 * (x ⟨0, 0⟩ + x ⟨0, 1⟩) * x ⟨1, 2⟩) := by
  rw [qsapObj_cpd_eq_cpdObj, cpdObj_def]
  have hlin : (∑ i : Fin 2, ∑ r : Fin (penaltyCounterexampleCount i),
      penaltyCounterexampleSelfEnergy i r * x ⟨i, r⟩) =
      (x ⟨0, 0⟩ + x ⟨0, 1⟩) + (x ⟨1, 0⟩ + 2 * x ⟨1, 1⟩ + 5 * x ⟨1, 2⟩) := by
    rw [Fin.sum_univ_two, sum_ce_block_zero, sum_ce_block_one,
      ce_self_00, ce_self_01, ce_self_10, ce_self_11, ce_self_12]; ring
  have hquad : (∑ i : Fin 2, ∑ j : Fin 2,
      if h : i < j then
        ∑ r, ∑ s, penaltyCounterexamplePairEnergy i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩
      else 0) =
      (x ⟨0, 0⟩ + x ⟨0, 1⟩) * (x ⟨1, 0⟩ + 5 * x ⟨1, 1⟩ + 6 * x ⟨1, 2⟩) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : ¬ (0 : Fin 2) < 0 := by decide
    have h01 : (0 : Fin 2) < 1 := by decide
    have h10 : ¬ (1 : Fin 2) < 0 := by decide
    have h11 : ¬ (1 : Fin 2) < 1 := by decide
    simp only [h00, ↓reduceDIte, h01, h10, h11, zero_add, add_zero]
    rw [sum_ce_block_zero, sum_ce_block_one, sum_ce_block_one,
      ce_pair_r0, ce_pair_r1, ce_pair_r2, ce_pair_r0, ce_pair_r1, ce_pair_r2]; ring
  rw [hlin, hquad]; ring

/-- Geometric penalty parameter sequence `σ k = 2 * 2 ^ k` for the counterexample. -/
noncomputable def penaltyCounterexampleSigma (k : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ k

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexampleSigma`. -/
theorem penaltyCounterexampleSigma_def (k : ℕ) :
    penaltyCounterexampleSigma k = 2 * (2 : ℝ) ^ k := rfl

/-- Fractional relaxation optimum `z = (1/2, 1/2; 1, 0, 0)` for the counterexample. -/
noncomputable def penaltyCounterexampleLim :
    (Σ i : Fin 2, Fin (penaltyCounterexampleCount i)) → ℝ :=
  fun p ↦ if p.1 = 0 then (1 / 2 : ℝ) else if p.2.1 = 0 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexampleLim`. -/
theorem penaltyCounterexampleLim_def :
    penaltyCounterexampleLim = fun p : Σ i : Fin 2, Fin (penaltyCounterexampleCount i) ↦
      if p.1 = 0 then (1 / 2 : ℝ) else if p.2.1 = 0 then 1 else 0 := rfl

private lemma ce_lim_00 : penaltyCounterexampleLim ⟨0, 0⟩ = 1 / 2 := by
  rw [penaltyCounterexampleLim_def]; simp
private lemma ce_lim_01 : penaltyCounterexampleLim ⟨0, 1⟩ = 1 / 2 := by
  rw [penaltyCounterexampleLim_def]; simp
private lemma ce_lim_10 : penaltyCounterexampleLim ⟨1, 0⟩ = 1 := by
  rw [penaltyCounterexampleLim_def]; simp
private lemma ce_lim_11 : penaltyCounterexampleLim ⟨1, 1⟩ = 0 := by
  rw [penaltyCounterexampleLim_def]; simp
private lemma ce_lim_12 : penaltyCounterexampleLim ⟨1, 2⟩ = 0 := by
  rw [penaltyCounterexampleLim_def]; simp

/-- Penalty-minimizer iterate sequence `x k` converging to `penaltyCounterexampleLim` while
preserving an exact tie `x k ⟨0, 0⟩ = x k ⟨0, 1⟩ > 0` at every iteration `k`. -/
noncomputable def penaltyCounterexampleSeq (k : ℕ) :
    (Σ i : Fin 2, Fin (penaltyCounterexampleCount i)) → ℝ :=
  match k with
  | 0 => penaltyCounterexampleLim
  | m + 1 =>
    let t := (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)
    fun p ↦ if p.1 = 0 then t / 2 else if p.2.1 = 0 then t else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.penaltyCounterexampleSeq`. -/
theorem penaltyCounterexampleSeq_def (k : ℕ) :
    penaltyCounterexampleSeq k = match k with
      | 0 => penaltyCounterexampleLim
      | m + 1 =>
        let t := (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)
        fun p ↦ if p.1 = 0 then t / 2 else if p.2.1 = 0 then t else 0 := rfl

private lemma ce_seq_zero : penaltyCounterexampleSeq 0 = penaltyCounterexampleLim := rfl

private lemma ce_seq_succ (m : ℕ) (p : Σ i : Fin 2, Fin (penaltyCounterexampleCount i)) :
    penaltyCounterexampleSeq (m + 1) p =
      let t := (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)
      if p.1 = 0 then t / 2 else if p.2.1 = 0 then t else 0 := rfl

private lemma ce_seq_succ_00 (m : ℕ) :
    penaltyCounterexampleSeq (m + 1) ⟨0, 0⟩ =
      ((penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)) / 2 := by
  rw [ce_seq_succ]; simp
private lemma ce_seq_succ_01 (m : ℕ) :
    penaltyCounterexampleSeq (m + 1) ⟨0, 1⟩ =
      ((penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)) / 2 := by
  rw [ce_seq_succ]; simp
private lemma ce_seq_succ_10 (m : ℕ) :
    penaltyCounterexampleSeq (m + 1) ⟨1, 0⟩ =
      (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1) := by
  rw [ce_seq_succ]; simp [(by decide : (1 : Fin 2) ≠ 0)]
private lemma ce_seq_succ_11 (m : ℕ) : penaltyCounterexampleSeq (m + 1) ⟨1, 1⟩ = 0 := by
  rw [ce_seq_succ]; simp [(by decide : (1 : Fin 2) ≠ 0)]
private lemma ce_seq_succ_12 (m : ℕ) : penaltyCounterexampleSeq (m + 1) ⟨1, 2⟩ = 0 := by
  rw [ce_seq_succ]; simp [(by decide : (1 : Fin 2) ≠ 0)]

private lemma ce_sigma_ge_two (m : ℕ) : 2 ≤ penaltyCounterexampleSigma m := by
  rw [penaltyCounterexampleSigma_def]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]

private lemma ce_isPenaltyOptimal (m : ℕ) :
    IsPenaltyOptimal (cpdLinearVec penaltyCounterexampleSelfEnergy)
      (cpdInteractionMat penaltyCounterexamplePairEnergy)
      (penaltyCounterexampleSigma m) (penaltyCounterexampleSeq (m + 1)) := by
  have hσ2 : 2 ≤ penaltyCounterexampleSigma m := ce_sigma_ge_two m
  let σ : ℝ := penaltyCounterexampleSigma m
  let t : ℝ := (σ - 1) / (σ + 1)
  have hσ1 : 0 < σ + 1 := by dsimp [σ]; linarith
  have ht_pos : 0 < t := div_pos (by dsimp [σ]; linarith) hσ1
  have ht_eq : (σ + 1) * t = σ - 1 := mul_div_cancel₀ _ hσ1.ne'
  refine ⟨fun ⟨i, r⟩ ↦ ?_, fun y hy ↦ ?_⟩
  · rcases ce_fin_two_cases i with rfl | rfl
    · rcases ce_fin_zero_cases r with rfl | rfl <;> [rw [ce_seq_succ_00]; rw [ce_seq_succ_01]] <;>
        positivity
    · rcases ce_fin_one_cases r with rfl | rfl | rfl
      · rw [ce_seq_succ_10]; exact ht_pos.le
      · rw [ce_seq_succ_11]
      · rw [ce_seq_succ_12]
  · rw [penaltyObj_def, penaltyObj_def, qsapObj_ce_eq, qsapObj_ce_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, sum_ce_block_zero, sum_ce_block_zero,
      sum_ce_block_one, sum_ce_block_one,
      ce_seq_succ_00, ce_seq_succ_01, ce_seq_succ_10, ce_seq_succ_11, ce_seq_succ_12]
    let u0 := y ⟨0, 0⟩ + y ⟨0, 1⟩
    let u1 := y ⟨1, 0⟩ + y ⟨1, 1⟩ + y ⟨1, 2⟩
    have hu0_nn : 0 ≤ u0 := add_nonneg (hy.nonneg ⟨0, 0⟩) (hy.nonneg ⟨0, 1⟩)
    have hy11 : 0 ≤ y ⟨1, 1⟩ := hy.nonneg ⟨1, 1⟩
    have hy12 : 0 ≤ y ⟨1, 2⟩ := hy.nonneg ⟨1, 2⟩
    have hexcess : 0 ≤ y ⟨1, 1⟩ + 4 * y ⟨1, 2⟩ + 4 * u0 * y ⟨1, 1⟩ + 5 * u0 * y ⟨1, 2⟩ := by
      positivity
    let d0 := u0 - t
    let d1 := u1 - t
    have hdiff :
        (u0 + u1 + u0 * u1 + (σ / 2) * ((u0 - 1) ^ 2 + (u1 - 1) ^ 2)) -
          (t / 2 + t / 2 + t + (t / 2 + t / 2) * t +
            (σ / 2) * ((t / 2 + t / 2 - 1) ^ 2 + (t + 0 + 0 - 1) ^ 2)) =
          (1 + t + σ * (t - 1)) * (d0 + d1) +
            (1 / 2 : ℝ) * ((σ - 1) * (d0 ^ 2 + d1 ^ 2) + (d0 + d1) ^ 2) := by
      dsimp [d0, d1]; ring
    have hstat : 1 + t + σ * (t - 1) = 0 := by linarith
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ((σ - 1) * (d0 ^ 2 + d1 ^ 2) + (d0 + d1) ^ 2) := by
      have hσ_sub : 0 ≤ σ - 1 := by dsimp [σ]; linarith
      nlinarith [sq_nonneg d0, sq_nonneg d1, sq_nonneg (d0 + d1)]
    rw [hstat, zero_mul, zero_add] at hdiff
    have hstep :
        (t / 2 + t / 2 + t + (t / 2 + t / 2) * t +
          (0 + 4 * 0 + 4 * (t / 2 + t / 2) * 0 + 5 * (t / 2 + t / 2) * 0)) +
          (σ / 2) * ((t / 2 + t / 2 - 1) ^ 2 + (t + 0 + 0 - 1) ^ 2) ≤
        (u0 + u1 + u0 * u1 +
          (y ⟨1, 1⟩ + 4 * y ⟨1, 2⟩ + 4 * u0 * y ⟨1, 1⟩ + 5 * u0 * y ⟨1, 2⟩)) +
          (σ / 2) * ((u0 - 1) ^ 2 + (u1 - 1) ^ 2) := by linarith
    simpa [σ, t, u0, u1] using hstep

private lemma ce_isRelaxationFeasible : IsRelaxationFeasible penaltyCounterexampleLim := by
  rw [isRelaxationFeasible_iff]
  refine ⟨fun i ↦ ?_, fun i r ↦ ?_⟩
  · rcases ce_fin_two_cases i with rfl | rfl
    · rw [sum_ce_block_zero, ce_lim_00, ce_lim_01]; norm_num
    · rw [sum_ce_block_one, ce_lim_10, ce_lim_11, ce_lim_12]; norm_num
  · rcases ce_fin_two_cases i with rfl | rfl
    · rcases ce_fin_zero_cases r with rfl | rfl <;> [rw [ce_lim_00]; rw [ce_lim_01]] <;> norm_num
    · rcases ce_fin_one_cases r with rfl | rfl | rfl
      · rw [ce_lim_10]; norm_num
      · rw [ce_lim_11]
      · rw [ce_lim_12]

private lemma ce_tendsto :
    Filter.Tendsto penaltyCounterexampleSeq
      (Filter.atTop ⊓ Filter.principal (Set.Ici 1)) (𝓝 penaltyCounterexampleLim) := by
  have hgeom : IsGeometricPenaltySeq 2 2 penaltyCounterexampleSigma := by
    rw [isGeometricPenaltySeq_iff]
    exact ⟨by norm_num, by norm_num, by rw [penaltyCounterexampleSigma_def]; norm_num,
      fun k ↦ by
        rw [penaltyCounterexampleSigma_def, penaltyCounterexampleSigma_def, pow_succ]
        ring⟩
  have ht_tend : Filter.Tendsto
      (fun m ↦ (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1))
      Filter.atTop (𝓝 1) := by
    have heq :
        (fun m ↦ (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1)) =
        (fun m ↦ 1 - 2 / (penaltyCounterexampleSigma m + 1)) := by
      ext m; have hpos : 0 < penaltyCounterexampleSigma m + 1 := by linarith [ce_sigma_ge_two m]
      field_simp; ring
    rw [heq]
    have hden := hgeom.tendsto_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  have hsucc : Filter.Tendsto (fun m ↦ penaltyCounterexampleSeq (m + 1))
      Filter.atTop (𝓝 penaltyCounterexampleLim) := by
    rw [tendsto_pi_nhds]
    rintro ⟨i, r⟩
    rcases ce_fin_two_cases i with rfl | rfl
    · rcases ce_fin_zero_cases r with rfl | rfl
      · simp_rw [ce_seq_succ_00, ce_lim_00]; exact ht_tend.div_const 2
      · simp_rw [ce_seq_succ_01, ce_lim_01]; exact ht_tend.div_const 2
    · rcases ce_fin_one_cases r with rfl | rfl | rfl
      · simp_rw [ce_seq_succ_10, ce_lim_10]; exact ht_tend
      · simp_rw [ce_seq_succ_11, ce_lim_11]; exact tendsto_const_nhds
      · simp_rw [ce_seq_succ_12, ce_lim_12]; exact tendsto_const_nhds
  exact ((Filter.tendsto_add_atTop_iff_nat 1).mp hsucc).mono_left inf_le_left

private lemma ce_isRelaxationOptimal :
    IsRelaxationOptimal (cpdLinearVec penaltyCounterexampleSelfEnergy)
      (cpdInteractionMat penaltyCounterexamplePairEnergy) penaltyCounterexampleLim := by
  refine ⟨ce_isRelaxationFeasible, fun y hy ↦ ?_⟩
  rw [qsapObj_ce_eq, qsapObj_ce_eq]
  have hsum0 : penaltyCounterexampleLim ⟨0, 0⟩ + penaltyCounterexampleLim ⟨0, 1⟩ = 1 := by
    rw [ce_lim_00, ce_lim_01]; norm_num
  have hsum1 : penaltyCounterexampleLim ⟨1, 0⟩ + penaltyCounterexampleLim ⟨1, 1⟩ +
      penaltyCounterexampleLim ⟨1, 2⟩ = 1 := by
    rw [ce_lim_10, ce_lim_11, ce_lim_12]; norm_num
  have hy0 := hy.sum_eq_one 0; rw [sum_ce_block_zero] at hy0
  have hy1 := hy.sum_eq_one 1; rw [sum_ce_block_one] at hy1
  rw [hsum0, hsum1, hy0, hy1, ce_lim_11, ce_lim_12]
  nlinarith [hy.nonneg 1 1, hy.nonneg 1 2]

private lemma ce_l0Norm_and_argmax :
    Fintype.card (Fin 2) < l0Norm penaltyCounterexampleLim ∧
      1 < (blockArgmax penaltyCounterexampleLim 0).card := by
  classical
  constructor
  · rw [l0Norm_eq_sum_blockL0Norm, Fin.sum_univ_two, blockL0Norm_def, blockL0Norm_def,
      Fintype.card_fin]
    have h0 : (Finset.univ.filter fun r : Fin (penaltyCounterexampleCount 0) ↦
        penaltyCounterexampleLim ⟨0, r⟩ ≠ 0) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases ce_fin_zero_cases r with rfl | rfl <;>
        [rw [ce_lim_00]; rw [ce_lim_01]] <;> norm_num
    have h1 : (Finset.univ.filter fun r : Fin (penaltyCounterexampleCount 1) ↦
        penaltyCounterexampleLim ⟨1, r⟩ ≠ 0) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases ce_fin_one_cases r with rfl | rfl | rfl
      · rw [ce_lim_10]; exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩
      · rw [ce_lim_11]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
      · rw [ce_lim_12]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.val h) (by simp)⟩
    rw [h0, h1, Finset.card_univ, Fintype.card_fin, penaltyCounterexampleCount_zero,
      Finset.card_singleton]
    decide
  · have h0 : blockArgmax penaltyCounterexampleLim 0 = Finset.univ := by
      ext r; rw [mem_blockArgmax_iff]
      refine ⟨fun _ ↦ Finset.mem_univ r, fun _ s ↦ ?_⟩
      rcases ce_fin_zero_cases r with rfl | rfl <;> rcases ce_fin_zero_cases s with rfl | rfl <;>
        simp [ce_lim_00, ce_lim_01]
    rw [h0, Finset.card_univ, Fintype.card_fin, penaltyCounterexampleCount_zero]; decide

/-- Explicit counterexample disproving the tied-argmax subsequence equality claim: there exist
a nondegenerate unequal-block interacting CPD instance (`l = ![2, 3]`, `B.IsSymm`,
`IsBlockHollow B`, `B ≠ 0`), a geometric penalty schedule `σ`, a global penalty-minimizer sequence
`x`, an infinite set `K ⊆ {k | 1 ≤ k}`, and a relaxation-optimal limit `z` with `l0Norm z > n`
and `1 < (blockArgmax z 0).card` such that `x` satisfies all assumptions of Algorithm 2 and the
subsequence limit hypotheses, yet NO infinite `K' ⊆ K`, threshold `k₀`, and QSAP-optimal (or
even QSAP-feasible) vector `xStar` satisfy `argmaxSupport (x k) = posSupport xStar` for all
`k ≥ k₀` in `K'`. -/
theorem theorem3_iii_counterexample :
    let a := cpdLinearVec penaltyCounterexampleSelfEnergy
    let B := cpdInteractionMat penaltyCounterexamplePairEnergy
    let σ := penaltyCounterexampleSigma
    let x := penaltyCounterexampleSeq
    let z := penaltyCounterexampleLim
    let K : Set ℕ := Set.Ici 1
    B.IsSymm ∧ IsBlockHollow B ∧ B ≠ 0 ∧
      IsGeometricPenaltySeq 2 2 σ ∧
      IsPenaltyMinimizerSeq a B σ x ∧
      K.Infinite ∧ (∀ k ∈ K, 1 ≤ k) ∧
      Filter.Tendsto x (Filter.atTop ⊓ Filter.principal K) (𝓝 z) ∧
      IsRelaxationOptimal a B z ∧
      Fintype.card (Fin 2) < l0Norm z ∧
      1 < (blockArgmax z 0).card ∧
      (∀ k, ⟨0, 0⟩ ∈ argmaxSupport (x k) ∧ ⟨0, 1⟩ ∈ argmaxSupport (x k)) ∧
      (∀ k, ⟨0, 0⟩ ∈ posSupport (x k) ∧ ⟨0, 1⟩ ∈ posSupport (x k)) ∧
      ¬ ∃ K' ⊆ K, K'.Infinite ∧ ∃ k₀ : ℕ, ∃ xStar,
        IsQSAPOptimal a B xStar ∧
          ∀ k, k₀ ≤ k → k ∈ K' → argmaxSupport (x k) = posSupport xStar := by
  classical
  dsimp only
  have hB_ne : cpdInteractionMat penaltyCounterexamplePairEnergy ≠ 0 := by
    intro hzero
    have hent := congr_fun (congr_fun hzero ⟨0, 0⟩) ⟨1, 0⟩
    rw [Matrix.zero_apply, cpdInteractionMat_apply_lt _ (by decide : (0 : Fin 2) < 1), ce_pair_r0]
      at hent
    norm_num at hent
  have hgeom : IsGeometricPenaltySeq 2 2 penaltyCounterexampleSigma := by
    rw [isGeometricPenaltySeq_iff]
    exact ⟨by norm_num, by norm_num, by rw [penaltyCounterexampleSigma_def]; norm_num,
      fun k ↦ by
        rw [penaltyCounterexampleSigma_def, penaltyCounterexampleSigma_def, pow_succ]
        ring⟩
  have hseq_tie_argmax : ∀ k,
      ⟨0, 0⟩ ∈ argmaxSupport (penaltyCounterexampleSeq k) ∧
      ⟨0, 1⟩ ∈ argmaxSupport (penaltyCounterexampleSeq k) := by
    intro k
    have heq : penaltyCounterexampleSeq k ⟨0, 0⟩ = penaltyCounterexampleSeq k ⟨0, 1⟩ := by
      cases k with
      | zero => rw [ce_seq_zero, ce_lim_00, ce_lim_01]
      | succ m => rw [ce_seq_succ_00, ce_seq_succ_01]
    simp only [mem_argmaxSupport_iff, mem_blockArgmax_iff]
    exact ⟨fun s ↦ by rcases ce_fin_zero_cases s with rfl | rfl; exacts [le_rfl, heq.symm.le],
      fun s ↦ by rcases ce_fin_zero_cases s with rfl | rfl; exacts [heq.le, le_rfl]⟩
  have hseq_tie_pos : ∀ k,
      ⟨0, 0⟩ ∈ posSupport (penaltyCounterexampleSeq k) ∧
      ⟨0, 1⟩ ∈ posSupport (penaltyCounterexampleSeq k) := by
    intro k
    simp only [mem_posSupport_iff]
    cases k with
    | zero => rw [ce_seq_zero, ce_lim_00, ce_lim_01]; norm_num
    | succ m =>
      have ht : 0 < (penaltyCounterexampleSigma m - 1) / (penaltyCounterexampleSigma m + 1) :=
        div_pos (by linarith [ce_sigma_ge_two m]) (by linarith [ce_sigma_ge_two m])
      rw [ce_seq_succ_00, ce_seq_succ_01]
      exact ⟨half_pos ht, half_pos ht⟩
  have hnot : ¬ ∃ K' ⊆ Set.Ici (1 : ℕ), K'.Infinite ∧ ∃ k₀ : ℕ, ∃ xStar,
      IsQSAPOptimal (cpdLinearVec penaltyCounterexampleSelfEnergy)
        (cpdInteractionMat penaltyCounterexamplePairEnergy) xStar ∧
        ∀ k, k₀ ≤ k → k ∈ K' →
          argmaxSupport (penaltyCounterexampleSeq k) = posSupport xStar := by
    rintro ⟨K', _, hK'_inf, k₀, xStar, hxStar, heq⟩
    obtain ⟨k, hkK', hk_gt⟩ := hK'_inf.exists_gt k₀
    have hk_eq := heq k hk_gt.le hkK'
    obtain ⟨h00, h01⟩ := hseq_tie_argmax k
    rw [hk_eq, mem_posSupport_iff] at h00 h01
    have hsum := hxStar.isQSAPFeasible.sum_eq_one 0
    rw [sum_ce_block_zero] at hsum
    have h00_1 : xStar ⟨0, 0⟩ = 1 :=
      (hxStar.isQSAPFeasible.eq_zero_or_eq_one 0 0).resolve_left h00.ne'
    have h01_1 : xStar ⟨0, 1⟩ = 1 :=
      (hxStar.isQSAPFeasible.eq_zero_or_eq_one 0 1).resolve_left h01.ne'
    linarith
  have hseq : IsPenaltyMinimizerSeq (cpdLinearVec penaltyCounterexampleSelfEnergy)
      (cpdInteractionMat penaltyCounterexamplePairEnergy) penaltyCounterexampleSigma
      penaltyCounterexampleSeq := by
    rw [isPenaltyMinimizerSeq_iff]
    exact ⟨hgeom.pos, hgeom.tendsto_atTop, ce_isRelaxationFeasible.isPenaltyFeasible,
      ce_isPenaltyOptimal⟩
  exact ⟨isSymm_cpdInteractionMat _, isBlockHollow_cpdInteractionMat _, hB_ne, hgeom, hseq,
    Set.Ici_infinite 1, fun _ hk ↦ hk, ce_tendsto, ce_isRelaxationOptimal,
    ce_l0Norm_and_argmax.1, ce_l0Norm_and_argmax.2, hseq_tie_argmax, hseq_tie_pos, hnot⟩

/-- Sharp subset repair applied to the counterexample sequence: although equality fails for all
large `k`, there exist an infinite subsequence `K' ⊆ Set.Ici 1`, `k₀ > 0`, and a QSAP-optimal
solution `xStar` satisfying `posSupport xStar ⊆ argmaxSupport (penaltyCounterexampleSeq k)` for
all `k ≥ k₀` in `K'`. -/
theorem theorem3_iii_counterexample_subset_repair :
    let a := cpdLinearVec penaltyCounterexampleSelfEnergy
    let B := cpdInteractionMat penaltyCounterexamplePairEnergy
    let x := penaltyCounterexampleSeq
    let K : Set ℕ := Set.Ici 1
    ∃ K' ⊆ K, K'.Infinite ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ xStar,
      IsQSAPOptimal a B xStar ∧
        ∀ k, k₀ ≤ k → k ∈ K' → posSupport xStar ⊆ argmaxSupport (x k) :=
  theorem3_iii_subset_repair (isSymm_cpdInteractionMat _) (isBlockHollow_cpdInteractionMat _)
    (Set.Ici_infinite 1) ce_tendsto ce_isRelaxationOptimal

end Counterexample

end Papers.arxiv_2308_00360
