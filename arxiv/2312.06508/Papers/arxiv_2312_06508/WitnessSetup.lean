module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.AdaptiveStepDefs

/-!
# Shared $K_2$ Witness Network, Delayed Schedule, and Step-Condition Helper

Lightweight shared setup on $K_2$ reused by `NonVacuityWitnesses`, `ErrataCounterexamples`, and
`ShrinkErrorCounterexample`:
- `twoNodeGraph`, `twoNodeMetroMatrix`, `twoNodeLazyMatrix`, and `twoNodeMetroMatrix_apply`;
- `altActiveSet`, `delayedThenCyclicTimestamp`, `asmPartialAsync_alt`, `exists_strictDelay_alt`,
  `cyclic_alt`, and `zeroDelay_alt`;
- `adaptStepCond_of_le_const` (global-Lipschitz sufficient condition for `adaptStepCond`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

/-- Complete 2-node undirected graph $K_2$ on `Fin 2`. -/
abbrev twoNodeGraph : SimpleGraph (Fin 2) := ⊤

theorem connected_twoNodeGraph : twoNodeGraph.Connected :=
  SimpleGraph.connected_top

/-- Metropolis averaging matrix on $K_2$ (all entries equal `1 / 2`). -/
noncomputable abbrev twoNodeMetroMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  metropolisMatrix twoNodeGraph

theorem isAveragingMatrix_twoNodeMetroMatrix :
    IsAveragingMatrix twoNodeGraph twoNodeMetroMatrix :=
  isAveragingMatrix_metropolisMatrix twoNodeGraph

/-- Lazy Metropolis averaging matrix on $K_2$ (symmetric, doubly stochastic, positive definite). -/
noncomputable abbrev twoNodeLazyMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  lazyMatrix twoNodeMetroMatrix

theorem twoNodeLazyMatrix_def : twoNodeLazyMatrix = lazyMatrix twoNodeMetroMatrix := by
  rfl

theorem isAveragingMatrix_twoNodeLazyMatrix :
    IsAveragingMatrix twoNodeGraph twoNodeLazyMatrix :=
  isAveragingMatrix_twoNodeMetroMatrix.lazy

theorem posDef_twoNodeLazyMatrix : twoNodeLazyMatrix.PosDef :=
  isAveragingMatrix_twoNodeMetroMatrix.posDef_lazy

/-- Alternating active index sets $K_0 = 2\mathbb{N}$, $K_1 = 2\mathbb{N} + 1$ on `Fin 2`. -/
def altActiveSet (i : Fin 2) : Set ℕ := {k | k % 2 = i.1}

/-- Delayed communication schedule on $K_2$ with delay `1` on early steps `k < 3` and `0` delay
from iteration `3` onward (exhibiting both partial asynchrony `(1, 1)` and `(eq:mkbest)`). -/
def delayedThenCyclicTimestamp (i j : Fin 2) (k : ℕ) : ℕ :=
  if i = j then k else if 1 ≤ k ∧ k < 3 then k - 1 else k

theorem asmPartialAsync_alt :
    AsmPartialAsync twoNodeGraph 1 1 altActiveSet delayedThenCyclicTimestamp := by
  refine ⟨fun i k ↦ ?_, fun i k _ ↦ by simp [delayedThenCyclicTimestamp], fun i j k _ _ ↦ ?_⟩
  · fin_cases i
    · by_cases hk : k % 2 = 0
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hk⟩
      · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [altActiveSet]; omega⟩
    · by_cases hk : k % 2 = 1
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hk⟩
      · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [altActiveSet]; omega⟩
  · dsimp [delayedThenCyclicTimestamp]; split_ifs <;> omega

theorem exists_strictDelay_alt :
    ∃ i j k, k ∈ altActiveSet i ∧ twoNodeGraph.Adj i j ∧ delayedThenCyclicTimestamp i j k ≠ k :=
  ⟨1, 0, 1, by simp [altActiveSet], by decide, by decide⟩

theorem cyclic_alt (r : ℕ) (i : Fin 2) :
    ∃ ℓ ∈ Finset.Ico r (r + 2), ℓ ∈ altActiveSet i := by
  fin_cases i
  · by_cases hr : r % 2 = 0
    · exact ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hr⟩
    · exact ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp [altActiveSet]; omega⟩
  · by_cases hr : r % 2 = 1
    · exact ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hr⟩
    · exact ⟨r + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp [altActiveSet]; omega⟩

theorem zeroDelay_alt (i j : Fin 2) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    delayedThenCyclicTimestamp i j ℓ = ℓ := by
  dsimp [delayedThenCyclicTimestamp]; split_ifs <;> omega

/-- Every entry of the Metropolis averaging matrix on $K_2$ equals `1 / 2`. -/
theorem twoNodeMetroMatrix_apply (i j : Fin 2) : twoNodeMetroMatrix i j = 1 / 2 := by
  have hcard : ∀ u : Fin 2, (twoNodeGraph.neighborSet u).ncard = 1 := fun u ↦ by
    fin_cases u
    · change (twoNodeGraph.neighborSet 0).ncard = 1
      rw [show twoNodeGraph.neighborSet 0 = {1} by ext v; fin_cases v <;> decide,
        Set.ncard_singleton]
    · change (twoNodeGraph.neighborSet 1).ncard = 1
      rw [show twoNodeGraph.neighborSet 1 = {0} by ext v; fin_cases v <;> decide,
        Set.ncard_singleton]
  have hoff : ∀ u v : Fin 2, u ≠ v → twoNodeMetroMatrix u v = 1 / 2 := fun u v huv ↦ by
    dsimp only [twoNodeMetroMatrix]
    rw [metropolisMatrix_offDiag_of_adj twoNodeGraph (show twoNodeGraph.Adj u v from huv),
      hcard u, hcard v]
    norm_num
  by_cases hij : i = j
  · subst hij
    dsimp only [twoNodeMetroMatrix]
    rw [metropolisMatrix_diag twoNodeGraph i]
    have hsum : ∑ j ∈ Finset.univ.erase i, metropolisMatrix twoNodeGraph i j = 1 / 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith
  · exact hoff i j hij

/-- Sufficient global-Lipschitz step-size condition implying `adaptStepCond`. -/
theorem adaptStepCond_of_le_const {n d : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    {α : ℝ} (hα : 0 < α) {f : Fin n → LocalSpace d → ℝ} {h : Fin n → LocalSpace d → EReal}
    {L : Fin n → ℝ} (hp : AsmProb f h L) {K : Fin n → Set ℕ} {γ : Fin n → ℕ → ℝ}
    (hγ_pos : ∀ i k, k ∈ K i → 0 < γ i k)
    (hγ_le : ∀ i k, k ∈ K i → γ i k ≤ 1 / (2 * α * L i + 1 - W i i))
    (x : ℕ → NetState n d) : adaptStepCond W α f K γ x :=
  adaptStepCond_iff.mpr fun i k hk ↦ by
  refine ⟨hγ_pos i k hk, (hγ_le i k hk).trans ?_⟩
  let u := x k i
  let v := x (k + 1) i
  have hw_pos : 0 < 1 - W i i := sub_pos.mpr (hW.diag_lt_one hn hG i)
  have hsec_nn : 0 ≤ localSecantLip f i u v := by
    rw [localSecantLip_def]
    exact div_nonneg ((convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      fun z _ ↦ hp.f_hasGradientAt i z).mp (hp.f_convex i) u (Set.mem_univ _) v (Set.mem_univ _))
      (sq_nonneg _)
  have hsec_le : localSecantLip f i u v ≤ L i := by
    rw [localSecantLip_def]
    by_cases hv : v - u = 0
    · simp [hv, (hp.smooth_pos i).le]
    · have hnsq : 0 < ‖v - u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
      refine (div_le_iff₀ hnsq).mpr ?_
      calc ⟪gradient (f i) v - gradient (f i) u, v - u⟫_ℝ
          ≤ ‖gradient (f i) v - gradient (f i) u‖ * ‖v - u‖ := real_inner_le_norm _ _
        _ ≤ (L i * ‖v - u‖) * ‖v - u‖ :=
            mul_le_mul_of_nonneg_right (hp.f_smooth i v u) (norm_nonneg _)
        _ = L i * ‖v - u‖ ^ 2 := by ring
  exact one_div_le_one_div_of_le (by linarith [mul_nonneg hα.le hsec_nn])
    (by linarith [mul_le_mul_of_nonneg_left hsec_le (by positivity : 0 ≤ 2 * α)])

end Papers.arxiv_2312_06508
