module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.OptimalityGap

import Papers.arxiv_2312_06508.AsyncProxDgd

/-!
# Topology-Dependent Bounds at the Midpoint Step Size

Formalizes the `v2` Remark (`effect of network topology`,
`arxiv.tex:751-758`):
- Midpoint step condition `proxDgdStepCond_midpoint` and reduced rate `proxDgdRate_midpoint`,
  `proxDgdRate_midpoint_lt_one` at $\alpha = (\min_i w_{ii})/L$.
- Combined optimality-gap and Theorem 2 linear-rate specialization
  `proxDgd_topology_gap_midpoint`, plus monotonicity (`topology_gap_mono`,
  `proxDgdRate_midpoint_antitone`).
- Metropolis minimum diagonal weight formula `metropolisMatrix_min_diag_eq` and complete-graph
  spectral mixing parameter `mixingBeta_metropolis_completeGraph`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace NNReal

section TopologyRemark

/-- The midpoint step size $\alpha = (\min_i w_{ii}) / L$ satisfies `proxDgdStepCond`. -/
theorem proxDgdStepCond_midpoint {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {L : ℝ} (hL : 0 < L) :
    proxDgdStepCond W (fun _ ↦ L) ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) / L) := by
  have hw := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hW.diag_pos i
  refine proxDgdStepCond_iff.mpr ⟨div_pos hw hL, fun i ↦ div_lt_div_of_pos_right ?_ hL⟩
  linarith [Finset.inf'_le (fun j ↦ W j j) (Finset.mem_univ i), hW.diag_pos i]

/-- At $\alpha = (\min_i w_{ii})/L$ ($0 < L$, $0 < \mu$), the rate is
$\sqrt{1 - \mu(\min_i w_{ii})/L}$. -/
theorem proxDgdRate_midpoint {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) :
    proxDgdRate W (fun _ ↦ L) (fun _ ↦ μ)
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) / L) =
      Real.sqrt (1 - μ * (Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) / L) := by
  let wmin := Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i; let α := wmin / L
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ W i i
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ μ * (2 - α * L / W i i)) = μ := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · have hle := Finset.inf'_le (fun i ↦ μ * (2 - α * L / W i i)) (Finset.mem_univ i₀)
      rw [show α * L / W i₀ i₀ = 1 by rw [show α * L = wmin from div_mul_cancel₀ _ hL.ne',
        show wmin = W i₀ i₀ from hi₀, div_self (hW.diag_pos i₀).ne']] at hle; linarith
    · have hdiv : α * L / W i i ≤ 1 := by
        rw [show α * L = wmin from div_mul_cancel₀ _ hL.ne', div_le_one (hW.diag_pos i)]
        exact Finset.inf'_le (fun j ↦ W j j) (Finset.mem_univ i)
      nlinarith
  rw [proxDgdRate_def, hinf]; congr 2; rw [show α * μ = μ * wmin / L by dsimp [α]; ring]

/-- At $\alpha = (\min_i w_{ii})/L$ ($0 < \mu \le L$), the midpoint radicand is nonnegative and
the reduced rate is strictly less than $1$. -/
theorem proxDgdRate_midpoint_lt_one {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) {L μ : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) :
    0 ≤ 1 - μ * (Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) / L ∧
      proxDgdRate W (fun _ ↦ L) (fun _ ↦ μ)
        ((Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) / L) < 1 := by
  have hw_le : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ W i i) ≤ 1 :=
    (Finset.inf'_le (fun i ↦ W i i) (Finset.mem_univ (0 : Fin n))).trans (hW.le_one 0 0)
  refine ⟨sub_nonneg.mpr ((div_le_one hL).mpr ((mul_le_of_le_one_right hμ.le hw_le).trans hμL)),
    proxDgdRate_lt_one hW (fun _ ↦ hL) (fun _ ↦ hμ) (proxDgdStepCond_midpoint hW hL)⟩

/-- Remark (`effect of network topology`, `arxiv.tex:751-758`): step condition, reduced rate,
Theorem 2 linear convergence rate, and Lemmas 1–2 optimality-gap bounds at
$\alpha = (\min_i w_{ii})/L$. -/
theorem proxDgd_topology_gap_midpoint {n d : ℕ} [NeZero n] (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {f : Fin n → LocalSpace d → ℝ}
    {h : Fin n → LocalSpace d → EReal} {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hp : AsmProb f h (fun _ ↦ L)) (hsc : AsmStrongConvexity f (fun _ ↦ μ)) :
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W),
        let wmin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i i)
        proxDgdStepCond W (fun _ ↦ L) (wmin / L) ∧
        proxDgdRate W (fun _ ↦ L) (fun _ ↦ μ) (wmin / L) = Real.sqrt (1 - μ * wmin / L) ∧
        0 ≤ 1 - μ * wmin / L ∧
        Real.sqrt (1 - μ * wmin / L) < 1 ∧
        (∀ {B D : ℕ} {K : Fin n → Set ℕ} {s : Fin n → Fin n → ℕ → ℕ},
          AsmPartialAsync G B D K s → ∀ x₀ : NetState n d,
            ∃ xStar : NetState n d,
              proxDgdOp W (wmin / L) f h xStar = xStar ∧
              (∀ y, proxDgdOp W (wmin / L) f h y = y → y = xStar) ∧
              ∀ k : ℕ, blockMaxNorm (asyncProxDgdIter G W (wmin / L) f h K s x₀ k - xStar) ≤
                (Real.sqrt (1 - μ * wmin / L)) ^ (k / (B + D + 1)) *
                  blockMaxNorm (x₀ - xStar)) ∧
        ∀ xStar : NetState n d, proxDgdOp W (wmin / L) f h xStar = xStar → ∀ i,
          ‖xStar i - avgNode xStar‖ ≤
            C₁ * Real.sqrt (wmin / (L * (1 - mixingBeta W hW.isHermitian hn)))) ∧
    (AsmStrongerCond f h → ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W),
        let wmin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i i)
        ∀ xStar : NetState n d, proxDgdOp W (wmin / L) f h xStar = xStar → ∀ i,
          ‖xStar i - avgNode xStar‖ ≤
            C₂ * (wmin / (L * (1 - mixingBeta W hW.isHermitian hn)))) ∧
    (AsmIdenticalStrongCond f h → ∀ {zOpt : LocalSpace d},
      IsMinOn (consensusObj f h) Set.univ zOpt → ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsAveragingMatrix G W),
        let wmin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ W i i)
        let β := mixingBeta W hW.isHermitian hn
        ∀ xStar : NetState n d, proxDgdOp W (wmin / L) f h xStar = xStar →
          (∀ i, ‖xStar i - avgNode xStar‖ ≤ C₃ * (wmin / (L * (1 - β)))) ∧
          netObj f h (consensusProj xStar) ≤ (optVal f h zOpt : EReal) +
            (((wmin / (L * (1 - β)) +
              L * (wmin / L) ^ 2 / (2 * (1 - β) ^ 2)) * C₃ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨C₁, hC₁, hgap₁⟩ := proxDgd_fixedPoint_consensus_error_order hn hG hp
  refine ⟨⟨C₁, hC₁, fun W hW ↦ ?_⟩, fun hstr ↦ ?_, fun hid zOpt hzOpt ↦ ?_⟩
  · have hstep := proxDgdStepCond_midpoint hW hL
    have hα := (proxDgdStepCond_iff.mp hstep).1
    have hrate := proxDgdRate_midpoint hW hL hμ
    obtain ⟨hnn, hlt⟩ := proxDgdRate_midpoint_lt_one hW hL hμ hμL
    refine ⟨hstep, hrate, hnn, hrate ▸ hlt, fun hPA x₀ ↦ ?_,
      fun xStar hx i ↦ by simpa only [div_div] using hgap₁ _ hα W hW xStar hx i⟩
    obtain ⟨xStar, hxStar, huniq, _, hbd⟩ :=
      tendsto_and_norm_asyncProxDgdIter_sub_le_of_partialAsync hW hp hsc hPA hstep x₀
    simp_rw [hrate] at hbd
    exact ⟨xStar, hxStar, huniq, hbd⟩
  · obtain ⟨C₂, hC₂, hgap₂⟩ := proxDgd_fixedPoint_strongGap_nonidentical hn hG hp hstr
    exact ⟨C₂, hC₂, fun W hW xStar hx i ↦ by
      have hα := (proxDgdStepCond_iff.mp (proxDgdStepCond_midpoint hW hL)).1
      simpa only [mul_div_assoc, div_div] using hgap₂ W hW _ hα xStar hx i⟩
  · obtain ⟨C₃, hC₃, hgap₃⟩ := proxDgd_fixedPoint_strongGap_identical hn hG hp hid hzOpt
    refine ⟨C₃, hC₃, fun W hW xStar hx ↦ ?_⟩
    have hα := (proxDgdStepCond_iff.mp (proxDgdStepCond_midpoint hW hL)).1
    have hres := hgap₃ W hW _ hα xStar hx
    have hLsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun _ : Fin n ↦ L) = L :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin n ↦ L) (Finset.mem_univ ⟨0, by omega⟩))
    simp only [hLsup] at hres
    exact ⟨fun i ↦ by simpa only [mul_div_assoc, div_div] using hres.1 i,
      by simpa only [div_div] using hres.2⟩

/-- Minimum diagonal weight of a Metropolis matrix:
$\min_i w_{ii} = 1 / (1 + \max_i |\mathcal{N}_i|)$. -/
theorem metropolisMatrix_min_diag_eq {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ metropolisMatrix G i i) =
      1 / (1 + (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G.degree i) : ℝ)) := by
  let Δ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ G.degree i
  let Δr := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (G.degree i : ℝ)
  have hΔ_eq : Δr = (Δ : ℝ) := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ Nat.cast_le.mpr (Finset.le_sup' (fun k ↦ G.degree k)
      (Finset.mem_univ j)))
    (by obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ G.degree i)
        rw [show Δ = G.degree j₀ from hj₀]
        exact Finset.le_sup' (fun i ↦ (G.degree i : ℝ)) (Finset.mem_univ j₀))
  have hrow : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, metropolisMatrix G i j =
      ∑ j ∈ G.neighborFinset i, 1 / ((max (G.degree i) (G.degree j) : ℝ) + 1) := fun i ↦ by
    rw [← Finset.sum_subset fun j hj ↦ Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm, Finset.mem_univ j⟩]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [metropolisMatrix_offDiag_of_adj G ((G.mem_neighborFinset i j).mp hj),
          G.ncard_neighborSet, G.ncard_neighborSet]
    · exact fun j hj hn ↦ metropolisMatrix_offDiag_of_not_adj G
        (Finset.ne_of_mem_erase hj).symm (by simpa [SimpleGraph.mem_neighborFinset] using hn)
  change _ = 1 / (1 +
    Δr); refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ G.degree i
    have hsum : ∑ j ∈ G.neighborFinset i₀,
        (1 : ℝ) / ((max (G.degree i₀) (G.degree j) : ℝ) + 1) = (Δ : ℝ) / (1 + (Δ : ℝ)) := by
      rw [Finset.sum_congr rfl fun j _ ↦ by
        rw [max_eq_left (Nat.cast_le.mpr ((Finset.le_sup' (fun k ↦ G.degree k)
          (Finset.mem_univ j)).trans hi₀.le)), show G.degree i₀ = Δ from hi₀.symm, add_comm],
        Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        show G.degree i₀ = Δ from hi₀.symm, nsmul_eq_mul, mul_one_div]
    have hdiag : metropolisMatrix G i₀ i₀ = 1 / (1 + Δr) := by
      rw [metropolisMatrix_diag, hrow, hsum, hΔ_eq]; field_simp; ring
    exact hdiag ▸ Finset.inf'_le (fun i ↦ metropolisMatrix G i i) (Finset.mem_univ i₀)
  · have hdeg : (0 : ℝ) < (G.degree i : ℝ) + 1 := by positivity
    have hsum_le : ∑ j ∈ G.neighborFinset i, (1 : ℝ) / ((max (G.degree i) (G.degree j) : ℝ) + 1) ≤
        (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) :=
      (Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le hdeg
        (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)).trans_eq
        (by simp [SimpleGraph.card_neighborFinset_eq_degree, div_eq_mul_inv])
    have hdiag_ge : 1 / ((G.degree i : ℝ) + 1) ≤ metropolisMatrix G i i := by
      rw [metropolisMatrix_diag, hrow]
      have h1 : 1 - (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) =
        1 / ((G.degree i : ℝ) + 1) := by field_simp; ring
      linarith
    have hle_Δ : (G.degree i : ℝ) + 1 ≤ 1 + Δr := by
      rw [hΔ_eq]; linarith [show (G.degree i : ℝ) ≤ (Δ : ℝ) from
        Nat.cast_le.mpr (Finset.le_sup' (fun k ↦ G.degree k) (Finset.mem_univ i))]
    exact (one_div_le_one_div_of_le hdeg hle_Δ).trans hdiag_ge

/-- On $K_n$ ($n \ge 2$), the Metropolis averaging matrix has $\beta = 0$. -/
theorem mixingBeta_metropolis_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    mixingBeta (metropolisMatrix (⊤ : SimpleGraph (Fin n)))
      (isAveragingMatrix_metropolisMatrix ⊤).isHermitian hn = 0 := by
  classical
  have _ : NeZero n := ⟨by omega⟩
  let G : SimpleGraph (Fin n) := ⊤; let W := metropolisMatrix G
  have hW := isAveragingMatrix_metropolisMatrix G; have hn_pos : (0 : ℝ) < n := by positivity
  have hdeg : ∀ i : Fin n, G.degree i = n - 1 := fun i ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, show G.neighborFinset i = Finset.univ.erase i
      from Finset.ext fun j ↦ by simp [G], Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have hW_entry : ∀ i j : Fin n, W i j = (n : ℝ)⁻¹ := fun i j ↦ by
    have hoff : ∀ u v : Fin n, u ≠ v → metropolisMatrix G u v = (n : ℝ)⁻¹ := fun u v huv ↦ by
      rw [metropolisMatrix_offDiag_of_adj G huv, G.ncard_neighborSet, G.ncard_neighborSet,
        hdeg u, hdeg v, max_self, one_div]; congr 1; norm_cast; omega
    by_cases hij : i = j
    · subst hij; dsimp [W]; rw [metropolisMatrix_diag]
      rw [Finset.sum_congr rfl fun k hk ↦ hoff i k (Finset.ne_of_mem_erase hk).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp; ring
    · exact hoff i j hij
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b := hSym.eigenvectorBasis finrank_euclideanSpace
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hones_in : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones]
  have hTo : ∀ u : EuclideanSpace ℝ (Fin n), Matrix.toEuclideanLin W u =
      ((n : ℝ)⁻¹ * ∑ j : Fin n, u j) • ones := fun u ↦ PiLp.ext fun i ↦ by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hW_entry, ← Finset.mul_sum, ones]
  have heig : ∀ k, Matrix.toEuclideanLin W (b k) = (hW.isHermitian.eigenvalues₀ k) • b k :=
    fun k ↦ hSym.apply_eigenvectorBasis finrank_euclideanSpace k
  have hmul_ones : ∀ k, hW.isHermitian.eigenvalues₀ k ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧ b k = c • ones :=
    fun k hk0 ↦ by
    let c := (hW.isHermitian.eigenvalues₀ k)⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n, b k j)
    have hbc : b k = c • ones := by
      have hbk := heig k; rw [hTo (b k)] at hbk; dsimp [c]; rw [mul_smul, hbk, inv_smul_smul₀ hk0]
    exact ⟨c, fun hc0 ↦ by
      have hn1 := b.orthonormal.1 k; rw [hbc, hc0, zero_smul, norm_zero] at hn1; norm_num at hn1,
        hbc⟩
  have hex_one : ∃ k, hW.isHermitian.eigenvalues₀ k = 1 := by
    by_contra hno; push Not at hno
    obtain ⟨k, hk⟩ : ∃ k, b.repr ones k ≠ 0 := by
      by_contra h0; push Not at h0
      have hzero : ones = 0 := b.repr.injective (PiLp.ext fun k ↦ by simp [h0 k])
      have h1 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hzero
      norm_num at h1
    have hrepr : b.repr (Matrix.toEuclideanLin W ones) k =
        hW.isHermitian.eigenvalues₀ k * b.repr ones k := by
      rw [b.repr_apply_apply, b.repr_apply_apply, ← hSym (b k) ones, heig k, real_inner_smul_left]
    rw [hTo ones, show ((n : ℝ)⁻¹ * ∑ j : Fin n, ones j) • ones = ones by
      simp [ones, hn_pos.ne']] at hrepr
    exact hno k (mul_right_cancel₀ hk (by linarith))
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  have h0_ne : hW.isHermitian.eigenvalues₀ idx0 ≠ 0 := by
    obtain ⟨k₁, hk₁⟩ := hex_one
    linarith [hW.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val (a := idx0)
      (b := k₁) |>.mpr (Nat.zero_le k₁.1))]
  obtain ⟨c₀, hc₀, hbc₀⟩ := hmul_ones idx0 h0_ne
  have heig0 : ∀ k : Fin (Fintype.card (Fin n)), k ≠ idx0 →
      hW.isHermitian.eigenvalues₀ k = 0 := fun k hk ↦ by
    by_contra hkne; obtain ⟨ck, hck, hbck⟩ := hmul_ones k hkne
    have horth : ⟪b idx0, b k⟫_ℝ = 0 := b.orthonormal.2 hk.symm
    rw [hbc₀, hbck, real_inner_smul_left, real_inner_smul_right, hones_in] at horth
    exact mul_ne_zero hc₀ (mul_ne_zero hck hn_pos.ne') horth
  rw [mixingBeta_def, heig0 ⟨1, by rw [Fintype.card_fin]; omega⟩
    (fun h ↦ by simpa [idx0] using congrArg Fin.val h),
    heig0 ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    (fun h ↦ by have := congrArg Fin.val h; dsimp [idx0] at this; omega), abs_zero, max_self]

/-- Remark (`arxiv.tex:757`): the optimality-gap factor `w / (L * (1 - β))` is monotone in
`w = min_i w_{ii}` and in `β`. -/
theorem topology_gap_mono {w₁ w₂ β₁ β₂ L : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂)
    (hβ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hL : 0 < L) :
    w₁ / (L * (1 - β₁)) ≤ w₂ / (L * (1 - β₂)) := by
  have h1 : 0 < L * (1 - β₂) := mul_pos hL (sub_pos.mpr hβ₂)
  have h2 : L * (1 - β₂) ≤ L * (1 - β₁) := mul_le_mul_of_nonneg_left (by linarith) hL.le
  exact (div_le_div_of_nonneg_right hw (h1.le.trans h2)).trans
    (div_le_div_of_nonneg_left (hw₁.trans hw) h1 h2)

/-- Remark (`arxiv.tex:757`): the reduced rate $\sqrt{1 - \mu(\min_i w_{ii})/L}$ is antitone in
$\min_i w_{ii}$ (smaller diagonal weight gives slower convergence). -/
theorem proxDgdRate_midpoint_antitone {L μ w₁ w₂ : ℝ} (hL : 0 < L) (hμ : 0 ≤ μ) (hw : w₁ ≤ w₂) :
    Real.sqrt (1 - μ * w₂ / L) ≤ Real.sqrt (1 - μ * w₁ / L) :=
  Real.sqrt_le_sqrt (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hμ) hL.le) 1)

end TopologyRemark

end Papers.arxiv_2312_06508
