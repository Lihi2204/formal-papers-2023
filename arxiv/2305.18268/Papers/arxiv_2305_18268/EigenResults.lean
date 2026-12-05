module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford M. Neal, Jeffrey S. Rosenthal,
   "Efficiency of reversible MCMC methods: elementary derivations and applications to composite
   methods", arXiv:2305.18268, https://arxiv.org/abs/2305.18268, DOI:
   https://doi.org/10.1017/jpr.2024.48. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18268.OperatorOrder

/-!
# Efficiency Dominance and Eigenvalues

Formalization of Section 6 (`sec-eigenresults`, lines 1053–1428) of Neal and Rosenthal
(`arXiv:2305.18268`), relating efficiency dominance of reversible Markov chains to their sorted
eigenvalues and matrix traces:

- `Papers.arxiv_2305_18268.eigenvalues_unique_of_antitone`: uniqueness of non-increasing
  eigenvalue sequences of a self-adjoint operator on a finite-dimensional real inner product
  space via Rayleigh–Ritz subspace dimension counting.
  `Papers.arxiv_2305_18268.EigenDominates` and `Papers.arxiv_2305_18268.eigenDominates_forall`:
  definition of eigenvalue dominance $\lambda_i \le \beta_i$ for sorted eigenvalues and invariance
  under choice of sorted orthonormal eigenbases.
- `Papers.arxiv_2305_18268.eigenefprop`: if $P$ and $Q$ are irreducible and reversible with
  respect to $\pi$ and $P$ efficiency-dominates $Q$, then $P$ eigen-dominates $Q$
  (Proposition `\ref{eigenefprop}`).
- `Papers.arxiv_2305_18268.not_efficiencyDominates_of_eigenDominates`: $3 \times 3$
  counterexamples $P, Q, R$ on the uniform distribution showing that eigen-dominance (even strict
  on $L^2_0(\pi)$) does not imply efficiency dominance.
- `Papers.arxiv_2305_18268.minmaxeigen`: if all non-trivial eigenvalues of $P$ are at most all
  non-trivial eigenvalues of $Q$, then $P$ efficiency-dominates $Q$ (Theorem `\ref{minmaxeigen}`).
- `Papers.arxiv_2305_18268.antitheticcor`: an antithetic reversible irreducible chain (all
  non-trivial eigenvalues $\le 0$) efficiency-dominates i.i.d. sampling $\Pi$
  (Corollary `\ref{antitheticcor}`).
- `Papers.arxiv_2305_18268.tracesame` and `Papers.arxiv_2305_18268.eigensame`: if $P \ne Q$
  are reversible and irreducible and $P$ efficiency-dominates $Q$, then
  $\mathrm{tr}(P) < \mathrm{tr}(Q)$ (Theorem `\ref{tracesame}`); hence distinct reversible
  irreducible chains with identical sorted eigenvalues are incomparable under efficiency dominance
  (Corollary `\ref{eigensame}`).
- `Papers.arxiv_2305_18268.eigensum`: lower bound
  $\mathrm{tr}(P) \ge \max(0, (2\pi_{\max} - 1) / \pi_{\max})$ for any transition matrix $P$ with
  stationary distribution $\pi$, and uniqueness of any positive diagonal entry at equality
  (Lemma `\ref{eigensum}`).
- `Papers.arxiv_2305_18268.nodom` and `Papers.arxiv_2305_18268.nodom_example_P1`: any
  irreducible reversible chain attaining $\mathrm{tr}(P) = \max(0, (2\pi_{\max} - 1) / \pi_{\max})$
  cannot be efficiency-dominated by any other irreducible reversible chain
  (Theorem `\ref{nodom}`), illustrated on the $3 \times 3$ chain $P_1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 6
(lines 1053–1428):
- Definition of eigen-dominance (lines 1061–1068): `EigenDominates`,
  `eigenvalues_unique_of_antitone`, `eigenDominates_forall`.
- Proposition `\ref{eigenefprop}` (lines 1071–1074): `eigenefprop`.
- Counterexample matrices $P, Q, R$ (lines 1100–1155):
  `not_efficiencyDominates_of_eigenDominates`.
- Theorem `\ref{minmaxeigen}` (lines 1161–1172): `minmaxeigen`.
- Corollary `\ref{antitheticcor}` (lines 1206–1212): `antitheticcor`.
- Theorem `\ref{tracesame}` (lines 1283–1290): `tracesame`.
- Corollary `\ref{eigensame}` (lines 1303–1311): `eigensame`.
- Lemma `\ref{eigensum}` (lines 1324–1333): `eigensum`, `eigensum_at_most_one_diag_nonzero`.
- Theorem `\ref{nodom}` (lines 1370–1378) and example $P_1$ (lines 1389–1399): `nodom`,
  `nodom_example_P1`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section RayleighRitzAndSortedEigenvalues

private theorem inner_self_eq_sum_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (ev : Fin n → ℝ)
    {T : E →ₗ[ℝ] E} (heig : ∀ i, T (v i) = ev i • v i) (f : E) :
    ⟪f, T f⟫_ℝ = ∑ i : Fin n, ev i * (v.repr f i) ^ 2 := by
  have hrepr : v.repr (T f) = WithLp.toLp 2 (fun i ↦ ev i * v.repr f i) := by
    ext i
    conv_lhs => rw [← v.sum_repr f, map_sum, map_sum]
    simp only [map_smul, heig, smul_smul]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [v.repr_self]
      simp [mul_comm]
    · intro j _ hji
      have horth : v.repr (v j) i = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp v.orthonormal i j]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, horth, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc ⟪f, T f⟫_ℝ
      = ⟪v.repr f, v.repr (T f)⟫_ℝ := (v.repr.inner_map_map f (T f)).symm
    _ = ∑ i : Fin n, v.repr (T f) i * v.repr f i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct]
    _ = ∑ i : Fin n, ev i * (v.repr f i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrepr]
        simp [sq, mul_left_comm, mul_comm]

private theorem norm_sq_eq_sum_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (f : E) :
    ‖f‖ ^ 2 = ∑ i : Fin n, (v.repr f i) ^ 2 := by
  calc ‖f‖ ^ 2
      = ⟪f, f⟫_ℝ := (real_inner_self_eq_norm_sq f).symm
    _ = ⟪v.repr f, v.repr f⟫_ℝ := (v.repr.inner_map_map f f).symm
    _ = ∑ i : Fin n, (v.repr f i) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, sq]

private theorem repr_eq_zero_of_mem_span_prefix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) {f : E}
    (hf : f ∈ Submodule.span ℝ
      (Set.range fun j : Fin (i.1 + 1) ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩))
    {k : Fin n} (hk : i.1 < k.1) :
    v.repr f k = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have hj := j.2
    have hne : (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin n) ≠ k := fun h ↦ by
      have hval : j.1 = k.1 := congrArg Fin.val h
      omega
    simp [v.repr_self, Ne.symm hne]
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul a x _ ihx => simp [ihx]

private theorem repr_eq_zero_of_mem_span_suffix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) {f : E}
    (hf : f ∈ Submodule.span ℝ
      (Set.range fun j : Fin (n - i.1) ↦ v ⟨i.1 + j.1, by omega⟩))
    {k : Fin n} (hk : k.1 < i.1) :
    v.repr f k = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have hj := j.2
    have hne : (⟨i.1 + j.1, by omega⟩ : Fin n) ≠ k := fun h ↦ by
      have hval : i.1 + j.1 = k.1 := congrArg Fin.val h
      omega
    simp [v.repr_self, Ne.symm hne]
  | zero => simp
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul a x _ ihx => simp [ihx]

private theorem lower_bound_inner_of_mem_span_prefix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (ev : Fin n → ℝ) (hev : Antitone ev)
    {T : E →ₗ[ℝ] E} (heig : ∀ k, T (v k) = ev k • v k) (i : Fin n) {f : E}
    (hf : f ∈ Submodule.span ℝ
      (Set.range fun j : Fin (i.1 + 1) ↦ v ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)) :
    ev i * ‖f‖ ^ 2 ≤ ⟪f, T f⟫_ℝ := by
  rw [norm_sq_eq_sum_orthonormal v f, inner_self_eq_sum_orthonormal v ev heig f, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hki : k.1 ≤ i.1
  · exact mul_le_mul_of_nonneg_right (hev hki) (sq_nonneg _)
  · have hzero : v.repr f k = 0 := repr_eq_zero_of_mem_span_prefix v i hf (by omega)
    simp [hzero]

private theorem upper_bound_inner_of_mem_span_suffix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) (ev : Fin n → ℝ) (hev : Antitone ev)
    {T : E →ₗ[ℝ] E} (heig : ∀ k, T (v k) = ev k • v k) (i : Fin n) {f : E}
    (hf : f ∈ Submodule.span ℝ
      (Set.range fun j : Fin (n - i.1) ↦ v ⟨i.1 + j.1, by omega⟩)) :
    ⟪f, T f⟫_ℝ ≤ ev i * ‖f‖ ^ 2 := by
  rw [norm_sq_eq_sum_orthonormal v f, inner_self_eq_sum_orthonormal v ev heig f, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hik : i.1 ≤ k.1
  · exact mul_le_mul_of_nonneg_right (hev hik) (sq_nonneg _)
  · have hzero : v.repr f k = 0 := repr_eq_zero_of_mem_span_suffix v i hf (by omega)
    simp [hzero]

private theorem exists_nonzero_inter_prefix_suffix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (v₁ v₂ : OrthonormalBasis (Fin n) ℝ E) (i : Fin n) :
    ∃ f : E,
      f ∈ Submodule.span ℝ
        (Set.range fun j : Fin (i.1 + 1) ↦ v₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩) ∧
      f ∈ Submodule.span ℝ
        (Set.range fun j : Fin (n - i.1) ↦ v₂ ⟨i.1 + j.1, by omega⟩) ∧
      f ≠ 0 := by
  let W₁ : Submodule ℝ E := Submodule.span ℝ
    (Set.range fun j : Fin (i.1 + 1) ↦ v₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)
  let W₂ : Submodule ℝ E := Submodule.span ℝ
    (Set.range fun j : Fin (n - i.1) ↦ v₂ ⟨i.1 + j.1, by omega⟩)
  have hli₁ : LinearIndependent ℝ
      (fun j : Fin (i.1 + 1) ↦ v₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩) :=
    v₁.toBasis.linearIndependent.comp
      (fun j : Fin (i.1 + 1) ↦ (⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ : Fin n))
      (fun a b h ↦ Fin.ext (Fin.mk.inj h))
  have hli₂ : LinearIndependent ℝ
      (fun j : Fin (n - i.1) ↦ v₂ ⟨i.1 + j.1, by omega⟩) :=
    v₂.toBasis.linearIndependent.comp
      (fun j : Fin (n - i.1) ↦ (⟨i.1 + j.1, by omega⟩ : Fin n))
      (fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
  have hfin₁ : Module.finrank ℝ W₁ = i.1 + 1 := by
    rw [finrank_span_eq_card hli₁, Fintype.card_fin]
  have hfin₂ : Module.finrank ℝ W₂ = n - i.1 := by
    rw [finrank_span_eq_card hli₂, Fintype.card_fin]
  have hfinE : Module.finrank ℝ E = n := by
    rw [Module.finrank_eq_card_basis v₁.toBasis, Fintype.card_fin]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hle : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ n := hfinE ▸ Submodule.finrank_le (W₁ ⊔ W₂)
  have hpos : 0 < Module.finrank ℝ ↥(W₁ ⊓ W₂) := by omega
  obtain ⟨⟨f, hf_mem⟩, hf_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  rw [Submodule.mem_inf] at hf_mem
  exact ⟨f, hf_mem.1, hf_mem.2, fun h0 ↦ hf_ne (Subtype.ext h0)⟩

/-- Uniqueness of non-increasing (`Antitone`) eigenvalue lists of a linear operator `T` on a
finite-dimensional real inner product space equipped with two orthonormal eigenbases
(Section 6, lines 1063–1068). -/
theorem eigenvalues_unique_of_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {T : E →ₗ[ℝ] E}
    (v₁ v₂ : OrthonormalBasis (Fin n) ℝ E) (ev₁ ev₂ : Fin n → ℝ)
    (hev₁_anti : Antitone ev₁) (hev₂_anti : Antitone ev₂)
    (heig₁ : ∀ i, T (v₁ i) = ev₁ i • v₁ i) (heig₂ : ∀ i, T (v₂ i) = ev₂ i • v₂ i) :
    ev₁ = ev₂ := by
  have hle (u₁ u₂ : OrthonormalBasis (Fin n) ℝ E) (e₁ e₂ : Fin n → ℝ)
      (he₁ : Antitone e₁) (he₂ : Antitone e₂)
      (h₁ : ∀ i, T (u₁ i) = e₁ i • u₁ i) (h₂ : ∀ i, T (u₂ i) = e₂ i • u₂ i)
      (i : Fin n) : e₁ i ≤ e₂ i := by
    obtain ⟨f, hf₁, hf₂, hf_ne⟩ := exists_nonzero_inter_prefix_suffix u₁ u₂ i
    have hlow := lower_bound_inner_of_mem_span_prefix u₁ e₁ he₁ h₁ i hf₁
    have hhigh := upper_bound_inner_of_mem_span_suffix u₂ e₂ he₂ h₂ i hf₂
    have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
    exact le_of_mul_le_mul_right (hlow.trans hhigh) hnorm_pos
  ext i
  exact le_antisymm
    (hle v₁ v₂ ev₁ ev₂ hev₁_anti hev₂_anti heig₁ heig₂ i)
    (hle v₂ v₁ ev₂ ev₁ hev₂_anti hev₁_anti heig₂ heig₁ i)

/-- **Eigen-dominance** (Section 6, lines 1061–1068): a reversible transition matrix $P$
eigen-dominates a reversible transition matrix $Q$ if their eigenvalues written in
non-increasing order $\lambda_1 \ge \cdots \ge \lambda_n$ and
$\beta_1 \ge \cdots \ge \beta_n$ satisfy $\lambda_i \le \beta_i$ for every $i$. -/
def EigenDominates {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (_hP : IsTransitionMatrix P) (_hQ : IsTransitionMatrix Q)
    (_hrevP : IsReversible π P) (_hrevQ : IsReversible π Q) : Prop :=
  ∃ (vP vQ : OrthonormalBasis (Fin (Fintype.card S - 1 + 1)) ℝ (WeightedL2 π hπ.pos))
    (evP evQ : Fin (Fintype.card S - 1 + 1) → ℝ),
    Antitone evP ∧ Antitone evQ ∧
    (∀ i, WeightedL2.matrixOp π hπ.pos P (vP i) = evP i • vP i) ∧
    (∀ i, WeightedL2.matrixOp π hπ.pos Q (vQ i) = evQ i • vQ i) ∧
    ∀ i, evP i ≤ evQ i

/-- `EigenDominates` holds if and only if $\lambda_i \le \beta_i$ for any chosen sorted
orthonormal eigenbases of $P$ and $Q$. -/
theorem eigenDominates_forall {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (vP vQ : OrthonormalBasis (Fin (Fintype.card S - 1 + 1)) ℝ (WeightedL2 π hπ.pos))
    (evP evQ : Fin (Fintype.card S - 1 + 1) → ℝ)
    (hevP_anti : Antitone evP) (hevQ_anti : Antitone evQ)
    (heigP : ∀ i, WeightedL2.matrixOp π hπ.pos P (vP i) = evP i • vP i)
    (heigQ : ∀ i, WeightedL2.matrixOp π hπ.pos Q (vQ i) = evQ i • vQ i) :
    EigenDominates hπ hP hQ hrevP hrevQ ↔ ∀ i, evP i ≤ evQ i := by
  refine ⟨fun ⟨vP', vQ', evP', evQ', hantiP', hantiQ', heigP', heigQ', hle⟩ ↦ ?_,
    fun hle ↦ ⟨vP, vQ, evP, evQ, hevP_anti, hevQ_anti, heigP, heigQ, hle⟩⟩
  have heqP : evP = evP' :=
    eigenvalues_unique_of_antitone vP vP' evP evP' hevP_anti hantiP' heigP heigP'
  have heqQ : evQ = evQ' :=
    eigenvalues_unique_of_antitone vQ vQ' evQ evQ' hevQ_anti hantiQ' heigQ heigQ'
  rw [heqP, heqQ]
  exact hle

theorem eigenDominates_refl {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hrevP : IsReversible π P) :
    EigenDominates hπ hP hP hrevP hrevP := by
  obtain ⟨vP, evP, _, _, hevP_anti, heigP⟩ :=
    exists_sorted_eigenbasis_weightedL2 hπ hP hrevP
  exact ⟨vP, vP, evP, evP, hevP_anti, hevP_anti, heigP, heigP, fun _ ↦ le_rfl⟩

theorem eigenDominates_trans {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q R : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hR : IsTransitionMatrix R) (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hrevR : IsReversible π R)
    (hPQ : EigenDominates hπ hP hQ hrevP hrevQ) (hQR : EigenDominates hπ hQ hR hrevQ hrevR) :
    EigenDominates hπ hP hR hrevP hrevR := by
  obtain ⟨vP, evP, _, _, hevP_anti, heigP⟩ := exists_sorted_eigenbasis_weightedL2 hπ hP hrevP
  obtain ⟨vQ, evQ, _, _, hevQ_anti, heigQ⟩ := exists_sorted_eigenbasis_weightedL2 hπ hQ hrevQ
  obtain ⟨vR, evR, _, _, hevR_anti, heigR⟩ := exists_sorted_eigenbasis_weightedL2 hπ hR hrevR
  have h1 := (eigenDominates_forall hπ hP hQ hrevP hrevQ vP vQ evP evQ
    hevP_anti hevQ_anti heigP heigQ).mp hPQ
  have h2 := (eigenDominates_forall hπ hQ hR hrevQ hrevR vQ vR evQ evR
    hevQ_anti hevR_anti heigQ heigR).mp hQR
  exact (eigenDominates_forall hπ hP hR hrevP hrevR vP vR evP evR
    hevP_anti hevR_anti heigP heigR).mpr fun i ↦ le_trans (h1 i) (h2 i)

end RayleighRitzAndSortedEigenvalues

section Proposition6AndCounterexamples

/-- **Proposition 6 (`\label{eigenefprop}`, lines 1071–1074)**:
If $P$ and $Q$ are irreducible and reversible with respect to $\pi$, and $P$ efficiency-dominates
$Q$, then $P$ eigen-dominates $Q$. -/
theorem eigenefprop {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (heff : EfficiencyDominates π hπ P hP Q hQ) :
    EigenDominates hπ hP hQ hrevP hrevQ := by
  obtain ⟨vP, evP, _, _, hevP_anti, heigP⟩ := exists_sorted_eigenbasis_weightedL2 hπ hP hrevP
  obtain ⟨vQ, evQ, _, _, hevQ_anti, heigQ⟩ := exists_sorted_eigenbasis_weightedL2 hπ hQ hrevQ
  have hquad := (linprop_iff_fullSpace hπ hP hQ hrevP hrevQ hirrP hirrQ).mp heff
  refine ⟨vP, vQ, evP, evQ, hevP_anti, hevQ_anti, heigP, heigQ, fun i ↦ ?_⟩
  obtain ⟨f, hf₁, hf₂, hf_ne⟩ := exists_nonzero_inter_prefix_suffix vP vQ i
  have hlow := lower_bound_inner_of_mem_span_prefix vP evP hevP_anti heigP i hf₁
  have hhigh := upper_bound_inner_of_mem_span_suffix vQ evQ hevQ_anti heigQ i hf₂
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
  exact le_of_mul_le_mul_right ((hlow.trans (hquad f)).trans hhigh) hnorm_pos

/-- Uniform stationary distribution $\pi(x) = 1/3$ on $S = \{0, 1, 2\}$. -/
noncomputable def uniformFin3 : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)

/-- Counterexample transition matrix $P$ on $\{0, 1, 2\}$ with $e = 1/20$
(Section 6, equation at lines 1106–1108). -/
noncomputable def counterexampleP : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0;
     1 / 2, 1 / 2 - 1 / 20, 1 / 20;
     0, 1 / 20, 1 - 1 / 20]

/-- Counterexample transition matrix $Q$ on $\{0, 1, 2\}$ with $e = 1/20$
(Section 6, equation at lines 1109–1111). -/
noncomputable def counterexampleQ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - 1 / 20, 1 / 20, 0;
     1 / 20, 1 / 2 - 1 / 20, 1 / 2;
     0, 1 / 2, 1 / 2]

/-- Counterexample transition matrix $R$ on $\{0, 1, 2\}$ with $e = 1/20$
(Section 6, equation at lines 1112–1114). -/
noncomputable def counterexampleR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - 1 / 20, 1 / 20, 0;
     1 / 20, 1 / 2, 1 / 2 - 1 / 20;
     0, 1 / 2 - 1 / 20, 1 / 2 + 1 / 20]

private theorem isIrreducible_fin3_tridiag {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hnonneg : ∀ x y, 0 ≤ M x y)
    (h01 : 0 < M 0 1) (h10 : 0 < M 1 0) (h12 : 0 < M 1 2) (h21 : 0 < M 2 1) :
    M.IsIrreducible := by
  refine ⟨hnonneg, fun x y ↦ ?_⟩
  let : Quiver (Fin 3) := Matrix.toQuiver M
  have e01 : (0 : Fin 3) ⟶ 1 := PLift.up h01
  have e10 : (1 : Fin 3) ⟶ 0 := PLift.up h10
  have e12 : (1 : Fin 3) ⟶ 2 := PLift.up h12
  have e21 : (2 : Fin 3) ⟶ 1 := PLift.up h21
  fin_cases x <;> fin_cases y
  · exact ⟨(Quiver.Path.nil.cons e01).cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e01).cons e12, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e10).cons e01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e12, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e21).cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e21, by simp⟩
  · exact ⟨(Quiver.Path.nil.cons e21).cons e12, by simp⟩

private theorem isAperiodicMatrix_of_diag_pos {S : Type*} {M : Matrix S S ℝ} {x₀ : S}
    (hdiag : 0 < M x₀ x₀) : IsAperiodicMatrix M := by
  intro p part ⟨hp1, _, hstep⟩
  have h := hstep x₀ x₀ hdiag
  rcases lt_or_eq_of_le (show (part x₀).val + 1 ≤ p from (part x₀).isLt) with hlt | heq
  · simp [Nat.mod_eq_of_lt hlt] at h
  · rw [heq, Nat.mod_self] at h
    omega

/-- **Converse counterexamples to Proposition 6** (Section 6, lines 1100–1155):
On $S = \{0, 1, 2\}$ with uniform stationary distribution $\pi(x) = 1/3$ and $e = 1/20$, the
reversible, irreducible, aperiodic chains $P, Q, R$ satisfy:
1. $P$ and $Q$ eigen-dominate each other, yet neither efficiency-dominates the other;
2. $P$ eigen-dominates $R$ (in fact strictly on $L^2_0(\pi)$), yet $P$ does not
   efficiency-dominate $R$. -/
theorem not_efficiencyDominates_of_eigenDominates :
    let π := uniformFin3
    let P := counterexampleP
    let Q := counterexampleQ
    let R := counterexampleR
    ∃ (hπ : IsPosProbDist π)
      (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q) (hR : IsTransitionMatrix R)
      (hrevP : IsReversible π P) (hrevQ : IsReversible π Q) (hrevR : IsReversible π R),
      P.IsIrreducible ∧ Q.IsIrreducible ∧ R.IsIrreducible ∧
      IsAperiodicMatrix P ∧ IsAperiodicMatrix Q ∧ IsAperiodicMatrix R ∧
      EigenDominates hπ hP hQ hrevP hrevQ ∧
      EigenDominates hπ hQ hP hrevQ hrevP ∧
      EigenDominates hπ hP hR hrevP hrevR ∧
      ¬ EfficiencyDominates π hπ P hP Q hQ ∧
      ¬ EfficiencyDominates π hπ Q hQ P hP ∧
      ¬ EfficiencyDominates π hπ P hP R hR := by
  let π := uniformFin3
  let P := counterexampleP
  let Q := counterexampleQ
  let R := counterexampleR
  have hπ : IsPosProbDist π := ⟨fun x ↦ by fin_cases x <;> norm_num [π, uniformFin3], by
    simp only [Fin.sum_univ_three, π, uniformFin3]; norm_num⟩
  have hP : IsTransitionMatrix P :=
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [P, counterexampleP],
     fun x ↦ by fin_cases x <;> simp [Fin.sum_univ_three, P, counterexampleP] <;> norm_num⟩
  have hQ : IsTransitionMatrix Q :=
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [Q, counterexampleQ],
     fun x ↦ by fin_cases x <;> simp [Fin.sum_univ_three, Q, counterexampleQ] <;> norm_num⟩
  have hR : IsTransitionMatrix R :=
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [R, counterexampleR],
     fun x ↦ by fin_cases x <;> simp [Fin.sum_univ_three, R, counterexampleR] <;> norm_num⟩
  have hrevP : IsReversible π P := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [π, uniformFin3, P, counterexampleP]
  have hrevQ : IsReversible π Q := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [π, uniformFin3, Q, counterexampleQ]
  have hrevR : IsReversible π R := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [π, uniformFin3, R, counterexampleR]
  have hirrP : P.IsIrreducible := isIrreducible_fin3_tridiag hP.nonneg
    (by norm_num [P, counterexampleP]) (by norm_num [P, counterexampleP])
    (by norm_num [P, counterexampleP]) (by norm_num [P, counterexampleP])
  have hirrQ : Q.IsIrreducible := isIrreducible_fin3_tridiag hQ.nonneg
    (by norm_num [Q, counterexampleQ]) (by norm_num [Q, counterexampleQ])
    (by norm_num [Q, counterexampleQ]) (by norm_num [Q, counterexampleQ])
  have hirrR : R.IsIrreducible := isIrreducible_fin3_tridiag hR.nonneg
    (by norm_num [R, counterexampleR]) (by norm_num [R, counterexampleR])
    (by norm_num [R, counterexampleR]) (by norm_num [R, counterexampleR])
  have haperP : IsAperiodicMatrix P :=
    isAperiodicMatrix_of_diag_pos (x₀ := 0) (by norm_num [P, counterexampleP])
  have haperQ : IsAperiodicMatrix Q :=
    isAperiodicMatrix_of_diag_pos (x₀ := 0) (by norm_num [Q, counterexampleQ])
  have haperR : IsAperiodicMatrix R :=
    isAperiodicMatrix_of_diag_pos (x₀ := 0) (by norm_num [R, counterexampleR])
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hσ0 : σ 0 = 2 := rfl
  have hσ1 : σ 1 = 1 := rfl
  have hσ2 : σ 2 = 0 := rfl
  let U : WeightedL2 π hπ.pos ≃ₗᵢ[ℝ] WeightedL2 π hπ.pos :=
    { toFun := fun f ↦ ⟨fun x ↦ f.toFun (σ x)⟩
      invFun := fun f ↦ ⟨fun x ↦ f.toFun (σ x)⟩
      left_inv := fun f ↦ by ext x; simp [σ]
      right_inv := fun f ↦ by ext x; simp [σ]
      map_add' := fun f g ↦ by ext x; rfl
      map_smul' := fun r f ↦ by ext x; rfl
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WeightedL2.norm_sq_eq, WeightedL2.norm_sq_eq]
        simp only [l2Inner_def]
        have hπ_inv : ∀ x, π (σ x) = π x := fun x ↦ by fin_cases x <;> rfl
        calc ∑ x, f.toFun (σ x) * f.toFun (σ x) * π x
            = ∑ x, f.toFun (σ x) * f.toFun (σ x) * π (σ x) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [hπ_inv x]
          _ = ∑ x, f.toFun x * f.toFun x * π x :=
              Equiv.sum_comp σ fun y ↦ f.toFun y * f.toFun y * π y }
  have hconj_PQ : ∀ f : WeightedL2 π hπ.pos,
      WeightedL2.matrixOp π hπ.pos Q (U f) = U (WeightedL2.matrixOp π hπ.pos P f) := by
    intro f
    ext x
    simp only [U, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases x <;>
      simp [hσ0, hσ1, hσ2, P, Q, counterexampleP, counterexampleQ] <;> ring
  obtain ⟨vP, evP, _, _, hevP_anti, heigP⟩ := exists_sorted_eigenbasis_weightedL2 hπ hP hrevP
  let vQ : OrthonormalBasis (Fin (Fintype.card (Fin 3) - 1 + 1)) ℝ (WeightedL2 π hπ.pos) :=
    vP.map U
  have heigQ : ∀ i, WeightedL2.matrixOp π hπ.pos Q (vQ i) = evP i • vQ i := by
    intro i
    change WeightedL2.matrixOp π hπ.pos Q (U (vP i)) = evP i • U (vP i)
    rw [hconj_PQ (vP i), heigP i, map_smul]
  have heig_PQ : EigenDominates hπ hP hQ hrevP hrevQ :=
    ⟨vP, vQ, evP, evP, hevP_anti, hevP_anti, heigP, heigQ, fun _ ↦ le_rfl⟩
  have heig_QP : EigenDominates hπ hQ hP hrevQ hrevP :=
    ⟨vQ, vP, evP, evP, hevP_anti, hevP_anti, heigQ, heigP, fun _ ↦ le_rfl⟩
  have heff_QR : EfficiencyDominates π hπ Q hQ R hR := by
    refine (linprop_iff_fullSpace hπ hQ hR hrevQ hrevR hirrQ hirrR).mpr fun f ↦ ?_
    rw [← sub_nonneg, WeightedL2.inner_eq_sum, WeightedL2.inner_eq_sum]
    simp [WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      π, uniformFin3, Q, R, counterexampleQ, counterexampleR]
    nlinarith [sq_nonneg (f.toFun 1 - f.toFun 2)]
  have heig_QR : EigenDominates hπ hQ hR hrevQ hrevR :=
    eigenefprop hπ hQ hR hrevQ hrevR hirrQ hirrR heff_QR
  have heig_PR : EigenDominates hπ hP hR hrevP hrevR :=
    eigenDominates_trans hπ hP hQ hR hrevP hrevQ hrevR heig_PQ heig_QR
  have hnot_PQ : ¬ EfficiencyDominates π hπ P hP Q hQ := by
    intro heff
    have hquad := (linprop_iff_fullSpace hπ hP hQ hrevP hrevQ hirrP hirrQ).mp heff
      ⟨![0, 0, 1]⟩
    rw [WeightedL2.inner_eq_sum, WeightedL2.inner_eq_sum] at hquad
    simp only [WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      π, uniformFin3, P, Q, counterexampleP, counterexampleQ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hquad
    norm_num at hquad
  have hnot_QP : ¬ EfficiencyDominates π hπ Q hQ P hP := by
    intro heff
    have hquad := (linprop_iff_fullSpace hπ hQ hP hrevQ hrevP hirrQ hirrP).mp heff
      ⟨![1, 0, 0]⟩
    rw [WeightedL2.inner_eq_sum, WeightedL2.inner_eq_sum] at hquad
    simp only [WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      π, uniformFin3, P, Q, counterexampleP, counterexampleQ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hquad
    norm_num at hquad
  have hnot_PR : ¬ EfficiencyDominates π hπ P hP R hR := by
    intro heff
    have hquad := (linprop_iff_fullSpace hπ hP hR hrevP hrevR hirrP hirrR).mp heff
      ⟨![0, 0, 1]⟩
    rw [WeightedL2.inner_eq_sum, WeightedL2.inner_eq_sum] at hquad
    simp only [WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      π, uniformFin3, P, R, counterexampleP, counterexampleR, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at hquad
    norm_num at hquad
  exact ⟨hπ, hP, hQ, hR, hrevP, hrevQ, hrevR, hirrP, hirrQ, hirrR,
    haperP, haperQ, haperR, heig_PQ, heig_QP, heig_PR, hnot_PQ, hnot_QP, hnot_PR⟩

end Proposition6AndCounterexamples

section MinMaxEigenAndAntithetic

/-- **Theorem 5 (`\label{minmaxeigen}`, lines 1161–1172)**:
Let $P$ and $Q$ be irreducible and reversible with respect to $\pi$, with sorted eigenvalues
$1 = \lambda_0 \ge \lambda_1 \ge \cdots \ge \lambda_m$ and
$1 = \beta_0 \ge \beta_1 \ge \cdots \ge \beta_m$ (where $v_0 = \mathbf{1}$). If every non-trivial
eigenvalue of $P$ is less than or equal to every non-trivial eigenvalue of $Q$
($\lambda_i \le \beta_j$ for all $i, j \ge 1$), then $P$ efficiency-dominates $Q$. -/
theorem minmaxeigen {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (vP vQ : OrthonormalBasis (Fin (Fintype.card S - 1 + 1)) ℝ (WeightedL2 π hπ.pos))
    (evP evQ : Fin (Fintype.card S - 1 + 1) → ℝ)
    (hvP0 : vP 0 = WeightedL2.constOne π hπ.pos)
    (hvQ0 : vQ 0 = WeightedL2.constOne π hπ.pos)
    (hevP_anti : Antitone evP) (hevQ_anti : Antitone evQ)
    (heigP : ∀ i, WeightedL2.matrixOp π hπ.pos P (vP i) = evP i • vP i)
    (heigQ : ∀ i, WeightedL2.matrixOp π hπ.pos Q (vQ i) = evQ i • vQ i)
    (hsep : ∀ i j : Fin (Fintype.card S - 1), evP i.succ ≤ evQ j.succ) :
    EfficiencyDominates π hπ P hP Q hQ := by
  refine (linprop hπ hP hQ hrevP hrevQ hirrP hirrQ).mpr ?_
  have hmain : ∀ f : l2ZeroSubspace π hπ.pos,
      ⟪(f : WeightedL2 π hπ.pos),
        WeightedL2.matrixOp π hπ.pos P (f : WeightedL2 π hπ.pos)⟫_ℝ ≤
      ⟪(f : WeightedL2 π hπ.pos),
        WeightedL2.matrixOp π hπ.pos Q (f : WeightedL2 π hπ.pos)⟫_ℝ := by
    intro f
    let g : WeightedL2 π hπ.pos := f
    change ⟪g, WeightedL2.matrixOp π hπ.pos P g⟫_ℝ ≤ ⟪g, WeightedL2.matrixOp π hπ.pos Q g⟫_ℝ
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hreprP0 : vP.repr g 0 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, hvP0, real_inner_comm, WeightedL2.inner_constOne]
        exact (WeightedL2.mem_l2ZeroSubspace_iff g).mp f.2
      have hreprQ0 : vQ.repr g 0 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply, hvQ0, real_inner_comm, WeightedL2.inner_constOne]
        exact (WeightedL2.mem_l2ZeroSubspace_iff g).mp f.2
      have hnormP : ‖g‖ ^ 2 = ∑ i : Fin (Fintype.card S - 1), (vP.repr g i.succ) ^ 2 := by
        rw [norm_sq_eq_sum_orthonormal vP g, Fin.sum_univ_succ]
        simp only [hreprP0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hnormQ : ‖g‖ ^ 2 = ∑ j : Fin (Fintype.card S - 1), (vQ.repr g j.succ) ^ 2 := by
        rw [norm_sq_eq_sum_orthonormal vQ g, Fin.sum_univ_succ]
        simp only [hreprQ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hnorm_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg0)
      let m := Fintype.card S - 1
      have hm_pos : 0 < m := by
        by_contra hm0
        have hsum0 : ∑ i : Fin (Fintype.card S - 1), (vP.repr g i.succ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
        linarith
      let i_max : Fin m := ⟨0, hm_pos⟩
      let j_min : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
      have hP_le : ⟪g, WeightedL2.matrixOp π hπ.pos P g⟫_ℝ ≤ evP i_max.succ * ‖g‖ ^ 2 := by
        rw [inner_self_eq_sum_orthonormal vP evP heigP g, Fin.sum_univ_succ, hreprP0,
          hnormP, Finset.mul_sum]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hidx : i_max.succ ≤ i.succ :=
          Fin.succ_le_succ_iff.mpr (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
        exact mul_le_mul_of_nonneg_right (hevP_anti hidx) (sq_nonneg _)
      have hQ_ge : evQ j_min.succ * ‖g‖ ^ 2 ≤ ⟪g, WeightedL2.matrixOp π hπ.pos Q g⟫_ℝ := by
        rw [inner_self_eq_sum_orthonormal vQ evQ heigQ g, Fin.sum_univ_succ, hreprQ0,
          hnormQ, Finset.mul_sum]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : j.1 ≤ m - 1 := Nat.le_pred_of_lt j.2
        have hidx : j.succ ≤ j_min.succ := Fin.succ_le_succ_iff.mpr hj_le
        exact mul_le_mul_of_nonneg_right (hevQ_anti hidx) (sq_nonneg _)
      have hmid : evP i_max.succ * ‖g‖ ^ 2 ≤ evQ j_min.succ * ‖g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hsep i_max j_min) hnorm_pos.le
      exact (hP_le.trans hmid).trans hQ_ge
  refine ⟨hmain, fun f ↦ ?_⟩
  rw [WeightedL2.matrixOp_sub, LinearMap.sub_apply, inner_sub_right]
  exact sub_nonneg.mpr (hmain f)

/-- **Corollary 1 (`\label{antitheticcor}`, lines 1206–1212)**:
If $P$ is irreducible and reversible with respect to $\pi$, and all its non-trivial eigenvalues
$\lambda_1, \ldots, \lambda_m$ are non-positive, then $P$ efficiency-dominates i.i.d. sampling
$\Pi(x, y) = \pi(y)$. -/
theorem antitheticcor {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hrevP : IsReversible π P)
    (hirrP : P.IsIrreducible)
    (vP : OrthonormalBasis (Fin (Fintype.card S - 1 + 1)) ℝ (WeightedL2 π hπ.pos))
    (evP : Fin (Fintype.card S - 1 + 1) → ℝ)
    (hvP0 : vP 0 = WeightedL2.constOne π hπ.pos)
    (hevP_anti : Antitone evP)
    (heigP : ∀ i, WeightedL2.matrixOp π hπ.pos P (vP i) = evP i • vP i)
    (hantithetic : ∀ i : Fin (Fintype.card S - 1), evP i.succ ≤ 0) :
    EfficiencyDominates π hπ P hP (iidMatrix π) (iidMatrix_isTransitionMatrix hπ) := by
  let evIID : Fin (Fintype.card S - 1 + 1) → ℝ := Fin.cases 1 (fun _ ↦ 0)
  have hevIID_anti : Antitone evIID := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact le_rfl
    · simp [evIID]
    · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
    · simp [evIID]
  have heigIID : ∀ i, WeightedL2.matrixOp π hπ.pos (iidMatrix π) (vP i) = evIID i • vP i := by
    intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [evIID, Fin.cases_zero, one_smul, hvP0]
      exact WeightedL2.matrixOp_constOne (iidMatrix_isTransitionMatrix hπ)
    · simp only [evIID, Fin.cases_succ, zero_smul]
      have hmem : vP i'.succ ∈ l2ZeroSubspace π hπ.pos := by
        rw [WeightedL2.mem_l2ZeroSubspace_iff, ← WeightedL2.inner_constOne, ← hvP0]
        exact (orthonormal_iff_ite.mp vP.orthonormal i'.succ 0).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i'))
      have h0 := congrArg Subtype.val
        (LinearMap.congr_fun (WeightedL2.matrixOpZero_iidMatrix_eq_zero hπ)
          ⟨vP i'.succ, hmem⟩)
      simpa using h0
  exact minmaxeigen hπ hP (iidMatrix_isTransitionMatrix hπ) hrevP (iidMatrix_isReversible π)
    hirrP (iidMatrix_isIrreducible hπ.pos) vP vP evP evIID hvP0 hvP0 hevP_anti hevIID_anti
    heigP heigIID fun i _ ↦ hantithetic i

end MinMaxEigenAndAntithetic

section TraceAndNoDominance

private theorem trace_eq_sum_eigenvalues_of_orthonormalBasis {S : Type*} [Fintype S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {M : Matrix S S ℝ} {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ (WeightedL2 π hπ.pos))
    (ev : Fin n → ℝ)
    (heig : ∀ i, WeightedL2.matrixOp π hπ.pos M (v i) = ev i • v i) :
    Matrix.trace M = ∑ i, ev i := by
  classical
  let e : WeightedL2 π hπ.pos ≃ₗ[ℝ] (S → ℝ) := WeightedL2.toFunLinearEquiv π hπ.pos
  have hconj : e.conj (WeightedL2.matrixOp π hπ.pos M) = Matrix.toLin' M := by
    ext f x
    rfl
  rw [← Matrix.trace_toLin'_eq M, ← hconj, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℝ v.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, heig i,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  change ev i * (v.toBasis.repr (v.toBasis i)) i = ev i
  rw [v.toBasis.repr_self, Finsupp.single_eq_same, mul_one]

/-- **Theorem 6 (`\label{tracesame}`, lines 1283–1290)**:
If $P$ and $Q$ are irreducible transition matrices reversible with respect to $\pi$,
$P$ efficiency-dominates $Q$, and $P \ne Q$, then $\mathrm{tr}(P) < \mathrm{tr}(Q)$. -/
theorem tracesame {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (heff : EfficiencyDominates π hπ P hP Q hQ) (hne : P ≠ Q) :
    Matrix.trace P < Matrix.trace Q := by
  classical
  have hQP : (WeightedL2.matrixOp π hπ.pos (Q - P)).IsSymmetric := by
    rw [WeightedL2.matrixOp_sub]
    exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
      (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
  have hev_nonneg : ∀ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)),
      0 ≤ hQP.eigenvalues rfl i :=
    (eigenthm_iff_op_eigenvalues hπ hP hQ hrevP hrevQ hirrP hirrQ).mp heff
  have hnot_all_zero : ¬ ∀ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)),
      hQP.eigenvalues rfl i = 0 := by
    intro hall0
    have hT0 : WeightedL2.matrixOp π hπ.pos (Q - P) = 0 := by
      refine eq_zero_of_isSymmetric_of_eigenvalues_eq_zero hQP fun μ hμ ↦ ?_
      obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hv_eig
      have hinner : ⟪v, WeightedL2.matrixOp π hπ.pos (Q - P) v⟫_ℝ = 0 := by
        rw [isSymmetric_inner_self_eq_sum rfl hQP v]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hall0 i]
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
      exact (mul_eq_zero.mp hinner).resolve_right hnorm_pos.ne'
    have hmat0 : Q - P = 0 := by
      ext x y
      have hvec := congrArg (fun f : WeightedL2 π hπ.pos ↦ f.toFun x)
        (congrFun (congrArg DFunLike.coe hT0) ⟨Pi.single y 1⟩)
      simpa [WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct, Pi.single_apply] using hvec
    exact hne (sub_eq_zero.mp hmat0).symm
  push Not at hnot_all_zero
  obtain ⟨i₀, hi₀⟩ := hnot_all_zero
  have hi₀_pos : 0 < hQP.eigenvalues rfl i₀ := lt_of_le_of_ne (hev_nonneg i₀) (Ne.symm hi₀)
  have hsum_pos : 0 < ∑ i : Fin (Module.finrank ℝ (WeightedL2 π hπ.pos)),
      hQP.eigenvalues rfl i :=
    Finset.sum_pos' (fun i _ ↦ hev_nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  rw [← trace_eq_sum_eigenvalues_of_orthonormalBasis hπ
      (hQP.eigenvectorBasis rfl) (hQP.eigenvalues rfl) (hQP.apply_eigenvectorBasis rfl),
    Matrix.trace_sub, sub_pos] at hsum_pos
  exact hsum_pos

/-- **Corollary 2 (`\label{eigensame}`, lines 1303–1311)**:
If $P$ and $Q$ are distinct irreducible transition matrices reversible with respect to $\pi$ and
have identical sorted eigenvalues, then neither efficiency-dominates the other. -/
theorem eigensame {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P Q : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (vP vQ : OrthonormalBasis (Fin (Fintype.card S - 1 + 1)) ℝ (WeightedL2 π hπ.pos))
    (evP evQ : Fin (Fintype.card S - 1 + 1) → ℝ)
    (heigP : ∀ i, WeightedL2.matrixOp π hπ.pos P (vP i) = evP i • vP i)
    (heigQ : ∀ i, WeightedL2.matrixOp π hπ.pos Q (vQ i) = evQ i • vQ i)
    (heq_ev : evP = evQ) (hne : P ≠ Q) :
    ¬ EfficiencyDominates π hπ P hP Q hQ ∧ ¬ EfficiencyDominates π hπ Q hQ P hP := by
  have htr_eq : Matrix.trace P = Matrix.trace Q := by
    rw [trace_eq_sum_eigenvalues_of_orthonormalBasis hπ vP evP heigP,
      trace_eq_sum_eigenvalues_of_orthonormalBasis hπ vQ evQ heigQ, heq_ev]
  exact ⟨fun hPQ ↦ (tracesame hπ hP hQ hrevP hrevQ hirrP hirrQ hPQ hne).ne htr_eq,
    fun hQP ↦ (tracesame hπ hQ hP hrevQ hrevP hirrQ hirrP hQP hne.symm).ne htr_eq.symm⟩

/-- **Lemma 4 (`\label{eigensum}`, lines 1324–1333)**:
For any transition matrix $P$ on a finite state space $S$ with stationary distribution $\pi$,
$\mathrm{tr}(P) \ge \max(0, (2\pi_{\max} - 1) / \pi_{\max})$ where $\pi_{\max} = \max_x \pi(x)$.
Moreover, if equality holds, then any state $x$ with $P(x, x) \ne 0$ satisfies
$\pi(x) = \pi_{\max} > 1/2$. -/
theorem eigensum {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P) :
    let π_max := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π
    max 0 ((2 * π_max - 1) / π_max) ≤ Matrix.trace P ∧
      (Matrix.trace P = max 0 ((2 * π_max - 1) / π_max) →
        ∀ x : S, P x x ≠ 0 → π x = π_max ∧ 1 / 2 < π_max) := by
  classical
  intro π_max
  obtain ⟨x_max, _, hx_max⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π
  have hx_max_eq : π x_max = π_max := hx_max.symm
  have hπ_max_pos : 0 < π_max := hx_max_eq ▸ hπ.pos x_max
  have htr_nonneg : 0 ≤ Matrix.trace P :=
    Finset.sum_nonneg fun x _ ↦ hP.nonneg x x
  have hdiag_le_tr : P x_max x_max ≤ Matrix.trace P :=
    Finset.single_le_sum (fun x _ ↦ hP.nonneg x x) (Finset.mem_univ x_max)
  have hstat_xmax : π_max ≤ π_max * P x_max x_max + (1 - π_max) := by
    have hsplit : ∑ x : S, π x * P x x_max =
        π x_max * P x_max x_max + ∑ x ∈ Finset.univ.erase x_max, π x * P x x_max :=
      (Finset.add_sum_erase Finset.univ (fun x ↦ π x * P x x_max) (Finset.mem_univ x_max)).symm
    have herase_le : ∑ x ∈ Finset.univ.erase x_max, π x * P x x_max ≤
        ∑ x ∈ Finset.univ.erase x_max, π x :=
      Finset.sum_le_sum fun x _ ↦ mul_le_of_le_one_right (hπ.nonneg x) (hP.le_one x x_max)
    have herase_sum : ∑ x ∈ Finset.univ.erase x_max, π x = 1 - π_max := by
      have h1 := Finset.add_sum_erase Finset.univ π (Finset.mem_univ x_max)
      rw [hx_max_eq] at h1
      linarith [hπ.sum_eq_one]
    have hst := hstat x_max
    rw [hsplit, hx_max_eq] at hst
    linarith
  have hfrac_le : (2 * π_max - 1) / π_max ≤ P x_max x_max := by
    rw [div_le_iff₀ hπ_max_pos]
    linarith
  refine ⟨max_le htr_nonneg (hfrac_le.trans hdiag_le_tr), fun htr_eq x hPxx ↦ ?_⟩
  by_cases hhalf : π_max ≤ 1 / 2
  · have hfrac_nonpos : (2 * π_max - 1) / π_max ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hπ_max_pos.le
    rw [max_eq_left hfrac_nonpos] at htr_eq
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hP.nonneg z z).mp htr_eq x
      (Finset.mem_univ x)
    exact absurd h0 hPxx
  · push Not at hhalf
    have hfrac_pos : 0 < (2 * π_max - 1) / π_max :=
      div_pos (by linarith) hπ_max_pos
    rw [max_eq_right hfrac_pos.le] at htr_eq
    have hdiag_eq_tr : P x_max x_max = Matrix.trace P := le_antisymm hdiag_le_tr (htr_eq ▸ hfrac_le)
    have herase_zero : ∑ z ∈ Finset.univ.erase x_max, P z z = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun z ↦ P z z) (Finset.mem_univ x_max)
      change P x_max x_max + ∑ z ∈ Finset.univ.erase x_max, P z z = Matrix.trace P at h1
      linarith
    have hxx_eq : x = x_max := by
      by_contra hne
      have hmem : x ∈ Finset.univ.erase x_max := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hP.nonneg z z).mp herase_zero x hmem
      exact hPxx h0
    exact ⟨hxx_eq ▸ hx_max_eq, hhalf⟩

/-- At equality in Lemma 4, at most one diagonal entry of $P$ is nonzero. -/
theorem eigensum_at_most_one_diag_nonzero {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ : IsPosProbDist π) {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    (hstat : IsStationary π P)
    (heq : Matrix.trace P =
      max 0 ((2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π - 1) /
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π))
    {x y : S} (hx : P x x ≠ 0) (hy : P y y ≠ 0) : x = y := by
  classical
  have h := (eigensum hπ hP hstat).2 heq
  obtain ⟨hx_max, hhalf⟩ := h x hx
  obtain ⟨hy_max, _⟩ := h y hy
  by_contra hxy
  have hsum_le : π x + π y ≤ ∑ z : S, π z := by
    have hpair : ∑ z ∈ ({x, y} : Finset S), π z = π x + π y := Finset.sum_pair hxy
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦ hπ.nonneg z
  linarith [hπ.sum_eq_one]

/-- **Theorem 7 (`\label{nodom}`, lines 1370–1378)**:
If $P$ is an irreducible reversible transition matrix with respect to $\pi$ whose trace attains
the lower bound $\max(0, (2\pi_{\max} - 1) / \pi_{\max})$ of Lemma 4, then no other irreducible
reversible transition matrix $Q \ne P$ can efficiency-dominate $P$. -/
theorem nodom {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hrevP : IsReversible π P)
    (hirrP : P.IsIrreducible)
    (htrP : Matrix.trace P =
      max 0 ((2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π - 1) /
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π))
    {Q : Matrix S S ℝ} (hQ : IsTransitionMatrix Q) (hrevQ : IsReversible π Q)
    (hirrQ : Q.IsIrreducible) (hne : Q ≠ P) :
    ¬ EfficiencyDominates π hπ Q hQ P hP := by
  intro heff
  have hlt : Matrix.trace Q < Matrix.trace P :=
    tracesame hπ hQ hP hrevQ hrevP hirrQ hirrP heff hne
  have hge := (eigensum hπ hQ (isStationary_of_isReversible hQ hrevQ)).1
  linarith

/-- Stationary distribution $\pi = (1/5, 1/5, 3/5)$ on $S = \{0, 1, 2\}$ for example $P_1$
(Section 6, lines 1390–1391). -/
noncomputable def probFin3_113 : Fin 3 → ℝ := ![1 / 5, 1 / 5, 3 / 5]

/-- Minimal-trace reversible transition matrix $P_1$ on $\{0, 1, 2\}$
(Section 6, equation at lines 1392–1394). -/
noncomputable def minimalTraceP1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     0, 0, 1;
     1 / 3, 1 / 3, 1 / 3]

/-- **Minimal-trace example $P_1$ for Theorem 7** (Section 6, lines 1389–1399):
On $S = \{0, 1, 2\}$ with $\pi = (1/5, 1/5, 3/5)$ ($\pi_{\max} = 3/5$), the transition matrix
$P_1$ is reversible and irreducible with $\mathrm{tr}(P_1) = 1/3 = (2\pi_{\max} - 1)/\pi_{\max}$,
and hence cannot be efficiency-dominated by any other irreducible reversible chain. -/
theorem nodom_example_P1 :
    let π := probFin3_113
    let P₁ := minimalTraceP1
    ∃ (hπ : IsPosProbDist π) (hP₁ : IsTransitionMatrix P₁),
      IsReversible π P₁ ∧ P₁.IsIrreducible ∧
      Matrix.trace P₁ =
        max 0 ((2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π - 1) /
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π) ∧
      ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : IsTransitionMatrix Q),
        IsReversible π Q → Q.IsIrreducible → Q ≠ P₁ → ¬ EfficiencyDominates π hπ Q hQ P₁ hP₁ := by
  let π := probFin3_113
  let P₁ := minimalTraceP1
  have hπ : IsPosProbDist π :=
    ⟨fun x ↦ by fin_cases x <;> norm_num [π, probFin3_113], by
      simp only [Fin.sum_univ_three, π, probFin3_113, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num⟩
  have hP₁ : IsTransitionMatrix P₁ :=
    ⟨fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [P₁, minimalTraceP1],
     fun x ↦ by fin_cases x <;> simp [Fin.sum_univ_three, P₁, minimalTraceP1]; norm_num⟩
  have hrevP₁ : IsReversible π P₁ := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> norm_num [π, probFin3_113, P₁, minimalTraceP1]
  have hirrP₁ : P₁.IsIrreducible := by
    refine ⟨hP₁.nonneg, fun x y ↦ ?_⟩
    let : Quiver (Fin 3) := Matrix.toQuiver P₁
    have e02 : (0 : Fin 3) ⟶ 2 := PLift.up (by norm_num [P₁, minimalTraceP1])
    have e20 : (2 : Fin 3) ⟶ 0 := PLift.up (by norm_num [P₁, minimalTraceP1])
    have e12 : (1 : Fin 3) ⟶ 2 := PLift.up (by norm_num [P₁, minimalTraceP1])
    have e21 : (2 : Fin 3) ⟶ 1 := PLift.up (by norm_num [P₁, minimalTraceP1])
    fin_cases x <;> fin_cases y
    · exact ⟨(Quiver.Path.nil.cons e02).cons e20, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons e02).cons e21, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e02, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons e12).cons e20, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons e12).cons e21, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e12, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e20, by simp⟩
    · exact ⟨Quiver.Path.nil.cons e21, by simp⟩
    · exact ⟨(Quiver.Path.nil.cons e20).cons e02, by simp⟩
  have hπ_max :
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π = 3 / 5 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun x _ ↦ ?_
      fin_cases x <;> norm_num [π, probFin3_113]
    · exact le_trans (by norm_num [π, probFin3_113])
        (Finset.le_sup' π (Finset.mem_univ (2 : Fin 3)))
  have htrP₁ : Matrix.trace P₁ =
      max 0 ((2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π - 1) /
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hπ.nonempty) π) := by
    rw [hπ_max]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, P₁, minimalTraceP1,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  exact ⟨hπ, hP₁, hrevP₁, hirrP₁, htrP₁,
    fun Q hQ hrevQ hirrQ hne ↦ nodom hπ hP₁ hrevP₁ hirrP₁ htrP₁ hQ hrevQ hirrQ hne⟩

end TraceAndNoDominance

end Papers.arxiv_2305_18268
