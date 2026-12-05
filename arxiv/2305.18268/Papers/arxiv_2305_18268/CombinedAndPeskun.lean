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
# Efficiency Dominance of Combined Chains and Peskun's Theorem (`arXiv:2305.18268`, Sections 5 & 7)

Formalization of Sections 5 (`sec-compareresults`) and 7 (`sec-peskun`) of Neal and Rosenthal
(`arXiv:2305.18268`):

- `Papers.arxiv_2305_18268.isIrreducible_convexComb` and
  `Papers.arxiv_2305_18268.isIrreducible_finset_sum`: irreducibility preservation for positive
  convex combinations of transition matrices.
- `Papers.arxiv_2305_18268.efficiencyDominates_convexComb_iff`: for reversible $P, P', Q$ with
  $P, P'$ irreducible and $0 < a < 1$, $P'$ efficiency-dominates $P$ if and only if
  $a P' + (1 - a) Q$ efficiency-dominates $a P + (1 - a) Q$ (Section 5, lines 891–897).
- `Papers.arxiv_2305_18268.gibbsthm`: efficiency dominance for finite mixtures
  $P' = \sum_k a_k P'_k$ over $P = \sum_k a_k P_k$ of reversible (not necessarily irreducible)
  components when each $P_k - P'_k$ has non-negative eigenvalues (Theorem `\ref{gibbsthm}`).
- `Papers.arxiv_2305_18268.blockDiagMatrix`,
  `Papers.arxiv_2305_18268.blockDiagonal_gibbs_improvement`, and
  `Papers.arxiv_2305_18268.gibbs_six_by_six_example`: block-diagonal Gibbs update improvement
  (Section 5, lines 1042–1050) and the explicit $6 \times 6$ two-component Gibbs example on
  $\{0, 1\} \times \{0, 1, 2\}$ showing an antithetic block update improves efficiency without
  Peskun dominance (Section 5, lines 962–1040).
- `Papers.arxiv_2305_18268.PeskunDominates`, `Papers.arxiv_2305_18268.rowsumlemma`,
  `Papers.arxiv_2305_18268.peskunprop`, and
  `Papers.arxiv_2305_18268.not_peskunDominates_of_efficiencyDominates`: elementary spectral proof
  of Peskun's theorem via the zero-row-sum off-diagonal-nonpositive eigenvalue lemma
  (Lemma `\ref{rowsumlemma}` and Proposition `\ref{peskunprop}`), together with the $3 \times 3$
  counterexample to the converse (Section 7, lines 1435–1535).

## Main declarations

- `Papers.arxiv_2305_18268.isIrreducible_convexComb`,
  `Papers.arxiv_2305_18268.isTransitionMatrix_finset_sum`,
  `Papers.arxiv_2305_18268.isReversible_finset_sum`,
  `Papers.arxiv_2305_18268.isIrreducible_finset_sum`,
  `Papers.arxiv_2305_18268.efficiencyDominates_convexComb_iff`,
  `Papers.arxiv_2305_18268.gibbsthm`,
  `Papers.arxiv_2305_18268.blockDiagMatrix`,
  `Papers.arxiv_2305_18268.blockDiagonal_gibbs_improvement`,
  `Papers.arxiv_2305_18268.gibbs_six_by_six_example`,
  `Papers.arxiv_2305_18268.PeskunDominates`,
  `Papers.arxiv_2305_18268.peskunDominates_iff`,
  `Papers.arxiv_2305_18268.rowsumlemma`,
  `Papers.arxiv_2305_18268.peskunprop`,
  `Papers.arxiv_2305_18268.not_peskunDominates_of_efficiencyDominates`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 5
(`sec-compareresults`, lines 874–1051) and Section 7 (`sec-peskun`, lines 1435–1535):
- Unlabelled Theorem (lines 891–911): `isIrreducible_convexComb`,
  `efficiencyDominates_convexComb_iff`.
- Theorem 4 (`\label{gibbsthm}`, lines 919–950): `gibbsthm`.
- Block-diagonal Gibbs improvement (lines 952–998, 1042–1050): `blockDiagMatrix`,
  `blockDiagonal_gibbs_improvement`.
- Explicit $6 \times 6$ two-component Gibbs example (lines 962–1040): `gibbs_six_by_six_example`.
- Lemma 5 (`\label{rowsumlemma}`, lines 1456–1484): `rowsumlemma`.
- Proposition 7 (`\label{peskunprop}`, lines 1448–1451, 1486–1494): `PeskunDominates`,
  `peskunprop`.
- Converse counterexample (lines 1513–1533): `not_peskunDominates_of_efficiencyDominates`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section Section5CombinedChains

/-- A convex combination `a • P + (1 - a) • Q` with `0 < a ≤ 1` of an irreducible matrix `P` and a
transition matrix `Q` is irreducible (Section 5, lines 900–901). -/
theorem isIrreducible_convexComb {S : Type*} [Fintype S] {P Q : Matrix S S ℝ}
    (hP : P.IsIrreducible) (hQ : IsTransitionMatrix Q) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (a • P + (1 - a) • Q).IsIrreducible :=
  isIrreducible_convexComb_left hP hQ.nonneg ha0 (sub_nonneg.mpr ha1)

/-- A finite convex combination of transition matrices is a transition matrix. -/
theorem isTransitionMatrix_finset_sum {S ι : Type*} [Fintype S] [Fintype ι]
    {P : ι → Matrix S S ℝ} (hP : ∀ k, IsTransitionMatrix (P k))
    {a : ι → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : ∑ k, a k = 1) :
    IsTransitionMatrix (∑ k, a k • P k) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_nonneg k) ((hP k).nonneg x y)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc ∑ k, ∑ y, a k * P k x y
        = ∑ k, a k * ∑ y, P k x y := Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ k, a k * 1 := Finset.sum_congr rfl fun k _ ↦ by rw [(hP k).row_sum x]
      _ = 1 := by simpa using ha_sum

/-- A finite linear combination of `π`-reversible matrices is `π`-reversible. -/
theorem isReversible_finset_sum {S ι : Type*} [Fintype ι]
    {π : S → ℝ} {P : ι → Matrix S S ℝ} (hP : ∀ k, IsReversible π (P k)) (a : ι → ℝ) :
    IsReversible π (∑ k, a k • P k) := by
  intro x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc π x * (a k * P k x y) = a k * (π x * P k x y) := by ring
    _ = a k * (π y * P k y x) := by rw [hP k x y]
    _ = π y * (a k * P k y x) := by ring

/-- A finite positive convex combination of nonnegative matrices is irreducible if at least one
summand is irreducible. -/
theorem isIrreducible_finset_sum {S ι : Type*} [Fintype ι]
    {P : ι → Matrix S S ℝ} (hP_nonneg : ∀ k x y, 0 ≤ P k x y)
    {a : ι → ℝ} (ha_pos : ∀ k, 0 < a k)
    {k₀ : ι} (hk₀ : (P k₀).IsIrreducible) :
    (∑ k, a k • P k).IsIrreducible := by
  classical
  have hsplit : ∑ k, a k • P k =
      a k₀ • P k₀ + (1 : ℝ) • ∑ k ∈ Finset.univ.erase k₀, a k • P k := by
    rw [one_smul]
    exact (Finset.add_sum_erase Finset.univ (fun k ↦ a k • P k) (Finset.mem_univ k₀)).symm
  rw [hsplit]
  refine isIrreducible_convexComb_left hk₀ (fun x y ↦ ?_) (ha_pos k₀) zero_le_one
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha_pos k).le (hP_nonneg k x y)

private theorem hasEigenvalue_smul_iff {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℝ) {a : ℝ} (ha : a ≠ 0) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (a • M)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' M) (a⁻¹ * μ) := by
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    have h1 : a • (M *ᵥ v) = μ • v := by simpa [Matrix.smul_mulVec] using hv_eig
    calc M *ᵥ v = a⁻¹ • (a • (M *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (μ • v) := by rw [h1]
      _ = (a⁻¹ * μ) • v := smul_smul a⁻¹ μ v
  · obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.smul_mulVec, hv_eig, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private theorem nonneg_inner_of_eigenvalues_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {J : Matrix S S ℝ}
    (hJ : (WeightedL2.matrixOp π hπ.pos J).IsSymmetric)
    (heig : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' J) μ → 0 ≤ μ)
    (f : WeightedL2 π hπ.pos) :
    0 ≤ ⟪f, WeightedL2.matrixOp π hπ.pos J f⟫_ℝ := by
  rw [isSymmetric_inner_self_eq_sum rfl hJ f]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  apply heig
  obtain ⟨v, hv_eig, hv_ne⟩ := (hJ.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v.toFun) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact congrArg WeightedL2.toFun hv_eig
  · intro h0; apply hv_ne; ext x; exact congrFun h0 x

/-- **Unlabelled Theorem (Section 5, lines 891–911)**:
Let $P$, $P'$, and $Q$ be reversible with respect to $\pi$, with $P$ and $P'$ irreducible, and let
$0 < a < 1$. Then $P'$ efficiency-dominates $P$ if and only if $a P' + (1 - a) Q$
efficiency-dominates $a P + (1 - a) Q$. -/
theorem efficiencyDominates_convexComb_iff {S : Type*} [Fintype S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {P P' Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hP' : IsTransitionMatrix P') (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevP' : IsReversible π P') (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrP' : P'.IsIrreducible)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    EfficiencyDominates π hπ P' hP' P hP ↔
      EfficiencyDominates π hπ
        (a • P' + (1 - a) • Q)
        (hP'.convexComb hQ ha0.le (sub_nonneg.mpr ha1.le) (add_sub_cancel a 1))
        (a • P + (1 - a) • Q)
        (hP.convexComb hQ ha0.le (sub_nonneg.mpr ha1.le) (add_sub_cancel a 1)) := by
  classical
  have hirr_cP : (a • P + (1 - a) • Q).IsIrreducible :=
    isIrreducible_convexComb hirrP hQ ha0 ha1.le
  have hirr_cP' : (a • P' + (1 - a) • Q).IsIrreducible :=
    isIrreducible_convexComb hirrP' hQ ha0 ha1.le
  have hrev_cP : IsReversible π (a • P + (1 - a) • Q) := hrevP.convexComb hrevQ a (1 - a)
  have hrev_cP' : IsReversible π (a • P' + (1 - a) • Q) := hrevP'.convexComb hrevQ a (1 - a)
  rw [eigenthm hπ hP' hP hrevP' hrevP hirrP' hirrP,
    eigenthm hπ _ _ hrev_cP' hrev_cP hirr_cP' hirr_cP]
  have hdiff : (a • P + (1 - a) • Q) - (a • P' + (1 - a) • Q) = a • (P - P') := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdiff]
  have hev_iff :
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (P - P')) μ → 0 ≤ μ) ↔
        (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (a • (P - P'))) μ → 0 ≤ μ) := by
    refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
    · have h1 := h (a⁻¹ * μ) ((hasEigenvalue_smul_iff (P - P') ha0.ne' μ).mp hμ)
      have hmul := mul_nonneg ha0.le h1
      rwa [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul] at hmul
    · have hμ' : Module.End.HasEigenvalue (Matrix.toLin' (P - P')) (a⁻¹ * (a * μ)) := by
        rwa [← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
      have h1 := h (a * μ) ((hasEigenvalue_smul_iff (P - P') ha0.ne' (a * μ)).mpr hμ')
      exact nonneg_of_mul_nonneg_right h1 ha0
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ ?_⟩
  · have h1' := hev_iff.mp h1
    have hsym_a : (WeightedL2.matrixOp π hπ.pos (a • (P - P'))).IsSymmetric := by
      rw [← hdiff, WeightedL2.matrixOp_sub]
      exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrev_cP).sub
        (WeightedL2.isSymmetric_matrixOp_of_isReversible hrev_cP')
    have hquad_a := nonneg_inner_of_eigenvalues_nonneg hπ hsym_a h1'
    exact ⟨h1', ((poslemma hπ hsym_a).mp hquad_a).2⟩
  · have h1' := hev_iff.mpr h1
    have hsym_diff : (WeightedL2.matrixOp π hπ.pos (P - P')).IsSymmetric := by
      rw [WeightedL2.matrixOp_sub]
      exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP).sub
        (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP')
    have hquad_diff := nonneg_inner_of_eigenvalues_nonneg hπ hsym_diff h1'
    exact ⟨h1', ((poslemma hπ hsym_diff).mp hquad_diff).2⟩

private theorem nonneg_inner_of_diag_eigenvalues_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {J : Matrix S S ℝ}
    (hJ : (WeightedL2.matrixOp π hπ.pos J).IsSymmetric)
    (heig : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Matrix.diagonal π * J)) μ → 0 ≤ μ)
    (f : WeightedL2 π hπ.pos) :
    0 ≤ ⟪f, WeightedL2.matrixOp π hπ.pos J f⟫_ℝ := by
  let DJ : Matrix S S ℝ := Matrix.diagonal π * J
  have hDJ_symm : (Matrix.toEuclideanLin DJ).IsSymmetric := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, DJ, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy := hJ ⟨Pi.single x 1⟩ ⟨Pi.single y 1⟩
    simp only [WeightedL2.inner_eq_sum, WeightedL2.matrixOp_toFun, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_mul] at hxy
    calc v.ofLp y * (π y * J y x * u.ofLp x)
        = v.ofLp y * u.ofLp x * (J y x * π y) := by ring
      _ = v.ofLp y * u.ofLp x * (J x y * π x) := by rw [hxy]
      _ = π x * J x y * v.ofLp y * u.ofLp x := by ring
  change 0 ≤ l2Inner π f.toFun (J *ᵥ f.toFun)
  rw [l2Inner_eq_dotProduct_diag, Matrix.mulVec_mulVec]
  let u : EuclideanSpace ℝ S := WithLp.toLp 2 f.toFun
  have heq_inner : f.toFun ⬝ᵥ (DJ *ᵥ f.toFun) = ⟪u, Matrix.toEuclideanLin DJ u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [heq_inner, isSymmetric_inner_self_eq_sum rfl hDJ_symm u]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  apply heig
  obtain ⟨w, hw_eig, hw_ne⟩ := (hDJ_symm.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hw_eig
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := w.ofLp) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact congrArg WithLp.ofLp hw_eig
  · intro h0; apply hw_ne; ext x; exact congrFun h0 x

/-- **Theorem 4 (`\label{gibbsthm}`, lines 919–950)**:
Let $P_1, \ldots, P_\ell$ and $P'_1, \ldots, P'_\ell$ be reversible with respect to $\pi$
(though not necessarily irreducible), and let $a_1, \ldots, a_\ell > 0$ satisfy $\sum_k a_k = 1$.
If $P = \sum_k a_k P_k$ and $P' = \sum_k a_k P'_k$ are irreducible and for each $k$ all
eigenvalues of $P_k - P'_k$ (or of $\mathrm{diag}(\pi)(P_k - P'_k)$) are non-negative, then $P'$
efficiency-dominates $P$. -/
theorem gibbsthm {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {P P' : ι → Matrix S S ℝ}
    (hP : ∀ k, IsTransitionMatrix (P k)) (hP' : ∀ k, IsTransitionMatrix (P' k))
    (hrevP : ∀ k, IsReversible π (P k)) (hrevP' : ∀ k, IsReversible π (P' k))
    {a : ι → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_sum : ∑ k, a k = 1)
    (hirrP : (∑ k, a k • P k).IsIrreducible)
    (hirrP' : (∑ k, a k • P' k).IsIrreducible)
    (heig : ∀ k,
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (P k - P' k)) μ → 0 ≤ μ) ∨
      (∀ μ : ℝ, Module.End.HasEigenvalue
        (Matrix.toLin' (Matrix.diagonal π * (P k - P' k))) μ → 0 ≤ μ)) :
    EfficiencyDominates π hπ
      (∑ k, a k • P' k) (isTransitionMatrix_finset_sum hP' (fun k ↦ (ha_pos k).le) ha_sum)
      (∑ k, a k • P k) (isTransitionMatrix_finset_sum hP (fun k ↦ (ha_pos k).le) ha_sum) := by
  classical
  let P_tot := ∑ k, a k • P k
  let P'_tot := ∑ k, a k • P' k
  have hP_tot := isTransitionMatrix_finset_sum hP (fun k ↦ (ha_pos k).le) ha_sum
  have hP'_tot := isTransitionMatrix_finset_sum hP' (fun k ↦ (ha_pos k).le) ha_sum
  have hrevP_tot := isReversible_finset_sum hrevP a
  have hrevP'_tot := isReversible_finset_sum hrevP' a
  have hquad_full : ∀ f : WeightedL2 π hπ.pos,
      0 ≤ ⟪f, WeightedL2.matrixOp π hπ.pos (P_tot - P'_tot) f⟫_ℝ := by
    intro f
    have hsum_toFun : ∀ (s : Finset ι) (g : ι → WeightedL2 π hπ.pos) (x : S),
        (∑ k ∈ s, g k).toFun x = ∑ k ∈ s, (g k).toFun x := by
      intro s g x
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
    have hdecomp : WeightedL2.matrixOp π hπ.pos (P_tot - P'_tot) f =
        ∑ k, a k • WeightedL2.matrixOp π hπ.pos (P k - P' k) f := by
      ext x
      rw [hsum_toFun]
      simp only [P_tot, P'_tot, WeightedL2.matrixOp_toFun, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, WeightedL2.smul_toFun,
        Pi.smul_apply]
      calc ∑ y, (∑ k, a k * P k x y - ∑ k, a k * P' k x y) * f.toFun y
          = ∑ y, ∑ k, a k * ((P k x y - P' k x y) * f.toFun y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k, ∑ y, a k * ((P k x y - P' k x y) * f.toFun y) := Finset.sum_comm
        _ = ∑ k, a k * ∑ y, (P k x y - P' k x y) * f.toFun y :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
    rw [hdecomp, inner_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [inner_smul_right]
    refine mul_nonneg (ha_pos k).le ?_
    have hsym_k : (WeightedL2.matrixOp π hπ.pos (P k - P' k)).IsSymmetric := by
      rw [WeightedL2.matrixOp_sub]
      exact (WeightedL2.isSymmetric_matrixOp_of_isReversible (hrevP k)).sub
        (WeightedL2.isSymmetric_matrixOp_of_isReversible (hrevP' k))
    rcases heig k with h1 | h2
    · exact nonneg_inner_of_eigenvalues_nonneg hπ hsym_k h1 f
    · exact nonneg_inner_of_diag_eigenvalues_nonneg hπ hsym_k h2 f
  refine (linprop hπ hP'_tot hP_tot hrevP'_tot hrevP_tot hirrP' hirrP).mpr ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · have h1 := hquad_full (f : WeightedL2 π hπ.pos)
    rw [WeightedL2.matrixOp_sub, LinearMap.sub_apply, inner_sub_right] at h1
    linarith
  · exact hquad_full (f : WeightedL2 π hπ.pos)

/-- Block-diagonal matrix on `B × K` with `b`-th diagonal block `M b : Matrix K K ℝ`
(Section 5, lines 958–960). -/
def blockDiagMatrix {B K : Type*} [DecidableEq B] (M : B → Matrix K K ℝ) :
    Matrix (B × K) (B × K) ℝ :=
  fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

@[simp] theorem blockDiagMatrix_apply_same {B K : Type*} [DecidableEq B]
    (M : B → Matrix K K ℝ) (b : B) (x y : K) :
    blockDiagMatrix M (b, x) (b, y) = M b x y := by
  simp [blockDiagMatrix]

@[simp] theorem blockDiagMatrix_apply_ne {B K : Type*} [DecidableEq B]
    (M : B → Matrix K K ℝ) {p q : B × K} (h : p.1 ≠ q.1) :
    blockDiagMatrix M p q = 0 := by
  simp [blockDiagMatrix, h]

theorem blockDiagMatrix_sub {B K : Type*} [DecidableEq B] (M M' : B → Matrix K K ℝ) :
    blockDiagMatrix M - blockDiagMatrix M' = blockDiagMatrix (fun b ↦ M b - M' b) := by
  ext p q
  simp only [Matrix.sub_apply, blockDiagMatrix]
  split_ifs <;> simp

theorem blockDiagMatrix_isTransitionMatrix {B K : Type*} [Fintype B] [Fintype K] [DecidableEq B]
    {M : B → Matrix K K ℝ} (hM : ∀ b, IsTransitionMatrix (M b)) :
    IsTransitionMatrix (blockDiagMatrix M) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · simp only [blockDiagMatrix]
    split_ifs
    · exact (hM p.1).nonneg p.2 q.2
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have hrow : ∀ b : B, (∑ y : K, blockDiagMatrix M p (b, y)) =
        if p.1 = b then 1 else 0 := by
      intro b
      simp only [blockDiagMatrix]
      split_ifs with hb
      · subst hb; exact (hM p.1).row_sum p.2
      · simp
    simp_rw [hrow]
    simp

theorem blockDiagMatrix_isReversible {B K : Type*} [DecidableEq B]
    {π_B : B → ℝ} {π_cond : B → K → ℝ} {M : B → Matrix K K ℝ}
    (hM : ∀ b, IsReversible (π_cond b) (M b)) :
    IsReversible (fun p : B × K ↦ π_B p.1 * π_cond p.1 p.2) (blockDiagMatrix M) := by
  intro p q
  by_cases hpq : p.1 = q.1
  · rcases p with ⟨b₁, x⟩
    rcases q with ⟨b₂, y⟩
    dsimp only at hpq
    subst hpq
    simp only [blockDiagMatrix_apply_same]
    calc (π_B b₁ * π_cond b₁ x) * M b₁ x y
        = π_B b₁ * (π_cond b₁ x * M b₁ x y) := by ring
      _ = π_B b₁ * (π_cond b₁ y * M b₁ y x) := by rw [hM b₁ x y]
      _ = (π_B b₁ * π_cond b₁ y) * M b₁ y x := by ring
  · have hqp : q.1 ≠ p.1 := Ne.symm hpq
    simp [blockDiagMatrix_apply_ne _ hpq, blockDiagMatrix_apply_ne _ hqp]

/-- Every eigenvalue of a block-diagonal matrix `blockDiagMatrix M` is an eigenvalue of one of its
diagonal blocks `M b` (Section 5, lines 978–982). -/
theorem hasEigenvalue_blockDiagMatrix {B K : Type*} [Fintype B] [Fintype K]
    [DecidableEq B] [DecidableEq K] (M : B → Matrix K K ℝ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (blockDiagMatrix M)) μ) :
    ∃ b : B, Module.End.HasEigenvalue (Matrix.toLin' (M b)) μ := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
  obtain ⟨⟨b₀, y₀⟩, hy₀⟩ := Function.ne_iff.mp hv_ne
  refine ⟨b₀, Module.End.hasEigenvalue_of_hasEigenvector (x := fun y ↦ v (b₀, y)) ⟨?_, ?_⟩⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext y
    have h1 := congrFun hv_eig (b₀, y)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMatrix,
      Pi.smul_apply, smul_eq_mul] at h1
    have hsum_b : ∀ b : B,
        (∑ y' : K, (if b₀ = b then M b₀ y y' else 0) * v (b, y')) =
          if b₀ = b then ∑ y' : K, M b₀ y y' * v (b₀, y') else 0 := by
      intro b
      split_ifs with hb
      · subst hb; rfl
      · simp
    simp_rw [hsum_b] at h1
    simpa [Matrix.mulVec, dotProduct] using h1
  · intro h0
    exact hy₀ (congrFun h0 y₀)

/-- Conversely, every eigenvalue of a block `M b₀` lifts to an eigenvalue of `blockDiagMatrix M` by
zero-padding outside block `b₀` (Section 5, lines 978–982). -/
theorem hasEigenvalue_blockDiagMatrix_of_block {B K : Type*} [Fintype B] [Fintype K]
    [DecidableEq B] [DecidableEq K] (M : B → Matrix K K ℝ) (b₀ : B) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (M b₀)) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (blockDiagMatrix M)) μ := by
  obtain ⟨w, hw_eig, hw_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw_eig
  let v : B × K → ℝ := fun p ↦ if p.1 = b₀ then w p.2 else 0
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext p
    rcases p with ⟨b, y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagMatrix, v,
      Pi.smul_apply, smul_eq_mul]
    by_cases hb : b = b₀
    · subst hb
      have hsum_b : ∀ b' : B,
          (∑ y' : K, (if b = b' then M b y y' else 0) * (if b' = b then w y' else 0)) =
            if b' = b then ∑ y' : K, M b y y' * w y' else 0 := by
        intro b'
        by_cases hbb' : b = b'
        · subst hbb'; simp
        · have hb'b : ¬ b' = b := Ne.symm hbb'
          simp [hbb', hb'b]
      simp_rw [hsum_b]
      simpa [Matrix.mulVec, dotProduct] using congrFun hw_eig y
    · simp [hb]
  · intro h0
    apply hw_ne
    ext y
    have hy := congrFun h0 (b₀, y)
    simpa [v] using hy

/-- **Block-diagonal Gibbs update improvement** (Section 5, lines 1042–1050):
On a product state space `B × K` with joint distribution
$\pi(b, y) = \pi_B(b)\,\pi_{\mathrm{cond}}(b, y)$,
suppose each conditional block transition matrix $P_{\mathrm{block}}(b)$ is replaced by an
efficiency-dominating reversible transition matrix $P'_{\mathrm{block}}(b)$. Then
$\mathrm{blockDiagMatrix}(P_{\mathrm{block}}) - \mathrm{blockDiagMatrix}(P'_{\mathrm{block}})$
has all eigenvalues non-negative, so combining with any reversible component $P_{\mathrm{other}}$
(with weight $1 - a \in (0, 1)$) yields an overall sampler that efficiency-dominates the
original sampler. -/
theorem blockDiagonal_gibbs_improvement {B K : Type*} [Fintype B] [Fintype K] [DecidableEq B]
    {π_B : B → ℝ} (hπ_B : IsPosProbDist π_B)
    {π_cond : B → K → ℝ} (hπ_cond : ∀ b, IsPosProbDist (π_cond b))
    {P_block P'_block : B → Matrix K K ℝ}
    (hP_block : ∀ b, IsTransitionMatrix (P_block b))
    (hP'_block : ∀ b, IsTransitionMatrix (P'_block b))
    (hrev_block : ∀ b, IsReversible (π_cond b) (P_block b))
    (hrev'_block : ∀ b, IsReversible (π_cond b) (P'_block b))
    (hirr_block : ∀ b, (P_block b).IsIrreducible)
    (hirr'_block : ∀ b, (P'_block b).IsIrreducible)
    (hdom_block : ∀ b,
      EfficiencyDominates (π_cond b) (hπ_cond b) (P'_block b) (hP'_block b)
        (P_block b) (hP_block b))
    {P_other : Matrix (B × K) (B × K) ℝ}
    (hP_other : IsTransitionMatrix P_other)
    (hrev_other : IsReversible (fun p : B × K ↦ π_B p.1 * π_cond p.1 p.2) P_other)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hirr_tot :
      (a • blockDiagMatrix P_block + (1 - a) • P_other).IsIrreducible)
    (hirr'_tot :
      (a • blockDiagMatrix P'_block + (1 - a) • P_other).IsIrreducible) :
    let π : B × K → ℝ := fun p ↦ π_B p.1 * π_cond p.1 p.2
    have hπ : IsPosProbDist π := by
      refine ⟨fun p ↦ mul_pos (hπ_B.pos p.1) ((hπ_cond p.1).pos p.2), ?_⟩
      rw [Fintype.sum_prod_type]
      calc ∑ b, ∑ y, π_B b * π_cond b y
          = ∑ b, π_B b * ∑ y, π_cond b y := Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ b, π_B b * 1 := Finset.sum_congr rfl fun b _ ↦ by rw [(hπ_cond b).sum_eq_one]
        _ = 1 := by simpa using hπ_B.sum_eq_one
    EfficiencyDominates π hπ
      (a • blockDiagMatrix P'_block + (1 - a) • P_other)
      ((blockDiagMatrix_isTransitionMatrix hP'_block).convexComb hP_other ha0.le
        (sub_nonneg.mpr ha1.le) (add_sub_cancel a 1))
      (a • blockDiagMatrix P_block + (1 - a) • P_other)
      ((blockDiagMatrix_isTransitionMatrix hP_block).convexComb hP_other ha0.le
        (sub_nonneg.mpr ha1.le) (add_sub_cancel a 1)) := by
  classical
  intro π hπ
  have hblock_eig :
      ∀ μ : ℝ, Module.End.HasEigenvalue
        (Matrix.toLin' (blockDiagMatrix P_block - blockDiagMatrix P'_block)) μ → 0 ≤ μ := by
    intro μ hμ
    rw [blockDiagMatrix_sub] at hμ
    obtain ⟨b, hb⟩ := hasEigenvalue_blockDiagMatrix (fun b ↦ P_block b - P'_block b) hμ
    have heig_b := (eigenthm (hπ_cond b) (hP'_block b) (hP_block b)
      (hrev'_block b) (hrev_block b) (hirr'_block b) (hirr_block b)).mp (hdom_block b)
    exact heig_b.1 μ hb
  let w : Fin 2 → ℝ := ![a, 1 - a]
  let P_list : Fin 2 → Matrix (B × K) (B × K) ℝ := ![blockDiagMatrix P_block, P_other]
  let P'_list : Fin 2 → Matrix (B × K) (B × K) ℝ := ![blockDiagMatrix P'_block, P_other]
  have hw_pos : ∀ k : Fin 2, 0 < w k := fun k ↦ by
    fin_cases k
    · exact ha0
    · exact sub_pos.mpr ha1
  have hw_sum : ∑ k : Fin 2, w k = 1 := by
    simp [w, Fin.sum_univ_two]
  have hsumP : ∑ k : Fin 2, w k • P_list k = a • blockDiagMatrix P_block + (1 - a) • P_other := by
    simp [w, P_list, Fin.sum_univ_two]
  have hsumP' : ∑ k : Fin 2, w k • P'_list k =
      a • blockDiagMatrix P'_block + (1 - a) • P_other := by
    simp [w, P'_list, Fin.sum_univ_two]
  have hgibbs := gibbsthm (P := P_list) (P' := P'_list) hπ
    (fun k ↦ by
      fin_cases k
      · exact blockDiagMatrix_isTransitionMatrix hP_block
      · exact hP_other)
    (fun k ↦ by
      fin_cases k
      · exact blockDiagMatrix_isTransitionMatrix hP'_block
      · exact hP_other)
    (fun k ↦ by
      fin_cases k
      · exact blockDiagMatrix_isReversible hrev_block
      · exact hrev_other)
    (fun k ↦ by
      fin_cases k
      · exact blockDiagMatrix_isReversible hrev'_block
      · exact hrev_other)
    hw_pos hw_sum
    (by rwa [hsumP])
    (by rwa [hsumP'])
    (fun k ↦ by
      fin_cases k
      · left
        have h0 : P_list ⟨0, by decide⟩ - P'_list ⟨0, by decide⟩ =
            blockDiagMatrix P_block - blockDiagMatrix P'_block := rfl
        rw [h0]
        exact hblock_eig
      · left
        intro μ hμ
        have h1 : P_list ⟨1, by decide⟩ - P'_list ⟨1, by decide⟩ =
            (0 : Matrix (B × K) (B × K) ℝ) := sub_self P_other
        rw [h1] at hμ
        obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.zero_mulVec] at hv_eig
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
        have h0 : μ * v x = 0 := by simpa using (congrFun hv_eig x).symm
        exact ((mul_eq_zero.mp h0).resolve_right hx).ge)
  intro f
  simpa only [hsumP, hsumP'] using hgibbs f

private theorem hasEigenvalue_rankOne_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (u w : S → ℝ) (hM : ∀ i j, M i j = u i * w j)
    (hwu : 0 ≤ w ⬝ᵥ u) {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' M) μ) :
    0 ≤ μ := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
  have hMv : ∀ i, u i * (w ⬝ᵥ v) = μ * v i := by
    intro i
    have h1 := congrFun hv_eig i
    simp only [Matrix.mulVec, dotProduct, hM, mul_assoc, ← Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  by_cases hwv : w ⬝ᵥ v = 0
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have h0 : μ * v i₀ = 0 := by simpa [hwv] using (hMv i₀).symm
    exact ((mul_eq_zero.mp h0).resolve_right hi₀).ge
  · have hdot : (w ⬝ᵥ u) * (w ⬝ᵥ v) = μ * (w ⬝ᵥ v) := by
      calc (w ⬝ᵥ u) * (w ⬝ᵥ v)
          = ∑ i, w i * (u i * (w ⬝ᵥ v)) := by
            simp only [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i, w i * (μ * v i) := Finset.sum_congr rfl fun i _ ↦ by rw [hMv i]
        _ = μ * (w ⬝ᵥ v) := by
            simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hμ_eq : μ = w ⬝ᵥ u := mul_right_cancel₀ hwv hdot.symm
    rw [hμ_eq]
    exact hwu

private noncomputable def gibbsExPi : Fin 2 × Fin 3 → ℝ :=
  fun p ↦ if p = (0, 1) then 4 / 9 else 1 / 9

private noncomputable def gibbsExCond1 : Fin 3 → Fin 2 → ℝ := ![
  ![1 / 2, 1 / 2],
  ![4 / 5, 1 / 5],
  ![1 / 2, 1 / 2]]

private noncomputable def gibbsExP1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  fun p q ↦ if p.2 = q.2 then gibbsExCond1 p.2 q.1 else 0

private noncomputable def gibbsExB2 : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![
  !![1 / 6, 4 / 6, 1 / 6; 1 / 6, 4 / 6, 1 / 6; 1 / 6, 4 / 6, 1 / 6],
  !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]]

private noncomputable def gibbsExB2' : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![
  !![0, 1, 0; 1 / 4, 2 / 4, 1 / 4; 0, 1, 0],
  !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]]

private noncomputable def gibbsExDiffBlock : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun b ↦ gibbsExB2 b - gibbsExB2' b

private noncomputable def gibbsExP2 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  blockDiagMatrix gibbsExB2

private noncomputable def gibbsExP2' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  blockDiagMatrix gibbsExB2'

private noncomputable def gibbsExP : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  (1 / 2 : ℝ) • gibbsExP1 + (1 / 2 : ℝ) • gibbsExP2

private noncomputable def gibbsExP' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  (1 / 2 : ℝ) • gibbsExP1 + (1 / 2 : ℝ) • gibbsExP2'

private theorem gibbsExP_apply (p q : Fin 2 × Fin 3) :
    gibbsExP p q = (1 / 2) * gibbsExP1 p q + (1 / 2) * gibbsExP2 p q := rfl

private theorem gibbsExP'_apply (p q : Fin 2 × Fin 3) :
    gibbsExP' p q = (1 / 2) * gibbsExP1 p q + (1 / 2) * gibbsExP2' p q := rfl

/-- **Explicit $6 \times 6$ two-component Gibbs example** (Section 5, lines 962–1040):
On $S = \{0, 1\} \times \{0, 1, 2\}$ with stationary distribution $\pi(0, 1) = 4/9$ and
$\pi(x) = 1/9$ for all other states, let $P_1$ and $P_2$ be the conditional Gibbs updates for
coordinates $1$ and $2$, and let $P'_2$ replace the upper-left $3 \times 3$ block of $P_2$ by the
antithetic matrix `!![0, 1, 0; 1/4, 2/4, 1/4; 0, 1, 0]`. Then:
1. $P_1$, $P_2$, and $P'_2$ are reversible transition matrices with respect to $\pi$, and both
   $P = \frac{1}{2} P_1 + \frac{1}{2} P_2$ and $P' = \frac{1}{2} P_1 + \frac{1}{2} P'_2$ are
   irreducible.
2. All eigenvalues of $P_2 - P'_2$ are non-negative (specifically in $\{1/2, 0\}$, with $1/2$ an
   eigenvalue).
3. By Theorem `\ref{gibbsthm}`, $P'$ efficiency-dominates $P$.
4. $P'$ does **not** Peskun-dominate $P$ (the transition probability from $(0, 0)$ to $(0, 2)$
   drops from $1/12$ to $0$). -/
theorem gibbs_six_by_six_example :
    let π : Fin 2 × Fin 3 → ℝ := fun p ↦ if p = (0, 1) then 4 / 9 else 1 / 9
    let π_cond1 : Fin 3 → Fin 2 → ℝ := ![
      ![1 / 2, 1 / 2],
      ![4 / 5, 1 / 5],
      ![1 / 2, 1 / 2]]
    let P_1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
      fun p q ↦ if p.2 = q.2 then π_cond1 p.2 q.1 else 0
    let B_2 : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![
      !![1 / 6, 4 / 6, 1 / 6; 1 / 6, 4 / 6, 1 / 6; 1 / 6, 4 / 6, 1 / 6],
      !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]]
    let B'_2 : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![
      !![0, 1, 0; 1 / 4, 2 / 4, 1 / 4; 0, 1, 0],
      !![1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3; 1 / 3, 1 / 3, 1 / 3]]
    let P_2 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := blockDiagMatrix B_2
    let P'_2 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := blockDiagMatrix B'_2
    let P : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := (1 / 2 : ℝ) • P_1 + (1 / 2 : ℝ) • P_2
    let P' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := (1 / 2 : ℝ) • P_1 + (1 / 2 : ℝ) • P'_2
    ∃ (hπ : IsPosProbDist π) (hP : IsTransitionMatrix P) (hP' : IsTransitionMatrix P'),
      IsReversible π P_1 ∧ IsReversible π P_2 ∧ IsReversible π P'_2 ∧
      P.IsIrreducible ∧ P'.IsIrreducible ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (P_2 - P'_2)) μ → 0 ≤ μ) ∧
      Module.End.HasEigenvalue (Matrix.toLin' (P_2 - P'_2)) (1 / 2) ∧
      EfficiencyDominates π hπ P' hP' P hP ∧
      ¬ ∀ x y : Fin 2 × Fin 3, x ≠ y → P x y ≤ P' x y := by
  change ∃ (hπ : IsPosProbDist gibbsExPi) (hP : IsTransitionMatrix gibbsExP)
      (hP' : IsTransitionMatrix gibbsExP'),
    IsReversible gibbsExPi gibbsExP1 ∧
    IsReversible gibbsExPi gibbsExP2 ∧
    IsReversible gibbsExPi gibbsExP2' ∧
    gibbsExP.IsIrreducible ∧ gibbsExP'.IsIrreducible ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (gibbsExP2 - gibbsExP2')) μ → 0 ≤ μ) ∧
    Module.End.HasEigenvalue (Matrix.toLin' (gibbsExP2 - gibbsExP2')) (1 / 2) ∧
    EfficiencyDominates gibbsExPi hπ gibbsExP' hP' gibbsExP hP ∧
    ¬ ∀ x y : Fin 2 × Fin 3, x ≠ y → gibbsExP x y ≤ gibbsExP' x y
  have hπ : IsPosProbDist gibbsExPi := by
    refine ⟨fun p ↦ ?_, ?_⟩
    · rcases p with ⟨b, y⟩; fin_cases b <;> fin_cases y <;> simp [gibbsExPi]
    · rw [Fintype.sum_prod_type]
      simp [gibbsExPi, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
  have hP1 : IsTransitionMatrix gibbsExP1 := by
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
    · rcases p with ⟨b₁, y₁⟩; rcases q with ⟨b₂, y₂⟩
      fin_cases b₁ <;> fin_cases y₁ <;> fin_cases b₂ <;> fin_cases y₂ <;>
        simp [gibbsExP1, gibbsExCond1] <;> norm_num
    · rcases p with ⟨b₁, y₁⟩
      rw [Fintype.sum_prod_type]
      fin_cases b₁ <;> fin_cases y₁ <;>
        simp [gibbsExP1, gibbsExCond1, Fin.sum_univ_two] <;> norm_num
  have hB2 : ∀ b : Fin 2, IsTransitionMatrix (gibbsExB2 b) := by
    intro b; fin_cases b
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [gibbsExB2] <;> norm_num
      · fin_cases i <;> simp [gibbsExB2, Fin.sum_univ_three] <;> norm_num
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [gibbsExB2]
      · fin_cases i <;> simp [gibbsExB2, Fin.sum_univ_three] <;> norm_num
  have hB'2 : ∀ b : Fin 2, IsTransitionMatrix (gibbsExB2' b) := by
    intro b; fin_cases b
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [gibbsExB2']; norm_num
      · fin_cases i <;> simp [gibbsExB2', Fin.sum_univ_three]; norm_num
    · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [gibbsExB2']
      · fin_cases i <;> simp [gibbsExB2', Fin.sum_univ_three] <;> norm_num
  have hP2 : IsTransitionMatrix gibbsExP2 := blockDiagMatrix_isTransitionMatrix hB2
  have hP'2 : IsTransitionMatrix gibbsExP2' := blockDiagMatrix_isTransitionMatrix hB'2
  have hP : IsTransitionMatrix gibbsExP :=
    hP1.convexComb hP2 (by norm_num) (by norm_num) (by norm_num)
  have hP' : IsTransitionMatrix gibbsExP' :=
    hP1.convexComb hP'2 (by norm_num) (by norm_num) (by norm_num)
  have hrev1 : IsReversible gibbsExPi gibbsExP1 := by
    intro p q
    rcases p with ⟨b₁, y₁⟩; rcases q with ⟨b₂, y₂⟩
    fin_cases b₁ <;> fin_cases y₁ <;> fin_cases b₂ <;> fin_cases y₂ <;>
      simp [gibbsExPi, gibbsExP1, gibbsExCond1] <;> norm_num
  have hrev2 : IsReversible gibbsExPi gibbsExP2 := by
    intro p q
    rcases p with ⟨b₁, y₁⟩; rcases q with ⟨b₂, y₂⟩
    fin_cases b₁ <;> fin_cases y₁ <;> fin_cases b₂ <;> fin_cases y₂ <;>
      simp [gibbsExPi, gibbsExP2, gibbsExB2] <;> norm_num
  have hrev'2 : IsReversible gibbsExPi gibbsExP2' := by
    intro p q
    rcases p with ⟨b₁, y₁⟩; rcases q with ⟨b₂, y₂⟩
    fin_cases b₁ <;> fin_cases y₁ <;> fin_cases b₂ <;> fin_cases y₂ <;>
      simp [gibbsExPi, gibbsExP2', gibbsExB2'] <;> norm_num
  have hirr_aux : ∀ (R : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ),
      (∀ p q, 0 ≤ R p q) →
      (∀ (b : Fin 2) (y : Fin 3), 0 < R (b, y) (b, 1)) →
      (∀ (b : Fin 2) (y : Fin 3), 0 < R (b, 1) (b, y)) →
      (∀ (b₁ b₂ : Fin 2), 0 < R (b₁, 1) (b₂, 1)) →
      R.IsIrreducible := by
    intro R hR_nonneg h_to1 h_from1 h_mid
    refine ⟨hR_nonneg, fun p q ↦ ?_⟩
    rcases p with ⟨b₁, y₁⟩; rcases q with ⟨b₂, y₂⟩
    let : Quiver (Fin 2 × Fin 3) := R.toQuiver
    let path : Quiver.Path (b₁, y₁) (b₂, y₂) :=
      ((Quiver.Path.nil.cons (PLift.up (h_to1 b₁ y₁))).cons
        (PLift.up (h_mid b₁ b₂))).cons (PLift.up (h_from1 b₂ y₂))
    refine ⟨path, ?_⟩
    simp [path]
  have hirrP : gibbsExP.IsIrreducible := by
    refine hirr_aux gibbsExP hP.nonneg (fun b y ↦ ?_) (fun b y ↦ ?_) (fun b₁ b₂ ↦ ?_)
    · fin_cases b <;> fin_cases y <;>
        simp [gibbsExP_apply, gibbsExP1, gibbsExP2, gibbsExB2, gibbsExCond1] <;> norm_num
    · fin_cases b <;> fin_cases y <;>
        simp [gibbsExP_apply, gibbsExP1, gibbsExP2, gibbsExB2, gibbsExCond1] <;> norm_num
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [gibbsExP_apply, gibbsExP1, gibbsExP2, gibbsExB2, gibbsExCond1] <;> norm_num
  have hirrP' : gibbsExP'.IsIrreducible := by
    refine hirr_aux gibbsExP' hP'.nonneg (fun b y ↦ ?_) (fun b y ↦ ?_) (fun b₁ b₂ ↦ ?_)
    · fin_cases b <;> fin_cases y <;>
        simp [gibbsExP'_apply, gibbsExP1, gibbsExP2', gibbsExB2', gibbsExCond1] <;> norm_num
    · fin_cases b <;> fin_cases y <;>
        simp [gibbsExP'_apply, gibbsExP1, gibbsExP2', gibbsExB2', gibbsExCond1] <;> norm_num
    · fin_cases b₁ <;> fin_cases b₂ <;>
        simp [gibbsExP'_apply, gibbsExP1, gibbsExP2', gibbsExB2', gibbsExCond1] <;> norm_num
  have hsub_blocks : gibbsExP2 - gibbsExP2' = blockDiagMatrix gibbsExDiffBlock :=
    blockDiagMatrix_sub gibbsExB2 gibbsExB2'
  have heig_diff :
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (gibbsExP2 - gibbsExP2')) μ → 0 ≤ μ := by
    intro μ hμ
    rw [hsub_blocks] at hμ
    obtain ⟨b, hb⟩ := hasEigenvalue_blockDiagMatrix gibbsExDiffBlock hμ
    fin_cases b
    · refine hasEigenvalue_rankOne_nonneg (M := gibbsExDiffBlock ⟨0, by decide⟩)
        ![2, -1, 2] ![1 / 12, -2 / 12, 1 / 12] (fun i j ↦ ?_) ?_ hb
      · fin_cases i <;> fin_cases j <;> simp [gibbsExDiffBlock, gibbsExB2, gibbsExB2'] <;> norm_num
      · simp [dotProduct, Fin.sum_univ_three]; norm_num
    · have hzero : gibbsExDiffBlock ⟨1, by decide⟩ = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [gibbsExDiffBlock, gibbsExB2, gibbsExB2']
      rw [hzero] at hb
      obtain ⟨v, hv_eig, hv_ne⟩ := hb.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.zero_mulVec] at hv_eig
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      have h0 : μ * v i = 0 := by simpa using (congrFun hv_eig i).symm
      exact ((mul_eq_zero.mp h0).resolve_right hi).ge
  have heig_half :
      Module.End.HasEigenvalue (Matrix.toLin' (gibbsExP2 - gibbsExP2')) (1 / 2) := by
    rw [hsub_blocks]
    refine hasEigenvalue_blockDiagMatrix_of_block gibbsExDiffBlock 0 ?_
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![2, -1, 2]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          gibbsExDiffBlock, gibbsExB2, gibbsExB2'] <;> norm_num
    · intro h0
      have h1 := congrFun h0 0
      simp at h1
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P_list : Fin 2 → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := ![gibbsExP1, gibbsExP2]
  let P'_list : Fin 2 → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := ![gibbsExP1, gibbsExP2']
  have hw_pos : ∀ k : Fin 2, 0 < w k := fun k ↦ by fin_cases k <;> simp [w]
  have hw_sum : ∑ k : Fin 2, w k = 1 := by simp [w, Fin.sum_univ_two]; norm_num
  have hsumP : ∑ k : Fin 2, w k • P_list k = gibbsExP := by
    simp [w, P_list, gibbsExP, Fin.sum_univ_two]
  have hsumP' : ∑ k : Fin 2, w k • P'_list k = gibbsExP' := by
    simp [w, P'_list, gibbsExP', Fin.sum_univ_two]
  have hdom : EfficiencyDominates gibbsExPi hπ gibbsExP' hP' gibbsExP hP := by
    have hgibbs := gibbsthm (P := P_list) (P' := P'_list) hπ
      (fun k ↦ by fin_cases k <;> simp [P_list, hP1, hP2])
      (fun k ↦ by fin_cases k <;> simp [P'_list, hP1, hP'2])
      (fun k ↦ by fin_cases k <;> simp [P_list, hrev1, hrev2])
      (fun k ↦ by fin_cases k <;> simp [P'_list, hrev1, hrev'2])
      hw_pos hw_sum
      (by rwa [hsumP])
      (by rwa [hsumP'])
      (fun k ↦ by
        fin_cases k
        · left
          have h0 : P_list ⟨0, by decide⟩ - P'_list ⟨0, by decide⟩ =
              (0 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) := sub_self gibbsExP1
          rw [h0]
          intro μ hμ
          obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.zero_mulVec] at hv_eig
          obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
          have h0' : μ * v x = 0 := by simpa using (congrFun hv_eig x).symm
          exact ((mul_eq_zero.mp h0').resolve_right hx).ge
        · left
          have h1 : P_list ⟨1, by decide⟩ - P'_list ⟨1, by decide⟩ =
              gibbsExP2 - gibbsExP2' := rfl
          rw [h1]
          exact heig_diff)
    intro f
    simpa only [hsumP, hsumP'] using hgibbs f
  refine ⟨hπ, hP, hP', hrev1, hrev2, hrev'2, hirrP, hirrP', heig_diff, heig_half, hdom, ?_⟩
  intro hpesk
  have h02 := hpesk (0, 0) (0, 2) (by decide)
  simp [gibbsExP_apply, gibbsExP'_apply, gibbsExP1, gibbsExP2, gibbsExP2',
    gibbsExB2, gibbsExB2'] at h02
  norm_num at h02

end Section5CombinedChains

section Section7Peskun

/-- **Peskun dominance** (Section 7, lines 1437–1440): transition matrix `P` Peskun-dominates `Q`
if $P(x, y) \ge Q(x, y)$ for all off-diagonal pairs $x \ne y$. -/
def PeskunDominates {S : Type*} (P Q : Matrix S S ℝ) : Prop :=
  ∀ x y : S, x ≠ y → Q x y ≤ P x y

theorem peskunDominates_iff {S : Type*} (P Q : Matrix S S ℝ) :
    PeskunDominates P Q ↔ ∀ x y : S, x ≠ y → Q x y ≤ P x y := Iff.rfl

/-- **Lemma 5 (`\label{rowsumlemma}`, lines 1456–1484)**:
If $Z$ is a square matrix with non-negative diagonal entries $Z_{ii} \ge 0$, non-positive
off-diagonal entries $Z_{ij} \le 0$ ($i \ne j$), and zero row sums $\sum_j Z_{ij} = 0$, then
every real eigenvalue of $Z$ is non-negative. -/
theorem rowsumlemma {S : Type*} [Fintype S] [DecidableEq S] {Z : Matrix S S ℝ}
    (hdiag : ∀ i, 0 ≤ Z i i) (hoff : ∀ i j, i ≠ j → Z i j ≤ 0)
    (hrow : ∀ i, ∑ j, Z i j = 0)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' Z) μ) :
    0 ≤ μ := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
  have hne_S : Nonempty S := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hv_ne (funext fun x ↦ (IsEmpty.false x).elim)
  obtain ⟨j, _, hj_max⟩ :=
    Finset.exists_max_image Finset.univ (fun k ↦ |v k|) Finset.univ_nonempty
  have hvj_ne : v j ≠ 0 := by
    intro hvj0
    apply hv_ne
    ext k
    have hle : |v k| ≤ 0 := by simpa [hvj0] using hj_max k (Finset.mem_univ k)
    exact abs_nonpos_iff.mp hle
  let s : ℝ := if 0 < v j then 1 else -1
  let w : S → ℝ := s • v
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    split_ifs <;> simp
  have hw_eig : Z *ᵥ w = μ • w := by
    dsimp only [w]
    rw [Matrix.mulVec_smul, hv_eig, smul_comm]
  have hwj_pos : 0 < w j := by
    dsimp only [w, s, Pi.smul_apply, smul_eq_mul]
    split_ifs with hpos
    · linarith
    · push Not at hpos
      have hlt : v j < 0 := lt_of_le_of_ne hpos hvj_ne
      linarith
  have hw_max : ∀ k, |w k| ≤ w j := by
    intro k
    have hwk : |w k| = |v k| := by simp [w, abs_mul, hs_abs]
    have hwj_abs : |w j| = |v j| := by simp [w, abs_mul, hs_abs]
    rw [hwk, ← abs_of_pos hwj_pos, hwj_abs]
    exact hj_max k (Finset.mem_univ k)
  have hmul_eq : μ * w j = Z j j * w j + ∑ i ∈ Finset.univ.erase j, Z j i * w i := by
    have h1 := congrFun hw_eig j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Z j i * w i) (Finset.mem_univ j)] at h1
    exact h1.symm
  have hoff_sum :
      (∑ i ∈ Finset.univ.erase j, Z j i) * w j ≤ ∑ i ∈ Finset.univ.erase j, Z j i * w i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hji_ne : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    have hwi_le : w i ≤ w j := le_trans (le_abs_self (w i)) (hw_max i)
    exact mul_le_mul_of_nonpos_left hwi_le (hoff j i hji_ne)
  have hrow_j : |Z j j| + ∑ i ∈ Finset.univ.erase j, Z j i = 0 := by
    rw [abs_of_nonneg (hdiag j)]
    have h1 := hrow j
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Z j i) (Finset.mem_univ j)] at h1
    exact h1
  have hprod_nonneg : 0 ≤ μ * w j := by
    calc 0 = (|Z j j| + ∑ i ∈ Finset.univ.erase j, Z j i) * w j := by rw [hrow_j, zero_mul]
      _ = Z j j * w j + (∑ i ∈ Finset.univ.erase j, Z j i) * w j := by
          rw [abs_of_nonneg (hdiag j)]; ring
      _ ≤ Z j j * w j + ∑ i ∈ Finset.univ.erase j, Z j i * w i := by linarith [hoff_sum]
      _ = μ * w j := hmul_eq.symm
  exact nonneg_of_mul_nonneg_left hprod_nonneg hwj_pos

/-- **Proposition 7 (Peskun's theorem, lines 1448–1451, 1486–1494)**:
If $P$ and $Q$ are irreducible transition matrices reversible with respect to $\pi$, and $P$
Peskun-dominates $Q$, then $P$ efficiency-dominates $Q$. -/
theorem peskunprop {S : Type*} [Fintype S]
    {π : S → ℝ} (hπ : IsPosProbDist π) {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q)
    (hrevP : IsReversible π P) (hrevQ : IsReversible π Q)
    (hirrP : P.IsIrreducible) (hirrQ : Q.IsIrreducible)
    (hpesk : PeskunDominates P Q) :
    EfficiencyDominates π hπ P hP Q hQ := by
  classical
  let Z : Matrix S S ℝ := Q - P
  have hoff : ∀ i j, i ≠ j → Z i j ≤ 0 := fun i j hij ↦ sub_nonpos.mpr (hpesk i j hij)
  have hrow : ∀ i, ∑ j, Z i j = 0 := by
    intro i
    simp only [Z, Matrix.sub_apply, Finset.sum_sub_distrib, hQ.row_sum i, hP.row_sum i, sub_self]
  have hdiag : ∀ i, 0 ≤ Z i i := by
    intro i
    have h1 := hrow i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Z i j) (Finset.mem_univ i)] at h1
    have hsum_le : ∑ j ∈ Finset.univ.erase i, Z i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  have heig : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Q - P)) μ → 0 ≤ μ :=
    fun μ hμ ↦ rowsumlemma hdiag hoff hrow hμ
  have hsym_QP : (WeightedL2.matrixOp π hπ.pos (Q - P)).IsSymmetric := by
    rw [WeightedL2.matrixOp_sub]
    exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
      (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
  have hquad : ∀ f : WeightedL2 π hπ.pos,
      0 ≤ ⟪f, WeightedL2.matrixOp π hπ.pos (Q - P) f⟫_ℝ :=
    nonneg_inner_of_eigenvalues_nonneg hπ hsym_QP heig
  refine (eigenthm hπ hP hQ hrevP hrevQ hirrP hirrQ).mpr ⟨heig, ?_⟩
  exact ((poslemma hπ hsym_QP).mp hquad).2

/-- **Converse counterexample to Peskun's theorem** (Section 7, lines 1513–1533):
On $S = \{0, 1, 2\}$ with $\pi = (1/2, 1/4, 1/4)$, let
$$P = \begin{pmatrix} 0 & 1/2 & 1/2 \\ 1 & 0 & 0 \\ 1 & 0 & 0 \end{pmatrix}, \qquad
  Q = \begin{pmatrix} 1/2 & 1/4 & 1/4 \\ 1/2 & 1/4 & 1/4 \\ 1/2 & 1/4 & 1/4 \end{pmatrix}.$$
Both $P$ and $Q$ are irreducible and reversible with respect to $\pi$, $P$ efficiency-dominates $Q$
(the eigenvalues of $Q - P$ are $1, 0, 0$), and $v(f, P) = 0 < 1/4 = v(f, Q)$ for the indicator
$f = \mathbf{1}_{\{0\}}$, yet $P$ does **not** Peskun-dominate $Q$ since
$Q(1, 2) = 1/4 > 0 = P(1, 2)$. -/
theorem not_peskunDominates_of_efficiencyDominates :
    let π : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1 / 2, 1 / 2; 1, 0, 0; 1, 0, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 / 2, 1 / 4, 1 / 4; 1 / 2, 1 / 4, 1 / 4; 1 / 2, 1 / 4, 1 / 4]
    let f : Fin 3 → ℝ := ![1, 0, 0]
    ∃ (hπ : IsPosProbDist π) (hP : IsTransitionMatrix P)
      (hQ : IsTransitionMatrix Q),
      IsReversible π P ∧ IsReversible π Q ∧
      P.IsIrreducible ∧ Q.IsIrreducible ∧
      EfficiencyDominates π hπ P hP Q hQ ∧
      asymptoticVariance π hπ P hP f = 0 ∧
      asymptoticVariance π hπ Q hQ f = 1 / 4 ∧
      ¬ PeskunDominates P Q := by
  intro π P Q f
  have hπ : IsPosProbDist π := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [π]
    · simp [π, Fin.sum_univ_three]; norm_num
  have hP : IsTransitionMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [P]
    · fin_cases i <;> simp [P, Fin.sum_univ_three]; norm_num
  have hQ : IsTransitionMatrix Q := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Q]
    · fin_cases i <;> simp [Q, Fin.sum_univ_three] <;> norm_num
  have hrevP : IsReversible π P := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [π, P] <;> norm_num
  have hrevQ : IsReversible π Q := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [π, Q] <;> norm_num
  have hirrP : P.IsIrreducible := by
    refine ⟨hP.nonneg, fun i j ↦ ?_⟩
    let : Quiver (Fin 3) := P.toQuiver
    have h01 : 0 < P 0 1 := by simp [P]
    have h02 : 0 < P 0 2 := by simp [P]
    have h10 : 0 < P 1 0 := by simp [P]
    have h20 : 0 < P 2 0 := by simp [P]
    fin_cases i <;> fin_cases j
    · exact ⟨(Quiver.Path.nil.cons (PLift.up h01)).cons (PLift.up h10), by simp⟩
    · exact ⟨Quiver.Path.nil.cons (PLift.up h01), by simp⟩
    · exact ⟨Quiver.Path.nil.cons (PLift.up h02), by simp⟩
    · exact ⟨Quiver.Path.nil.cons (PLift.up h10), by simp⟩
    · exact ⟨(Quiver.Path.nil.cons (PLift.up h10)).cons (PLift.up h01), by simp⟩
    · exact ⟨(Quiver.Path.nil.cons (PLift.up h10)).cons (PLift.up h02), by simp⟩
    · exact ⟨Quiver.Path.nil.cons (PLift.up h20), by simp⟩
    · exact ⟨(Quiver.Path.nil.cons (PLift.up h20)).cons (PLift.up h01), by simp⟩
    · exact ⟨(Quiver.Path.nil.cons (PLift.up h20)).cons (PLift.up h02), by simp⟩
  have hQ_iid : Q = iidMatrix π := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, π]
  have hirrQ : Q.IsIrreducible := by
    rw [hQ_iid]
    exact iidMatrix_isIrreducible hπ.pos
  have heig_QP : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Q - P)) μ → 0 ≤ μ := by
    intro μ hμ
    refine hasEigenvalue_rankOne_nonneg (M := Q - P)
      ![1 / 2, -1 / 2, -1 / 2] ![1, -1 / 2, -1 / 2] (fun i j ↦ ?_) ?_ hμ
    · fin_cases i <;> fin_cases j <;> simp [Q, P] <;> norm_num
    · simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hdom : EfficiencyDominates π hπ P hP Q hQ := by
    have hsym_QP : (WeightedL2.matrixOp π hπ.pos (Q - P)).IsSymmetric := by
      rw [WeightedL2.matrixOp_sub]
      exact (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevQ).sub
        (WeightedL2.isSymmetric_matrixOp_of_isReversible hrevP)
    have hquad : ∀ g : WeightedL2 π hπ.pos,
        0 ≤ ⟪g, WeightedL2.matrixOp π hπ.pos (Q - P) g⟫_ℝ :=
      nonneg_inner_of_eigenvalues_nonneg hπ hsym_QP heig_QP
    exact (eigenthm hπ hP hQ hrevP hrevQ hirrP hirrQ).mpr
      ⟨heig_QP, ((poslemma hπ hsym_QP).mp hquad).2⟩
  let f₀ : Fin 3 → ℝ := ![1 / 2, -1 / 2, -1 / 2]
  have hf_center : (fun x ↦ f x - ∑ y, f y * π y) = f₀ := by
    ext i
    fin_cases i <;> simp [f, π, f₀, Fin.sum_univ_three] <;> norm_num
  have hvP : asymptoticVariance π hπ P hP f = 0 := by
    rw [asymptoticVariance_eq_center hπ hP f, hf_center]
    refine asymptoticVariance_eq_zero_of_neg_one_eigenvector hπ hP hrevP hirrP ?_
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, f₀] <;> norm_num
  have hvQ : asymptoticVariance π hπ Q hQ f = 1 / 4 := by
    rw [asymptoticVariance_eq_center hπ hQ f, hf_center]
    let g₀ : l2ZeroSubspace π hπ.pos := ⟨⟨f₀⟩, by
      rw [WeightedL2.mem_l2ZeroSubspace_iff]
      simp [f₀, π, Fin.sum_univ_three]; norm_num⟩
    have hg₀_fun : (g₀ : WeightedL2 π hπ.pos).toFun = f₀ := rfl
    have hv_iid : asymptoticVariance π hπ Q hQ (g₀ : WeightedL2 π hπ.pos).toFun =
        asymptoticVariance π hπ (iidMatrix π) (iidMatrix_isTransitionMatrix hπ)
          (g₀ : WeightedL2 π hπ.pos).toFun := by
      congr 1
    rw [← hg₀_fun, hv_iid, asymptoticVariance_iidMatrix hπ g₀, WeightedL2.inner_eq_sum]
    simp [g₀, f₀, π, Fin.sum_univ_three]
    norm_num
  refine ⟨hπ, hP, hQ, hrevP, hrevQ, hirrP, hirrQ, hdom, hvP, hvQ, ?_⟩
  intro hpesk
  have h12 := hpesk 1 2 (by decide)
  simp [P, Q] at h12
  norm_num at h12

end Section7Peskun

end Papers.arxiv_2305_18268
