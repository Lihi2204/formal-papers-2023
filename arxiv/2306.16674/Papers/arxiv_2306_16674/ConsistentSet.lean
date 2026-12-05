module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Yeh, Jing Yu, Yuanyuan Shi,
   Adam Wierman, "Online learning for robust voltage control under uncertain grid topology",
   arXiv:2306.16674 (v4), https://arxiv.org/abs/2306.16674, DOI:
   https://doi.org/10.1109/TSG.2024.3383804. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16674.Model

/-!
# Consistent Parameter Sets, Euclidean Isometries, and Model-Chasing Competitiveness

Formalizes Lemma 1, Lemma 2, structural
properties of consistent parameter sets (compactness, convexity, nonemptiness, nestedness, and
Euclidean images), the greedy projection NCBC minimizer, and
topology-change detection from Sections III--V of Christopher Yeh, Jing Yu, Yuanyuan Shi, and
Adam Wierman, *Online learning for robust voltage control under uncertain grid topology*
(`arXiv:2306.16674v4`) under standard Lean axioms.

Reuses canonical upstream carriers `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`,
`TauCeti.upperTriangle`, `TauCeti.card_upperTriangle`, `TauCeti.symmetricCoordinates`,
`EuclideanSpace ℝ (Fin m)`, and `Optimization.linDistFlowMatrix`.

## Source correspondence

- Lemma 2 (`\label{thm:ncbc}`, `04_proofs_unknowneta.tex`:127--133): `SymmMatrix`,
  `upperTriEquivFin`, `symmToEuclidean`, `norm_symmToEuclidean`, `dist_symmToEuclidean`,
  `paramToEuclidean`, `norm_paramToEuclidean`, `dist_paramToEuclidean`,
  `metric_diam_symmSetToEuclid`, `metric_diam_paramSetToEuclid`, `lemma_ncbc_competitive`,
  `lemma_ncbc_competitive_known_eta`.
- Lemma 1 (`\label{eq:consistent-set}`, `04_proofs_unknowneta.tex`:56--121):
  `InVoltageParamFamily`, `IsVoltageParamConsistent`, `consistentSet`, `consistentSetInit`,
  `conjectured_vpar_telescope`, `lemma_sel_is_consistent`, `lemma_sel_is_consistent_init`,
  `lemma_sel_is_consistent_of_qc_zero`.
- Consistent set structure (`04_proofs_unknowneta.tex`:123--125): `trueParam_mem_consistentSet`,
  `trueParam_mem_consistentSetInit`, `consistentSet_antitone`, `consistentSetInit_antitone`,
  `convex_consistentSet`, `convex_consistentSetInit`, `isCompact_consistentSet`,
  `isCompact_consistentSetInit`, and Euclidean image lemmas for unknown and known $\eta^\star$.
- Greedy projection (`\label{eq:ncbc-proj}`, `05_experiments.tex`:54--61):
  `exists_greedyProj_consistentSetInit`.
- Topology-change detection (`05_experiments.tex`:216--218):
  `topology_change_detected_of_consistentSet_empty`,
  `topology_change_detected_of_consistentSetInit_empty`.

## Formalization notes

- In `arXiv:2306.16674v4`, eq. (10) omits the initial condition
  $v(1) - \hat{X} q^c(0) \in \mathcal{V}^{\mathrm{par}}$ used in the proof of Lemma 1. When
  $q^c(0) \ne 0$, membership in `consistentSet` does not imply `IsVoltageParamConsistent` even
  under all standing Assumptions 1--3 on a radial tree network
  (`not_isVoltageParamConsistent_of_mem_consistentSet_counterexample`). The repaired set
  `consistentSetInit` restores exact equivalence (`lemma_sel_is_consistent_init`), and agrees with
  `consistentSet` whenever $q^c(0) = 0$ and $v(1) \in \mathcal{V}^{\mathrm{par}}$
  (`consistentSetInit_eq_consistentSet_of_qc_zero`, `lemma_sel_is_consistent_of_qc_zero`).
-/

public section

namespace Papers.arxiv_2306_16674

open Matrix BigOperators Optimization

/-! ### 1. Norm-Preserving Continuous Linear Bijections & Lemma 2 -/

section EuclideanBijection
variable {n : ℕ}

/-- Canonical subspace $\mathbb{S}^n$ of real symmetric $n \times n$ matrices via Mathlib's
`selfAdjoint.submodule` (equipped with the `TauCeti` Frobenius normed structure). -/
abbrev SymmMatrix (n : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- Every element of `SymmMatrix n` has symmetric underlying matrix. -/
theorem symmMatrix_coe_isSymm (X : SymmMatrix n) : (X : Matrix (Fin n) (Fin n) ℝ).IsSymm :=
  selfAdjoint.transpose_coe X

/-- Construct an element of `SymmMatrix n` from a symmetric real matrix. -/
def mkSymmMatrix {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) : SymmMatrix n :=
  ⟨X, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hX)⟩

theorem mkSymmMatrix_def {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    mkSymmMatrix hX =
      ⟨X, Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hX)⟩ := by
  rfl

@[simp]
theorem coe_mkSymmMatrix {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    (mkSymmMatrix hX : Matrix (Fin n) (Fin n) ℝ) = X := by rfl

/-- Canonical bijection between `TauCeti.upperTriangle n` and `Fin (n * (n + 1) / 2)`. -/
noncomputable def upperTriEquivFin (n : ℕ) :
    TauCeti.upperTriangle n ≃ Fin (n * (n + 1) / 2) :=
  Fintype.equivFinOfCardEq (TauCeti.card_upperTriangle n)

theorem upperTriEquivFin_def (n : ℕ) :
    upperTriEquivFin n = Fintype.equivFinOfCardEq (TauCeti.card_upperTriangle n) := by rfl

/-- Continuous linear equivalence between $\mathbb{S}^n$ and $\mathbb{R}^{n(n+1)/2}$ reading off
upper-triangular entries via `TauCeti.symmetricCoordinates` and `upperTriEquivFin`. -/
noncomputable def symmToEuclidean (n : ℕ) :
    SymmMatrix n ≃L[ℝ] EuclideanSpace ℝ (Fin (n * (n + 1) / 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X ↦
        WithLp.toLp 2 (fun k ↦ TauCeti.symmetricCoordinates n X ((upperTriEquivFin n).symm k))
      map_add' := fun X Y ↦ by ext k; simp
      map_smul' := fun c X ↦ by ext k; simp
      invFun := fun v ↦ (TauCeti.symmetricCoordinates n).symm (fun p ↦ v (upperTriEquivFin n p))
      left_inv := fun X ↦ by
        have h : (fun p ↦ TauCeti.symmetricCoordinates n X
            ((upperTriEquivFin n).symm (upperTriEquivFin n p))) =
            TauCeti.symmetricCoordinates n X := by funext p; simp
        change (TauCeti.symmetricCoordinates n).symm _ = X
        rw [h, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun v ↦ by
        ext k
        change TauCeti.symmetricCoordinates n
          ((TauCeti.symmetricCoordinates n).symm fun p ↦ v (upperTriEquivFin n p))
          ((upperTriEquivFin n).symm k) = v k
        rw [ContinuousLinearEquiv.apply_symm_apply]; simp }

@[simp]
theorem symmToEuclidean_apply (X : SymmMatrix n) (k : Fin (n * (n + 1) / 2)) :
    symmToEuclidean n X k =
      (X : Matrix (Fin n) (Fin n) ℝ) ((upperTriEquivFin n).symm k).1.1
        ((upperTriEquivFin n).symm k).1.2 := by
  change TauCeti.symmetricCoordinates n X ((upperTriEquivFin n).symm k) = _
  rw [TauCeti.symmetricCoordinates_apply]

/-- `symmToEuclidean` preserves the upper-triangular norm $\|\cdot\|_\triangle$. -/
theorem norm_symmToEuclidean (X : SymmMatrix n) :
    ‖symmToEuclidean n X‖ = triNorm (X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [EuclideanSpace.norm_eq, triNorm_def, triNormSq_def]
  congr 1
  refine Fintype.sum_equiv (upperTriEquivFin n).symm
    (fun k ↦ ‖symmToEuclidean n X k‖ ^ 2)
    (fun p ↦ (X : Matrix (Fin n) (Fin n) ℝ) p.1.1 p.1.2 ^ 2) fun k ↦ ?_
  rw [symmToEuclidean_apply, Real.norm_eq_abs, sq_abs]

/-- `symmToEuclidean` is an isometry between $(\mathbb{S}^n, \|\cdot\|_\triangle)$ and
$\mathbb{R}^{n(n+1)/2}$. -/
theorem dist_symmToEuclidean (X Y : SymmMatrix n) :
    dist (symmToEuclidean n X) (symmToEuclidean n Y) =
      triNorm ((X : Matrix (Fin n) (Fin n) ℝ) - (Y : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [dist_eq_norm, ← map_sub, norm_symmToEuclidean, Submodule.coe_sub]

/-- Continuous linear equivalence between $\mathbb{S}^n \times \mathbb{R}$ and
$\mathbb{R}^{1 + n(n+1)/2}$ scaling the noise coordinate by $\delta > 0$. -/
noncomputable def paramToEuclidean (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (SymmMatrix n × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + n * (n + 1) / 2)) :=
  let e : Fin (n * (n + 1) / 2 + 1) ≃ Fin (1 + n * (n + 1) / 2) :=
    finCongr (Nat.add_comm (n * (n + 1) / 2) 1)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun P ↦
        WithLp.toLp 2 (fun i ↦
          Fin.cons (α := fun _ ↦ ℝ) (δ * P.2) (fun k ↦ symmToEuclidean n P.1 k) (e.symm i))
      map_add' := fun P Q ↦ by
        ext i; rcases Fin.eq_zero_or_eq_succ (e.symm i) with h0 | ⟨k, hk⟩
        · simp [h0, mul_add]
        · simp [hk]
      map_smul' := fun c P ↦ by
        ext i; rcases Fin.eq_zero_or_eq_succ (e.symm i) with h0 | ⟨k, hk⟩
        · simp [h0]; ring
        · simp [hk]
      invFun := fun v ↦
        ((symmToEuclidean n).symm (WithLp.toLp 2 (fun k ↦ v (e k.succ))), v (e 0) / δ)
      left_inv := fun P ↦ by
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        ext i j
        · have hv : WithLp.toLp 2 (fun k : Fin (n * (n + 1) / 2) ↦
              Fin.cons (α := fun _ ↦ ℝ) (δ * P.2) (fun j ↦ symmToEuclidean n P.1 j)
                (e.symm (e k.succ))) =
              symmToEuclidean n P.1 := by ext k; simp
          change (((symmToEuclidean n).symm _) : Matrix (Fin n) (Fin n) ℝ) i j =
            (P.1 : Matrix (Fin n) (Fin n) ℝ) i j
          rw [hv, ContinuousLinearEquiv.symm_apply_apply]
        · change Fin.cons (α := fun _ ↦ ℝ) (δ * P.2)
            (fun k ↦ symmToEuclidean n P.1 k) (e.symm (e 0)) / δ = P.2
          simp [mul_div_cancel_left₀ P.2 hδ0]
      right_inv := fun v ↦ by
        have hδ0 : δ ≠ 0 := ne_of_gt hδ
        ext i
        have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
        rcases Fin.eq_zero_or_eq_succ (e.symm i) with h0 | ⟨k, hk⟩
        · conv_rhs => rw [hi, h0]
          simp [h0, mul_div_cancel₀ (v (e 0)) hδ0]
        · conv_rhs => rw [hi, hk]
          simp [hk, ContinuousLinearEquiv.apply_symm_apply] }

/-- `paramToEuclidean` preserves the weighted norm $\|\cdot\|_{\triangle, \delta}$. -/
theorem norm_paramToEuclidean {δ : ℝ} (hδ : 0 < δ) (P : SymmMatrix n × ℝ) :
    ‖paramToEuclidean n δ hδ P‖ = triDeltaNorm δ (P.1 : Matrix (Fin n) (Fin n) ℝ) P.2 := by
  let e : Fin (n * (n + 1) / 2 + 1) ≃ Fin (1 + n * (n + 1) / 2) :=
    finCongr (Nat.add_comm (n * (n + 1) / 2) 1)
  rw [EuclideanSpace.norm_eq, triDeltaNorm_eq_sqrt_triNorm_sq, ← norm_symmToEuclidean P.1]
  congr 1
  have hsum : (∑ i : Fin (1 + n * (n + 1) / 2), ‖paramToEuclidean n δ hδ P i‖ ^ 2) =
      ∑ j : Fin (n * (n + 1) / 2 + 1),
        ‖Fin.cons (α := fun _ ↦ ℝ) (δ * P.2) (fun k ↦ symmToEuclidean n P.1 k) j‖ ^ 2 := by
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_; rfl
  rw [hsum, Fin.sum_univ_succ]
  congr 1
  · simp [Real.norm_eq_abs, mul_pow]
  · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- `paramToEuclidean` is an isometry between
$(\mathbb{S}^n \times \mathbb{R}, \|\cdot\|_{\triangle, \delta})$ and
$\mathbb{R}^{1 + n(n+1)/2}$. -/
theorem dist_paramToEuclidean {δ : ℝ} (hδ : 0 < δ) (P Q : SymmMatrix n × ℝ) :
    dist (paramToEuclidean n δ hδ P) (paramToEuclidean n δ hδ Q) =
      triDeltaNorm δ ((P.1 : Matrix (Fin n) (Fin n) ℝ) - (Q.1 : Matrix (Fin n) (Fin n) ℝ))
        (P.2 - Q.2) := by
  rw [dist_eq_norm, ← map_sub, norm_paramToEuclidean hδ]; rfl

private theorem triDeltaNorm_eq_toLp_norm (δ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    triDeltaNorm δ X η =
      ‖WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ δ * η)
        (fun p : TauCeti.upperTriangle n ↦ X p.1.1 p.1.2))‖ := by
  rw [triDeltaNorm_def, triDeltaNormSq_def, triNormSq_def, EuclideanSpace.norm_eq,
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  congr 1
  simp [Real.norm_eq_abs, mul_pow]

/-- Triangle inequality for $\|\cdot\|_{\triangle, \delta}$ on arbitrary matrices and scalars. -/
theorem triDeltaNorm_add_le (δ : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) (η₁ η₂ : ℝ) :
    triDeltaNorm δ (X + Y) (η₁ + η₂) ≤ triDeltaNorm δ X η₁ + triDeltaNorm δ Y η₂ := by
  rw [triDeltaNorm_eq_toLp_norm, triDeltaNorm_eq_toLp_norm, triDeltaNorm_eq_toLp_norm]
  have hsum : WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ δ * (η₁ + η₂))
        (fun p : TauCeti.upperTriangle n ↦ (X + Y) p.1.1 p.1.2)) =
      WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ δ * η₁)
        (fun p : TauCeti.upperTriangle n ↦ X p.1.1 p.1.2)) +
      WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ δ * η₂)
        (fun p : TauCeti.upperTriangle n ↦ Y p.1.1 p.1.2)) := by
    ext x; rcases x with ⟨⟩ | p <;> simp [mul_add]
  rw [hsum]
  exact norm_add_le _ _

/-- Difference triangle inequality for $\|\cdot\|_{\triangle, \delta}$. -/
theorem triDeltaNorm_sub_le (δ : ℝ) (X Y Z : Matrix (Fin n) (Fin n) ℝ) (η₁ η₂ η₃ : ℝ) :
    triDeltaNorm δ (X - Z) (η₁ - η₃) ≤
      triDeltaNorm δ (X - Y) (η₁ - η₂) + triDeltaNorm δ (Y - Z) (η₂ - η₃) := by
  rw [show X - Z = (X - Y) + (Y - Z) by abel, show η₁ - η₃ = (η₁ - η₂) + (η₂ - η₃) by ring]
  exact triDeltaNorm_add_le δ (X - Y) (Y - Z) (η₁ - η₂) (η₂ - η₃)

/-- Image of a matrix set $\mathcal{X} \subseteq \mathbb{R}^{n \times n}$ inside Euclidean space
$\mathbb{R}^{n(n+1)/2}$ via `symmToEuclidean`. -/
noncomputable def symmSetToEuclid (n : ℕ) (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    Set (EuclideanSpace ℝ (Fin (n * (n + 1) / 2))) :=
  (symmToEuclidean n) '' {X : SymmMatrix n | (X : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳}

theorem symmSetToEuclid_def (n : ℕ) (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) :
    symmSetToEuclid n 𝒳 =
      (symmToEuclidean n) '' {X : SymmMatrix n | (X : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳} := by rfl

@[simp]
theorem mem_symmSetToEuclid {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {y : EuclideanSpace ℝ (Fin (n * (n + 1) / 2))} :
    y ∈ symmSetToEuclid n 𝒳 ↔
      (((symmToEuclidean n).symm y : SymmMatrix n) : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳 := by
  constructor
  · rintro ⟨X, hX, rfl⟩; simpa using hX
  · intro hy; exact ⟨(symmToEuclidean n).symm y, hy, (symmToEuclidean n).apply_symm_apply y⟩

/-- Image of a parameter set $P \subseteq \mathbb{R}^{n \times n} \times \mathbb{R}$ inside
Euclidean space $\mathbb{R}^{1 + n(n+1)/2}$ via `paramToEuclidean`. -/
noncomputable def paramSetToEuclid (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin (1 + n * (n + 1) / 2))) :=
  (paramToEuclidean n δ hδ) '' {q : SymmMatrix n × ℝ | ((q.1 : Matrix (Fin n) (Fin n) ℝ), q.2) ∈ P}

theorem paramSetToEuclid_def (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)) :
    paramSetToEuclid n δ hδ P =
      (paramToEuclidean n δ hδ) ''
        {q : SymmMatrix n × ℝ | ((q.1 : Matrix (Fin n) (Fin n) ℝ), q.2) ∈ P} := by rfl

@[simp]
theorem mem_paramSetToEuclid {δ : ℝ} {hδ : 0 < δ}
    {P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)}
    {y : EuclideanSpace ℝ (Fin (1 + n * (n + 1) / 2))} :
    y ∈ paramSetToEuclid n δ hδ P ↔
      ((((paramToEuclidean n δ hδ).symm y).1 : Matrix (Fin n) (Fin n) ℝ),
        ((paramToEuclidean n δ hδ).symm y).2) ∈ P := by
  constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro hy
    exact ⟨(paramToEuclidean n δ hδ).symm y, hy, (paramToEuclidean n δ hδ).apply_symm_apply y⟩

private theorem isClosed_symmMatrix_carrier (n : ℕ) :
    IsClosed ((selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
      Set (Matrix (Fin n) (Fin n) ℝ))) := by
  have heq : (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :
      Set (Matrix (Fin n) (Fin n) ℝ)) =
      ⋂ i : Fin n, ⋂ j : Fin n, {X : Matrix (Fin n) (Fin n) ℝ | X j i = X i j} := by
    ext X
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    change IsSelfAdjoint X ↔ ∀ i j : Fin n, X j i = X i j
    rw [← Matrix.isHermitian_iff_isSelfAdjoint, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm.ext_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((continuous_apply i).comp (continuous_apply j))
      ((continuous_apply j).comp (continuous_apply i))

/-- Monotonicity of `symmSetToEuclid`. -/
theorem symmSetToEuclid_mono {𝒳₁ 𝒳₂ : Set (Matrix (Fin n) (Fin n) ℝ)} (h : 𝒳₁ ⊆ 𝒳₂) :
    symmSetToEuclid n 𝒳₁ ⊆ symmSetToEuclid n 𝒳₂ :=
  fun _ hy ↦ mem_symmSetToEuclid.mpr (h (mem_symmSetToEuclid.mp hy))

/-- Monotonicity of `paramSetToEuclid`. -/
theorem paramSetToEuclid_mono {δ : ℝ} (hδ : 0 < δ)
    {P₁ P₂ : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)} (h : P₁ ⊆ P₂) :
    paramSetToEuclid n δ hδ P₁ ⊆ paramSetToEuclid n δ hδ P₂ :=
  fun _ hy ↦ mem_paramSetToEuclid.mpr (h (mem_paramSetToEuclid.mp hy))

/-- Compactness is preserved by `symmSetToEuclid`. -/
theorem isCompact_symmSetToEuclid {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒳 : IsCompact 𝒳) :
    IsCompact (symmSetToEuclid n 𝒳) := by
  have hpre : IsCompact {X : SymmMatrix n | (X : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳} :=
    (isClosed_symmMatrix_carrier n).isClosedEmbedding_subtypeVal.isCompact_preimage h𝒳
  exact hpre.image (symmToEuclidean n).continuous

/-- Convexity is preserved by `symmSetToEuclid`. -/
theorem convex_symmSetToEuclid {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} (h𝒳 : Convex ℝ 𝒳) :
    Convex ℝ (symmSetToEuclid n 𝒳) :=
  (h𝒳.linear_preimage (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype).linear_image
    (symmToEuclidean n).toLinearMap

/-- Compactness is preserved by `paramSetToEuclid`. -/
theorem isCompact_paramSetToEuclid {δ : ℝ} (hδ : 0 < δ)
    {P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)} (hP : IsCompact P) :
    IsCompact (paramSetToEuclid n δ hδ P) := by
  have hce : Topology.IsClosedEmbedding
      (fun q : SymmMatrix n × ℝ ↦ ((q.1 : Matrix (Fin n) (Fin n) ℝ), q.2)) :=
    (isClosed_symmMatrix_carrier n).isClosedEmbedding_subtypeVal.prodMap
      Topology.IsClosedEmbedding.id
  exact (hce.isCompact_preimage hP).image (paramToEuclidean n δ hδ).continuous

/-- Convexity is preserved by `paramSetToEuclid`. -/
theorem convex_paramSetToEuclid {δ : ℝ} (hδ : 0 < δ)
    {P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)} (hP : Convex ℝ P) :
    Convex ℝ (paramSetToEuclid n δ hδ P) :=
  (hP.linear_preimage
    ((selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype.prodMap
      LinearMap.id)).linear_image
    (paramToEuclidean n δ hδ).toLinearMap

/-- Diameter bridge: for a compact set $\mathcal{X} \subseteq \mathbb{S}^n$, the Euclidean
diameter of `symmSetToEuclid n 𝒳` equals `triDiam 𝒳`. -/
theorem metric_diam_symmSetToEuclid {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hSymm : ∀ X ∈ 𝒳, X.IsSymm) (h𝒳 : IsCompact 𝒳) :
    Metric.diam (symmSetToEuclid n 𝒳) = triDiam 𝒳 := by
  have hbddE : Bornology.IsBounded (symmSetToEuclid n 𝒳) :=
    (isCompact_symmSetToEuclid h𝒳).isBounded
  have hbddM : BddAbove ((fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      triNorm (p.1 - p.2)) '' (𝒳 ×ˢ 𝒳)) :=
    ((h𝒳.prod h𝒳).image
      (continuous_triNorm.comp (continuous_fst.sub continuous_snd))).bddAbove
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (triDiam_nonneg 𝒳) fun x hx y hy ↦ ?_
    obtain ⟨X, hX, rfl⟩ := hx
    obtain ⟨Y, hY, rfl⟩ := hy
    rw [dist_symmToEuclidean, triDiam_def]
    exact le_csSup hbddM
      (Set.mem_image_of_mem
        (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ triNorm (p.1 - p.2))
        (Set.mk_mem_prod (show (X : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳 from hX)
          (show (Y : Matrix (Fin n) (Fin n) ℝ) ∈ 𝒳 from hY)))
  · rw [triDiam_def]
    by_cases hne : 𝒳.Nonempty
    · refine csSup_le (Set.Nonempty.image _ (hne.prod hne)) ?_
      rintro _ ⟨⟨X, Y⟩, ⟨hX, hY⟩, rfl⟩
      let Xs : SymmMatrix n := mkSymmMatrix (hSymm X hX)
      let Ys : SymmMatrix n := mkSymmMatrix (hSymm Y hY)
      have hx : symmToEuclidean n Xs ∈ symmSetToEuclid n 𝒳 := ⟨Xs, hX, rfl⟩
      have hy : symmToEuclidean n Ys ∈ symmSetToEuclid n 𝒳 := ⟨Ys, hY, rfl⟩
      have hle := Metric.dist_le_diam_of_mem hbddE hx hy
      rw [dist_symmToEuclidean] at hle
      exact hle
    · have hX0 : 𝒳 = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hX0, Metric.diam_nonneg]

/-- Diameter bridge: for a compact set $P \subseteq \mathbb{S}^n \times \mathbb{R}$ and
$\delta > 0$, the Euclidean diameter of `paramSetToEuclid n δ hδ P` equals `triDeltaDiam δ P`. -/
theorem metric_diam_paramSetToEuclid {δ : ℝ} (hδ : 0 < δ)
    {P : Set (Matrix (Fin n) (Fin n) ℝ × ℝ)}
    (hSymm : ∀ p ∈ P, p.1.IsSymm) (hP : IsCompact P) :
    Metric.diam (paramSetToEuclid n δ hδ P) = triDeltaDiam δ P := by
  have hbddE : Bornology.IsBounded (paramSetToEuclid n δ hδ P) :=
    (isCompact_paramSetToEuclid hδ hP).isBounded
  have hcont : Continuous
      (fun p : (Matrix (Fin n) (Fin n) ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × ℝ) ↦
        triDeltaNorm δ (p.1.1 - p.2.1) (p.1.2 - p.2.2)) :=
    (continuous_triDeltaNorm δ).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))
  have hbddM : BddAbove ((fun p :
      (Matrix (Fin n) (Fin n) ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × ℝ) ↦
      triDeltaNorm δ (p.1.1 - p.2.1) (p.1.2 - p.2.2)) '' (P ×ˢ P)) :=
    ((hP.prod hP).image hcont).bddAbove
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (triDeltaDiam_nonneg δ P) fun x hx y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    rw [dist_paramToEuclidean hδ, triDeltaDiam_def]
    exact le_csSup hbddM
      (Set.mem_image_of_mem
        (fun p : (Matrix (Fin n) (Fin n) ℝ × ℝ) × (Matrix (Fin n) (Fin n) ℝ × ℝ) ↦
          triDeltaNorm δ (p.1.1 - p.2.1) (p.1.2 - p.2.2))
        (Set.mk_mem_prod (show ((p.1 : Matrix (Fin n) (Fin n) ℝ), p.2) ∈ P from hp)
          (show ((q.1 : Matrix (Fin n) (Fin n) ℝ), q.2) ∈ P from hq)))
  · rw [triDeltaDiam_def]
    by_cases hne : P.Nonempty
    · refine csSup_le (Set.Nonempty.image _ (hne.prod hne)) ?_
      rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      let ps : SymmMatrix n × ℝ := (mkSymmMatrix (hSymm p hp), p.2)
      let qs : SymmMatrix n × ℝ := (mkSymmMatrix (hSymm q hq), q.2)
      have hx : paramToEuclidean n δ hδ ps ∈ paramSetToEuclid n δ hδ P := ⟨ps, hp, rfl⟩
      have hy : paramToEuclidean n δ hδ qs ∈ paramSetToEuclid n δ hδ P := ⟨qs, hq, rfl⟩
      have hle := Metric.dist_le_diam_of_mem hbddE hx hy
      rw [dist_paramToEuclidean hδ] at hle
      exact hle
    · have hP0 : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hP0, Metric.diam_nonneg]

/-- **Lemma 2**: Any $\gamma$-competitive NCBC movement bound in
$\mathbb{R}^{1 + n(n+1)/2}$ transfers isometrically via `paramToEuclidean` to the identical
movement bound in $(\mathbb{S}^n \times \mathbb{R}, \|\cdot\|_{\triangle, \delta})$. -/
theorem lemma_ncbc_competitive {δ γ D : ℝ} (hδ : 0 < δ) (T : ℕ)
    (θ : ℕ → SymmMatrix n × ℝ)
    (hncbc : ∑ t ∈ Finset.range T,
      ‖paramToEuclidean n δ hδ (θ (t + 1)) - paramToEuclidean n δ hδ (θ t)‖ ≤ γ * D) :
    ∑ t ∈ Finset.range T,
      triDeltaNorm δ (((θ (t + 1)).1 : Matrix (Fin n) (Fin n) ℝ) -
        ((θ t).1 : Matrix (Fin n) (Fin n) ℝ)) ((θ (t + 1)).2 - (θ t).2) ≤ γ * D := by
  have heq :
      (∑ t ∈ Finset.range T,
        triDeltaNorm δ (((θ (t + 1)).1 : Matrix (Fin n) (Fin n) ℝ) -
          ((θ t).1 : Matrix (Fin n) (Fin n) ℝ)) ((θ (t + 1)).2 - (θ t).2)) =
        ∑ t ∈ Finset.range T,
          ‖paramToEuclidean n δ hδ (θ (t + 1)) - paramToEuclidean n δ hδ (θ t)‖ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← map_sub, norm_paramToEuclidean hδ]; rfl
  rw [heq]; exact hncbc

/-- Known-$\eta^\star$ counterpart of Lemma 2 on $\mathbb{R}^{n(n+1)/2}$ via
`symmToEuclidean`. -/
theorem lemma_ncbc_competitive_known_eta {γ D : ℝ} (T : ℕ) (Xseq : ℕ → SymmMatrix n)
    (hncbc : ∑ t ∈ Finset.range T,
      ‖symmToEuclidean n (Xseq (t + 1)) - symmToEuclidean n (Xseq t)‖ ≤ γ * D) :
    ∑ t ∈ Finset.range T,
      triNorm ((Xseq (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
        (Xseq t : Matrix (Fin n) (Fin n) ℝ)) ≤ γ * D := by
  have heq :
      (∑ t ∈ Finset.range T,
        triNorm ((Xseq (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xseq t : Matrix (Fin n) (Fin n) ℝ))) =
        ∑ t ∈ Finset.range T,
          ‖symmToEuclidean n (Xseq (t + 1)) - symmToEuclidean n (Xseq t)‖ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← map_sub, norm_symmToEuclidean, Submodule.coe_sub]
  rw [heq]; exact hncbc

end EuclideanBijection

/-! ### 2. Consistent Parameter Sets & Lemma 1 -/

section ConsistentSet
variable {n : ℕ}

/-- Voltage-control parametrization $\mathbb{T}[(X, \eta)]$: dynamics $f(v, u) = v + X u$,
uniform increment bound $\|w(t)\|_\infty \le \eta$, and partial-voltage containment
$(v_{\mathrm{init}} - X q^c_{\mathrm{init}}) + \sum_{\tau < t} w(\tau) \in
\mathcal{V}^{\mathrm{par}}$ for all $t \ge 0$. -/
def InVoltageParamFamily (vInit qcInit : Fin n → ℝ) (𝒱par : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ) : Prop :=
  (∀ v u, f v u = v + X *ᵥ u) ∧
    (∀ t : ℕ, ‖w t‖ ≤ η) ∧
    ∀ t : ℕ, (vInit - X *ᵥ qcInit) + ∑ τ ∈ Finset.range t, w τ ∈ 𝒱par

theorem inVoltageParamFamily_def (vInit qcInit : Fin n → ℝ) (𝒱par : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ) :
    InVoltageParamFamily vInit qcInit 𝒱par X η f w =
      ((∀ v u, f v u = v + X *ᵥ u) ∧
        (∀ t : ℕ, ‖w t‖ ≤ η) ∧
        ∀ t : ℕ, (vInit - X *ᵥ qcInit) + ∑ τ ∈ Finset.range t, w τ ∈ 𝒱par) := by rfl

@[simp]
theorem inVoltageParamFamily_iff (vInit qcInit : Fin n → ℝ) (𝒱par : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ) :
    InVoltageParamFamily vInit qcInit 𝒱par X η f w ↔
      (∀ v u, f v u = v + X *ᵥ u) ∧
        (∀ t : ℕ, ‖w t‖ ≤ η) ∧
        ∀ t : ℕ, (vInit - X *ᵥ qcInit) + ∑ τ ∈ Finset.range t, w τ ∈ 𝒱par := Iff.rfl

/-- Consistency of a parameter pair $(\hat{X}, \hat\eta) \in \mathcal{X} \times [0, \bar\eta]$
with a $T$-step trajectory under Definition 2 and the parametrization $\mathbb{T}$. -/
def IsVoltageParamConsistent (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) : Prop :=
  Xhat ∈ 𝒳 ∧ 0 ≤ ηhat ∧ ηhat ≤ ηmax ∧
    ∃ (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ),
      InVoltageParamFamily (v 0) (qc 0) 𝒱par Xhat ηhat f w ∧
        ∀ t < T, v (t + 1) = f (v t) (u t) + w t

theorem isVoltageParamConsistent_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) :
    IsVoltageParamConsistent 𝒳 𝒱par ηmax T v u qc Xhat ηhat =
      (Xhat ∈ 𝒳 ∧ 0 ≤ ηhat ∧ ηhat ≤ ηmax ∧
        ∃ (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ),
          InVoltageParamFamily (v 0) (qc 0) 𝒱par Xhat ηhat f w ∧
            ∀ t < T, v (t + 1) = f (v t) (u t) + w t) := by rfl

@[simp]
theorem isVoltageParamConsistent_iff (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) :
    IsVoltageParamConsistent 𝒳 𝒱par ηmax T v u qc Xhat ηhat ↔
      Xhat ∈ 𝒳 ∧ 0 ≤ ηhat ∧ ηhat ≤ ηmax ∧
        ∃ (f : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (w : ℕ → Fin n → ℝ),
          ((∀ v' u', f v' u' = v' + Xhat *ᵥ u') ∧
            (∀ t : ℕ, ‖w t‖ ≤ ηhat) ∧
            ∀ t : ℕ, (v 0 - Xhat *ᵥ qc 0) + ∑ τ ∈ Finset.range t, w τ ∈ 𝒱par) ∧
            ∀ t < T, v (t + 1) = f (v t) (u t) + w t := Iff.rfl

/-- Literal consistent set $P_T$ from eq. (10). -/
def consistentSet (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × ℝ) :=
  {p | p.1 ∈ 𝒳 ∧ 0 ≤ p.2 ∧ p.2 ≤ ηmax ∧
    ∀ t < T,
      ‖v (t + 1) - v t - p.1 *ᵥ u t‖ ≤ p.2 ∧
      v (t + 1) - p.1 *ᵥ qc (t + 1) ∈ 𝒱par}

theorem consistentSet_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    consistentSet 𝒳 𝒱par ηmax T v u qc =
      {p | p.1 ∈ 𝒳 ∧ 0 ≤ p.2 ∧ p.2 ≤ ηmax ∧
        ∀ t < T,
          ‖v (t + 1) - v t - p.1 *ᵥ u t‖ ≤ p.2 ∧
          v (t + 1) - p.1 *ᵥ qc (t + 1) ∈ 𝒱par} := by rfl

@[simp]
theorem mem_consistentSet {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ} {Xhat : Matrix (Fin n) (Fin n) ℝ} {ηhat : ℝ} :
    (Xhat, ηhat) ∈ consistentSet 𝒳 𝒱par ηmax T v u qc ↔
      Xhat ∈ 𝒳 ∧ 0 ≤ ηhat ∧ ηhat ≤ ηmax ∧
        ∀ t < T,
          ‖v (t + 1) - v t - Xhat *ᵥ u t‖ ≤ ηhat ∧
          v (t + 1) - Xhat *ᵥ qc (t + 1) ∈ 𝒱par := Iff.rfl

/-- At horizon $T = 0$ (before any transition is observed),
$P_0 = \mathcal{X} \times [0, \bar\eta]$. -/
@[simp]
theorem consistentSet_zero (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (v u qc : ℕ → Fin n → ℝ) :
    consistentSet 𝒳 𝒱par ηmax 0 v u qc = 𝒳 ×ˢ Set.Icc 0 ηmax := by
  ext ⟨X, η⟩; simp [Set.mem_prod]

/-- Repaired consistent set $P_T^{\mathrm{init}}$ adjoining the $t = 0$ initial partial-voltage
constraint $v(0) - \hat{X} q^c(0) \in \mathcal{V}^{\mathrm{par}}$ to eq. (10). -/
def consistentSetInit (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × ℝ) :=
  {p | p.1 ∈ 𝒳 ∧ 0 ≤ p.2 ∧ p.2 ≤ ηmax ∧ v 0 - p.1 *ᵥ qc 0 ∈ 𝒱par ∧
    ∀ t < T,
      ‖v (t + 1) - v t - p.1 *ᵥ u t‖ ≤ p.2 ∧
      v (t + 1) - p.1 *ᵥ qc (t + 1) ∈ 𝒱par}

theorem consistentSetInit_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    consistentSetInit 𝒳 𝒱par ηmax T v u qc =
      {p | p.1 ∈ 𝒳 ∧ 0 ≤ p.2 ∧ p.2 ≤ ηmax ∧ v 0 - p.1 *ᵥ qc 0 ∈ 𝒱par ∧
        ∀ t < T,
          ‖v (t + 1) - v t - p.1 *ᵥ u t‖ ≤ p.2 ∧
          v (t + 1) - p.1 *ᵥ qc (t + 1) ∈ 𝒱par} := by rfl

@[simp]
theorem mem_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ} {Xhat : Matrix (Fin n) (Fin n) ℝ} {ηhat : ℝ} :
    (Xhat, ηhat) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc ↔
      Xhat ∈ 𝒳 ∧ 0 ≤ ηhat ∧ ηhat ≤ ηmax ∧ v 0 - Xhat *ᵥ qc 0 ∈ 𝒱par ∧
        ∀ t < T,
          ‖v (t + 1) - v t - Xhat *ᵥ u t‖ ≤ ηhat ∧
          v (t + 1) - Xhat *ᵥ qc (t + 1) ∈ 𝒱par := Iff.rfl

/-- Every element of `consistentSetInit` lies in `consistentSet`. -/
theorem consistentSetInit_subset_consistentSet (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    consistentSetInit 𝒳 𝒱par ηmax T v u qc ⊆ consistentSet 𝒳 𝒱par ηmax T v u qc := by
  rintro ⟨X, η⟩ ⟨hX, h0, h1, _, hP⟩; exact ⟨hX, h0, h1, hP⟩

/-- When $q^c(0) = 0$ and $v(0) \in \mathcal{V}^{\mathrm{par}}$, the repaired set
`consistentSetInit` coincides with the literal set `consistentSet`. -/
theorem consistentSetInit_eq_consistentSet_of_qc_zero {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hqc0 : qc 0 = 0) (hv0 : v 0 ∈ 𝒱par) :
    consistentSetInit 𝒳 𝒱par ηmax T v u qc = consistentSet 𝒳 𝒱par ηmax T v u qc := by
  ext ⟨X, η⟩
  simp only [mem_consistentSetInit, mem_consistentSet]
  have hinit : v 0 - X *ᵥ qc 0 ∈ 𝒱par := by simpa [hqc0] using hv0
  tauto

/-- Telescoping identity for conjectured partial voltages: if $q^c(\tau + 1) = q^c(\tau) + u(\tau)$
for $\tau < T$, then $(v(0) - \hat{X} q^c(0)) + \sum_{\tau < t} (v(\tau+1) - v(\tau) -
\hat{X} u(\tau)) = v(t) - \hat{X} q^c(t)$ for all $t \le T$. -/
theorem conjectured_vpar_telescope {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hqc : ∀ t < T, qc (t + 1) = qc t + u t)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (ht : t ≤ T) :
    (v 0 - Xhat *ᵥ qc 0) +
      ∑ τ ∈ Finset.range t, (v (τ + 1) - v τ - Xhat *ᵥ u τ) =
      v t - Xhat *ᵥ qc t := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_le ht
    rw [Finset.sum_range_succ, ← add_assoc, ih (le_of_lt hm), hqc m hm]
    ext i; simp [mulVec_add]; ring

/-- **Lemma 1** (sharp form with literal `consistentSet`): Along any trajectory with
$q^c(t+1) = q^c(t) + u(t)$, $(\hat{X}, \hat\eta)$ is consistent iff
$(\hat{X}, \hat\eta) \in P_T$ and $v(0) - \hat{X} q^c(0) \in \mathcal{V}^{\mathrm{par}}$. -/
theorem lemma_sel_is_consistent {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hqc : ∀ t < T, qc (t + 1) = qc t + u t)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) :
    IsVoltageParamConsistent 𝒳 𝒱par ηmax T v u qc Xhat ηhat ↔
      (Xhat, ηhat) ∈ consistentSet 𝒳 𝒱par ηmax T v u qc ∧ v 0 - Xhat *ᵥ qc 0 ∈ 𝒱par := by
  constructor
  · rintro ⟨hX, hη0, hη1, f, w, ⟨hf, hw, hvpar⟩, htraj⟩
    have h0 : v 0 - Xhat *ᵥ qc 0 ∈ 𝒱par := by simpa using hvpar 0
    refine ⟨⟨hX, hη0, hη1, fun t ht ↦ ?_⟩, h0⟩
    have hwt : ∀ τ < T, w τ = v (τ + 1) - v τ - Xhat *ᵥ u τ := fun τ hτ ↦ by
      have h1 := htraj τ hτ; rw [hf] at h1
      ext i; have h1i := congr_fun h1 i
      simp only [Pi.add_apply, Pi.sub_apply] at h1i ⊢; linarith
    refine ⟨(hwt t ht) ▸ hw t, ?_⟩
    have hsum : (v 0 - Xhat *ᵥ qc 0) + ∑ τ ∈ Finset.range (t + 1), w τ =
        v (t + 1) - Xhat *ᵥ qc (t + 1) := by
      have hcongr : ∑ τ ∈ Finset.range (t + 1), w τ =
          ∑ τ ∈ Finset.range (t + 1), (v (τ + 1) - v τ - Xhat *ᵥ u τ) :=
        Finset.sum_congr rfl fun τ hτ ↦
          hwt τ (Nat.lt_of_lt_of_le (Finset.mem_range.mp hτ) ht)
      rw [hcongr]; exact conjectured_vpar_telescope hqc Xhat ht
    rw [← hsum]; exact hvpar (t + 1)
  · rintro ⟨⟨hX, hη0, hη1, hP⟩, h0⟩
    refine ⟨hX, hη0, hη1, fun x u' ↦ x + Xhat *ᵥ u',
      fun t ↦ if t < T then v (t + 1) - v t - Xhat *ᵥ u t else 0,
      ⟨fun _ _ ↦ rfl, fun t ↦ ?_, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
    · dsimp; split_ifs with ht
      · exact (hP t ht).1
      · simpa using hη0
    · by_cases ht : t ≤ T
      · have hcongr : (∑ τ ∈ Finset.range t,
            if τ < T then v (τ + 1) - v τ - Xhat *ᵥ u τ else 0) =
            ∑ τ ∈ Finset.range t, (v (τ + 1) - v τ - Xhat *ᵥ u τ) :=
          Finset.sum_congr rfl fun τ hτ ↦ by
            simp [Nat.lt_of_lt_of_le (Finset.mem_range.mp hτ) ht]
        rw [hcongr, conjectured_vpar_telescope hqc Xhat ht]
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · exact h0
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
          exact (hP m (Nat.lt_of_succ_le ht)).2
      · have hTlt : T < t := not_le.mp ht
        have hcongr : (∑ τ ∈ Finset.range t,
            if τ < T then v (τ + 1) - v τ - Xhat *ᵥ u τ else 0) =
            ∑ τ ∈ Finset.range T, (v (τ + 1) - v τ - Xhat *ᵥ u τ) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range t).filter (fun τ ↦ τ < T) = Finset.range T := by
            ext τ; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_trans h hTlt, h⟩⟩
          rw [hfilt]
        rw [hcongr, conjectured_vpar_telescope hqc Xhat le_rfl]
        rcases Nat.eq_zero_or_pos T with rfl | hpos
        · exact h0
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
          exact (hP m (Nat.lt_succ_self m)).2
    · simp only [ht, ↓reduceIte]; ext i; simp

/-- **Lemma 1** (repaired set): Exact equivalence between trajectory consistency and membership
in `consistentSetInit`. -/
theorem lemma_sel_is_consistent_init {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hqc : ∀ t < T, qc (t + 1) = qc t + u t)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) :
    IsVoltageParamConsistent 𝒳 𝒱par ηmax T v u qc Xhat ηhat ↔
      (Xhat, ηhat) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc := by
  rw [lemma_sel_is_consistent hqc]
  simp only [mem_consistentSet, mem_consistentSetInit]
  tauto

/-- **Lemma 1** ($q^c(0) = 0$ specialization): When $q^c(0) = 0$ and
$v(0) \in \mathcal{V}^{\mathrm{par}}$, trajectory consistency is exactly equivalent to membership
in `consistentSet`. -/
theorem lemma_sel_is_consistent_of_qc_zero {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hqc : ∀ t < T, qc (t + 1) = qc t + u t) (hqc0 : qc 0 = 0) (hv0 : v 0 ∈ 𝒱par)
    (Xhat : Matrix (Fin n) (Fin n) ℝ) (ηhat : ℝ) :
    IsVoltageParamConsistent 𝒳 𝒱par ηmax T v u qc Xhat ηhat ↔
      (Xhat, ηhat) ∈ consistentSet 𝒳 𝒱par ηmax T v u qc := by
  rw [lemma_sel_is_consistent_init hqc,
    consistentSetInit_eq_consistentSet_of_qc_zero hqc0 hv0]

/-- Initial-step counterexample for literal eq. (10) when $q^c(0) \ne 0$: on a 1-bus radial
tree (`Optimization.linDistFlowMatrix`) satisfying all standing Assumptions 1--3 and the exact
linear dynamics, `(Xhat, 1) ∈ consistentSet` yet `¬ IsVoltageParamConsistent`. -/
theorem not_isVoltageParamConsistent_of_mem_consistentSet_counterexample :
    let parent : Fin 1 → Option (Fin 1) := fun _ ↦ none
    let hacc : ∀ j : Fin 1, Acc (fun i k ↦ parent k = some i) j :=
      fun j ↦ Acc.intro j fun _ h ↦ absurd h (by simp [parent])
    let Xstar : Matrix (Fin 1) (Fin 1) ℝ := linDistFlowMatrix parent hacc (fun _ ↦ (1 / 2 : ℝ))
    let 𝒳 : Set (Matrix (Fin 1) (Fin 1) ℝ) := {X | X 0 0 ∈ Set.Icc (1 : ℝ) 2}
    let 𝒱par : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
    let qMin : Fin 1 → ℝ := fun _ ↦ -1
    let qMax : Fin 1 → ℝ := fun _ ↦ 1
    let vMin : Fin 1 → ℝ := fun _ ↦ -3
    let vMax : Fin 1 → ℝ := fun _ ↦ 5
    let vpar : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let qc : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
    let u : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then -1 else 0
    let v : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0
    let Xhat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 2
    IsBoundedNoiseDiff vpar 0 1 ∧
      IsCompactConvexPsdModelSet 𝒳 Xstar ∧
      HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax 1 (1 / 2) ∧
      qc 0 ∈ Set.Icc qMin qMax ∧
      (∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t) ∧
      (∀ t : ℕ, qc (t + 1) = qc t + u t) ∧
      (Xhat, (1 : ℝ)) ∈ consistentSet 𝒳 𝒱par 1 1 v u qc ∧
      ¬ IsVoltageParamConsistent 𝒳 𝒱par 1 1 v u qc Xhat 1 := by
  intro parent hacc Xstar 𝒳 𝒱par qMin qMax vMin vMax vpar qc u v Xhat
  have hX00 : Xstar 0 0 = 1 := by
    rw [show Xstar 0 0 = 2 * ∑ k ∈ treeAncestors parent hacc 0 ∩ treeAncestors parent hacc 0,
      (1 / 2 : ℝ) from linDistFlowMatrix_apply parent hacc _ 0 0,
      treeAncestors_eq_of_parent_none hacc (i := (0 : Fin 1)) rfl]; norm_num
  have h𝒳_img : 𝒳 = (fun c : ℝ ↦ Matrix.of fun _ _ : Fin 1 ↦ c) '' Set.Icc (1 : ℝ) 2 := by
    ext X
    refine ⟨fun hX ↦ ⟨X 0 0, hX, by ext i j; fin_cases i; fin_cases j; rfl⟩, ?_⟩
    rintro ⟨c, hc, rfl⟩; exact hc
  have hAs1 : IsBoundedNoiseDiff vpar 0 1 := by
    rw [isBoundedNoiseDiff_iff]
    refine ⟨le_rfl, zero_le_one, fun t ↦ ?_⟩
    simp [vpar]
  have hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar := by
    rw [isCompactConvexPsdModelSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h𝒳_img]
      exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id)
    · intro X hX Y hY a b ha hb hab
      change a * X 0 0 + b * Y 0 0 ∈ Set.Icc (1 : ℝ) 2
      exact convex_Icc (1 : ℝ) 2 hX hY ha hb hab
    · intro X hX
      rw [mem_psdNonnegCone]
      refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, fun i j ↦ ?_⟩
      · ext i j; fin_cases i; fin_cases j; rfl
      · simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, Fin.default_eq_zero]
        have h1 : (0 : ℝ) ≤ X 0 0 := by linarith [hX.1]
        nlinarith [sq_nonneg (x 0)]
      · fin_cases i; fin_cases j; dsimp; linarith [hX.1]
    · simp [𝒳, hX00]
  have hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax 1 (1 / 2) := by
    rw [hasRobustFeasibleControl_iff]
    refine ⟨isCompact_Icc, convex_Icc _ _, fun t ↦ ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩,
      by norm_num, fun vp hvp X _ ↦ ⟨0, ⟨fun _ ↦ by norm_num [qMin], fun _ ↦ by norm_num [qMax]⟩,
        ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩⟩
    · have h0 := hvp.1 i
      simp only [mulVec_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, vMin]
      linarith
    · have h1 := hvp.2 i
      simp only [mulVec_zero, Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.one_apply, smul_eq_mul, vMax]
      linarith
  refine ⟨hAs1, hAs2, hAs3,
    ⟨fun _ ↦ by simp [qc, qMin], fun _ ↦ by simp [qc, qMax]⟩,
    fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · ext i; fin_cases i; cases t with
    | zero => simp [v, qc, vpar, mulVec, dotProduct, hX00]
    | succ k => simp [v, qc, vpar, mulVec, dotProduct]
  · ext i; fin_cases i; cases t with
    | zero => simp [qc, u]
    | succ k => simp [qc, u]
  · refine ⟨⟨by norm_num [Xhat], by norm_num [Xhat]⟩, zero_le_one, le_rfl, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    refine ⟨?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i
      simp [v, u, Xhat, mulVec, dotProduct]; norm_num
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (fin_cases i; simp [v, qc, Xhat, mulVec, dotProduct])
  · rintro ⟨_, _, _, f, w, ⟨_, _, hvpar⟩, _⟩
    have h0 := (hvpar 0).1 0
    simp [v, qc, Xhat, mulVec, dotProduct] at h0

end ConsistentSet

/-! ### 3. Structural Properties, Euclidean Images, Greedy Projection, & Topology Detection -/

section StructureAndApplications
variable {n : ℕ}

/-- Under Assumptions 1--3 and the exact linear voltage dynamics, the true parameter pair
$(X^\star, \eta^\star)$ lies in `consistentSet` at every horizon $T$. -/
theorem trueParam_mem_consistentSet {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε : ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hv : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t)
    (hqc : ∀ t : ℕ, qc (t + 1) = qc t + u t) (T : ℕ) :
    (Xstar, ηstar) ∈ consistentSet 𝒳 𝒱par ηmax T v u qc := by
  obtain ⟨hη0, hη1, hw⟩ := (isBoundedNoiseDiff_iff vpar ηstar ηmax).mp hAs1
  obtain ⟨_, _, _, hXmem⟩ := (isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp hAs2
  obtain ⟨_, _, hvpar, _, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  refine ⟨hXmem, hη0, hη1, fun t _ ↦ ⟨?_, ?_⟩⟩
  · have hdiff : v (t + 1) - v t - Xstar *ᵥ u t = vpar (t + 1) - vpar t := by
      rw [hv (t + 1), hv t, hqc t]; ext i; simp [mulVec_add]; ring
    rw [hdiff]; exact hw t
  · have hvp : v (t + 1) - Xstar *ᵥ qc (t + 1) = vpar (t + 1) := by
      rw [hv (t + 1)]; ext i; simp
    rw [hvp]; exact hvpar (t + 1)

/-- Under Assumptions 1--3 and the exact linear voltage dynamics, $(X^\star, \eta^\star)$ lies in
the repaired set `consistentSetInit` at every horizon $T$. -/
theorem trueParam_mem_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε : ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hv : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t)
    (hqc : ∀ t : ℕ, qc (t + 1) = qc t + u t) (T : ℕ) :
    (Xstar, ηstar) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc := by
  have hmem := trueParam_mem_consistentSet hAs1 hAs2 hAs3 hv hqc T
  obtain ⟨_, _, hvpar, _, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have h0 : v 0 - Xstar *ᵥ qc 0 ∈ 𝒱par := by
    have hvp : v 0 - Xstar *ᵥ qc 0 = vpar 0 := by rw [hv 0]; ext i; simp
    rw [hvp]; exact hvpar 0
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, h0, hmem.2.2.2⟩

/-- Nestedness of `consistentSet`: $P_{T_2} \subseteq P_{T_1}$ whenever $T_1 \le T_2$. -/
theorem consistentSet_antitone (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (v u qc : ℕ → Fin n → ℝ) :
    Antitone (fun T ↦ consistentSet 𝒳 𝒱par ηmax T v u qc) := by
  intro T₁ T₂ hT ⟨X, η⟩ ⟨hX, h0, h1, hP⟩
  exact ⟨hX, h0, h1, fun t ht ↦ hP t (Nat.lt_of_lt_of_le ht hT)⟩

/-- Nestedness of `consistentSetInit`: $P_{T_2}^{\mathrm{init}} \subseteq P_{T_1}^{\mathrm{init}}$
whenever $T_1 \le T_2$. -/
theorem consistentSetInit_antitone (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (v u qc : ℕ → Fin n → ℝ) :
    Antitone (fun T ↦ consistentSetInit 𝒳 𝒱par ηmax T v u qc) := by
  intro T₁ T₂ hT ⟨X, η⟩ ⟨hX, h0, h1, hinit, hP⟩
  exact ⟨hX, h0, h1, hinit, fun t ht ↦ hP t (Nat.lt_of_lt_of_le ht hT)⟩

private lemma affine_mulVec_comb (y z : Fin n → ℝ) (X₁ X₂ : Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    y - (a • X₁ + b • X₂) *ᵥ z = a • (y - X₁ *ᵥ z) + b • (y - X₂ *ᵥ z) := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, add_mulVec, smul_mulVec, smul_eq_mul]
  linear_combination y i * hab.symm

/-- Each consistent set $P_T$ is convex when $\mathcal{X}$ and $\mathcal{V}^{\mathrm{par}}$ are
convex. -/
theorem convex_consistentSet {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} (h𝒳 : Convex ℝ 𝒳) (h𝒱 : Convex ℝ 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Convex ℝ (consistentSet 𝒳 𝒱par ηmax T v u qc) := by
  rintro ⟨X₁, η₁⟩ ⟨hX₁, hη₁0, hη₁1, hP₁⟩ ⟨X₂, η₂⟩ ⟨hX₂, hη₂0, hη₂1, hP₂⟩ a b ha hb hab
  have hη : a * η₁ + b * η₂ ∈ Set.Icc 0 ηmax :=
    convex_Icc 0 ηmax ⟨hη₁0, hη₁1⟩ ⟨hη₂0, hη₂1⟩ ha hb hab
  refine ⟨h𝒳 hX₁ hX₂ ha hb hab, hη.1, hη.2, fun t ht ↦ ⟨?_, ?_⟩⟩
  · dsimp
    rw [affine_mulVec_comb (v (t + 1) - v t) (u t) X₁ X₂ hab]
    calc
      ‖a • (v (t + 1) - v t - X₁ *ᵥ u t) + b • (v (t + 1) - v t - X₂ *ᵥ u t)‖
        ≤ ‖a • (v (t + 1) - v t - X₁ *ᵥ u t)‖ + ‖b • (v (t + 1) - v t - X₂ *ᵥ u t)‖ :=
          norm_add_le _ _
      _ = a * ‖v (t + 1) - v t - X₁ *ᵥ u t‖ + b * ‖v (t + 1) - v t - X₂ *ᵥ u t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * η₁ + b * η₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hP₁ t ht).1 ha)
            (mul_le_mul_of_nonneg_left (hP₂ t ht).1 hb)
  · dsimp
    rw [affine_mulVec_comb (v (t + 1)) (qc (t + 1)) X₁ X₂ hab]
    exact h𝒱 (hP₁ t ht).2 (hP₂ t ht).2 ha hb hab

/-- Each repaired consistent set $P_T^{\mathrm{init}}$ is convex when $\mathcal{X}$ and
$\mathcal{V}^{\mathrm{par}}$ are convex. -/
theorem convex_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} (h𝒳 : Convex ℝ 𝒳) (h𝒱 : Convex ℝ 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Convex ℝ (consistentSetInit 𝒳 𝒱par ηmax T v u qc) := by
  rintro ⟨X₁, η₁⟩ ⟨hX₁, hη₁0, hη₁1, h0₁, hP₁⟩ ⟨X₂, η₂⟩ ⟨hX₂, hη₂0, hη₂1, h0₂, hP₂⟩ a b ha hb hab
  have hC := convex_consistentSet h𝒳 h𝒱 ηmax T v u qc ⟨hX₁, hη₁0, hη₁1, hP₁⟩
    ⟨hX₂, hη₂0, hη₂1, hP₂⟩ ha hb hab
  refine ⟨hC.1, hC.2.1, hC.2.2.1, ?_, hC.2.2.2⟩
  dsimp
  rw [affine_mulVec_comb (v 0) (qc 0) X₁ X₂ hab]
  exact h𝒱 h0₁ h0₂ ha hb hab

private theorem continuous_mulVec_left (z : Fin n → ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X *ᵥ z) := by
  refine continuous_pi fun i ↦ ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-- Each consistent set $P_T$ is compact when $\mathcal{X}$ and $\mathcal{V}^{\mathrm{par}}$ are
compact. -/
theorem isCompact_consistentSet {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} (h𝒳 : IsCompact 𝒳) (h𝒱 : IsCompact 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    IsCompact (consistentSet 𝒳 𝒱par ηmax T v u qc) := by
  have hclosed : IsClosed (consistentSet 𝒳 𝒱par ηmax T v u qc) := by
    have heq : consistentSet 𝒳 𝒱par ηmax T v u qc =
        (Prod.fst ⁻¹' 𝒳) ∩ (Prod.snd ⁻¹' Set.Icc 0 ηmax) ∩
        (⋂ t : ℕ, ⋂ (_ : t < T),
          {p : Matrix (Fin n) (Fin n) ℝ × ℝ | ‖v (t + 1) - v t - p.1 *ᵥ u t‖ ≤ p.2} ∩
          {p : Matrix (Fin n) (Fin n) ℝ × ℝ | v (t + 1) - p.1 *ᵥ qc (t + 1) ∈ 𝒱par}) := by
      ext ⟨X, η⟩
      simp only [mem_consistentSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc,
        Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    refine ((h𝒳.isClosed.preimage continuous_fst).inter
      (isClosed_Icc.preimage continuous_snd)).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ (isClosed_le ?_ continuous_snd).inter
        (h𝒱.isClosed.preimage ?_))
    · exact continuous_norm.comp
        (continuous_const.sub ((continuous_mulVec_left (u t)).comp continuous_fst))
    · exact continuous_const.sub ((continuous_mulVec_left (qc (t + 1))).comp continuous_fst)
  refine IsCompact.of_isClosed_subset (h𝒳.prod (isCompact_Icc (a := (0 : ℝ)) (b := ηmax)))
    hclosed ?_
  rintro ⟨X, η⟩ ⟨hX, h0, h1, _⟩; exact ⟨hX, h0, h1⟩

/-- Each repaired consistent set $P_T^{\mathrm{init}}$ is compact when $\mathcal{X}$ and
$\mathcal{V}^{\mathrm{par}}$ are compact. -/
theorem isCompact_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} (h𝒳 : IsCompact 𝒳) (h𝒱 : IsCompact 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    IsCompact (consistentSetInit 𝒳 𝒱par ηmax T v u qc) := by
  have heq : consistentSetInit 𝒳 𝒱par ηmax T v u qc =
      consistentSet 𝒳 𝒱par ηmax T v u qc ∩
        {p : Matrix (Fin n) (Fin n) ℝ × ℝ | v 0 - p.1 *ᵥ qc 0 ∈ 𝒱par} := by
    ext ⟨X, η⟩
    simp only [mem_consistentSetInit, Set.mem_inter_iff, mem_consistentSet, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (isCompact_consistentSet h𝒳 h𝒱 ηmax T v u qc).inter_right
    (h𝒱.isClosed.preimage
      (continuous_const.sub ((continuous_mulVec_left (qc 0)).comp continuous_fst)))

/-- Euclidean image of `consistentSetInit` is compact. -/
theorem isCompact_paramSetToEuclid_consistentSetInit {δ : ℝ} (hδ : 0 < δ)
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    (h𝒳 : IsCompact 𝒳) (h𝒱 : IsCompact 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    IsCompact (paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax T v u qc)) :=
  isCompact_paramSetToEuclid hδ (isCompact_consistentSetInit h𝒳 h𝒱 ηmax T v u qc)

/-- Euclidean image of `consistentSetInit` is convex. -/
theorem convex_paramSetToEuclid_consistentSetInit {δ : ℝ} (hδ : 0 < δ)
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    (h𝒳 : Convex ℝ 𝒳) (h𝒱 : Convex ℝ 𝒱par)
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Convex ℝ (paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax T v u qc)) :=
  convex_paramSetToEuclid hδ (convex_consistentSetInit h𝒳 h𝒱 ηmax T v u qc)

/-- Under Assumptions 1--3 and the exact dynamics, the Euclidean image of `consistentSetInit` is
nonempty at every horizon $T$. -/
theorem nonempty_paramSetToEuclid_consistentSetInit {δ : ℝ} (hδ : 0 < δ)
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax ε : ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hv : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t)
    (hqc : ∀ t : ℕ, qc (t + 1) = qc t + u t) (T : ℕ) :
    (paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax T v u qc)).Nonempty := by
  have hXmem : Xstar ∈ 𝒳 := ((isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp hAs2).2.2.2
  exact ⟨paramToEuclidean n δ hδ (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXmem), ηstar),
    (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXmem), ηstar),
    trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv hqc T, rfl⟩

/-- Euclidean images of `consistentSetInit` form a nested (antitone) sequence of bodies. -/
theorem antitone_paramSetToEuclid_consistentSetInit {δ : ℝ} (hδ : 0 < δ)
    (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (v u qc : ℕ → Fin n → ℝ) :
    Antitone (fun T ↦ paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax T v u qc)) :=
  fun _ _ hT ↦ paramSetToEuclid_mono hδ (consistentSetInit_antitone 𝒳 𝒱par ηmax v u qc hT)

/-- Every Euclidean consistent body is contained in the initial parameter body
`paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax)`. -/
theorem paramSetToEuclid_consistentSetInit_subset_initial {δ : ℝ} (hδ : 0 < δ)
    (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax T v u qc) ⊆
      paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
  paramSetToEuclid_mono hδ fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- Known-$\eta^\star$ slice of the repaired consistent set: matrices $\hat{X}$ such that
$(\hat{X}, \eta^\star) \in P_T^{\mathrm{init}}$. -/
def consistentSetKnownEtaInit (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηstar ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | (X, ηstar) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc}

theorem consistentSetKnownEtaInit_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (ηstar ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc =
      {X | (X, ηstar) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc} := by rfl

@[simp]
theorem mem_consistentSetKnownEtaInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηstar ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    {Xhat : Matrix (Fin n) (Fin n) ℝ} :
    Xhat ∈ consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc ↔
      Xhat ∈ 𝒳 ∧ 0 ≤ ηstar ∧ ηstar ≤ ηmax ∧ v 0 - Xhat *ᵥ qc 0 ∈ 𝒱par ∧
        ∀ t < T,
          ‖v (t + 1) - v t - Xhat *ᵥ u t‖ ≤ ηstar ∧
          v (t + 1) - Xhat *ᵥ qc (t + 1) ∈ 𝒱par := Iff.rfl

/-- Compactness of the Euclidean image of `consistentSetKnownEtaInit`. -/
theorem isCompact_symmSetToEuclid_consistentSetKnownEtaInit
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    (h𝒳 : IsCompact 𝒳) (h𝒱 : IsCompact 𝒱par)
    (ηstar ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    IsCompact (symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc)) := by
  have hclosed : IsClosed (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc) :=
    (isCompact_consistentSetInit h𝒳 h𝒱 ηmax T v u qc).isClosed.preimage
      (continuous_id.prodMk continuous_const)
  exact isCompact_symmSetToEuclid (IsCompact.of_isClosed_subset h𝒳 hclosed fun _ h ↦ h.1)

/-- Convexity of the Euclidean image of `consistentSetKnownEtaInit`. -/
theorem convex_symmSetToEuclid_consistentSetKnownEtaInit
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    (h𝒳 : Convex ℝ 𝒳) (h𝒱 : Convex ℝ 𝒱par)
    (ηstar ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    Convex ℝ (symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc)) := by
  have hconv : Convex ℝ (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc) := by
    intro X₁ hX₁ X₂ hX₂ a b ha hb hab
    have h := convex_consistentSetInit h𝒳 h𝒱 ηmax T v u qc hX₁ hX₂ ha hb hab
    have hη : a • ηstar + b • ηstar = ηstar := by
      simp only [smul_eq_mul]; linear_combination ηstar * hab
    change (a • X₁ + b • X₂, ηstar) ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc
    rw [← hη]
    exact h
  exact convex_symmSetToEuclid hconv

/-- Nonemptiness of the Euclidean image of `consistentSetKnownEtaInit` under Assumptions 1--3. -/
theorem nonempty_symmSetToEuclid_consistentSetKnownEtaInit
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax ε : ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hv : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t)
    (hqc : ∀ t : ℕ, qc (t + 1) = qc t + u t) (T : ℕ) :
    (symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc)).Nonempty := by
  have hXmem : Xstar ∈ 𝒳 := ((isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp hAs2).2.2.2
  exact ⟨symmToEuclidean n (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXmem)),
    mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXmem),
    trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv hqc T, rfl⟩

/-- Euclidean images of `consistentSetKnownEtaInit` are nested (antitone) in time $T$. -/
theorem antitone_symmSetToEuclid_consistentSetKnownEtaInit
    (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηstar ηmax : ℝ) (v u qc : ℕ → Fin n → ℝ) :
    Antitone (fun T ↦
      symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc)) :=
  fun _ _ hT ↦ symmSetToEuclid_mono fun _ hX ↦
    consistentSetInit_antitone 𝒳 𝒱par ηmax v u qc hT hX

/-- Every known-$\eta^\star$ Euclidean consistent body is contained in `symmSetToEuclid n 𝒳`. -/
theorem symmSetToEuclid_consistentSetKnownEtaInit_subset_initial
    (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (ηstar ηmax : ℝ) (T : ℕ) (v u qc : ℕ → Fin n → ℝ) :
    symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax T v u qc) ⊆
      symmSetToEuclid n 𝒳 :=
  symmSetToEuclid_mono fun _ hX ↦ hX.1

/-- Existence of a greedy projection NCBC minimizer: whenever
$P_T^{\mathrm{init}}$ is nonempty and $\mathcal{X}, \mathcal{V}^{\mathrm{par}}$ are compact,
there exists $(X', \eta') \in P_T^{\mathrm{init}}$ minimizing
$\|(X, \eta) - (X_{\mathrm{prev}}, \eta_{\mathrm{prev}})\|_{\triangle, \delta}$ over
$P_T^{\mathrm{init}}$. -/
theorem exists_greedyProj_consistentSetInit {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {ηmax δ : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (h𝒳 : IsCompact 𝒳) (h𝒱 : IsCompact 𝒱par)
    (hne : (consistentSetInit 𝒳 𝒱par ηmax T v u qc).Nonempty)
    (Xprev : Matrix (Fin n) (Fin n) ℝ) (ηprev : ℝ) :
    ∃ p ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc,
      ∀ q ∈ consistentSetInit 𝒳 𝒱par ηmax T v u qc,
        triDeltaNorm δ (p.1 - Xprev) (p.2 - ηprev) ≤
          triDeltaNorm δ (q.1 - Xprev) (q.2 - ηprev) := by
  have hcont : Continuous
      (fun p : Matrix (Fin n) (Fin n) ℝ × ℝ ↦ triDeltaNorm δ (p.1 - Xprev) (p.2 - ηprev)) :=
    (continuous_triDeltaNorm δ).comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  exact (isCompact_consistentSetInit h𝒳 h𝒱 ηmax T v u qc).exists_isMinOn hne hcont.continuousOn

/-- Topology-change detection: if the consistent set $P_T$ becomes empty, then no fixed parameter
pair $(X^\star, \eta^\star)$ can satisfy Assumptions 1--3 with the observed linear voltage
dynamics. -/
theorem topology_change_detected_of_consistentSet_empty
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hempty : consistentSet 𝒳 𝒱par ηmax T v u qc = ∅) :
    ¬ ∃ (Xstar : Matrix (Fin n) (Fin n) ℝ) (ηstar ε : ℝ)
        (vpar : ℕ → Fin n → ℝ) (qMin qMax vMin vMax : Fin n → ℝ),
        IsBoundedNoiseDiff vpar ηstar ηmax ∧
        IsCompactConvexPsdModelSet 𝒳 Xstar ∧
        HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε ∧
        (∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t) ∧
        (∀ t : ℕ, qc (t + 1) = qc t + u t) := by
  rintro ⟨Xstar, ηstar, ε, vpar, qMin, qMax, vMin, vMax, hAs1, hAs2, hAs3, hv, hqc⟩
  exact Set.notMem_empty (Xstar, ηstar)
    (hempty ▸ trueParam_mem_consistentSet hAs1 hAs2 hAs3 hv hqc T)

/-- Topology-change detection for `consistentSetInit`: if $P_T^{\mathrm{init}} = \emptyset$, then
no fixed $(X^\star, \eta^\star)$ satisfies Assumptions 1--3 with the observed linear dynamics. -/
theorem topology_change_detected_of_consistentSetInit_empty
    {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {ηmax : ℝ} {T : ℕ} {v u qc : ℕ → Fin n → ℝ}
    (hempty : consistentSetInit 𝒳 𝒱par ηmax T v u qc = ∅) :
    ¬ ∃ (Xstar : Matrix (Fin n) (Fin n) ℝ) (ηstar ε : ℝ)
        (vpar : ℕ → Fin n → ℝ) (qMin qMax vMin vMax : Fin n → ℝ),
        IsBoundedNoiseDiff vpar ηstar ηmax ∧
        IsCompactConvexPsdModelSet 𝒳 Xstar ∧
        HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε ∧
        (∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t) ∧
        (∀ t : ℕ, qc (t + 1) = qc t + u t) := by
  rintro ⟨Xstar, ηstar, ε, vpar, qMin, qMax, vMin, vMax, hAs1, hAs2, hAs3, hv, hqc⟩
  exact Set.notMem_empty (Xstar, ηstar)
    (hempty ▸ trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv hqc T)

end StructureAndApplications

end Papers.arxiv_2306_16674
