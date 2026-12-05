module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
public import Papers.arxiv_2305_16257.KernelPresentations
public import Papers.arxiv_2305_16257.SurrogateRegret
public import Papers.arxiv_2305_16257.MatrixSpectralBounds

/-!
# Approximate Quadratic Relaxation and Halved Score Rule (`arXiv:2305.16257v1`)

Formalizes Appendix B.4 (`lemma:relaxed-score`, `appendix.tex:685-740`) and `main.tex:454-459` of
Zhou, Sun, and Babanezhad (`arXiv:2305.16257v1`) under standard Lean axioms, establishing the
admissibility of the quadratic relaxation `approxRelaxation` and the halved approximate score rule
`approxHalvedScore`, together with a `Fin 2` counterexample showing that the un-halved formula in
`main.tex:455` and `appendix.tex:688` violates admissibility.

## Source correspondence

* `appendix.tex:685-740` (`lemma:relaxed-score`) and `main.tex:454-459` — prefix subgradient
  matrix `histGradMatrix`, quadratic energy `approxQuad`, remaining diagonal trace `tailDiagSum`,
  relaxation `approxRelaxation`, halved score rule `approxHalvedScore`, telescoping bound
  `sum_dotProduct_approxHalvedScore_le`, and `Fin 2` counterexample
  `counterexample_unhalved_score_not_admissible`.
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators

/-! ### Prefix subgradient accumulation, quadratic relaxation, and halved score rule -/

/-- Prefix subgradient matrix `G^t ∈ ℝ^{k × V}` accumulating rounds `0 ≤ j < t`. -/
noncomputable def histGradMatrix {k n : ℕ} {V : Type*} (v : Fin n → V) (t : Fin (n + 1))
    (hist : Fin t.val → Fin k → ℝ) : Matrix (Fin k) V ℝ :=
  Matrix.of fun i u ↦ by
    classical
    exact ∑ j : Fin t.val with v (Fin.castLE (Nat.lt_succ_iff.mp t.isLt) j) = u, hist j i

/-- Unfolding identity for `histGradMatrix` when `[DecidableEq V]`. -/
theorem histGradMatrix_apply {k n : ℕ} {V : Type*} [DecidableEq V] (v : Fin n → V)
    (t : Fin (n + 1)) (hist : Fin t.val → Fin k → ℝ) (i : Fin k) (u : V) :
    histGradMatrix v t hist i u =
      ∑ j : Fin t.val with v (Fin.castLE (Nat.lt_succ_iff.mp t.isLt) j) = u, hist j i := by
  classical
  simp only [histGradMatrix, Matrix.of_apply]; convert rfl

@[simp]
theorem histGradMatrix_zero {k n : ℕ} {V : Type*} (v : Fin n → V)
    (hist : Fin (0 : Fin (n + 1)).val → Fin k → ℝ) : histGradMatrix v 0 hist = 0 := by
  classical
  ext i u
  rw [histGradMatrix_apply]
  exact Finset.sum_eq_zero fun j ↦ by have := j.isLt; simp at this

/-- At `t = Fin.last n`, `histGradMatrix` recovers `aggGradMatrix`. -/
theorem histGradMatrix_last {k n : ℕ} {V : Type*} (v : Fin n → V) (grads : Fin n → Fin k → ℝ) :
    histGradMatrix v (Fin.last n) grads = aggGradMatrix grads v := by
  classical
  ext i u
  rw [histGradMatrix_apply, aggGradMatrix_apply]
  refine Finset.sum_congr (Finset.filter_congr fun j _ ↦ ?_) fun _ _ ↦ rfl
  simp

/-- Snoc update law `G^{t+1}_{i, u} = G^t_{i, u} + [v_t = u] · g_i`. -/
theorem histGradMatrix_snoc {k n : ℕ} {V : Type*} [DecidableEq V] (v : Fin n → V) (t : Fin n)
    (hist : Fin t.val → Fin k → ℝ) (g : Fin k → ℝ) (i : Fin k) (u : V) :
    histGradMatrix v t.succ (Fin.snoc hist g) i u =
      histGradMatrix v t.castSucc hist i u + if v t = u then g i else 0 := by
  rw [histGradMatrix_apply, histGradMatrix_apply]
  let sn : Fin (t.val + 1) → Fin k → ℝ := @Fin.snoc t.val (fun _ ↦ Fin k → ℝ) hist g
  have hf : ∑ j : Fin (t.val + 1),
      (if v (Fin.castLE (Nat.lt_succ_iff.mp t.succ.isLt) j) = u
        then sn j i else 0) =
      (∑ j : Fin t.val,
        (if v (Fin.castLE (Nat.lt_succ_iff.mp t.castSucc.isLt) j) = u
          then hist j i else 0)) + (if v t = u then g i else 0) := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sn, Fin.snoc_castSucc]
    · have hlast : Fin.castLE (Nat.lt_succ_iff.mp t.succ.isLt) (Fin.last t.val) = t := Fin.ext rfl
      simp [sn, Fin.snoc_last, hlast]
  simpa [sn, Finset.sum_filter] using hf

/-- Quadratic history energy `Q_t = ∑_{i=1}^k (G_i^t)ᵀ symMat(M) G_i^t` (`appendix.tex:690`). -/
noncomputable def approxQuad {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin (n + 1)) (hist : Fin t.val → Fin k → ℝ) : ℝ :=
  quadSmoothness (symMat M) (histGradMatrix v t hist)

/-- Unfolding identity for `approxQuad`. -/
theorem approxQuad_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : Fin n → V)
    (t : Fin (n + 1)) (hist : Fin t.val → Fin k → ℝ) :
    approxQuad M v t hist = quadSmoothness (symMat M) (histGradMatrix v t hist) := by rfl

@[simp]
theorem approxQuad_zero {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : Fin n → V)
    (hist : Fin (0 : Fin (n + 1)).val → Fin k → ℝ) : approxQuad M v 0 hist = 0 := by
  rw [approxQuad_def, histGradMatrix_zero, quadSmoothness_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [show (0 : Matrix (Fin k) V ℝ) i = 0 from rfl, mulVec_zero, dotProduct_zero]

/-- Terminal value `Q_n = quadSmoothness M (aggGradMatrix grads v)` (`appendix.tex:910`). -/
theorem approxQuad_last {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : Fin n → V)
    (grads : Fin n → Fin k → ℝ) :
    approxQuad M v (Fin.last n) grads = quadSmoothness M (aggGradMatrix grads v) := by
  rw [approxQuad_def, histGradMatrix_last, quadSmoothness_def, quadSmoothness_def]
  exact Finset.sum_congr rfl fun i _ ↦ dotProduct_symMat_mulVec M _

/-- Linear coupling vector `G^{t-1} M_{:, t} + G^{t-1} (M_{t, :})ᵀ` (`main.tex:454`,
`appendix.tex:688`). -/
noncomputable def histGradColRow {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ ∑ u : V, histGradMatrix v t.castSucc hist i u * (M u (v t) + M (v t) u)

/-- Unfolding identity for `histGradColRow`. -/
theorem histGradColRow_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : Fin n → V)
    (t : Fin n) (hist : Fin t.val → Fin k → ℝ) (i : Fin k) :
    histGradColRow M v t hist i =
      ∑ u : V, histGradMatrix v t.castSucc hist i u * (M u (v t) + M (v t) u) := by rfl

/-- Exact recursion `Q_t = Q_{t-1} + gᵀ (G^{t-1} M_{:,t} + G^{t-1} M_{t,:}ᵀ) + M_{t,t} ‖g‖_2²`
(`appendix.tex:712`, `main.tex:457`). -/
theorem approxQuad_snoc {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (v : Fin n → V)
    (t : Fin n) (hist : Fin t.val → Fin k → ℝ) (g : Fin k → ℝ) :
    approxQuad M v t.succ (Fin.snoc hist g) =
      approxQuad M v t.castSucc hist + dotProduct g (histGradColRow M v t hist) +
        M (v t) (v t) * l2VecNorm g ^ 2 := by
  classical
  rw [approxQuad_def, approxQuad_def, quadSmoothness_def, quadSmoothness_def]
  have hstep : ∀ i : Fin k,
      dotProduct (histGradMatrix v t.succ (Fin.snoc hist g) i)
        (symMat M *ᵥ histGradMatrix v t.succ (Fin.snoc hist g) i) =
      dotProduct (histGradMatrix v t.castSucc hist i)
        (symMat M *ᵥ histGradMatrix v t.castSucc hist i) +
        g i * histGradColRow M v t hist i + M (v t) (v t) * g i ^ 2 := by
    intro i
    let gi := histGradMatrix v t.castSucc hist i
    let bi : V → ℝ := Pi.single (v t) (g i)
    have hrow : histGradMatrix v t.succ (Fin.snoc hist g) i = gi + bi := by
      ext u; rw [histGradMatrix_snoc]; simp only [Pi.add_apply, gi, bi, Pi.single_apply]
      by_cases h : v t = u <;> simp [eq_comm, h]
    have hsym_gi : dotProduct bi (symMat M *ᵥ gi) = dotProduct gi (symMat M *ᵥ bi) := by
      calc dotProduct bi (symMat M *ᵥ gi)
          = dotProduct (bi ᵥ* symMat M) gi := dotProduct_mulVec bi (symMat M) gi
        _ = dotProduct (bi ᵥ* (symMat M)ᵀ) gi := by rw [(isSymm_symMat M).eq]
        _ = dotProduct (symMat M *ᵥ bi) gi := by rw [vecMul_transpose]
        _ = dotProduct gi (symMat M *ᵥ bi) := dotProduct_comm _ _
    have hbi_M_gi : 2 * dotProduct gi (symMat M *ᵥ bi) = g i * histGradColRow M v t hist i := by
      simp only [dotProduct, mulVec, bi, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, symMat_apply, histGradColRow_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [gi]; ring
    have hbi_M_bi : dotProduct bi (symMat M *ᵥ bi) = M (v t) (v t) * g i ^ 2 := by
      simp only [dotProduct, mulVec, bi, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, symMat_apply]
      ring
    rw [hrow, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_gi]
    rw [← hbi_M_gi, ← hbi_M_bi]; ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dotProduct, l2VecNorm_sq]

/-- Remaining diagonal trace `∑_{j=t}^{n-1} M_{v_j, v_j}` (`appendix.tex:692`). -/
noncomputable def tailDiagSum {n : ℕ} {V : Type*} (M : Matrix V V ℝ) (v : Fin n → V)
    (t : Fin (n + 1)) : ℝ :=
  by classical exact ∑ j : Fin n with t.val ≤ j.val, M (v j) (v j)

/-- Unfolding identity for `tailDiagSum`. -/
theorem tailDiagSum_def {n : ℕ} {V : Type*} (M : Matrix V V ℝ) (v : Fin n → V)
    (t : Fin (n + 1)) :
    tailDiagSum M v t =
      (by classical exact ∑ j : Fin n with t.val ≤ j.val, M (v j) (v j)) := by rfl

@[simp]
theorem tailDiagSum_zero {n : ℕ} {V : Type*} (M : Matrix V V ℝ) (v : Fin n → V) :
    tailDiagSum M v 0 = ∑ j : Fin n, M (v j) (v j) := by
  classical simp [tailDiagSum_def]

@[simp]
theorem tailDiagSum_last {n : ℕ} {V : Type*} (M : Matrix V V ℝ) (v : Fin n → V) :
    tailDiagSum M v (Fin.last n) = 0 := by
  classical
  rw [tailDiagSum_def]
  exact Finset.sum_eq_zero fun j hj ↦ by simp only [Finset.mem_filter, Fin.val_last] at hj; omega

/-- Diagonal trace equivalence `∑ j, M (e j) (e j) = M.trace` for bijective `e : Fin n ≃ V`. -/
private lemma sum_diag_equiv {n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (e : Fin n ≃ V) :
    ∑ j : Fin n, M (e j) (e j) = M.trace := by
  rw [Matrix.trace]; exact Fintype.sum_equiv e _ (fun u ↦ M u u) fun _ ↦ rfl

/-- Diagonal step identity `tailDiagSum M v t.castSucc = M_{v_t, v_t} + tailDiagSum M v t.succ`. -/
theorem tailDiagSum_castSucc {n : ℕ} {V : Type*} (M : Matrix V V ℝ) (v : Fin n → V) (t : Fin n) :
    tailDiagSum M v t.castSucc = M (v t) (v t) + tailDiagSum M v t.succ := by
  classical
  rw [tailDiagSum_def, tailDiagSum_def]
  have hpart : Finset.univ.filter (fun j : Fin n ↦ t.castSucc.val ≤ j.val) =
      insert t (Finset.univ.filter (fun j : Fin n ↦ t.succ.val ≤ j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hnot : t ∉ Finset.univ.filter (fun j : Fin n ↦ t.succ.val ≤ j.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
  rw [hpart, Finset.sum_insert hnot]

/-- Approximate relaxation function `Rel_t(∇_{1:t}; M_ε)` (`appendix.tex:692`). -/
noncomputable def approxRelaxation {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (D : ℝ) (v : Fin n → V) (t : Fin (n + 1)) (hist : Fin t.val → Fin k → ℝ) : ℝ :=
  Real.sqrt (approxQuad M v t hist + D ^ 2 * tailDiagSum M v t)

/-- Unfolding identity for `approxRelaxation`. -/
theorem approxRelaxation_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (D : ℝ)
    (v : Fin n → V) (t : Fin (n + 1)) (hist : Fin t.val → Fin k → ℝ) :
    approxRelaxation M D v t hist =
      Real.sqrt (approxQuad M v t hist + D ^ 2 * tailDiagSum M v t) := by rfl

/-- Initial relaxation value `Rel_0(∅; M) = D √(tr M)` when `0 ≤ D` and `e : Fin n ≃ V`. -/
theorem approxRelaxation_zero_equiv {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    {D : ℝ} (hD : 0 ≤ D) (e : Fin n ≃ V) (hist : Fin (0 : Fin (n + 1)).val → Fin k → ℝ) :
    approxRelaxation (k := k) M D e 0 hist = D * Real.sqrt M.trace := by
  rw [approxRelaxation_def, approxQuad_zero, tailDiagSum_zero, sum_diag_equiv, zero_add,
    Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD]

/-- Terminal relaxation value `Rel_n(∇_{1:n}; M) = √(quadSmoothness M G)`. -/
theorem approxRelaxation_last {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (D : ℝ)
    (v : Fin n → V) (grads : Fin n → Fin k → ℝ) :
    approxRelaxation M D v (Fin.last n) grads =
      Real.sqrt (quadSmoothness M (aggGradMatrix grads v)) := by
  rw [approxRelaxation_def, approxQuad_last, tailDiagSum_last, mul_zero, add_zero]

/-- Halved approximate score rule `ψ_t = -(1/2)(G^{t-1} M_{:,t} + G^{t-1} M_{t,:}ᵀ) / √a`
(`lemma:relaxed-score` repaired from `appendix.tex:688`). -/
noncomputable def approxHalvedScore {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (D : ℝ) (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  -((1 / (2 * approxRelaxation M D v t.castSucc hist)) • histGradColRow M v t hist)

/-- Unfolding identity for `approxHalvedScore`. -/
theorem approxHalvedScore_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (D : ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) :
    approxHalvedScore M D v t hist =
      -((1 / (2 * approxRelaxation M D v t.castSucc hist)) • histGradColRow M v t hist) := by rfl

/-- Un-halved score formula literally written in `main.tex:455` and `appendix.tex:688`, recorded
for counterexample verification (`README.md#formalization-notes`). -/
noncomputable def approxPaperLiteralScore {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (D : ℝ) (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  -((1 / approxRelaxation M D v t.castSucc hist) • histGradColRow M v t hist)

/-- Unfolding identity for `approxPaperLiteralScore`. -/
theorem approxPaperLiteralScore_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ) (D : ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) :
    approxPaperLiteralScore M D v t hist =
      -((1 / approxRelaxation M D v t.castSucc hist) • histGradColRow M v t hist) := by rfl

private lemma diag_nonneg_of_posSemidef_symMat {V : Type*} {M : Matrix V V ℝ}
    (hM : (symMat M).PosSemidef) (u : V) : 0 ≤ M u u := by
  have h := hM.diag_nonneg (i := u)
  simpa [symMat_apply] using h

private lemma approxQuad_nonneg_of_posSemidef {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : (symMat M).PosSemidef) (v : Fin n → V) (t : Fin (n + 1))
    (hist : Fin t.val → Fin k → ℝ) : 0 ≤ approxQuad M v t hist := by
  rw [approxQuad_def, quadSmoothness_def]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (histGradMatrix v t hist i)

private lemma tailDiagSum_nonneg_of_posSemidef {n : ℕ} {V : Type*} {M : Matrix V V ℝ}
    (hM : (symMat M).PosSemidef) (v : Fin n → V) (t : Fin (n + 1)) : 0 ≤ tailDiagSum M v t := by
  classical
  rw [tailDiagSum_def]
  exact Finset.sum_nonneg fun j _ ↦ diag_nonneg_of_posSemidef_symMat hM (v j)

/-- **Lemma B.5 (repaired score rule)** (`lemma:relaxed-score`, `appendix.tex:685-740`): whenever
`symMat M ≽ 0`, `approxHalvedScore` satisfies `IsAdmissibleScoreRule D (approxRelaxation M D v)`
for every `D : ℝ`. -/
theorem approxHalvedScore_isAdmissibleScoreRule {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : (symMat M).PosSemidef) (D : ℝ) (v : Fin n → V) :
    IsAdmissibleScoreRule D (approxRelaxation (k := k) M D v)
      (approxHalvedScore (k := k) M D v) := by
  rw [isAdmissibleScoreRule_iff]
  intro t hist _ g hg
  set w := histGradColRow M v t hist
  set a := approxQuad M v t.castSucc hist + D ^ 2 * tailDiagSum M v t.castSucc
  have ha_nn : 0 ≤ a := add_nonneg (approxQuad_nonneg_of_posSemidef hM v t.castSucc hist)
    (mul_nonneg (sq_nonneg D) (tailDiagSum_nonneg_of_posSemidef hM v t.castSucc))
  have hrel_pre : approxRelaxation M D v t.castSucc hist = Real.sqrt a := rfl
  have hupper : ∀ g' : Fin k → ℝ, l2VecNorm g' ≤ D →
      approxQuad M v t.succ (Fin.snoc hist g') + D ^ 2 * tailDiagSum M v t.succ ≤
        a + dotProduct g' w := by
    intro g' hg'
    have hg'_nn : 0 ≤ l2VecNorm g' := by rw [l2VecNorm_def]; exact norm_nonneg _
    have hD_nn : 0 ≤ D := hg'_nn.trans hg'
    have hsq' : l2VecNorm g' ^ 2 ≤ D ^ 2 := by nlinarith
    have hm := diag_nonneg_of_posSemidef_symMat hM (v t)
    dsimp only [a]
    rw [approxQuad_snoc, tailDiagSum_castSucc]
    nlinarith
  have hdisc : ∀ g' : Fin k → ℝ, l2VecNorm g' ≤ D → 0 ≤ a + dotProduct g' w := by
    intro g' hg'
    have hsn_nn : 0 ≤ approxQuad M v t.succ (Fin.snoc hist g') +
        D ^ 2 * tailDiagSum M v t.succ :=
      add_nonneg (approxQuad_nonneg_of_posSemidef hM v t.succ _)
        (mul_nonneg (sq_nonneg D) (tailDiagSum_nonneg_of_posSemidef hM v t.succ))
    exact hsn_nn.trans (hupper g' hg')
  have hdisc_g := hdisc g hg
  have hstep : approxRelaxation M D v t.succ (Fin.snoc hist g) ≤ Real.sqrt (a + dotProduct g w) :=
    Real.sqrt_le_sqrt (hupper g hg)
  rw [approxHalvedScore_def, hrel_pre, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hneg_g : l2VecNorm (-g) ≤ D := by
      rwa [l2VecNorm_def, WithLp.toLp_neg, norm_neg, ← l2VecNorm_def]
    have hdisc_neg := hdisc (-g) hneg_g
    rw [neg_dotProduct] at hdisc_neg
    have hgw0 : dotProduct g w = 0 := by linarith
    rw [hgw0, add_zero] at hstep
    change -(1 / (2 * Real.sqrt a) * dotProduct g w) +
      approxRelaxation M D v t.succ (Fin.snoc hist g) ≤ Real.sqrt a
    rw [hgw0, mul_zero, neg_zero, zero_add]
    exact hstep
  · have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    set u := dotProduct g w
    have hdiv : Real.sqrt a + u / (2 * Real.sqrt a) = (2 * a + u) / (2 * Real.sqrt a) := by
      field_simp [hsa.ne']; rw [Real.sq_sqrt ha_pos.le]; ring
    have hRHS_nn : 0 ≤ Real.sqrt a + u / (2 * Real.sqrt a) := by
      rw [hdiv]; exact div_nonneg (by linarith) (by positivity)
    have hsq_le : a + u ≤ (Real.sqrt a + u / (2 * Real.sqrt a)) ^ 2 := by
      have hid : (Real.sqrt a + u / (2 * Real.sqrt a)) ^ 2 =
          Real.sqrt a ^ 2 + 2 * Real.sqrt a * (u / (2 * Real.sqrt a)) +
            (u / (2 * Real.sqrt a)) ^ 2 := by ring
      rw [hid, Real.sq_sqrt ha_pos.le,
        show 2 * Real.sqrt a * (u / (2 * Real.sqrt a)) = u by field_simp [hsa.ne']]
      linarith [sq_nonneg (u / (2 * Real.sqrt a))]
    have hsqrt_le : Real.sqrt (a + u) ≤ Real.sqrt a + u / (2 * Real.sqrt a) :=
      Real.sqrt_le_iff.mpr ⟨hRHS_nn, hsq_le⟩
    linarith [show -(1 / (2 * Real.sqrt a) * u) = -(u / (2 * Real.sqrt a)) by ring]

/-- Telescoping bound for any sequence of gradients `grads : Fin n → Fin k → ℝ` with
`‖grads t‖_2 ≤ D` when `symMat M ≽ 0`:
`∑_t (grads t)ᵀ ψ_t ≤ Rel_0(∅; M) - Rel_n(grads; M)`. -/
theorem sum_dotProduct_approxHalvedScore_le {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : (symMat M).PosSemidef) {D : ℝ} (v : Fin n → V)
    (grads : Fin n → Fin k → ℝ) (hgrads : ∀ t, l2VecNorm (grads t) ≤ D) :
    ∑ t : Fin n, dotProduct (grads t) (approxHalvedScore M D v t
        (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)) ≤
      approxRelaxation (k := k) M D v 0 Fin.elim0 -
        approxRelaxation (k := k) M D v (Fin.last n) grads := by
  have hrule := approxHalvedScore_isAdmissibleScoreRule (k := k) (n := n) hM D v
  rw [isAdmissibleScoreRule_iff] at hrule
  have hstep : ∀ (m : ℕ) (hm : m ≤ n),
      ∑ t : Fin m, dotProduct (grads ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)
        (approxHalvedScore M D v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩
          (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_of_lt_of_le t.isLt hm)⟩)) ≤
        approxRelaxation (k := k) M D v 0 Fin.elim0 -
          approxRelaxation M D v ⟨m, Nat.lt_succ_of_le hm⟩
            (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
    intro m; induction m with
    | zero =>
      intro hm
      have helim : (fun j : Fin 0 ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) = Fin.elim0 :=
        funext fun j ↦ Fin.elim0 j
      simp [helim]
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      let hist : Fin tFin.val → Fin k → ℝ :=
        fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
      have hsnoc : Fin.snoc hist (grads tFin) =
          (fun j : Fin (m + 1) ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
        ext j i
        by_cases hj : j.val < m
        · have : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]; rfl
        · have hjm : j.val = m := by omega
          have : j = Fin.last m := Fin.ext hjm
          rw [this, Fin.snoc_last]; simp [tFin]
      have hsc := hrule tFin hist (fun j ↦ hgrads _) (grads tFin) (hgrads tFin)
      have hrel_cast : approxRelaxation M D v tFin.castSucc hist =
          approxRelaxation M D v ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
            (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩) := rfl
      have hrel_succ : approxRelaxation M D v tFin.succ (Fin.snoc hist (grads tFin)) =
          approxRelaxation M D v ⟨m + 1, Nat.lt_succ_of_le hm⟩
            (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
        rw [hsnoc]; rfl
      rw [hrel_cast, hrel_succ] at hsc
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hterm : dotProduct (grads ⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩)
          (approxHalvedScore M D v ⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩
            (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt
              (Nat.lt_of_lt_of_le (Fin.last m).isLt hm)⟩)) =
          dotProduct (grads tFin) (approxHalvedScore M D v tFin hist) := rfl
      rw [hterm]
      linarith
  exact hstep n le_rfl

/-- **Lemma B.5 (existential admissibility)** (`lemma:relaxed-score`, `appendix.tex:695-698`):
for `Kinv ≽ 0` and `λ > 0`, `approxRelaxation (regularizedKernel Kinv lam) D v` is admissible
(`IsAdmissibleRelaxation`). -/
theorem approxRelaxation_isAdmissible_of_posDef {k n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (D : ℝ) (v : Fin n → V) :
    IsAdmissibleRelaxation D Kinv lam v
      (approxRelaxation (k := k) (regularizedKernel Kinv lam) D v) := by
  classical
  have hM := regularizedKernel_posDef hK hlam
  have hsym : symMat (regularizedKernel Kinv lam) = regularizedKernel Kinv lam := by
    refine symMat_of_isSymm (by
      simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq)
  have hrule := approxHalvedScore_isAdmissibleScoreRule (k := k) (n := n)
    (hsym ▸ hM.posSemidef) D v
  rw [isAdmissibleScoreRule_iff] at hrule
  rw [isAdmissibleRelaxation_iff]
  refine ⟨fun t hist hhist ε hε ↦ ⟨approxHalvedScore _ D v t hist, fun g hg ↦
    by linarith [hrule t hist hhist g hg]⟩, fun grads _ F hF ↦ ?_⟩
  rw [approxRelaxation_last]
  have hrel := hF.isRelaxedLabeling hK hlam
  rw [isRelaxedLabeling_def, ← trace_mul_mul_transpose_eq_quadSmoothness] at hrel
  rw [sum_dotProduct_eq_trace_mul_aggGradMatrix_transpose,
    ← trace_mul_mul_transpose_eq_quadSmoothness]
  have hmin := trace_opt_min_le hM (aggGradMatrix grads v) F hrel
  linarith

/-- Recursive score admissibility for `approxRelaxation M D v` with respect to `symMat M`. -/
theorem approxRelaxation_symm_isAdmissibleScoreRule {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : (symMat M).PosSemidef) (D : ℝ) (v : Fin n → V) :
    IsAdmissibleScoreRule D (approxRelaxation (k := k) M D v)
      (approxHalvedScore (k := k) M D v) :=
  approxHalvedScore_isAdmissibleScoreRule hM D v

/-- Counterexample refuting the un-halved score formula `approxPaperLiteralScore` (`main.tex:455`,
`appendix.tex:688`): on `V = Fin 2, k = 2, D = 1`, `M = [[1, 4/5], [4/5, 1]]` (`M ≻ 0`),
`hist 0 = ![1, 0]`, and `g = ![-3/5, 4/5]` (`‖g‖_2 = 1 ≤ D`), the un-halved score yields
`(12/25) √2 + √26 / 5 > √2 = Rel_1(hist)`. -/
theorem counterexample_unhalved_score_not_admissible :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 4 / 5
    let hist : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let g : Fin 2 → ℝ := ![-3 / 5, 4 / 5]
    M.PosDef ∧ (symMat M).PosSemidef ∧ (∀ j, l2VecNorm (hist j) ≤ 1) ∧ l2VecNorm g ≤ 1 ∧
      approxRelaxation M 1 id 1 hist <
        dotProduct g (approxPaperLiteralScore M 1 id 1 hist) +
          approxRelaxation M 1 id 2 (Fin.snoc hist g) := by
  intro M hist g
  have hM_symm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_herm : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hM_pos : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_
    rw [star_trivial]
    have hq : dotProduct x (M *ᵥ x) = (x 0 + 4 / 5 * x 1) ^ 2 + (9 / 25 : ℝ) * x 1 ^ 2 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      rw [hx1]; ring_nf; exact sq_pos_of_ne_zero hx0
    · have : 0 < (9 / 25 : ℝ) * x 1 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + 4 / 5 * x 1)]
  have hsym_psd : (symMat M).PosSemidef := by
    rw [symMat_of_isSymm hM_symm]; exact hM_pos.posSemidef
  have hhist : ∀ j : Fin 1, l2VecNorm (hist j) ≤ 1 := fun _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [← l2VecNorm_def, l2VecNorm_sq, Fin.sum_univ_two]; norm_num
    rw [l2VecNorm_def]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (le_of_eq hsq)
  have hg : l2VecNorm g ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 g‖ ^ 2 = 1 := by
      rw [← l2VecNorm_def, l2VecNorm_sq, Fin.sum_univ_two]; norm_num [g]
    rw [l2VecNorm_def]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (le_of_eq hsq)
  have hG1 : histGradMatrix id (1 : Fin 3) hist = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
    ext i j; rw [histGradMatrix_apply, Finset.sum_filter]
    change (∑ a : Fin 1, _) = _
    rw [Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [hist]
  have hrel1 : approxRelaxation M 1 id 1 hist = Real.sqrt 2 := by
    rw [approxRelaxation_def, approxQuad_def, quadSmoothness_def, tailDiagSum_def]
    have htail1 : (∑ j : Fin 2 with (1 : Fin 3).val ≤ j.val, M (id j) (id j)) = 1 := by
      have hf : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 3).val ≤ j.val) = {1} := by decide
      rw [hf]; simp [M]
    rw [hG1, htail1, symMat_of_isSymm hM_symm]
    simp [M, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  have hrel2 : approxRelaxation M 1 id 2 (Fin.snoc hist g) = Real.sqrt 26 / 5 := by
    rw [approxRelaxation_def, approxQuad_def, quadSmoothness_def, tailDiagSum_def]
    have hG2 : histGradMatrix id (2 : Fin 3) (Fin.snoc hist g) =
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 1 | 0, 1 => -3 / 5 | 1, 0 => 0 | 1, 1 => 4 / 5 := by
      ext i j
      change histGradMatrix id (1 : Fin 2).succ (Fin.snoc hist g) i j = _
      rw [histGradMatrix_snoc,
        show histGradMatrix id (1 : Fin 2).castSucc hist =
          histGradMatrix id (1 : Fin 3) hist from rfl, hG1]
      fin_cases i <;> fin_cases j
      · simp
      · simp [g]
      · simp
      · simp [g]
    have htail2 : (∑ j : Fin 2 with (2 : Fin 3).val ≤ j.val, M (id j) (id j)) = 0 := by
      have hf : (Finset.univ.filter fun j : Fin 2 ↦ (2 : Fin 3).val ≤ j.val) = ∅ := by decide
      rw [hf]; simp
    rw [hG2, htail2, symMat_of_isSymm hM_symm]
    have hq2 : (∑ i : Fin 2, dotProduct
        ((Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℝ) | 0, 1 => -3 / 5 | 1, 0 => 0 | 1, 1 => 4 / 5) i)
        (M *ᵥ (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℝ) | 0, 1 => -3 / 5 | 1, 0 => 0 | 1, 1 => 4 / 5) i)) +
        (1 : ℝ) ^ 2 * 0 = 26 / 25 := by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    rw [hq2, Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hscore : dotProduct g (approxPaperLiteralScore M 1 id 1 hist) =
      (12 / 25 : ℝ) * Real.sqrt 2 := by
    have hrel1' : approxRelaxation M 1 id (1 : Fin 2).castSucc hist = Real.sqrt 2 := hrel1
    rw [approxPaperLiteralScore_def, hrel1']
    have hcol : histGradColRow M id 1 hist = ![8 / 5, 0] := by
      ext i; rw [histGradColRow_def]
      have hG1' : histGradMatrix id (1 : Fin 2).castSucc hist =
          Matrix.of fun r s : Fin 2 ↦ if r = 0 ∧ s = 0 then (1 : ℝ) else 0 := hG1
      rw [hG1']
      fin_cases i <;> simp [M]; norm_num
    rw [hcol, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    simp only [g, dotProduct, Fin.sum_univ_two]
    have hsqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr two_pos),
        mul_comm, Real.mul_self_sqrt (by norm_num)]
    calc -(1 / Real.sqrt 2 * (-3 / 5 * ![8 / 5, 0] 0 + 4 / 5 * ![8 / 5, 0] 1))
        = (24 / 25 : ℝ) * (Real.sqrt 2)⁻¹ := by norm_num; ring
      _ = (12 / 25 : ℝ) * Real.sqrt 2 := by rw [hsqrt2]; ring
  have hineq : Real.sqrt 2 < (12 / 25 : ℝ) * Real.sqrt 2 + Real.sqrt 26 / 5 := by
    have h1 : Real.sqrt 2 < (3 / 2 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have h2 : (5 : ℝ) < Real.sqrt 26 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3 : (13 / 25 : ℝ) * Real.sqrt 2 < 39 / 50 := by nlinarith
    linarith
  refine ⟨hM_pos, hsym_psd, hhist, hg, ?_⟩
  rw [hrel1, hscore, hrel2]
  exact hineq

end Papers.arxiv_2305_16257
