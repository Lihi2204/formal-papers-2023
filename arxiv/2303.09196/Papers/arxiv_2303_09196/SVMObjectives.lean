module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.Cones
public import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Ordered-Risk SVM Objectives and Continuity / Convexity Lemmas

Primal and dual objectives, feasibility predicates, RKHS representer identities, and continuity
and convexity properties for the ordered-risk support vector machine (`app:svm`,
`content-old/appendix/svm.tex`).

## Source correspondence

- `content-old/appendix/svm.tex`, Appendix B (`\label{app:svm}`, lines 1–106):
  - `\label{eq:primal-problem}` (lines 19–24): `svmHingeVec`, `svmPrimalObjReal`, `svmPrimalObj`,
    `svmPrimalObj_eq_coe`, `continuous_svmPrimalObjReal`.
  - `\label{eq:svm-dual-problem}` (lines 28–33): `IsSVMDualFeasible`, `svmSupportSetJ`,
    `svmDualObj`, `svmDualWeight`, `svmDualObj_eq_norm_sq`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Real Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2303_09196

/-! ### SVM primal and dual objectives -/

section SVMDefinitions

variable {H XDom : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H XDom ℝ]

/-- Hinge-loss vector $[1 - Y_i (f(X_i) - b)]_+$ for `i : Fin n` (`eq:primal-problem`). -/
def svmHingeVec {n : ℕ} (X : Fin n → XDom) (Y : Fin n → ℝ) (f : H) (b : ℝ) : Fin n → ℝ :=
  fun i ↦ max (1 - Y i * (f (X i) - b)) 0

/-- Definitional unfolding of `svmHingeVec`. -/
lemma svmHingeVec_apply {n : ℕ} (X : Fin n → XDom) (Y : Fin n → ℝ) (f : H) (b : ℝ) (i : Fin n) :
    svmHingeVec X Y f b i = max (1 - Y i * (f (X i) - b)) 0 :=
  rfl

/-- Real-valued primal objective for the ordered-risk SVM (`eq:primal-problem`):
$\frac{1}{2}\|f\|_{\mathcal{H}}^2 + \lambda \sup_{\mu \in A} \langle \mu, [1 - Y \odot (K f - b)]_+
\rangle$. -/
def svmPrimalObjReal {n : ℕ} (A : Set (Fin n → ℝ)) (X : Fin n → XDom) (Y : Fin n → ℝ) (lam : ℝ)
    (f : H) (b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖f‖ ^ 2 + lam * orderedRiskReal A (svmHingeVec X Y f b)

/-- Definitional unfolding of `svmPrimalObjReal`. -/
lemma svmPrimalObjReal_def {n : ℕ} (A : Set (Fin n → ℝ)) (X : Fin n → XDom) (Y : Fin n → ℝ)
    (lam : ℝ) (f : H) (b : ℝ) :
    svmPrimalObjReal A X Y lam f b =
      (1 / 2 : ℝ) * ‖f‖ ^ 2 + lam * orderedRiskReal A (svmHingeVec X Y f b) :=
  rfl

/-- Extended-real primal objective for the ordered-risk SVM (`eq:primal-problem`). -/
def svmPrimalObj {n : ℕ} (A : Set (Fin n → ℝ)) (X : Fin n → XDom) (Y : Fin n → ℝ) (lam : ℝ)
    (f : H) (b : ℝ) : EReal :=
  (((1 / 2 : ℝ) * ‖f‖ ^ 2 : ℝ) : EReal) + (lam : EReal) * orderedRisk A (svmHingeVec X Y f b)

/-- Definitional unfolding of `svmPrimalObj`. -/
lemma svmPrimalObj_def {n : ℕ} (A : Set (Fin n → ℝ)) (X : Fin n → XDom) (Y : Fin n → ℝ)
    (lam : ℝ) (f : H) (b : ℝ) :
    svmPrimalObj A X Y lam f b =
      (((1 / 2 : ℝ) * ‖f‖ ^ 2 : ℝ) : EReal) + (lam : EReal) * orderedRisk A (svmHingeVec X Y f b) :=
  rfl

/-- On any nonempty ambiguity set `A ⊆ simplex n`, `svmPrimalObj` equals the coercion of
`svmPrimalObjReal`. -/
theorem svmPrimalObj_eq_coe {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) (X : Fin n → XDom) (Y : Fin n → ℝ) (lam : ℝ) (f : H) (b : ℝ) :
    svmPrimalObj A X Y lam f b = (svmPrimalObjReal A X Y lam f b : EReal) := by
  rw [svmPrimalObj, svmPrimalObjReal_def,
    orderedRisk_eq_coe_orderedRiskReal hAne (bddAbove_dotProduct_of_subset_simplex hAsub _),
    ← EReal.coe_mul, ← EReal.coe_add]

/-- Dual feasibility predicate (`eq:svm-dual-problem`): $\alpha \ge 0$, $\beta \ge 0$,
$\sum_i \alpha_i Y_i = 0$, and $(\alpha + \beta) / \lambda \in A$. -/
def IsSVMDualFeasible {n : ℕ} (A : Set (Fin n → ℝ)) (Y : Fin n → ℝ) (lam : ℝ)
    (α β : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∑ i : Fin n, α i * Y i = 0) ∧
    (fun i ↦ (α i + β i) / lam) ∈ A

/-- Definitional unfolding of `IsSVMDualFeasible`. -/
lemma isSVMDualFeasible_iff {n : ℕ} {A : Set (Fin n → ℝ)} {Y : Fin n → ℝ} {lam : ℝ}
    {α β : Fin n → ℝ} :
    IsSVMDualFeasible A Y lam α β ↔
      (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∑ i : Fin n, α i * Y i = 0) ∧
        (fun i ↦ (α i + β i) / lam) ∈ A :=
  Iff.rfl

/-- Support-vector index set $\mathcal{J} = \{j \in [n] \colon \alpha_j > 0,\, \beta_j > 0\}$
(`prop:svm-reformulation`). -/
def svmSupportSetJ {n : ℕ} (α β : Fin n → ℝ) : Set (Fin n) :=
  {j | 0 < α j ∧ 0 < β j}

/-- Membership characterization of `svmSupportSetJ`. -/
@[simp]
lemma mem_svmSupportSetJ_iff {n : ℕ} {α β : Fin n → ℝ} {j : Fin n} :
    j ∈ svmSupportSetJ α β ↔ 0 < α j ∧ 0 < β j :=
  Iff.rfl

variable [CompleteSpace H]

variable (H) in
/-- Dual quadratic objective (`eq:svm-dual-problem`):
$\sum_{i=1}^n \alpha_i - \frac{1}{2} \sum_{i,j=1}^n \alpha_i \alpha_j Y_i Y_j \kappa(X_i, X_j)$.
-/
def svmDualObj {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, α i) -
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, α i * α j * Y i * Y j * RKHS.kernel H (X i) (X j) 1

/-- Definitional unfolding of `svmDualObj`. -/
lemma svmDualObj_def {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) :
    svmDualObj H X Y α = (∑ i : Fin n, α i) -
      (1 / 2 : ℝ) *
        ∑ i : Fin n, ∑ j : Fin n, α i * α j * Y i * Y j * RKHS.kernel H (X i) (X j) 1 :=
  rfl

variable (H) in
/-- Representer RKHS function $f^\star = \sum_{i=1}^n \alpha_i Y_i \kappa(X_i, \cdot)$
(`prop:svm-reformulation`). -/
def svmDualWeight {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) : H :=
  ∑ i : Fin n, (α i * Y i) • RKHS.kerFun H (X i) (1 : ℝ)

/-- Definitional unfolding of `svmDualWeight`. -/
lemma svmDualWeight_def {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) :
    svmDualWeight H X Y α = ∑ i : Fin n, (α i * Y i) • RKHS.kerFun H (X i) (1 : ℝ) :=
  rfl

/-- Inner product against the representer weight `svmDualWeight H X Y α`. -/
lemma inner_svmDualWeight {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) (f : H) :
    ⟪f, svmDualWeight H X Y α⟫_ℝ = ∑ i : Fin n, α i * Y i * f (X i) := by
  simp only [svmDualWeight, inner_sum, real_inner_smul_right, RKHS.inner_kerFun]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ⟪f (X i), (1 : ℝ)⟫_ℝ = f (X i) := by simp
  rw [h1]

/-- Symmetry of the scalar kernel diagonal evaluation `RKHS.kernel H x y 1`. -/
lemma kernel_apply_one_comm (x y : XDom) :
    RKHS.kernel H x y (1 : ℝ) = RKHS.kernel H y x (1 : ℝ) := by
  have h1 : RKHS.kernel H x y (1 : ℝ) = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
      RKHS.kernel_inner H x y (1 : ℝ) (1 : ℝ)
  have h2 : RKHS.kernel H y x (1 : ℝ) = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
      RKHS.kernel_inner H y x (1 : ℝ) (1 : ℝ)
  rw [h1, h2, real_inner_comm]

/-- Point evaluation of the representer weight `svmDualWeight H X Y α`. -/
lemma svmDualWeight_apply {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) (z : XDom) :
    svmDualWeight H X Y α z = ∑ i : Fin n, α i * Y i * RKHS.kernel H (X i) z (1 : ℝ) := by
  have hz : svmDualWeight H X Y α z = ⟪svmDualWeight H X Y α, RKHS.kerFun H z 1⟫_ℝ := by
    simp [RKHS.inner_kerFun]
  rw [hz, svmDualWeight, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, RKHS.inner_kerFun, RKHS.kerFun_apply]
  have h1 : ⟪RKHS.kernel H z (X i) 1, (1 : ℝ)⟫_ℝ = RKHS.kernel H z (X i) 1 := by simp
  rw [h1, kernel_apply_one_comm]

/-- Squared-norm identity for `svmDualObj` (`svm.tex`, lines 68 and 100). -/
theorem svmDualObj_eq_norm_sq {n : ℕ} (X : Fin n → XDom) (Y α : Fin n → ℝ) :
    svmDualObj H X Y α = (∑ i : Fin n, α i) - (1 / 2 : ℝ) * ‖svmDualWeight H X Y α‖ ^ 2 := by
  rw [svmDualObj, ← real_inner_self_eq_norm_sq, inner_svmDualWeight]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [svmDualWeight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernel_apply_one_comm (X i) (X j)]
  ring

end SVMDefinitions

/-! ### Convexity and continuity of ordered risk and SVM primal objective -/

section SVMObjectiveProperties

variable {H XDom : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H XDom ℝ]

/-- Convexity of the epigraph `{(u, r) : H × ℝ | (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ r}`. -/
lemma convex_epigraph_half_norm_sq :
    Convex ℝ {p : H × ℝ | (1 / 2 : ℝ) * ‖p.1‖ ^ 2 ≤ p.2} := by
  rintro ⟨u, r⟩ hr ⟨v, s⟩ hs a b ha hb hab
  have h1 : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ r := hr
  have h2 : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ s := hs
  change (1 / 2 : ℝ) * ‖a • u + b • v‖ ^ 2 ≤ a * r + b * s
  have hquad : a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2) -
      (1 / 2 : ℝ) * ‖a • u + b • v‖ ^ 2 = (1 / 2 : ℝ) * (a * b) * ‖u - v‖ ^ 2 := by
    have hsum : ‖a • u + b • v‖ ^ 2 =
        a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (a • u + b • v), ← real_inner_self_eq_norm_sq u,
        ← real_inner_self_eq_norm_sq v]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v u]
      ring
    have hdiff : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (u - v), ← real_inner_self_eq_norm_sq u,
        ← real_inner_self_eq_norm_sq v]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm v u]
      ring
    have ha1 : a - a ^ 2 = a * b := by
      calc a - a ^ 2 = a * (1 - a) := by ring
        _ = a * b := by rw [← hab]; ring
    have hb1 : b - b ^ 2 = a * b := by
      calc b - b ^ 2 = b * (1 - b) := by ring
        _ = a * b := by rw [← hab]; ring
    rw [hsum, hdiff]
    calc a * ((1 / 2 : ℝ) * ‖u‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖v‖ ^ 2) -
          (1 / 2 : ℝ) * (a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2)
        = (1 / 2 : ℝ) * (a - a ^ 2) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * (b - b ^ 2) * ‖v‖ ^ 2 -
            a * b * ⟪u, v⟫_ℝ := by ring
      _ = (1 / 2 : ℝ) * (a * b) * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
            rw [ha1, hb1]; ring
  have hdiff : 0 ≤ (1 / 2 : ℝ) * (a * b) * ‖u - v‖ ^ 2 := by positivity
  nlinarith

/-- Monotonicity of `orderedRiskReal A` when `A ⊆ simplex n`. -/
lemma orderedRiskReal_mono {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) {x y : Fin n → ℝ} (hxy : ∀ i, x i ≤ y i) :
    orderedRiskReal A x ≤ orderedRiskReal A y := by
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hdot : μ ⬝ᵥ x ≤ μ ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxy i) ((mem_simplex_iff.mp (hAsub hμ)).1 i)
  exact hdot.trans (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub y) ⟨μ, hμ, rfl⟩)

/-- Nonnegativity of `orderedRiskReal A s` for coordinatewise nonnegative `s` and
`A ⊆ simplex n`. -/
lemma orderedRiskReal_nonneg_of_nonneg {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) {s : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ orderedRiskReal A s := by
  obtain ⟨μ₀, hμ₀⟩ := hAne
  have h0 : 0 ≤ μ₀ ⬝ᵥ s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg ((mem_simplex_iff.mp (hAsub hμ₀)).1 i) (hs i)
  exact h0.trans (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub s) ⟨μ₀, hμ₀, rfl⟩)

/-- Convexity of `orderedRiskReal A` on `Set.univ` when `A ⊆ simplex n` is nonempty. -/
lemma convexOn_orderedRiskReal {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) : ConvexOn ℝ Set.univ (orderedRiskReal A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hx : μ ⬝ᵥ x ≤ orderedRiskReal A x :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub x) ⟨μ, hμ, rfl⟩
  have hy : μ ⬝ᵥ y ≤ orderedRiskReal A y :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub y) ⟨μ, hμ, rfl⟩
  change μ ⬝ᵥ (a • x + b • y) ≤ a • orderedRiskReal A x + b • orderedRiskReal A y
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Positive homogeneity of `orderedRiskReal A` for `0 ≤ c` when `A ⊆ simplex n` is nonempty. -/
lemma orderedRiskReal_smul_nonneg {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) {c : ℝ} (hc : 0 ≤ c) (s : Fin n → ℝ) :
    orderedRiskReal A (c • s) = c * orderedRiskReal A s := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [orderedRiskReal_def, hAne.image_const]
  · apply le_antisymm
    · refine csSup_le (hAne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      dsimp only
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub s) ⟨μ, hμ, rfl⟩) hc_pos.le
    · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hc_pos), inv_mul_cancel_left₀ hc_pos.ne']
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      dsimp only
      have hdot : μ ⬝ᵥ s = c⁻¹ * (μ ⬝ᵥ (c • s)) := by
        rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hc_pos.ne']
      rw [hdot]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub (c • s)) ⟨μ, hμ, rfl⟩)
        (inv_pos.mpr hc_pos).le

/-- Continuity of `orderedRiskReal A` when `A ⊆ simplex n` is nonempty. -/
lemma continuous_orderedRiskReal {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) : Continuous (orderedRiskReal A) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / (n + 1 : ℝ), div_pos hε (by positivity), fun t hst ↦ ?_⟩
  have hbound : ∀ u v : Fin n → ℝ, dist u v < ε / (n + 1 : ℝ) →
      orderedRiskReal A u - orderedRiskReal A v ≤ (n : ℝ) * (ε / (n + 1 : ℝ)) := fun u v huv ↦ by
    have hpt : ∀ μ ∈ A, μ ⬝ᵥ u ≤ μ ⬝ᵥ v + (n : ℝ) * (ε / (n + 1 : ℝ)) := fun μ hμ ↦ by
      have hdiff : μ ⬝ᵥ u - μ ⬝ᵥ v ≤ ∑ _ : Fin n, 1 * (ε / (n + 1 : ℝ)) := by
        rw [← dotProduct_sub]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hμi := mem_Icc_of_mem_simplex (hAsub hμ) i
        have hdi : |u i - v i| < ε / (n + 1 : ℝ) := by
          have := (dist_pi_lt_iff (div_pos hε (by positivity))).mp huv i
          simpa [Real.dist_eq] using this
        calc μ i * (u i - v i) ≤ μ i * |u i - v i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hμi.1
          _ ≤ 1 * (ε / (n + 1 : ℝ)) :=
              mul_le_mul hμi.2 hdi.le (abs_nonneg _) zero_le_one
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_mul] at hdiff
      linarith
    have hsup : orderedRiskReal A u ≤ orderedRiskReal A v + (n : ℝ) * (ε / (n + 1 : ℝ)) := by
      refine csSup_le (hAne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      have hle : μ ⬝ᵥ v ≤ orderedRiskReal A v :=
        le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub v) ⟨μ, hμ, rfl⟩
      exact (hpt μ hμ).trans (add_le_add hle le_rfl)
    linarith
  have h1 := hbound t s hst
  have h2 := hbound s t (dist_comm s t ▸ hst)
  have hlt : (n : ℝ) * (ε / (n + 1 : ℝ)) < ε := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (n : ℝ) * (ε / (n + 1 : ℝ)) = ((n : ℝ) / ((n : ℝ) + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) hε
      _ = ε := one_mul ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the real-valued SVM primal objective `p ↦ svmPrimalObjReal A X Y lam p.1 p.2`. -/
lemma continuous_svmPrimalObjReal {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAsub : A ⊆ simplex n) (X : Fin n → XDom) (Y : Fin n → ℝ) (lam : ℝ) :
    Continuous (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) := by
  have hhinge : Continuous (fun p : H × ℝ ↦ svmHingeVec X Y p.1 p.2) := by
    refine continuous_pi fun i ↦ Continuous.max ?_ continuous_const
    have heval : Continuous (fun p : H × ℝ ↦ p.1 (X i)) :=
      (RKHS.continuous_eval_const (X i)).comp continuous_fst
    exact continuous_const.sub (continuous_const.mul (heval.sub continuous_snd))
  have h1 : Continuous (fun p : H × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) :=
    continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2)
  have h2 : Continuous (fun p : H × ℝ ↦ lam * orderedRiskReal A (svmHingeVec X Y p.1 p.2)) :=
    continuous_const.mul ((continuous_orderedRiskReal hAne hAsub).comp hhinge)
  exact h1.add h2

end SVMObjectiveProperties

end Papers.arxiv_2303_09196
