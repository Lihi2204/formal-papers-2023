module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.CoinModels
public import Papers.arxiv_2309_01928.PitowskyApprox
public import Papers.arxiv_2309_01928.StatePolytope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quantum Representation, Spectral Decomposition, and Theorem 9 Erratum (`arXiv:2309.01928v3`)

This module formalizes Section 6 (Theorems 9, 10, 11, and the functional-relabeling corollary) of
László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum
Mechanics* (`arXiv:2309.01928v3`):

1. **Canonical representation space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ and outcome subspaces**:
   `coordSubspace`, `outcomeSubspace`, `outcomeSubspace_orthogonal` (equation (71)),
   `iSup_outcomeSubspace_eq_top` (equation (72)), `biInf_outcomeSubspace_eq_coordSubspace`.
2. **Theorem 9**: exact and $\varepsilon$-approximate quantum trace
   representation on $\nu^*(M, S)$ (`exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope`,
   `exists_unitVec_quantumTrace_approx_of_mem_vertexHullPolytope`,
   `quantumRepresentation_vertexHullPolytope`), and on all of $\varphi(M, S)$ when
   $\mathfrak{P} = \emptyset$
   (`exists_unitVec_quantumTrace_eq_of_mem_phiPolytope_of_possibleMeas_empty`).
3. **Theorem 9 boundary erratum (`\label{Theorem:Main}` when $\mathfrak{P} \ne \emptyset$)**:
   `errata_theorem_main_fractionalPhiVertex_not_approx`,
   `errata_theorem_main_not_exists_hilbert_rep`, and `errata_theorem_main_euclidean_not_approx`,
   showing that for `twoMeasTwoOutcomeSetup` and `fractionalPhiVertex ∈ phiPolytope`, no real or
   complex Hilbert space (finite- or infinite-dimensional) and no orthogonal outcome subspaces can
   $\varepsilon$-approximate `fractionalPhiVertex` for any $\varepsilon \le 1/6$.
4. **Theorems 10 & 11 and functional relabeling**:
   `observableOp`, `observableOp_isSymmetric`, `expectedVal_eq_quantumTrace_observableOp`,
   `exists_unitVec_expectedVal_eq_quantumTrace_observableOp`,
   `eigenspace_observableOp_eq_outcomeSubspace`, `eigenvalues_observableOp_eq_range`,
   `OutcomeLabeling.relabel`, and `expectedVal_relabel_eq_quantumTrace_observableOp`.

## Formalization Notes

* When $\mathfrak{P} \ne \emptyset$, Theorem 9 cannot hold on all of
  $\varphi(M, S)$: see `errata_theorem_main_fractionalPhiVertex_not_approx` and
  `README.md#formalization-notes`. The
  repaired theorem holds exactly on $\nu^*(M, S) = \mathrm{conv}(\mathrm{binaryVertices}(S))$,
  which coincides with $\varphi(M, S)$ whenever $\mathfrak{P} = \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

namespace OperationalSetup

/-! ### 1. Canonical Hilbert Space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ and Outcome Subspaces -/

/-- The coordinate subspace of $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ supported on deterministic
choice functions satisfying a predicate $P$. -/
def coordSubspace (S : OperationalSetup) (P : S.ChoiceIdx → Prop) :
    Submodule ℝ (EuclideanSpace ℝ S.ChoiceIdx) where
  carrier := { ψ | ∀ c : S.ChoiceIdx, ¬ P c → ψ c = 0 }
  add_mem' {u v} hu hv c hc := by simp [hu c hc, hv c hc]
  zero_mem' _ _ := rfl
  smul_mem' a {u} hu c hc := by simp [hu c hc]

@[simp, grind =]
lemma mem_coordSubspace_iff {S : OperationalSetup} {P : S.ChoiceIdx → Prop}
    {ψ : EuclideanSpace ℝ S.ChoiceIdx} :
    ψ ∈ S.coordSubspace P ↔ ∀ c : S.ChoiceIdx, ¬ P c → ψ c = 0 := Iff.rfl

lemma starProjection_coordSubspace_apply {S : OperationalSetup} (P : S.ChoiceIdx → Prop)
    [DecidablePred P] (ψ : EuclideanSpace ℝ S.ChoiceIdx) :
    (S.coordSubspace P).starProjection ψ =
      WithLp.toLp 2 (fun c ↦ if P c then ψ c else 0) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ (fun w hw ↦ ?_)
  · intro c hc; change (if P c then ψ c else 0) = 0; simp [hc]
  · rw [euclidean_inner_eq]
    refine Finset.sum_eq_zero (fun c _ ↦ ?_)
    change (ψ c - (if P c then ψ c else 0)) * w c = 0
    by_cases hPc : P c
    · simp [hPc]
    · rw [hw c hPc, mul_zero]

lemma quantumTrace_coordSubspace {S : OperationalSetup} (P : S.ChoiceIdx → Prop)
    [DecidablePred P] (Ψ : EuclideanSpace ℝ S.ChoiceIdx) :
    quantumTrace Ψ (subspaceProjOp (S.coordSubspace P)) =
      ∑ c : S.ChoiceIdx with P c, (Ψ c) ^ 2 := by
  rw [quantumTrace_subspaceProjOp_eq_inner, starProjection_coordSubspace_apply,
    euclidean_inner_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  change Ψ c * (if P c then Ψ c else 0) = if P c then (Ψ c) ^ 2 else 0
  split_ifs <;> ring

/-- The closed subspace $E_i^r \subseteq \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ representing the
outcome $x = (r, i) \in I^M$, consisting of all vectors supported on choice functions $c$ with
$c(r) = i$. -/
def outcomeSubspace (S : OperationalSetup) (x : S.OutcomeIdx) :
    Submodule ℝ (EuclideanSpace ℝ S.ChoiceIdx) :=
  S.coordSubspace (fun c ↦ x.2 = c x.1)

lemma outcomeSubspace_def (S : OperationalSetup) (x : S.OutcomeIdx) :
    S.outcomeSubspace x = S.coordSubspace (fun c ↦ x.2 = c x.1) := rfl

@[simp, grind =]
lemma mem_outcomeSubspace_iff {S : OperationalSetup} {x : S.OutcomeIdx}
    {ψ : EuclideanSpace ℝ S.ChoiceIdx} :
    ψ ∈ S.outcomeSubspace x ↔ ∀ c : S.ChoiceIdx, x.2 ≠ c x.1 → ψ c = 0 := Iff.rfl

lemma starProjection_outcomeSubspace_apply {S : OperationalSetup} (x : S.OutcomeIdx)
    (ψ : EuclideanSpace ℝ S.ChoiceIdx) (c : S.ChoiceIdx) :
    (S.outcomeSubspace x).starProjection ψ c = if x.2 = c x.1 then ψ c else 0 := by
  rw [outcomeSubspace_def, starProjection_coordSubspace_apply]

lemma quantumTrace_outcomeSubspace {S : OperationalSetup}
    (Ψ : EuclideanSpace ℝ S.ChoiceIdx) (x : S.OutcomeIdx) :
    quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) =
      ∑ c : S.ChoiceIdx with x.2 = c x.1, (Ψ c) ^ 2 :=
  quantumTrace_coordSubspace (fun c ↦ x.2 = c x.1) Ψ

/-- Distinct outcome subspaces $E_i^r$ and $E_j^r$ ($i \ne j$) of the same measurement $r$ are
orthogonal (Theorem 9, equation (71) `\label{eq:orthogonal}`). -/
theorem outcomeSubspace_orthogonal {S : OperationalSetup} {r : Fin S.numMeas}
    {i j : Fin (S.numOutcomes r)} (hij : i ≠ j) :
    S.outcomeSubspace ⟨r, i⟩ ⟂ S.outcomeSubspace ⟨r, j⟩ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [euclidean_inner_eq]
  refine Finset.sum_eq_zero (fun c _ ↦ ?_)
  by_cases hci : i = c r
  · rw [hv c (fun h : j = c r ↦ hij (hci.trans h.symm)), mul_zero]
  · rw [hu c hci, zero_mul]

/-- The outcome subspaces $\{E_i^r\}_{1 \le i \le m_r}$ of any measurement $r$ span the entire
representation Hilbert space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ (Theorem 9, equation (72)
`\label{eq:kiadja}`). -/
theorem iSup_outcomeSubspace_eq_top (S : OperationalSetup) (r : Fin S.numMeas) :
    (⨆ i : Fin (S.numOutcomes r), S.outcomeSubspace ⟨r, i⟩) = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  have hdecomp :
      ψ = ∑ i : Fin (S.numOutcomes r), (S.outcomeSubspace ⟨r, i⟩).starProjection ψ := by
    ext c; rw [euclidean_sum_apply]; simp [starProjection_outcomeSubspace_apply]
  rw [hdecomp]
  refine Submodule.sum_mem _ (fun i _ ↦ ?_)
  exact le_iSup (fun i : Fin (S.numOutcomes r) ↦ S.outcomeSubspace ⟨r, i⟩) i
    ((S.outcomeSubspace ⟨r, i⟩).starProjection_apply_mem ψ)

/-- The intersection $\bigwedge_{x \in s} E_x$ of outcome subspaces over a finite set
$s \subseteq I^M$ is the coordinate subspace supported on choice functions $c$ satisfying
$x_2 = c(x_1)$ for all $x \in s$. -/
theorem biInf_outcomeSubspace_eq_coordSubspace (S : OperationalSetup)
    (s : Finset S.OutcomeIdx) :
    (⨅ x ∈ s, S.outcomeSubspace x) = S.coordSubspace (fun c ↦ ∀ x ∈ s, x.2 = c x.1) := by
  ext ψ
  simp only [Submodule.mem_iInf, mem_outcomeSubspace_iff, mem_coordSubspace_iff]
  constructor
  · intro h c hnot; push Not at hnot; rcases hnot with ⟨x, hxs, hcx⟩; exact h x hxs c hcx
  · intro h x hxs c hcx; exact h c (fun hall ↦ hcx (hall x hxs))

lemma quantumTrace_biInf_outcomeSubspace {S : OperationalSetup}
    (Ψ : EuclideanSpace ℝ S.ChoiceIdx) (s : Finset S.OutcomeIdx) :
    quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s, S.outcomeSubspace x)) =
      ∑ c : S.ChoiceIdx with ∀ x ∈ s, x.2 = c x.1, (Ψ c) ^ 2 := by
  rw [S.biInf_outcomeSubspace_eq_coordSubspace s]
  exact quantumTrace_coordSubspace (fun c ↦ ∀ x ∈ s, x.2 = c x.1) Ψ

/-! ### 2. Section 6, Theorem 9: Repaired Quantum Representation -/

/-- Every vector $\vec{Z} \in \nu^*(M, S)$ (`vertexHullPolytope`) is a convex combination of the
canonical choice vertices `S.binaryVertexOfChoice c` ($c \in \mathrm{ChoiceIdx}(S)$). -/
theorem exists_weights_of_mem_vertexHullPolytope {S : OperationalSetup} {Z : S.StateVec}
    (hZ : Z ∈ S.vertexHullPolytope) :
    ∃ lam : S.ChoiceIdx → ℝ,
      (∀ c : S.ChoiceIdx, 0 ≤ lam c) ∧
      (∑ c : S.ChoiceIdx, lam c = 1) ∧
      Z = ∑ c : S.ChoiceIdx, lam c • S.binaryVertexOfChoice c := by
  rw [mem_vertexHullPolytope_iff, S.binaryVertices_eq_range_binaryVertexOfChoice] at hZ
  let C : Set S.StateVec :=
    { v | ∃ lam : S.ChoiceIdx → ℝ,
      (∀ c : S.ChoiceIdx, 0 ≤ lam c) ∧
      (∑ c : S.ChoiceIdx, lam c = 1) ∧
      v = ∑ c : S.ChoiceIdx, lam c • S.binaryVertexOfChoice c }
  suffices hmem : Z ∈ C from hmem
  refine convexHull_min ?_ ?_ hZ
  · rintro _ ⟨c₀, rfl⟩
    refine ⟨fun c ↦ if c = c₀ then 1 else 0, ?_, by simp, by simp⟩
    intro c; dsimp; split_ifs <;> norm_num
  · intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    rcases hu₁ with ⟨lam₁, hnonneg₁, hsum₁, rfl⟩
    rcases hu₂ with ⟨lam₂, hnonneg₂, hsum₂, rfl⟩
    refine ⟨fun c ↦ a * lam₁ c + b * lam₂ c, ?_, ?_, ?_⟩
    · intro c; have h1 := hnonneg₁ c; have h2 := hnonneg₂ c; positivity
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum₁, hsum₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- **Theorem 9 (`\label{Theorem:Main}`, exact representation on $\nu^*(M, S)$)**:
For every state vector $\vec{Z} \in \nu^*(M, S)$ (`vertexHullPolytope`), there exists a unit vector
$\Psi_{\vec{Z}} \in \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ ($\|\Psi_{\vec{Z}}\| = 1$) such that the
quantum trace formula reproduces every single-outcome coordinate $Z_i^r$ and every possible
conjunction coordinate $Z_s$ ($s \in S$) with exact equality. -/
theorem exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope {S : OperationalSetup}
    {Z : S.StateVec} (hZ : Z ∈ S.vertexHullPolytope) :
    ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) = Z (Sum.inl x)) ∧
      (∀ s : S.possibleOutcomeConj,
        quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) = Z (Sum.inr s)) := by
  rcases exists_weights_of_mem_vertexHullPolytope hZ with ⟨lam, hlam_nonneg, hlam_sum, hZ_eq⟩
  let Ψ : EuclideanSpace ℝ S.ChoiceIdx := WithLp.toLp 2 (fun c ↦ Real.sqrt (lam c))
  have hΨ_sq : ∀ c : S.ChoiceIdx, (Ψ c) ^ 2 = lam c :=
    fun c ↦ Real.sq_sqrt (hlam_nonneg c)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · have hnorm_sq : ‖Ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [hΨ_sq]; exact hlam_sum
    nlinarith [norm_nonneg Ψ]
  · intro ⟨r, i⟩
    rw [quantumTrace_outcomeSubspace, hZ_eq, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    simp only [hΨ_sq, Pi.smul_apply, smul_eq_mul, binaryVertexOfChoice_inl, mul_ite, mul_one,
      mul_zero]
  · intro s
    rw [quantumTrace_biInf_outcomeSubspace, hZ_eq, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    simp only [hΨ_sq, Pi.smul_apply, smul_eq_mul, binaryVertexOfChoice_inr, mul_ite, mul_one,
      mul_zero]

/-- **Theorem 9 (`\label{Theorem:Main}`, $\varepsilon$-approximation form on $\nu^*(M, S)$)**:
For every $\vec{Z} \in \nu^*(M, S)$ and every $\varepsilon > 0$, there exists a unit vector
$\Psi_{\vec{Z}} \in \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ reproducing all single-outcome and
conjunction probabilities within $\varepsilon$ (equations (69)–(70)). -/
theorem exists_unitVec_quantumTrace_approx_of_mem_vertexHullPolytope {S : OperationalSetup}
    {Z : S.StateVec} (hZ : Z ∈ S.vertexHullPolytope) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        |quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) - Z (Sum.inl x)| < ε) ∧
      (∀ s : S.possibleOutcomeConj,
        |quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) -
          Z (Sum.inr s)| < ε) := by
  rcases exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope hZ with ⟨Ψ, hnorm, h1, h2⟩
  exact ⟨Ψ, hnorm, fun x ↦ by simpa [h1 x] using hε, fun s ↦ by simpa [h2 s] using hε⟩

/-- Bundled **Theorem 9 on $\nu^*(M, S)$**: pairwise orthogonality (71),
completeness (72), and exact quantum trace representation for every state $\vec{Z} \in \nu^*(M, S)$.
-/
theorem quantumRepresentation_vertexHullPolytope (S : OperationalSetup) :
    (∀ {r : Fin S.numMeas} {i j : Fin (S.numOutcomes r)}, i ≠ j →
      S.outcomeSubspace ⟨r, i⟩ ⟂ S.outcomeSubspace ⟨r, j⟩) ∧
    (∀ r : Fin S.numMeas,
      (⨆ i : Fin (S.numOutcomes r), S.outcomeSubspace ⟨r, i⟩) = ⊤) ∧
    (∀ {Z : S.StateVec}, Z ∈ S.vertexHullPolytope →
      ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx, ‖Ψ‖ = 1 ∧
        (∀ x : S.OutcomeIdx,
          quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) = Z (Sum.inl x)) ∧
        (∀ s : S.possibleOutcomeConj,
          quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) = Z (Sum.inr s))) :=
  ⟨fun hij ↦ S.outcomeSubspace_orthogonal hij, S.iSup_outcomeSubspace_eq_top,
    fun hZ ↦ S.exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope hZ⟩

/-- **Theorem 9 (`\label{Theorem:Main}` when $\mathfrak{P} = \emptyset$)**: whenever no two
measurements are simultaneously possible, $\varphi(M, S) = \nu^*(M, S)$ and the exact quantum
representation on $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ holds for every $\vec{Z} \in \varphi(M, S)$.
-/
theorem exists_unitVec_quantumTrace_eq_of_mem_phiPolytope_of_possibleMeas_empty
    {S : OperationalSetup} (hP : S.possibleMeas = ∅) {Z : S.StateVec} (hZ : Z ∈ S.phiPolytope) :
    ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) = Z (Sum.inl x)) ∧
      (∀ s : S.possibleOutcomeConj,
        quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) = Z (Sum.inr s)) := by
  rw [S.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty hP] at hZ
  exact S.exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope hZ

/-- $\varepsilon$-approximation form of Theorem 9 on all of $\varphi(M, S)$ when
$\mathfrak{P} = \emptyset$. -/
theorem exists_unitVec_quantumTrace_approx_of_mem_phiPolytope_of_possibleMeas_empty
    {S : OperationalSetup} (hP : S.possibleMeas = ∅) {Z : S.StateVec} (hZ : Z ∈ S.phiPolytope)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        |quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) - Z (Sum.inl x)| < ε) ∧
      (∀ s : S.possibleOutcomeConj,
        |quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) -
          Z (Sum.inr s)| < ε) := by
  rw [S.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty hP] at hZ
  exact S.exists_unitVec_quantumTrace_approx_of_mem_vertexHullPolytope hZ hε

/-! ### 3. Section 6, Theorems 10 & 11: Observable Operators and Spectral Decomposition -/

/-- The observable operator $A_r = \sum_{i=1}^{m_r} \alpha_i^r E_i^r$ associated with an outcome
labeling $L$ of the $r$-th measurement (equation (89) `\label{eq:spektral}`). -/
noncomputable def observableOp {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) :
    EuclideanSpace ℝ S.ChoiceIdx →ₗ[ℝ] EuclideanSpace ℝ S.ChoiceIdx :=
  ∑ i : Fin (S.numOutcomes r), L.val i • subspaceProjOp (S.outcomeSubspace ⟨r, i⟩)

lemma observableOp_def {S : OperationalSetup} {r : Fin S.numMeas} (L : S.OutcomeLabeling r) :
    observableOp L =
      ∑ i : Fin (S.numOutcomes r), L.val i • subspaceProjOp (S.outcomeSubspace ⟨r, i⟩) := rfl

@[simp, grind =]
lemma observableOp_apply {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (ψ : EuclideanSpace ℝ S.ChoiceIdx) (c : S.ChoiceIdx) :
    observableOp L ψ c = L.val (c r) * ψ c := by
  rw [observableOp_def, LinearMap.sum_apply, euclidean_sum_apply]
  have hsum :
      (∑ i : Fin (S.numOutcomes r),
        (L.val i • subspaceProjOp (S.outcomeSubspace ⟨r, i⟩)) ψ c) =
        ∑ i : Fin (S.numOutcomes r), if i = c r then L.val i * ψ c else 0 := by
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp [subspaceProjOp_apply, starProjection_outcomeSubspace_apply, mul_ite]
  rw [hsum]; simp

/-- The observable operator $A_r$ is self-adjoint (symmetric) on the representation Hilbert space
$\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$. -/
theorem observableOp_isSymmetric {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) : (observableOp L).IsSymmetric := by
  intro u v
  rw [euclidean_inner_eq, euclidean_inner_eq]
  refine Finset.sum_congr rfl (fun c _ ↦ ?_)
  simp only [observableOp_apply]; ring

/-- **Theorem 10 (`\label{trace}`, equation (88) `\label{eq:mean-trA}`)**:
For any state vector $\Psi \in \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ reproducing the single-outcome
probabilities of $\vec{Z}$ for measurement $r$, the expected value
$\langle \alpha_r \rangle_{\vec{Z}}$ coincides with the quantum trace $\mathrm{tr}(P_\Psi A_r)$. -/
theorem expectedVal_eq_quantumTrace_observableOp {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (Z : S.StateVec) (Ψ : EuclideanSpace ℝ S.ChoiceIdx)
    (hΨ : ∀ i : Fin (S.numOutcomes r),
      quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace ⟨r, i⟩)) = Z (Sum.inl ⟨r, i⟩)) :
    L.expectedVal Z = quantumTrace Ψ (observableOp L) := by
  rw [OutcomeLabeling.expectedVal_def, quantumTrace_eq_inner, observableOp_def,
    LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [LinearMap.smul_apply, real_inner_smul_right, ← quantumTrace_eq_inner, hΨ i]

/-- **Theorem 10 (`\label{trace}` on $\nu^*(M, S)$)**:
For every state $\vec{Z} \in \nu^*(M, S)$, there exists a unit state vector
$\Psi_{\vec{Z}} \in \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ such that for every measurement $r$ and
every outcome labeling $L$ of $r$, $\langle \alpha_r \rangle_{\vec{Z}} =
\mathrm{tr}(P_{\Psi_{\vec{Z}}} A_r)$. -/
theorem exists_unitVec_expectedVal_eq_quantumTrace_observableOp {S : OperationalSetup}
    {Z : S.StateVec} (hZ : Z ∈ S.vertexHullPolytope) :
    ∃ Ψ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ‖ = 1 ∧
      ∀ (r : Fin S.numMeas) (L : S.OutcomeLabeling r),
        L.expectedVal Z = quantumTrace Ψ (observableOp L) := by
  rcases exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope hZ with ⟨Ψ, hnorm, h1, _⟩
  exact ⟨Ψ, hnorm, fun r L ↦ expectedVal_eq_quantumTrace_observableOp L Z Ψ (fun i ↦ h1 ⟨r, i⟩)⟩

/-- **Theorem 11 (`\label{spectral}`, eigenspace characterization)**:
For each outcome $i$ of measurement $r$, the eigenspace of $A_r$ for the eigenvalue $\alpha_i^r$ is
precisely the outcome subspace $E_i^r$. -/
theorem eigenspace_observableOp_eq_outcomeSubspace {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (i : Fin (S.numOutcomes r)) :
    { ψ : EuclideanSpace ℝ S.ChoiceIdx | observableOp L ψ = L.val i • ψ } =
      (S.outcomeSubspace ⟨r, i⟩ : Set (EuclideanSpace ℝ S.ChoiceIdx)) := by
  ext ψ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_outcomeSubspace_iff]
  constructor
  · intro heig c hic
    have hc : observableOp L ψ c = (L.val i • ψ) c := congr($heig c)
    rw [observableOp_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have hne : L.val (c r) ≠ L.val i := fun h ↦ hic (L.injective h).symm
    have hsub : (L.val (c r) - L.val i) * ψ c = 0 := by linarith
    rcases mul_eq_zero.1 hsub with h0 | hψ0
    · exact False.elim (hne (sub_eq_zero.1 h0))
    · exact hψ0
  · intro hmem
    ext c
    rw [observableOp_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hic : i = c r
    · rw [← hic]
    · rw [hmem c hic, mul_zero, mul_zero]

/-- **Theorem 11 (`\label{spectral}`, eigenvalue characterization)**:
The set of eigenvalues of the observable operator $A_r$ is precisely the set of possible measurement
results $\{\alpha_i^r \mid 1 \le i \le m_r\}$. -/
theorem eigenvalues_observableOp_eq_range {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) :
    { x : ℝ | ∃ ψ : EuclideanSpace ℝ S.ChoiceIdx, ψ ≠ 0 ∧ observableOp L ψ = x • ψ } =
      Set.range L.val := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨ψ, hψ_ne, heig⟩
    have hex_c : ∃ c : S.ChoiceIdx, ψ c ≠ 0 := by
      by_contra! hall
      exact hψ_ne (by ext c; exact hall c)
    rcases hex_c with ⟨c, hψc⟩
    refine ⟨c r, ?_⟩
    have hc : observableOp L ψ c = (x • ψ) c := congr($heig c)
    rw [observableOp_apply, PiLp.smul_apply, smul_eq_mul] at hc
    have hsub : (L.val (c r) - x) * ψ c = 0 := by linarith
    rcases mul_eq_zero.1 hsub with h0 | hψ0
    · exact sub_eq_zero.1 h0
    · exact False.elim (hψc hψ0)
  · rintro ⟨i, rfl⟩
    let c₀ : S.ChoiceIdx := fun r' ↦
      if h : r' = r then h ▸ i else ⟨0, S.numOutcomes_pos r'⟩
    have hc₀ : c₀ r = i := by simp [c₀]
    let ψ : EuclideanSpace ℝ S.ChoiceIdx := EuclideanSpace.single c₀ 1
    refine ⟨ψ, ?_, ?_⟩
    · intro h0
      have h1 : ψ c₀ = 0 := congr($h0 c₀)
      simp [ψ] at h1
    · ext c
      rw [observableOp_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hcc₀ : c = c₀
      · subst hcc₀; rw [hc₀]
      · have hψc : ψ c = 0 := by simp [ψ, hcc₀]
        rw [hψc, mul_zero, mul_zero]

/-- Functional relabeling $f \circ \alpha_r$ of the outcomes of measurement $r$ by an injective
function $f : \mathbb{R} \to \mathbb{R}$ (Section 6, lines 2061–2068). -/
def OutcomeLabeling.relabel {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (f : ℝ → ℝ) (hf : Function.Injective f) :
    S.OutcomeLabeling r where
  val := f ∘ L.val
  injective := hf.comp L.injective

@[simp, grind =]
lemma OutcomeLabeling.relabel_val {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (f : ℝ → ℝ) (hf : Function.Injective f)
    (i : Fin (S.numOutcomes r)) :
    (L.relabel f hf).val i = f (L.val i) := rfl

/-- Corollary to Theorems 10 and 11 (Section 6, lines 2061–2068): for any injective relabeling
$f : \mathbb{R} \to \mathbb{R}$, the expected value $\langle f(\alpha_r) \rangle_{\vec{Z}}$ equals
the quantum trace $\mathrm{tr}(P_\Psi f(A_r))$ of the relabeled observable operator. -/
theorem expectedVal_relabel_eq_quantumTrace_observableOp {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (f : ℝ → ℝ) (hf : Function.Injective f)
    (Z : S.StateVec) (Ψ : EuclideanSpace ℝ S.ChoiceIdx)
    (hΨ : ∀ i : Fin (S.numOutcomes r),
      quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace ⟨r, i⟩)) = Z (Sum.inl ⟨r, i⟩)) :
    (L.relabel f hf).expectedVal Z = quantumTrace Ψ (observableOp (L.relabel f hf)) :=
  expectedVal_eq_quantumTrace_observableOp (L.relabel f hf) Z Ψ hΨ

end OperationalSetup

/-! ### 4. Section 6, Theorem 9 Erratum: Refutation on $\varphi(M, S)$ -/

private lemma iInf_closedSubmodule_conj00 {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H]
    (E : twoMeasTwoOutcomeSetup.OutcomeIdx → ClosedSubmodule 𝕜 H) :
    (⨅ x ∈ conj00.1, E x) = E x00 ⊓ E x10 := by
  refine le_antisymm ?_ ?_
  · exact le_inf (iInf₂_le x00 (by simp)) (iInf₂_le x10 (by simp))
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right

private lemma iInf_closedSubmodule_conj01 {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H]
    (E : twoMeasTwoOutcomeSetup.OutcomeIdx → ClosedSubmodule 𝕜 H) :
    (⨅ x ∈ conj01.1, E x) = E x00 ⊓ E x11 := by
  refine le_antisymm ?_ ?_
  · exact le_inf (iInf₂_le x00 (by simp)) (iInf₂_le x11 (by simp))
  · refine le_iInf₂ fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right

/-- **Theorem 9 Erratum (arbitrary real or complex Hilbert space, any dimension)**:
For `twoMeasTwoOutcomeSetup` and the fractional extreme point
`fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope`, no real or complex Hilbert space $H$,
no vector $\Psi \in H$, and no closed subspaces $E_x \subseteq H$ satisfying $(E_{1,0} \perp
E_{1,1})$ can $\varepsilon$-approximate the operational probabilities of `fractionalPhiVertex` for
any $\varepsilon \le 1/6$. -/
theorem errata_theorem_main_fractionalPhiVertex_not_approx {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (Ψ : H) (E : twoMeasTwoOutcomeSetup.OutcomeIdx → ClosedSubmodule 𝕜 H)
    (horth : (E x10 : Submodule 𝕜 H) ⟂ (E x11 : Submodule 𝕜 H))
    {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ¬ (|RCLike.re (inner 𝕜 Ψ ((E x00 : Submodule 𝕜 H).starProjection Ψ)) -
          fractionalPhiVertex (Sum.inl x00)| < ε ∧
       |RCLike.re (inner 𝕜 Ψ
            (((⨅ x ∈ conj00.1, E x : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H).starProjection Ψ)) -
          fractionalPhiVertex (Sum.inr conj00)| < ε ∧
       |RCLike.re (inner 𝕜 Ψ
            (((⨅ x ∈ conj01.1, E x : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H).starProjection Ψ)) -
          fractionalPhiVertex (Sum.inr conj01)| < ε) := by
  rintro ⟨h00, hc00, hc01⟩
  rw [← hilbertProjProb_eq_re_inner, fractionalPhiVertex_inl] at h00
  rw [iInf_closedSubmodule_conj00, ← hilbertProjProb_eq_re_inner] at hc00
  rw [iInf_closedSubmodule_conj01, ← hilbertProjProb_eq_re_inner] at hc01
  have hf00 : fractionalPhiVertex (Sum.inr conj00) = 1 / 2 := by
    simp [fractionalPhiVertex_inr]
  have hf01 : fractionalPhiVertex (Sum.inr conj01) = 1 / 2 := by
    simp [fractionalPhiVertex_inr]
  rw [hf00] at hc00
  rw [hf01] at hc01
  have hbound := errata_hilbert_marginal_bound Ψ (E x00) (E x10) (E x11) horth
  rw [abs_lt] at h00 hc00 hc01
  linarith

/-- **Theorem 9 Erratum (nonexistence of unrestricted Hilbert representation on $\varphi(M, S)$)**:
For `twoMeasTwoOutcomeSetup` and any $\varepsilon \le 1/6$, there exist no real or complex Hilbert
space $H$ and orthogonal closed outcome subspaces $E_i^r \subseteq H$ representing every
$\vec{Z} \in \varphi(M, S)$ within precision $\varepsilon$. -/
theorem errata_theorem_main_not_exists_hilbert_rep {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ¬ ∃ E : twoMeasTwoOutcomeSetup.OutcomeIdx → ClosedSubmodule 𝕜 H,
      (∀ {r : Fin twoMeasTwoOutcomeSetup.numMeas}
        {i j : Fin (twoMeasTwoOutcomeSetup.numOutcomes r)},
        i ≠ j → (E ⟨r, i⟩ : Submodule 𝕜 H) ⟂ (E ⟨r, j⟩ : Submodule 𝕜 H)) ∧
      (∀ Z ∈ twoMeasTwoOutcomeSetup.phiPolytope, ∃ Ψ : H, ‖Ψ‖ = 1 ∧
        (∀ x : twoMeasTwoOutcomeSetup.OutcomeIdx,
          |RCLike.re (inner 𝕜 Ψ ((E x : Submodule 𝕜 H).starProjection Ψ)) - Z (Sum.inl x)| < ε) ∧
        (∀ s : twoMeasTwoOutcomeSetup.possibleOutcomeConj,
          |RCLike.re (inner 𝕜 Ψ
            (((⨅ x ∈ s.1, E x : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H).starProjection Ψ)) -
            Z (Sum.inr s)| < ε)) := by
  rintro ⟨E, horth, hrep⟩
  rcases hrep fractionalPhiVertex fractionalPhiVertex_mem_phiPolytope with ⟨Ψ, _, h1, h2⟩
  exact errata_theorem_main_fractionalPhiVertex_not_approx Ψ E (horth (r := 1) (by decide)) hε
    ⟨h1 x00, h2 conj00, h2 conj01⟩

/-- **Theorem 9 Erratum (finite-dimensional Euclidean trace specialization)**:
For `twoMeasTwoOutcomeSetup` and any $\varepsilon \le 1/6$, no finite-dimensional Euclidean space
$\mathbb{R}^d$ and subspaces $E_x$ satisfying $E_{1,0} \perp E_{1,1}$ can reproduce
`fractionalPhiVertex` within $\varepsilon$ under `quantumTrace`. -/
theorem errata_theorem_main_euclidean_not_approx (d : ℕ) (Ψ : EuclideanSpace ℝ (Fin d))
    (E : twoMeasTwoOutcomeSetup.OutcomeIdx → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (horth : E x10 ⟂ E x11) {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ¬ (|quantumTrace Ψ (subspaceProjOp (E x00)) - fractionalPhiVertex (Sum.inl x00)| < ε ∧
       |quantumTrace Ψ (subspaceProjOp (⨅ x ∈ conj00.1, E x)) -
          fractionalPhiVertex (Sum.inr conj00)| < ε ∧
       |quantumTrace Ψ (subspaceProjOp (⨅ x ∈ conj01.1, E x)) -
          fractionalPhiVertex (Sum.inr conj01)| < ε) := by
  rintro ⟨h00, hc00, hc01⟩
  have hinf00 : (⨅ x ∈ conj00.1, E x) = E x00 ⊓ E x10 := by
    refine le_antisymm
      (le_inf (iInf₂_le x00 (by simp)) (iInf₂_le x10 (by simp)))
      (le_iInf₂ fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact inf_le_left; exact inf_le_right]
  have hinf01 : (⨅ x ∈ conj01.1, E x) = E x00 ⊓ E x11 := by
    refine le_antisymm
      (le_inf (iInf₂_le x00 (by simp)) (iInf₂_le x11 (by simp)))
      (le_iInf₂ fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact inf_le_left; exact inf_le_right]
  rw [hinf00] at hc00
  rw [hinf01] at hc01
  have hf00 : fractionalPhiVertex (Sum.inr conj00) = 1 / 2 := by
    simp [fractionalPhiVertex_inr]
  have hf01 : fractionalPhiVertex (Sum.inr conj01) = 1 / 2 := by
    simp [fractionalPhiVertex_inr]
  rw [fractionalPhiVertex_inl] at h00
  rw [hf00] at hc00
  rw [hf01] at hc01
  have hbound := errata_quantum_representation_marginal_bound Ψ (E x00) (E x10) (E x11) horth
  rw [abs_lt] at h00 hc00 hc01
  linarith

end Papers.arxiv_2309_01928
