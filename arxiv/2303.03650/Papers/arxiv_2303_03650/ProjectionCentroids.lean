module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_03650.SymmetricDivergences

import Mathlib.Topology.Order.Compact

/-!
# $f$- and $f^*$-Projection Centroids of Markov Generator Sequences

Formalizes Section 3.7 (lines 1264–1416) and the $\ell^2$-regularized projection
formulation of Section 3.5 (lines 1211–1217) of Michael C. H. Choi and Geoffrey Wolfer,
*Systematic Approaches to Generate Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`),
under standard Lean axioms:

* **Objectives, Duality, Regularized Projections & Polygon Symmetry**: `genFProjCentroidObj`,
  `genFStarProjCentroidObj`, `IsGenFProjCentroid`, `IsUniqueGenFProjCentroid`,
  `IsGenFStarProjCentroid`, `IsUniqueGenFStarProjCentroid`, $n = 1$ reduction, $*$-conjugate
  transfer, Pythagorean optimality criteria, $\pi$-dual / $2n$-polygon symmetry, and
  $\ell^2$-regularized projection objectives (`genFProjL2RegObj`, `genFStarProjL2RegObj`,
  `IsGenFProjL2Reg`, `IsGenFStarProjL2Reg`, $\lambda = 0$ retrieval).
* **General Existence and Uniqueness**: existence and uniqueness of $M_n^f$ and $M_n^{f^*}$ under
  strictly convex $f$ on $(0, \infty)$ with $f(1) = 0$ and $f'(1) = 0$
  (`exists_isUniqueGenFProjCentroid_of_pos_edge`, `existsUnique_genFProjCentroid`,
  `existsUnique_genFStarProjCentroid`).
* **Single-Chain KL Projections & Explicit Centroids**: single-chain KL projections $P_0, P_1$,
  explicit centroids `alphaFProjCentroid`, `alphaFStarProjCentroid`, `chiSqFProjCentroid`,
  `chiSqFStarProjCentroid`, `hellingerProjCentroid`, `klFProjCentroid`, `klFStarProjCentroid`,
  centroid Pythagorean laws, specializations at $\alpha = 2, 1/2$, and a `Fin 3` ($n = 2$)
  benchmark.

## Main declarations

* `genFProjCentroidObj`, `genFStarProjCentroidObj`, `IsGenFProjCentroid`,
  `IsUniqueGenFProjCentroid`, `IsGenFStarProjCentroid`, `IsUniqueGenFStarProjCentroid`,
  `isUniqueGenFStarProjCentroid_iff_starConjugate`, `genFProjCentroidObj_piDual`,
  `genFStarProjCentroidObj_piDual`, `genFProjCentroidObj_append_piDual`,
  `genFStarProjCentroidObj_append_piDual`, `genFProjL2RegObj`, `genFStarProjL2RegObj`,
  `IsGenFProjL2Reg`, `IsGenFStarProjL2Reg`, `isGenFProjL2Reg_zero_iff`,
  `isGenFStarProjL2Reg_zero_iff`.
* `exists_isUniqueGenFProjCentroid_of_pos_edge`, `existsUnique_genFProjCentroid`,
  `existsUnique_genFStarProjCentroid`.
* `genKLDiv_pythagorean_f`, `genKLDiv_pythagorean_fStar`,
  `isUniqueGenFProj_klFun`, `isUniqueGenFStarProj_klFun`.
* `alphaFProjCentroid`, `alphaFStarProjCentroid`, `chiSqFProjCentroid`,
  `chiSqFStarProjCentroid`, `hellingerProjCentroid`, `klFProjCentroid`,
  `klFStarProjCentroid`, `isUniqueGenFProjCentroid_alphaDivGen`,
  `isUniqueGenFStarProjCentroid_alphaDivGen`, `isUniqueGenFProjCentroid_chiSqDiv`,
  `isUniqueGenFStarProjCentroid_chiSqDiv`, `isUniqueGenFProjCentroid_hellingerSq`,
  `isUniqueGenFStarProjCentroid_hellingerSq`, `isUniqueGenFProjCentroid_klFun`,
  `isUniqueGenFStarProjCentroid_klFun`, `projectionCentroids_finThree_benchmark`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 3.5 (lines 1211–1217): $\ell^2$-regularized reversible projection problems
  $M^f(L, \pi, \lambda)$ and $M^{f^*}(L, \pi, \lambda)$ and $\lambda = 0$ retrieval.
* Section 3.7 (Figure 1, Theorem 3.9, Remark 3.5, Theorem 3.10,
  Remark 3.6, lines 1264–1416): centroid definitions, $n = 1$ reduction, Figure 1 $2n$-polygon
  symmetry, general existence and uniqueness under strictly convex $f$, and closed-form $\alpha$-,
  $\chi^2$-, squared Hellinger, and Kullback–Leibler centroids.

## Formalization notes

* Following the interior parameterization $a = \pi(x) M(x, y) \in (0, \infty)$ in Section 3.7.1
  (lines 1371–1395), `IsGenFProjCentroid` and `IsGenFStarProjCentroid` quantify over positive
  off-diagonal reversible generators `IsPosReversibleGenerator`, avoiding the $0\,f(a/0) = 0$
  boundary collapse at $M = 0 \in \mathcal{L}(\pi)$ (`genFDiv_zero_right`). In Section 3.7.1 line
  1393, the proof writes $\phi'(1) = 0$ for $\phi(a) = \sum_j \beta_j f(a / \beta_j)$ (whose
  zero-derivative point varies with $\beta_j$, whereas each summand vanishes at $a = \beta_j$
  since $f'(1) = 0$); `exists_isUniqueGenFProjCentroid_of_pos_edge` establishes coercivity and
  strict convexity directly on $[\min_j \beta_j, \max_j \beta_j] \subseteq (0, \infty)$ using
  $f'(1) = 0$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2303_03650

open Matrix ProbabilityTheory InformationTheory

/-! ### 1. Centroid Objectives, Predicates, Conjugate Duality, and Polygon Symmetry -/
section CentroidDefs
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

/-- Total left $f$-divergence objective $\sum_{i=1}^n D_f(M \Vert L_i)$ for $M_n^f$. -/
noncomputable def genFProjCentroidObj (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M : Matrix X X ℝ) : ℝ := ∑ i : Fin n, genFDiv π f M (L i)
/-- Definitional expansion of `genFProjCentroidObj`. -/
theorem genFProjCentroidObj_def (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M : Matrix X X ℝ) : genFProjCentroidObj π f L M = ∑ i : Fin n, genFDiv π f M (L i) := by rfl
/-- Total right $f$-divergence objective $\sum_{i=1}^n D_f(L_i \Vert M)$ for $M_n^{f^*}$. -/
noncomputable def genFStarProjCentroidObj (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M : Matrix X X ℝ) : ℝ := ∑ i : Fin n, genFDiv π f (L i) M
/-- Definitional expansion of `genFStarProjCentroidObj`. -/
theorem genFStarProjCentroidObj_def (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M : Matrix X X ℝ) :
    genFStarProjCentroidObj π f L M = ∑ i : Fin n, genFDiv π f (L i) M := by rfl
/-- Interior $f$-projection centroid over positive off-diagonal $\pi$-reversible generators. -/
@[expose] def IsGenFProjCentroid (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M → genFProjCentroidObj π f L M₀ ≤ genFProjCentroidObj π f L M
/-- Definitional expansion of `IsGenFProjCentroid`. -/
@[simp, grind =] theorem isGenFProjCentroid_def (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsGenFProjCentroid π f L M₀ ↔ IsPosReversibleGenerator π M₀ ∧
      ∀ M, IsPosReversibleGenerator π M →
        genFProjCentroidObj π f L M₀ ≤ genFProjCentroidObj π f L M := by rfl
/-- Unique interior $f$-projection centroid $M_n^f$. -/
@[expose] def IsUniqueGenFProjCentroid (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧ ∀ M, IsPosReversibleGenerator π M →
    genFProjCentroidObj π f L M₀ ≤ genFProjCentroidObj π f L M ∧
      (genFProjCentroidObj π f L M = genFProjCentroidObj π f L M₀ ↔ M = M₀)
/-- Definitional expansion of `IsUniqueGenFProjCentroid`. -/
@[simp, grind =] theorem isUniqueGenFProjCentroid_def (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsUniqueGenFProjCentroid π f L M₀ ↔ IsPosReversibleGenerator π M₀ ∧
      ∀ M, IsPosReversibleGenerator π M →
        genFProjCentroidObj π f L M₀ ≤ genFProjCentroidObj π f L M ∧
          (genFProjCentroidObj π f L M = genFProjCentroidObj π f L M₀ ↔ M = M₀) := by rfl
/-- Uniqueness of `IsUniqueGenFProjCentroid`. -/
theorem IsUniqueGenFProjCentroid.eq {π : X → ℝ} {f : ℝ → ℝ} {L : Fin n → Matrix X X ℝ}
    {M₀ M₁ : Matrix X X ℝ} (h₀ : IsUniqueGenFProjCentroid π f L M₀)
    (h₁ : IsUniqueGenFProjCentroid π f L M₁) : M₀ = M₁ :=
  ((h₀.2 M₁ h₁.1).2.mp (le_antisymm (h₁.2 M₀ h₀.1).1 (h₀.2 M₁ h₁.1).1)).symm
/-- Interior $f^*$-projection centroid over positive off-diagonal $\pi$-reversible generators. -/
@[expose] def IsGenFStarProjCentroid (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧ ∀ M, IsPosReversibleGenerator π M →
    genFStarProjCentroidObj π f L M₀ ≤ genFStarProjCentroidObj π f L M
/-- Definitional expansion of `IsGenFStarProjCentroid`. -/
@[simp, grind =] theorem isGenFStarProjCentroid_def (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsGenFStarProjCentroid π f L M₀ ↔ IsPosReversibleGenerator π M₀ ∧
      ∀ M, IsPosReversibleGenerator π M →
        genFStarProjCentroidObj π f L M₀ ≤ genFStarProjCentroidObj π f L M := by rfl
/-- Unique interior $f^*$-projection centroid $M_n^{f^*}$. -/
@[expose] def IsUniqueGenFStarProjCentroid (π : X → ℝ) (f : ℝ → ℝ) (L : Fin n → Matrix X X ℝ)
    (M₀ : Matrix X X ℝ) : Prop :=
  IsPosReversibleGenerator π M₀ ∧ ∀ M, IsPosReversibleGenerator π M →
    genFStarProjCentroidObj π f L M₀ ≤ genFStarProjCentroidObj π f L M ∧
      (genFStarProjCentroidObj π f L M = genFStarProjCentroidObj π f L M₀ ↔ M = M₀)
/-- Definitional expansion of `IsUniqueGenFStarProjCentroid`. -/
@[simp, grind =] theorem isUniqueGenFStarProjCentroid_def (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsUniqueGenFStarProjCentroid π f L M₀ ↔ IsPosReversibleGenerator π M₀ ∧
      ∀ M, IsPosReversibleGenerator π M →
        genFStarProjCentroidObj π f L M₀ ≤ genFStarProjCentroidObj π f L M ∧
          (genFStarProjCentroidObj π f L M = genFStarProjCentroidObj π f L M₀ ↔ M = M₀) := by rfl
/-- Uniqueness of `IsUniqueGenFStarProjCentroid`. -/
theorem IsUniqueGenFStarProjCentroid.eq {π : X → ℝ} {f : ℝ → ℝ} {L : Fin n → Matrix X X ℝ}
    {M₀ M₁ : Matrix X X ℝ} (h₀ : IsUniqueGenFStarProjCentroid π f L M₀)
    (h₁ : IsUniqueGenFStarProjCentroid π f L M₁) : M₀ = M₁ :=
  ((h₀.2 M₁ h₁.1).2.mp (le_antisymm (h₁.2 M₀ h₀.1).1 (h₀.2 M₁ h₁.1).1)).symm
/-- Single-chain ($n = 1$) evaluation of `genFProjCentroidObj`. -/
@[simp, grind =] theorem genFProjCentroidObj_fin_one (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin 1 → Matrix X X ℝ) (M : Matrix X X ℝ) :
    genFProjCentroidObj π f L M = genFDiv π f M (L 0) := Fin.sum_univ_one _
/-- Single-chain ($n = 1$) evaluation of `genFStarProjCentroidObj`. -/
@[simp, grind =] theorem genFStarProjCentroidObj_fin_one (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin 1 → Matrix X X ℝ) (M : Matrix X X ℝ) :
    genFStarProjCentroidObj π f L M = genFDiv π f (L 0) M := Fin.sum_univ_one _
/-- Reduction $M_1^f = M^f$ for `IsUniqueGenFProjCentroid`. -/
theorem isUniqueGenFProjCentroid_fin_one_iff {π : X → ℝ} {f : ℝ → ℝ}
    {L : Fin 1 → Matrix X X ℝ} {M₀ : Matrix X X ℝ} :
    IsUniqueGenFProjCentroid π f L M₀ ↔ IsUniqueGenFProj π f (L 0) M₀ := by simp
/-- Reduction $M_1^{f^*} = M^{f^*}$ for `IsUniqueGenFStarProjCentroid`. -/
theorem isUniqueGenFStarProjCentroid_fin_one_iff {π : X → ℝ} {f : ℝ → ℝ}
    {L : Fin 1 → Matrix X X ℝ} {M₀ : Matrix X X ℝ} :
    IsUniqueGenFStarProjCentroid π f L M₀ ↔ IsUniqueGenFStarProj π f (L 0) M₀ := by simp
/-- Conjugate transfer between unique $f^*$-centroids and $f$-centroids for `starConjugate f`. -/
theorem isUniqueGenFStarProjCentroid_iff_starConjugate {π : X → ℝ} {f : ℝ → ℝ}
    {L : Fin n → Matrix X X ℝ} {M₀ : Matrix X X ℝ} (hL : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFStarProjCentroid π f L M₀ ↔
      IsUniqueGenFProjCentroid π (starConjugate f) L M₀ := by
  have hdu : ∀ {M : Matrix X X ℝ}, HasPosOffDiag M →
      genFStarProjCentroidObj π f L M = genFProjCentroidObj π (starConjugate f) L M :=
    fun hM ↦ Finset.sum_congr rfl fun i _ ↦ genFDiv_eq_starConjugate π f (hL i) hM
  simp only [isUniqueGenFStarProjCentroid_def, isUniqueGenFProjCentroid_def]
  exact and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ by
    rw [hdu hM₀.hasPosOffDiag, hdu hM.hasPosOffDiag]
/-- Conjugate transfer from unique $f$-centroids for $f$ to unique $f^*$-centroids for $f^*$. -/
theorem isUniqueGenFProjCentroid_iff_starConjugate {π : X → ℝ} {f : ℝ → ℝ}
    {L : Fin n → Matrix X X ℝ} {M₀ : Matrix X X ℝ} (hL : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFProjCentroid π f L M₀ ↔
      IsUniqueGenFStarProjCentroid π (starConjugate f) L M₀ := by
  have hdu : ∀ {M : Matrix X X ℝ}, HasPosOffDiag M →
      genFProjCentroidObj π f L M = genFStarProjCentroidObj π (starConjugate f) L M :=
    fun hM ↦ Finset.sum_congr rfl fun i _ ↦ genFDiv_eq_starConjugate π f hM (hL i)
  simp only [isUniqueGenFProjCentroid_def, isUniqueGenFStarProjCentroid_def]
  exact and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ by
    rw [hdu hM₀.hasPosOffDiag, hdu hM.hasPosOffDiag]
/-- Deduction of unique $f$-projection centroid optimality from the centroid Pythagorean law. -/
theorem isUniqueGenFProjCentroid_of_pythagorean (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (hf_pos : ∀ t > 0, t ≠ 1 → 0 < f t)
    {L : Fin n → Matrix X X ℝ} {M₀ : Matrix X X ℝ} (hM₀ : IsPosReversibleGenerator π M₀)
    (hpyth : ∀ M, IsPosReversibleGenerator π M →
      genFProjCentroidObj π f L M = (n : ℝ) * genFDiv π f M M₀ + genFProjCentroidObj π f L M₀) :
    IsUniqueGenFProjCentroid π f L M₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    by_cases ht1 : t = 1 <;> [exact ht1 ▸ hf1.symm.le; exact (hf_pos t ht ht1).le]
  refine ⟨hM₀, fun M hM ↦ ?_⟩
  have hnn := mul_nonneg hn_pos.le
    (genFDiv_nonneg_of_posOffDiag (fun x ↦ (hπ x).le) hM.hasPosOffDiag hM₀.hasPosOffDiag hf_nn)
  rw [hpyth M hM, add_eq_right, mul_eq_zero, or_iff_right hn_pos.ne']
  exact ⟨by linarith, genFDiv_eq_zero_iff_of_posOffDiag hπ hM.isMarkovGenerator
    hM₀.isMarkovGenerator hM.hasPosOffDiag hM₀.hasPosOffDiag hf1 hf_pos⟩
/-- Deduction of unique $f^*$-projection centroid optimality from the centroid Pythagorean law. -/
theorem isUniqueGenFStarProjCentroid_of_pythagorean (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (hf_pos : ∀ t > 0, t ≠ 1 → 0 < f t)
    {L : Fin n → Matrix X X ℝ} {M₀ : Matrix X X ℝ} (hM₀ : IsPosReversibleGenerator π M₀)
    (hpyth : ∀ M, IsPosReversibleGenerator π M → genFStarProjCentroidObj π f L M =
      genFStarProjCentroidObj π f L M₀ + (n : ℝ) * genFDiv π f M₀ M) :
    IsUniqueGenFStarProjCentroid π f L M₀ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf_nn : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    by_cases ht1 : t = 1 <;> [exact ht1 ▸ hf1.symm.le; exact (hf_pos t ht ht1).le]
  refine ⟨hM₀, fun M hM ↦ ?_⟩
  have hnn := mul_nonneg hn_pos.le
    (genFDiv_nonneg_of_posOffDiag (fun x ↦ (hπ x).le) hM₀.hasPosOffDiag hM.hasPosOffDiag hf_nn)
  rw [hpyth M hM, add_eq_left, mul_eq_zero, or_iff_right hn_pos.ne']
  exact ⟨by linarith, (genFDiv_eq_zero_iff_of_posOffDiag hπ hM₀.isMarkovGenerator
    hM.isMarkovGenerator hM₀.hasPosOffDiag hM.hasPosOffDiag hf1 hf_pos).trans eq_comm⟩
/-- **$\pi$-dual bisection symmetry (left centroid objective)** on $\mathcal{L}(\pi)$. -/
theorem genFProjCentroidObj_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFProjCentroidObj π f (fun i ↦ piDual π (L i)) M = genFProjCentroidObj π f L M :=
  Finset.sum_congr rfl fun i _ ↦ (genFDiv_piDual_right_of_reversible hπ f hM (L i)).symm
/-- **$\pi$-dual bisection symmetry (right centroid objective)** on $\mathcal{L}(\pi)$. -/
theorem genFStarProjCentroidObj_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFStarProjCentroidObj π f (fun i ↦ piDual π (L i)) M = genFStarProjCentroidObj π f L M :=
  Finset.sum_congr rfl fun i _ ↦ (genFDiv_piDual_left_of_reversible hπ f (L i) hM).symm
/-- **Symmetric $2n$-polygon identity (left centroid objective)** on $(L_i, L_{i,\pi})$. -/
theorem genFProjCentroidObj_append_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFProjCentroidObj π f (Fin.append L (fun i ↦ piDual π (L i))) M =
      2 * genFProjCentroidObj π f L M := by
  rw [genFProjCentroidObj_def, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [← genFProjCentroidObj_def, ← genFProjCentroidObj_def,
    genFProjCentroidObj_piDual hπ f L hM, two_mul]
/-- **Symmetric $2n$-polygon identity (right centroid objective)** on $(L_i, L_{i,\pi})$. -/
theorem genFStarProjCentroidObj_append_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFStarProjCentroidObj π f (Fin.append L (fun i ↦ piDual π (L i))) M =
      2 * genFStarProjCentroidObj π f L M := by
  rw [genFStarProjCentroidObj_def, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← genFStarProjCentroidObj_def, ← genFStarProjCentroidObj_def,
    genFStarProjCentroidObj_piDual hπ f L hM, two_mul]
/-- Equivalence of `IsUniqueGenFProjCentroid` between `(L_i)` and its $\pi$-dual $2n$-polygon. -/
theorem isUniqueGenFProjCentroid_append_piDual_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsUniqueGenFProjCentroid π f (Fin.append L (fun i ↦ piDual π (L i))) M₀ ↔
      IsUniqueGenFProjCentroid π f L M₀ := by
  simp only [isUniqueGenFProjCentroid_def]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFProjCentroidObj_append_piDual hπ f L hM₀.isReversibleGenerator,
    genFProjCentroidObj_append_piDual hπ f L hM.isReversibleGenerator]
  exact ⟨fun ⟨hle, heq⟩ ↦ ⟨by linarith, (mul_right_inj' two_ne_zero).symm.trans heq⟩,
    fun ⟨hle, heq⟩ ↦ ⟨by linarith, (mul_right_inj' two_ne_zero).trans heq⟩⟩
/-- Equivalence of `IsUniqueGenFStarProjCentroid` between `(L_i)` and its $\pi$-dual
$2n$-polygon. -/
theorem isUniqueGenFStarProjCentroid_append_piDual_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (M₀ : Matrix X X ℝ) :
    IsUniqueGenFStarProjCentroid π f (Fin.append L (fun i ↦ piDual π (L i))) M₀ ↔
      IsUniqueGenFStarProjCentroid π f L M₀ := by
  simp only [isUniqueGenFStarProjCentroid_def]
  refine and_congr_right fun hM₀ ↦ forall₂_congr fun M hM ↦ ?_
  rw [genFStarProjCentroidObj_append_piDual hπ f L hM₀.isReversibleGenerator,
    genFStarProjCentroidObj_append_piDual hπ f L hM.isReversibleGenerator]
  exact ⟨fun ⟨hle, heq⟩ ↦ ⟨by linarith, (mul_right_inj' two_ne_zero).symm.trans heq⟩,
    fun ⟨hle, heq⟩ ↦ ⟨by linarith, (mul_right_inj' two_ne_zero).trans heq⟩⟩

/-- $\ell^2$-regularized left $f$-projection objective
$D_f(M \Vert L) + \lambda \sum_{x \in X} (1 + M(x, x))^2$. -/
noncomputable def genFProjL2RegObj (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M : Matrix X X ℝ) : ℝ := genFDiv π f M L + lam * ∑ x : X, (1 + M x x) ^ 2
/-- Definitional expansion of `genFProjL2RegObj`. -/
theorem genFProjL2RegObj_def (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M : Matrix X X ℝ) :
    genFProjL2RegObj π f L lam M = genFDiv π f M L + lam * ∑ x : X, (1 + M x x) ^ 2 := by rfl
/-- At $\lambda = 0$, `genFProjL2RegObj` reduces to `genFDiv π f M L`. -/
@[simp, grind =] theorem genFProjL2RegObj_zero (π : X → ℝ) (f : ℝ → ℝ) (L M : Matrix X X ℝ) :
    genFProjL2RegObj π f L 0 M = genFDiv π f M L := by simp [genFProjL2RegObj_def]
/-- $\ell^2$-regularized right $f$-projection objective
$D_f(L \Vert M) + \lambda \sum_{x \in X} (1 + M(x, x))^2$. -/
noncomputable def genFStarProjL2RegObj (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M : Matrix X X ℝ) : ℝ := genFDiv π f L M + lam * ∑ x : X, (1 + M x x) ^ 2
/-- Definitional expansion of `genFStarProjL2RegObj`. -/
theorem genFStarProjL2RegObj_def (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M : Matrix X X ℝ) :
    genFStarProjL2RegObj π f L lam M = genFDiv π f L M + lam * ∑ x : X, (1 + M x x) ^ 2 := by rfl
/-- At $\lambda = 0$, `genFStarProjL2RegObj` reduces to `genFDiv π f L M`. -/
@[simp, grind =] theorem genFStarProjL2RegObj_zero (π : X → ℝ) (f : ℝ → ℝ) (L M : Matrix X X ℝ) :
    genFStarProjL2RegObj π f L 0 M = genFDiv π f L M := by simp [genFStarProjL2RegObj_def]
/-- Interior $\ell^2$-regularized $f$-projection $M^f(L, \pi, \lambda)$. -/
@[expose] def IsGenFProjL2Reg (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M₀ : Matrix X X ℝ) : Prop := IsPosReversibleGenerator π M₀ ∧
  ∀ M, IsPosReversibleGenerator π M →
    genFProjL2RegObj π f L lam M₀ ≤ genFProjL2RegObj π f L lam M
/-- Definitional expansion of `IsGenFProjL2Reg`. -/
@[simp, grind =] theorem isGenFProjL2Reg_def (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ)
    (lam : ℝ) (M₀ : Matrix X X ℝ) : IsGenFProjL2Reg π f L lam M₀ ↔
    IsPosReversibleGenerator π M₀ ∧ ∀ M, IsPosReversibleGenerator π M →
      genFProjL2RegObj π f L lam M₀ ≤ genFProjL2RegObj π f L lam M := by rfl
/-- Interior $\ell^2$-regularized $f^*$-projection $M^{f^*}(L, \pi, \lambda)$. -/
@[expose] def IsGenFStarProjL2Reg (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ) (lam : ℝ)
    (M₀ : Matrix X X ℝ) : Prop := IsPosReversibleGenerator π M₀ ∧
    ∀ M, IsPosReversibleGenerator π M →
      genFStarProjL2RegObj π f L lam M₀ ≤ genFStarProjL2RegObj π f L lam M
/-- Definitional expansion of `IsGenFStarProjL2Reg`. -/
@[simp, grind =] theorem isGenFStarProjL2Reg_def (π : X → ℝ) (f : ℝ → ℝ) (L : Matrix X X ℝ)
    (lam : ℝ) (M₀ : Matrix X X ℝ) : IsGenFStarProjL2Reg π f L lam M₀ ↔
    IsPosReversibleGenerator π M₀ ∧ ∀ M, IsPosReversibleGenerator π M →
      genFStarProjL2RegObj π f L lam M₀ ≤ genFStarProjL2RegObj π f L lam M := by rfl
/-- Zero-regularization retrieval $M^f(L, \pi, 0) = M^f(L, \pi)$. -/
theorem isGenFProjL2Reg_zero_iff (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsGenFProjL2Reg π f L 0 M₀ ↔ IsGenFProj π f L M₀ := by simp [isGenFProj_iff]
/-- Zero-regularization retrieval $M^{f^*}(L, \pi, 0) = M^{f^*}(L, \pi)$. -/
theorem isGenFStarProjL2Reg_zero_iff (π : X → ℝ) (f : ℝ → ℝ) (L M₀ : Matrix X X ℝ) :
    IsGenFStarProjL2Reg π f L 0 M₀ ↔ IsGenFStarProj π f L M₀ := by simp [isGenFStarProj_iff]
end CentroidDefs

/-! ### 2. Existence and Uniqueness of Centroids under Strictly Convex $f$ -/
section ExistenceAndUniqueness

private lemma exists_unique_pos_min_weighted_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {β : ι → ℝ} (hβ : ∀ j ∈ s, 0 < β j) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1) :
    ∃ a₀ > 0, ∀ a > 0, (∑ j ∈ s, β j * f (a₀ / β j)) ≤ (∑ j ∈ s, β j * f (a / β j)) ∧
      ((∑ j ∈ s, β j * f (a / β j)) = (∑ j ∈ s, β j * f (a₀ / β j)) ↔ a = a₀) := by
  let Φ : ℝ → ℝ := fun a ↦ ∑ j ∈ s, β j * f (a / β j)
  have hΦ_sc : StrictConvexOn ℝ (Set.Ioi 0) Φ := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
    simp only [Set.mem_Ioi] at hx hy
    simp only [Φ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum_of_nonempty hs fun j hj ↦ ?_
    have hcomb : u • (x / β j) + v • (y / β j) = (u * x + v * y) / β j := by
      simp only [smul_eq_mul]; ring
    have hsc := hf.2 (div_pos hx (hβ j hj)) (div_pos hy (hβ j hj))
      (fun h ↦ hxy ((div_left_inj₀ (hβ j hj).ne').mp h)) hu hv huv
    rw [hcomb] at hsc; simp only [smul_eq_mul] at hsc
    linarith [mul_lt_mul_of_pos_left hsc (hβ j hj)]
  set b_min : ℝ := s.inf' hs β; set b_max : ℝ := s.sup' hs β
  have hb_min : 0 < b_min := (Finset.lt_inf'_iff hs).mpr hβ
  have hb_le : b_min ≤ b_max :=
    (Finset.inf'_le β hs.choose_spec).trans (Finset.le_sup' β hs.choose_spec)
  have hanti := strictAntiOn_Ioc_of_strictConvexOn_Ioi_hasDerivAt_one hf hf1 hf'
  have hmono := strictMonoOn_Ici_of_strictConvexOn_Ioi_hasDerivAt_one hf hf1 hf'
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hb_le)
    ((hΦ_sc.convexOn.continuousOn isOpen_Ioi).mono fun _ ha ↦ hb_min.trans_le ha.1)
  have ha₀_pos : 0 < a₀ := hb_min.trans_le ha₀_mem.1
  have hglobal : ∀ a > 0, Φ a₀ ≤ Φ a := fun a ha ↦ by
    rcases lt_or_ge a b_min with hlt | hge
    · refine (ha₀_min ⟨le_rfl, hb_le⟩).trans (Finset.sum_lt_sum_of_nonempty hs fun j hj ↦ ?_).le
      have hub : b_min / β j ≤ 1 := (div_le_one (hβ j hj)).mpr (Finset.inf'_le β hj)
      have hdl : a / β j < b_min / β j := div_lt_div_of_pos_right hlt (hβ j hj)
      exact mul_lt_mul_of_pos_left
        (hanti ⟨div_pos ha (hβ j hj), hdl.le.trans hub⟩ ⟨div_pos hb_min (hβ j hj), hub⟩ hdl)
        (hβ j hj)
    · rcases lt_or_ge b_max a with hgt | hle
      · refine (ha₀_min ⟨hb_le, le_rfl⟩).trans (Finset.sum_lt_sum_of_nonempty hs fun j hj ↦ ?_).le
        have hlb : 1 ≤ b_max / β j := (one_le_div (hβ j hj)).mpr (Finset.le_sup' β hj)
        have hdr : b_max / β j < a / β j := div_lt_div_of_pos_right hgt (hβ j hj)
        exact mul_lt_mul_of_pos_left (hmono hlb (hlb.trans hdr.le) hdr) (hβ j hj)
      · exact ha₀_min ⟨hge, hle⟩
  refine ⟨a₀, ha₀_pos, fun a ha ↦ ⟨hglobal a ha, ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩⟩⟩
  by_contra hne
  have hsc := hΦ_sc.2 ha ha₀_pos hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  linarith [hglobal ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * a₀) (by positivity)]
private def edgeWeight {X : Type*} {n : ℕ} (π : X → ℝ) (L : Fin n → Matrix X X ℝ) (x y : X) :
    Fin n ⊕ Fin n → ℝ
  | Sum.inl i => π x * L i x y
  | Sum.inr i => π y * L i y x
private noncomputable def edgeSupport {X : Type*} {n : ℕ} (π : X → ℝ)
    (L : Fin n → Matrix X X ℝ) (x y : X) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.filter fun j ↦ 0 < edgeWeight π L x y j
private noncomputable def edgePhi {X : Type*} {n : ℕ} (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (x y : X) (a : ℝ) : ℝ :=
  ∑ j ∈ edgeSupport π L x y, edgeWeight π L x y j * f (a / edgeWeight π L x y j)
private lemma edgePhi_eq_swap {X : Type*} {n : ℕ} (π : X → ℝ) (f : ℝ → ℝ)
    (L : Fin n → Matrix X X ℝ) (x y : X) (a : ℝ) : edgePhi π f L x y a = edgePhi π f L y x a := by
  simp only [edgePhi, edgeSupport, Finset.sum_filter, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
private lemma jumpRateMatrix_congr_offDiag {X : Type*} [Fintype X] {q₁ q₂ : X → X → ℝ}
    (hoff : ∀ ⦃x y : X⦄, x ≠ y → q₁ x y = q₂ x y) :
    jumpRateMatrix q₁ = jumpRateMatrix q₂ :=
  eq_of_offDiag_eq_of_row_sum_eq (fun _ ↦ by rw [sum_jumpRateMatrix_row, sum_jumpRateMatrix_row])
    (fun _ _ hxy ↦ by rw [jumpRateMatrix_of_ne _ hxy, jumpRateMatrix_of_ne _ hxy, hoff hxy])
private lemma isPosReversibleGenerator_jumpRateMatrix {X : Type*} [Fintype X] {π : X → ℝ}
    {q : X → X → ℝ} (hpos : ∀ ⦃x y : X⦄, x ≠ y → 0 < q x y)
    (hdb : ∀ ⦃x y : X⦄, x ≠ y → π x * q x y = π y * q y x) :
    IsPosReversibleGenerator π (jumpRateMatrix q) := by
  refine ⟨⟨(isMarkovGenerator_jumpRateMatrix_iff q).mpr
    (hasNonnegOffDiag_iff.mpr fun _ _ hxy ↦ (hpos hxy).le), fun x y ↦ ?_⟩,
    hasPosOffDiag_jumpRateMatrix_iff.mpr hpos⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [jumpRateMatrix_of_ne q hxy, jumpRateMatrix_of_ne q (Ne.symm hxy), hdb hxy]

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

private lemma sum_offDiag_swap_local (g : X → X → ℝ) :
    ∑ x : X, ∑ y ∈ Finset.univ.erase x, g x y = ∑ x : X, ∑ y ∈ Finset.univ.erase x, g y x := by
  have hf (x : X) (h : X → ℝ) :
      ∑ y ∈ Finset.univ.erase x, h y = ∑ y : X, if x = y then 0 else h y := by
    rw [← Finset.add_sum_erase _ (fun y ↦ if x = y then 0 else h y) (Finset.mem_univ x)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.ne_of_mem_erase hy).symm]
  simp_rw [hf]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    by_cases hxy : x = y <;> simp [hxy, Ne.symm]
private lemma genFProjCentroidObj_eq_half_sum_edgePhi {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : ℝ → ℝ)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    {M : Matrix X X ℝ} (hM : IsReversibleGenerator π M) :
    genFProjCentroidObj π f L M =
      (1 / 2 : ℝ) * ∑ x : X, ∑ y ∈ Finset.univ.erase x, edgePhi π f L x y (π x * M x y) := by
  have hterm : ∀ (i : Fin n) (u v : X), u ≠ v → π u * (L i u v * f (M u v / L i u v)) =
      if 0 < π u * L i u v then (π u * L i u v) * f ((π u * M u v) / (π u * L i u v)) else 0 := by
    intro i u v huv
    rcases eq_or_lt_of_le ((hL i).offDiag huv) with h0 | hpos
    · simp [← h0]
    · simp only [mul_pos (hπ u) hpos, ↓reduceIte, mul_div_mul_left _ _ (hπ u).ne', mul_assoc]
  have hpair : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      (∑ i : Fin n, (π x * (L i x y * f (M x y / L i x y)) +
        π y * (L i y x * f (M y x / L i y x)))) = edgePhi π f L x y (π x * M x y) := by
    intro x y hy; have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    rw [edgePhi, edgeSupport, Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hterm i x y hxy, hterm i y x (Ne.symm hxy), hM.detailed_balance y x]; rfl
  have hsum : genFProjCentroidObj π f L M =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, ∑ i : Fin n, π x * (L i x y * f (M x y / L i x y)) := by
    rw [genFProjCentroidObj_def]; simp_rw [genFDiv_def, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hadd := congr_arg₂ (· + ·) hsum (hsum.trans (sum_offDiag_swap_local _))
  simp_rw [← two_mul, ← Finset.sum_add_distrib] at hadd
  linarith [hadd.trans (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl (hpair x))]
/-- **Active-edge $f$-projection centroid existence and uniqueness**: if $\pi > 0$,
$f$ is strictly convex on $(0, \infty)$ with $f(1) = 0$ and $f'(1) = 0$, every $L_i$ is a Markov
generator, and each unordered pair $\{x, y\}$ ($x \ne y$) has $L_i(x, y) > 0$ or $L_i(y, x) > 0$
for some $i$, then a unique interior $f$-projection centroid $M_n^f$ exists. -/
theorem exists_isUniqueGenFProjCentroid_of_pos_edge {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hedge : ∀ ⦃x y : X⦄, x ≠ y → ∃ i, 0 < L i x y ∨ 0 < L i y x) :
    ∃ M₀, IsUniqueGenFProjCentroid π f L M₀ := by
  have hne_supp : ∀ ⦃x y : X⦄, x ≠ y → (edgeSupport π L x y).Nonempty := fun x y hxy ↦ by
    obtain ⟨i, hi | hi⟩ := hedge hxy
    · exact ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_pos (hπ x) hi⟩⟩
    · exact ⟨Sum.inr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_pos (hπ y) hi⟩⟩
  have hex_edge : ∀ (x y : X), x ≠ y → ∃ a₀ > 0, ∀ a > 0,
      edgePhi π f L x y a₀ ≤ edgePhi π f L x y a ∧
        (edgePhi π f L x y a = edgePhi π f L x y a₀ ↔ a = a₀) := fun x y hxy ↦
    exists_unique_pos_min_weighted_sum (edgeSupport π L x y) (hne_supp hxy)
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2) hf hf1 hf'
  let aStar : X → X → ℝ := fun x y ↦ if hxy : x ≠ y then (hex_edge x y hxy).choose else 0
  have haStar : ∀ ⦃x y : X⦄, x ≠ y → 0 < aStar x y ∧ ∀ a > 0,
      edgePhi π f L x y (aStar x y) ≤ edgePhi π f L x y a ∧
        (edgePhi π f L x y a = edgePhi π f L x y (aStar x y) ↔ a = aStar x y) := by
    intro x y hxy; dsimp only [aStar]; split_ifs; exact (hex_edge x y hxy).choose_spec
  have haStar_symm : ∀ ⦃x y : X⦄, x ≠ y → aStar x y = aStar y x := fun x y hxy ↦ by
    have h1 := ((haStar hxy).2 _ (haStar (Ne.symm hxy)).1).1
    have h2 := ((haStar (Ne.symm hxy)).2 _ (haStar hxy).1).1
    rw [← edgePhi_eq_swap π f L x y (aStar y x), ← edgePhi_eq_swap π f L x y (aStar x y)] at h2
    exact (((haStar hxy).2 _ (haStar (Ne.symm hxy)).1).2.mp (le_antisymm h2 h1)).symm
  let M₀ : Matrix X X ℝ := jumpRateMatrix fun x y ↦ aStar x y / π x
  have hM₀_flux : ∀ ⦃x y : X⦄, x ≠ y → π x * M₀ x y = aStar x y := fun x y hxy ↦ by
    change π x * jumpRateMatrix (fun u v ↦ aStar u v / π u) x y = aStar x y
    rw [jumpRateMatrix_of_ne _ hxy, mul_div_cancel₀ _ (hπ x).ne']
  have hM₀_rev : IsPosReversibleGenerator π M₀ := isPosReversibleGenerator_jumpRateMatrix
    (fun x y hxy ↦ div_pos (haStar hxy).1 (hπ x)) (fun x y hxy ↦ by
      rw [mul_div_cancel₀ _ (hπ x).ne', mul_div_cancel₀ _ (hπ y).ne', haStar_symm hxy])
  refine ⟨M₀, hM₀_rev, fun M hM ↦ ?_⟩
  rw [genFProjCentroidObj_eq_half_sum_edgePhi hπ f hL hM₀_rev.isReversibleGenerator,
    genFProjCentroidObj_eq_half_sum_edgePhi hπ f hL hM.isReversibleGenerator]
  have hterm_le : ∀ x : X, ∀ y ∈ Finset.univ.erase x,
      edgePhi π f L x y (π x * M₀ x y) ≤ edgePhi π f L x y (π x * M x y) := fun x y hy ↦ by
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    rw [hM₀_flux hxy]; exact ((haStar hxy).2 _ (mul_pos (hπ x) (hM.hasPosOffDiag hxy))).1
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ Finset.sum_le_sum (hterm_le x)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩⟩
  have hdiff_zero : ∑ x : X, ∑ y ∈ Finset.univ.erase x,
      (edgePhi π f L x y (π x * M x y) - edgePhi π f L x y (π x * M₀ x y)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]; linarith
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y hy ↦ sub_nonneg.mpr (hterm_le x y hy)).mp hdiff_zero
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [hM.isMarkovGenerator.row_sum, hM₀_rev.isMarkovGenerator.row_sum])
    (fun x y hxy ↦ mul_left_cancel₀ (hπ x).ne' ?_)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
    sub_nonneg.mpr (hterm_le x z hz)).mp (houter x (Finset.mem_univ x))
  have hxy_eq := sub_eq_zero.mp (hinner y (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩))
  rw [hM₀_flux hxy] at hxy_eq ⊢
  exact ((haStar hxy).2 _ (mul_pos (hπ x) (hM.hasPosOffDiag hxy))).2.mp hxy_eq
/-- **Existence and uniqueness of the $f$-projection centroid $M_n^f$** under strictly convex $f$
on $(0, \infty)$ with $f(1) = 0$ and $f'(1) = 0$. -/
theorem existsUnique_genFProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) : ∃! M₀, IsUniqueGenFProjCentroid π f L M₀ := by
  obtain ⟨M₀, hM₀⟩ := exists_isUniqueGenFProjCentroid_of_pos_edge hπ hf hf1 hf' hL
    (fun _ _ hxy ↦ ⟨⟨0, hn⟩, Or.inl (hL_pos ⟨0, hn⟩ hxy)⟩)
  exact ⟨M₀, hM₀, fun _ hM₁ ↦ hM₁.eq hM₀⟩
/-- **Existence and uniqueness of the $f^*$-projection centroid $M_n^{f^*}$** deduced via strict
convexity and zero derivative at $1$ of `starConjugate f`. -/
theorem existsUnique_genFStarProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hf' : HasDerivAt f 0 1)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) : ∃! M₀, IsUniqueGenFStarProjCentroid π f L M₀ := by
  obtain ⟨M₀, hM₀, huniq⟩ := existsUnique_genFProjCentroid hn hπ
    (strictConvexOn_Ioi_starConjugate hf) (by rw [starConjugate_one, hf1])
    (hasDerivAt_starConjugate_one hf1 hf') hL hL_pos
  exact ⟨M₀, (isUniqueGenFStarProjCentroid_iff_starConjugate hL_pos).mpr hM₀, fun M₁ hM₁ ↦
    huniq M₁ ((isUniqueGenFStarProjCentroid_iff_starConjugate hL_pos).mp hM₁)⟩
end ExistenceAndUniqueness

/-! ### 3. Single-Chain Kullback–Leibler Projections -/
section SingleChainKL

private lemma mul_klFun_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * klFun (a / b) = a * (Real.log a - Real.log b) + b - a := by
  rw [klFun_apply, Real.log_div ha.ne' hb.ne']; field_simp [hb.ne']

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sum_offDiag_eq_zero_of_antisymm {g : X → X → ℝ}
    (hanti : ∀ ⦃x y : X⦄, x ≠ y → g y x = -g x y) :
    ∑ x : X, ∑ y ∈ Finset.univ.erase x, g x y = 0 := by
  have hswap := sum_offDiag_swap_local g
  have hneg : ∑ x : X, ∑ y ∈ Finset.univ.erase x, g y x =
      -∑ x : X, ∑ y ∈ Finset.univ.erase x, g x y := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ hy ↦ hanti (Finset.ne_of_mem_erase hy).symm
  linarith
/-- **Pythagorean identity for $D_{\mathrm{KL}}$ ($f$-projection $P_0$, geometric mean)**. -/
theorem genKLDiv_pythagorean_f {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genKLDiv π Mbar L =
      genKLDiv π Mbar (powerMeanRev π 0 L) + genKLDiv π (powerMeanRev π 0 L) L := by
  let P := powerMeanRev π 0 L
  have hP := isPosReversibleGenerator_powerMeanRev hπ 0 hL hL_pos
  refine sub_eq_zero.mp ?_
  rw [genKLDiv_def, genKLDiv_def, genKLDiv_def, genFDiv_def, genFDiv_def, genFDiv_def]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_).trans
    (sum_offDiag_eq_zero_of_antisymm (g := fun x y ↦ (1 / 2 : ℝ) *
      (π x * Mbar x y - π x * P x y) * (Real.log (π y * L y x) - Real.log (π x * L x y)))
      fun x y _ ↦ by rw [hMbar.detailed_balance y x, hP.detailed_balance y x]; ring)
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  have hLxy : 0 < L x y := hL_pos hxy
  have hLπxy : 0 < piDual π L x y := (hL_pos.piDual hπ) hxy
  have hlogP : Real.log (powerMeanRev π 0 L x y) =
      (1 / 2 : ℝ) * (Real.log (L x y) + Real.log (piDual π L x y)) := by
    rw [powerMeanRev_zero_of_ne hπ hL hxy, Real.log_sqrt (mul_pos hLxy hLπxy).le,
      Real.log_mul hLxy.ne' hLπxy.ne']; ring
  have hflux := congrArg Real.log (mul_piDual_of_ne (hπ x).ne' hxy : π x * piDual π L x y = _)
  rw [Real.log_mul (hπ x).ne' hLπxy.ne',
    Real.log_mul (hπ y).ne' (hL_pos (Ne.symm hxy)).ne'] at hflux
  have hlogLπ : Real.log (piDual π L x y) - Real.log (L x y) =
      Real.log (π y * L y x) - Real.log (π x * L x y) := by
    rw [Real.log_mul (hπ y).ne' (hL_pos (Ne.symm hxy)).ne',
      Real.log_mul (hπ x).ne' hLxy.ne']; linarith
  rw [mul_klFun_div_of_pos (hMbar.hasPosOffDiag hxy) hLxy,
    mul_klFun_div_of_pos (hMbar.hasPosOffDiag hxy) (hP.hasPosOffDiag hxy),
    mul_klFun_div_of_pos (hP.hasPosOffDiag hxy) hLxy, hlogP]
  change _ = _
  linear_combination (1 / 2 : ℝ) * (π x * Mbar x y - π x * powerMeanRev π 0 L x y) * hlogLπ
/-- **Pythagorean identity for $D_{\mathrm{KL}}$ ($f^*$-projection $P_1$, additive mean)**. -/
theorem genKLDiv_pythagorean_fStar {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) {Mbar : Matrix X X ℝ}
    (hMbar : IsPosReversibleGenerator π Mbar) :
    genKLDiv π L Mbar =
      genKLDiv π L (powerMeanRev π 1 L) + genKLDiv π (powerMeanRev π 1 L) Mbar := by
  let P := powerMeanRev π 1 L
  have hP := isPosReversibleGenerator_powerMeanRev hπ 1 hL hL_pos
  refine sub_eq_zero.mp ?_
  rw [genKLDiv_def, genKLDiv_def, genKLDiv_def, genFDiv_def, genFDiv_def, genFDiv_def]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_).trans
    (sum_offDiag_eq_zero_of_antisymm (g := fun x y ↦ (1 / 2 : ℝ) *
      (π y * L y x - π x * L x y) * (Real.log (π x * Mbar x y) - Real.log (π x * P x y)))
      fun x y _ ↦ by rw [hMbar.detailed_balance y x, hP.detailed_balance y x]; ring)
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
  have hflux : π x * (powerMeanRev π 1 L x y - L x y) =
      (1 / 2 : ℝ) * (π y * L y x - π x * L x y) := by
    rw [powerMeanRev_one_of_ne hπ hL hxy]
    linear_combination (1 / 2 : ℝ) * mul_piDual_of_ne (hπ x).ne' hxy
  have hlog : Real.log (Mbar x y) - Real.log (powerMeanRev π 1 L x y) =
      Real.log (π x * Mbar x y) - Real.log (π x * powerMeanRev π 1 L x y) := by
    rw [Real.log_mul (hπ x).ne' (hMbar.hasPosOffDiag hxy).ne',
      Real.log_mul (hπ x).ne' (hP.hasPosOffDiag hxy).ne']; ring
  rw [mul_klFun_div_of_pos (hL_pos hxy) (hMbar.hasPosOffDiag hxy),
    mul_klFun_div_of_pos (hL_pos hxy) (hP.hasPosOffDiag hxy),
    mul_klFun_div_of_pos (hP.hasPosOffDiag hxy) (hMbar.hasPosOffDiag hxy)]
  linear_combination
    (Real.log (π x * Mbar x y) - Real.log (π x * powerMeanRev π 1 L x y)) * hflux +
      π x * (powerMeanRev π 1 L x y - L x y) * hlog
/-- **Unique $f$-projection for $D_{\mathrm{KL}}$**: $P_0$ (`powerMeanRev π 0 L`). -/
theorem isUniqueGenFProj_klFun {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFProj π klFun L (powerMeanRev π 0 L) :=
  isUniqueGenFProj_of_pythagorean hπ klFun_one (fun _ ht ht1 ↦ klFun_pos_of_ne_one ht ht1)
    (isPosReversibleGenerator_powerMeanRev hπ 0 hL hL_pos)
    (fun _ hM ↦ by simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_f hπ hL hL_pos hM)
/-- **Unique $f^*$-projection for $D_{\mathrm{KL}}$**: $P_1$ (`powerMeanRev π 1 L`). -/
theorem isUniqueGenFStarProj_klFun {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (hL_pos : HasPosOffDiag L) :
    IsUniqueGenFStarProj π klFun L (powerMeanRev π 1 L) :=
  isUniqueGenFStarProj_of_pythagorean hπ klFun_one (fun _ ht ht1 ↦ klFun_pos_of_ne_one ht ht1)
    (isPosReversibleGenerator_powerMeanRev hπ 1 hL hL_pos)
    (fun _ hM ↦ by simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_fStar hπ hL hL_pos hM)
end SingleChainKL

/-! ### 4. Explicit Projection Centroids -/
section ExplicitCentroids
variable {X : Type*} [Fintype X] {n : ℕ}

/-- Explicit $f$-projection centroid $M_n^f$ under $\alpha$-divergence. -/
noncomputable def alphaFProjCentroid (π : X → ℝ) (α : ℝ) (L : Fin n → Matrix X X ℝ) :
    Matrix X X ℝ := jumpRateMatrix fun x y ↦
  ((1 / (n : ℝ)) * ∑ i : Fin n,
    (powerMeanRev π (((1 - α) : ℝ) : EReal) (L i) x y) ^ (1 - α)) ^ (1 / (1 - α))
/-- Definitional expansion of `alphaFProjCentroid`. -/
theorem alphaFProjCentroid_def (π : X → ℝ) (α : ℝ) (L : Fin n → Matrix X X ℝ) :
    alphaFProjCentroid π α L = jumpRateMatrix fun x y ↦ ((1 / (n : ℝ)) * ∑ i : Fin n,
      (powerMeanRev π (((1 - α) : ℝ) : EReal) (L i) x y) ^ (1 - α)) ^ (1 / (1 - α)) := by rfl
/-- Off-diagonal evaluation of `alphaFProjCentroid`. -/
@[simp, grind =] theorem alphaFProjCentroid_of_ne (π : X → ℝ) (α : ℝ)
    (L : Fin n → Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    alphaFProjCentroid π α L x y = ((1 / (n : ℝ)) * ∑ i : Fin n,
      (powerMeanRev π (((1 - α) : ℝ) : EReal) (L i) x y) ^ (1 - α)) ^ (1 / (1 - α)) := by
  exact jumpRateMatrix_of_ne _ hxy
/-- Explicit $f^*$-projection centroid $M_n^{f^*}$ under $\alpha$-divergence. -/
noncomputable def alphaFStarProjCentroid (π : X → ℝ) (α : ℝ) (L : Fin n → Matrix X X ℝ) :
    Matrix X X ℝ := jumpRateMatrix fun x y ↦
  ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (α : EReal) (L i) x y) ^ α) ^ (1 / α)
/-- Definitional expansion of `alphaFStarProjCentroid`. -/
theorem alphaFStarProjCentroid_def (π : X → ℝ) (α : ℝ) (L : Fin n → Matrix X X ℝ) :
    alphaFStarProjCentroid π α L = jumpRateMatrix fun x y ↦
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (α : EReal) (L i) x y) ^ α) ^ (1 / α) := by rfl
/-- Off-diagonal evaluation of `alphaFStarProjCentroid`. -/
@[simp, grind =] theorem alphaFStarProjCentroid_of_ne (π : X → ℝ) (α : ℝ)
    (L : Fin n → Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    alphaFStarProjCentroid π α L x y =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (α : EReal) (L i) x y) ^ α) ^ (1 / α) := by
  exact jumpRateMatrix_of_ne _ hxy
/-- Explicit $f$-projection centroid $M_n^f$ under $\chi^2$-divergence. -/
noncomputable def chiSqFProjCentroid (π : X → ℝ) (L : Fin n → Matrix X X ℝ) : Matrix X X ℝ :=
  jumpRateMatrix fun x y ↦ ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (-1) (L i) x y)⁻¹)⁻¹
/-- Definitional expansion of `chiSqFProjCentroid`. -/
theorem chiSqFProjCentroid_def (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    chiSqFProjCentroid π L = jumpRateMatrix fun x y ↦
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (-1) (L i) x y)⁻¹)⁻¹ := by rfl
/-- Off-diagonal evaluation of `chiSqFProjCentroid`. -/
@[simp, grind =] theorem chiSqFProjCentroid_of_ne (π : X → ℝ) (L : Fin n → Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) : chiSqFProjCentroid π L x y =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π (-1) (L i) x y)⁻¹)⁻¹ := by
  exact jumpRateMatrix_of_ne _ hxy
/-- Explicit $f^*$-projection centroid $M_n^{f^*}$ under $\chi^2$-divergence. -/
noncomputable def chiSqFStarProjCentroid (π : X → ℝ) (L : Fin n → Matrix X X ℝ) : Matrix X X ℝ :=
  jumpRateMatrix fun x y ↦
    ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π 2 (L i) x y) ^ 2) ^ (1 / 2 : ℝ)
/-- Definitional expansion of `chiSqFStarProjCentroid`. -/
theorem chiSqFStarProjCentroid_def (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    chiSqFStarProjCentroid π L = jumpRateMatrix fun x y ↦
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π 2 (L i) x y) ^ 2) ^ (1 / 2 : ℝ) := by rfl
/-- Off-diagonal evaluation of `chiSqFStarProjCentroid`. -/
@[simp, grind =] theorem chiSqFStarProjCentroid_of_ne (π : X → ℝ) (L : Fin n → Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) : chiSqFStarProjCentroid π L x y =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (powerMeanRev π 2 (L i) x y) ^ 2) ^ (1 / 2 : ℝ) := by
  exact jumpRateMatrix_of_ne _ hxy
/-- **$\chi^2$ left centroid as the $\alpha = 2$ specialization of `alphaFProjCentroid`**. -/
theorem chiSqFProjCentroid_eq_alphaFProjCentroid_two (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    chiSqFProjCentroid π L = alphaFProjCentroid π 2 L := by
  exact jumpRateMatrix_congr_offDiag fun _ _ _ ↦ by
    have h1 : (1 - (2 : ℝ)) = -1 := by norm_num
    have h2 : (((1 - (2 : ℝ)) : ℝ) : EReal) = (-1 : EReal) := by norm_num
    have h3 : (1 / (-1 : ℝ)) = -1 := by norm_num
    rw [h2, h1, h3, Real.rpow_neg_one]; simp_rw [Real.rpow_neg_one]
/-- **$\chi^2$ right centroid as the $\alpha = 2$ specialization of `alphaFStarProjCentroid`**. -/
theorem chiSqFStarProjCentroid_eq_alphaFStarProjCentroid_two (π : X → ℝ)
    (L : Fin n → Matrix X X ℝ) : chiSqFStarProjCentroid π L = alphaFStarProjCentroid π 2 L := by
  exact jumpRateMatrix_congr_offDiag fun _ _ _ ↦ by
    have hc : ((2 : ℝ) : EReal) = (2 : EReal) := by norm_cast
    rw [hc]; simp_rw [Real.rpow_two]
/-- Explicit $f$- and $f^*$-projection centroid under squared Hellinger distance. -/
noncomputable def hellingerProjCentroid (π : X → ℝ) (L : Fin n → Matrix X X ℝ) : Matrix X X ℝ :=
  jumpRateMatrix fun x y ↦
    ((1 / (n : ℝ)) * ∑ i : Fin n, √(powerMeanRev π ((1 / 2 : ℝ) : EReal) (L i) x y)) ^ 2
/-- Definitional expansion of `hellingerProjCentroid`. -/
theorem hellingerProjCentroid_def (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    hellingerProjCentroid π L = jumpRateMatrix fun x y ↦
      ((1 / (n : ℝ)) * ∑ i : Fin n, √(powerMeanRev π ((1 / 2 : ℝ) : EReal) (L i) x y)) ^ 2 := by rfl
/-- Off-diagonal evaluation of `hellingerProjCentroid`. -/
@[simp, grind =] theorem hellingerProjCentroid_of_ne (π : X → ℝ) (L : Fin n → Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) : hellingerProjCentroid π L x y =
      ((1 / (n : ℝ)) * ∑ i : Fin n, √(powerMeanRev π ((1 / 2 : ℝ) : EReal) (L i) x y)) ^ 2 := by
  exact jumpRateMatrix_of_ne _ hxy
/-- **Squared Hellinger centroid as the $\alpha = 1/2$ specialization of `alphaFProjCentroid`**. -/
theorem hellingerProjCentroid_eq_alphaFProjCentroid_half (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    hellingerProjCentroid π L = alphaFProjCentroid π (1 / 2) L := by
  exact jumpRateMatrix_congr_offDiag fun _ _ _ ↦ by
    have h1 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    have h2 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
    rw [h1, h2, Real.rpow_two]; simp_rw [Real.sqrt_eq_rpow]
/-- Explicit $f$-projection centroid $M_n^f$ under Kullback–Leibler divergence. -/
noncomputable def klFProjCentroid (π : X → ℝ) (L : Fin n → Matrix X X ℝ) : Matrix X X ℝ :=
  jumpRateMatrix fun x y ↦ (∏ i : Fin n, powerMeanRev π 0 (L i) x y) ^ (1 / (n : ℝ))
/-- Definitional expansion of `klFProjCentroid`. -/
theorem klFProjCentroid_def (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    klFProjCentroid π L = jumpRateMatrix fun x y ↦
      (∏ i : Fin n, powerMeanRev π 0 (L i) x y) ^ (1 / (n : ℝ)) := by rfl
/-- Off-diagonal evaluation of `klFProjCentroid`. -/
@[simp, grind =] theorem klFProjCentroid_of_ne (π : X → ℝ) (L : Fin n → Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    klFProjCentroid π L x y = (∏ i : Fin n, powerMeanRev π 0 (L i) x y) ^ (1 / (n : ℝ)) := by
  exact jumpRateMatrix_of_ne _ hxy
/-- Explicit $f^*$-projection centroid $M_n^{f^*}$ under Kullback–Leibler divergence. -/
noncomputable def klFStarProjCentroid (π : X → ℝ) (L : Fin n → Matrix X X ℝ) : Matrix X X ℝ :=
  jumpRateMatrix fun x y ↦ (1 / (n : ℝ)) * ∑ i : Fin n, powerMeanRev π 1 (L i) x y
/-- Definitional expansion of `klFStarProjCentroid`. -/
theorem klFStarProjCentroid_def (π : X → ℝ) (L : Fin n → Matrix X X ℝ) :
    klFStarProjCentroid π L = jumpRateMatrix fun x y ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, powerMeanRev π 1 (L i) x y := by rfl
/-- Off-diagonal evaluation of `klFStarProjCentroid`. -/
@[simp, grind =] theorem klFStarProjCentroid_of_ne (π : X → ℝ) (L : Fin n → Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    klFStarProjCentroid π L x y = (1 / (n : ℝ)) * ∑ i : Fin n, powerMeanRev π 1 (L i) x y := by
  exact jumpRateMatrix_of_ne _ hxy

private lemma isPosRev_jumpRateMatrix_of_homog {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {Q : Fin n → Matrix X X ℝ} (hQ : ∀ i, IsPosReversibleGenerator π (Q i))
    {F : (Fin n → ℝ) → ℝ} (hpos : ∀ u, (∀ i, 0 < u i) → 0 < F u)
    (hhom : ∀ c > 0, ∀ u, (∀ i, 0 < u i) → F (fun i ↦ c * u i) = c * F u) :
    IsPosReversibleGenerator π (jumpRateMatrix fun x y ↦ F fun i ↦ Q i x y) :=
  isPosReversibleGenerator_jumpRateMatrix
    (fun x y hxy ↦ hpos _ fun i ↦ (hQ i).hasPosOffDiag hxy)
    (fun x y hxy ↦ by
      rw [← hhom (π x) (hπ x) _ (fun i ↦ (hQ i).hasPosOffDiag hxy),
        ← hhom (π y) (hπ y) _ (fun i ↦ (hQ i).hasPosOffDiag (Ne.symm hxy))]
      exact congrArg F (funext fun i ↦ (hQ i).detailed_balance x y))
private lemma isPosRev_alphaFStarProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsPosReversibleGenerator π (alphaFStarProjCentroid π α L) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine isPosRev_jumpRateMatrix_of_homog hπ
    (fun i ↦ isPosReversibleGenerator_powerMeanRev hπ (α : EReal) (hL i) (hL_pos i))
    (fun u hu ↦ Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hn_pos)
      (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hu i) α) hne)) _) fun c hc u hu ↦ ?_
  have havg : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, u i ^ α := mul_nonneg (one_div_nonneg.mpr hn_pos.le)
    (Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hu i) α) hne).le
  have hinner : ((1 / (n : ℝ)) * ∑ i : Fin n, (c * u i) ^ α) =
      c ^ α * ((1 / (n : ℝ)) * ∑ i : Fin n, u i ^ α) := by
    simp_rw [Real.mul_rpow hc.le (hu _).le, ← Finset.mul_sum]; ring
  rw [hinner, Real.mul_rpow (Real.rpow_nonneg hc.le α) havg, ← Real.rpow_mul hc.le,
    mul_one_div_cancel hα0, Real.rpow_one]
private lemma isPosRev_alphaFProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα1 : α ≠ 1) {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsPosReversibleGenerator π (alphaFProjCentroid π α L) :=
  isPosRev_alphaFStarProjCentroid hn hπ (sub_ne_zero.mpr hα1.symm) hL hL_pos
private lemma isPosRev_klFProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) : IsPosReversibleGenerator π (klFProjCentroid π L) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine isPosRev_jumpRateMatrix_of_homog hπ
    (fun i ↦ isPosReversibleGenerator_powerMeanRev hπ 0 (hL i) (hL_pos i))
    (fun u hu ↦ Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hu i) _) fun c hc u hu ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.mul_rpow (pow_nonneg hc.le n) (Finset.prod_pos fun i _ ↦ hu i).le,
    ← Real.rpow_natCast c n, ← Real.rpow_mul hc.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
private lemma isPosRev_klFStarProjCentroid (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsPosReversibleGenerator π (klFStarProjCentroid π L) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact isPosRev_jumpRateMatrix_of_homog hπ
    (fun i ↦ isPosReversibleGenerator_powerMeanRev hπ 1 (hL i) (hL_pos i))
    (fun u hu ↦ mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn))
      (Finset.sum_pos (fun i _ ↦ hu i) hne))
    (fun _ _ _ _ ↦ by simp_rw [← Finset.mul_sum]; ring)

variable [DecidableEq X]

private lemma sum_genFDiv_eq (π : X → ℝ) (f : ℝ → ℝ) (A B : Fin n → Matrix X X ℝ) :
    ∑ i : Fin n, genFDiv π f (A i) (B i) =
      ∑ x : X, π x * ∑ y ∈ Finset.univ.erase x, ∑ i : Fin n, B i x y * f (A i x y / B i x y) := by
  symm; simp only [genFDiv_def]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n))]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma centroid_pythagorean_fStar_of_pointwise (π : X → ℝ) (f : ℝ → ℝ)
    {L Q : Fin n → Matrix X X ℝ} {C M : Matrix X X ℝ}
    (hpy_M : ∀ i, genFDiv π f (L i) M = genFDiv π f (L i) (Q i) + genFDiv π f (Q i) M)
    (hpy_C : ∀ i, genFDiv π f (L i) C = genFDiv π f (L i) (Q i) + genFDiv π f (Q i) C)
    (hpt : ∀ ⦃x y : X⦄, x ≠ y → (∑ i : Fin n, M x y * f (Q i x y / M x y)) =
      (∑ i : Fin n, C x y * f (Q i x y / C x y)) + (n : ℝ) * (M x y * f (C x y / M x y))) :
    genFStarProjCentroidObj π f L M =
      genFStarProjCentroidObj π f L C + (n : ℝ) * genFDiv π f C M := by
  have hmid : (∑ i : Fin n, genFDiv π f (Q i) M) =
      (∑ i : Fin n, genFDiv π f (Q i) C) + (n : ℝ) * genFDiv π f C M := by
    rw [sum_genFDiv_eq, sum_genFDiv_eq, genFDiv_def, Finset.mul_sum _ _ (n : ℝ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_left_comm (n : ℝ) (π x), ← mul_add]; refine congrArg (π x * ·) ?_
    rw [Finset.mul_sum _ _ (n : ℝ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hy ↦ hpt (Finset.ne_of_mem_erase hy).symm
  simp only [genFStarProjCentroidObj_def]
  have hM := (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpy_M i).trans
    Finset.sum_add_distrib
  have hC := (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpy_C i).trans
    Finset.sum_add_distrib
  linarith
private lemma centroid_pythagorean_f_of_pointwise (π : X → ℝ) (f : ℝ → ℝ)
    {L Q : Fin n → Matrix X X ℝ} {C M : Matrix X X ℝ}
    (hpy_M : ∀ i, genFDiv π f M (L i) = genFDiv π f M (Q i) + genFDiv π f (Q i) (L i))
    (hpy_C : ∀ i, genFDiv π f C (L i) = genFDiv π f C (Q i) + genFDiv π f (Q i) (L i))
    (hpt : ∀ ⦃x y : X⦄, x ≠ y → (∑ i : Fin n, Q i x y * f (M x y / Q i x y)) =
      (n : ℝ) * (C x y * f (M x y / C x y)) + ∑ i : Fin n, Q i x y * f (C x y / Q i x y)) :
    genFProjCentroidObj π f L M = (n : ℝ) * genFDiv π f M C + genFProjCentroidObj π f L C := by
  have hmid : (∑ i : Fin n, genFDiv π f M (Q i)) =
      (n : ℝ) * genFDiv π f M C + ∑ i : Fin n, genFDiv π f C (Q i) := by
    rw [sum_genFDiv_eq, sum_genFDiv_eq, genFDiv_def, Finset.mul_sum _ _ (n : ℝ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_left_comm (n : ℝ) (π x), ← mul_add]; refine congrArg (π x * ·) ?_
    rw [Finset.mul_sum _ _ (n : ℝ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hy ↦ hpt (Finset.ne_of_mem_erase hy).symm
  simp only [genFProjCentroidObj_def]
  have hM := (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpy_M i).trans
    Finset.sum_add_distrib
  have hC := (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpy_C i).trans
    Finset.sum_add_distrib
  linarith
/-- **Centroid Pythagorean identity for $D_\alpha$ ($f^*$-projection centroid $M_n^{f^*}$)**. -/
theorem genAlphaDiv_centroid_pythagorean_fStar (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Fin n → Matrix X X ℝ}
    (hL : ∀ i, (L i).IsMarkovGenerator) (hL_pos : ∀ i, HasPosOffDiag (L i))
    {M : Matrix X X ℝ} (hM : IsPosReversibleGenerator π M) :
    genFStarProjCentroidObj π (alphaDivGen α) L M =
      genFStarProjCentroidObj π (alphaDivGen α) L (alphaFStarProjCentroid π α L) +
        (n : ℝ) * genAlphaDiv π α (alphaFStarProjCentroid π α L) M := by
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Q : Fin n → Matrix X X ℝ := fun i ↦ powerMeanRev π (α : EReal) (L i)
  have hQ_pos := fun i ↦ hasPosOffDiag_powerMeanRev hπ (α : EReal) (hL_pos i)
  have hC := isPosRev_alphaFStarProjCentroid hn hπ hα0 hL hL_pos
  have hexp : ∀ {u v : ℝ}, 0 < u → 0 < v → v * alphaDivGen α (u / v) =
      (u ^ α * v ^ (1 - α) - α * u - (1 - α) * v) / (α * (α - 1)) := fun {u v} hu hv ↦ by
    rw [alphaDivGen_of_pos α (div_pos hu hv), Real.div_rpow hu.le hv.le]
    have hvpow : v * (v ^ α)⁻¹ = v ^ (1 - α) := by
      calc v * (v ^ α)⁻¹ = v ^ (1 : ℝ) * v ^ (-α) := by rw [Real.rpow_one, Real.rpow_neg hv.le]
        _ = v ^ (1 - α) := by rw [← Real.rpow_add hv, sub_eq_add_neg]
    have hvdiv : v * (u ^ α / v ^ α) = u ^ α * v ^ (1 - α) := by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm v, mul_assoc, hvpow]
    have hvlin : v * (α * (u / v)) = α * u := by field_simp [hv.ne']
    calc v * ((u ^ α / v ^ α - α * (u / v) - (1 - α)) / (α * (α - 1)))
        = (v * (u ^ α / v ^ α) - v * (α * (u / v)) - (1 - α) * v) / (α * (α - 1)) := by ring
      _ = _ := by rw [hvdiv, hvlin]
  rw [genAlphaDiv_def]
  refine centroid_pythagorean_fStar_of_pointwise π (alphaDivGen α)
    (fun i ↦ by
      simp_rw [← genAlphaDiv_def]
      exact genAlphaDiv_pythagorean_fStar hπ hα0 hα1 (hL i) (hL_pos i) hM)
    (fun i ↦ by
      simp_rw [← genAlphaDiv_def]
      exact genAlphaDiv_pythagorean_fStar hπ hα0 hα1 (hL i) (hL_pos i) hC) fun x y hxy ↦ ?_
  have hc : 0 < alphaFStarProjCentroid π α L x y := hC.hasPosOffDiag hxy
  have hC_pow : (n : ℝ) * (alphaFStarProjCentroid π α L x y) ^ α = ∑ i : Fin n, Q i x y ^ α := by
    have hsum_pos : 0 < ∑ i : Fin n, Q i x y ^ α :=
      Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hQ_pos i hxy) α) hne_fin
    rw [alphaFStarProjCentroid_of_ne π α L hxy,
      ← Real.rpow_mul (mul_pos (one_div_pos.mpr hn_pos) hsum_pos).le,
      one_div_mul_cancel hα0, Real.rpow_one]; field_simp [hn_pos.ne']
  have hpt : ∀ {v : ℝ}, 0 < v → (∑ i : Fin n, v * alphaDivGen α (Q i x y / v)) =
      ((∑ i : Fin n, Q i x y ^ α) * v ^ (1 - α) - α * (∑ i : Fin n, Q i x y) -
        (n : ℝ) * (1 - α) * v) / (α * (α - 1)) := fun {v} hv ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ hexp (hQ_pos i hxy) hv).trans ?_
    rw [← Finset.sum_div]; congr 1
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hc_one : (alphaFStarProjCentroid π α L x y) ^ α *
      (alphaFStarProjCentroid π α L x y) ^ (1 - α) = alphaFStarProjCentroid π α L x y := by
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  rw [hpt (hM.hasPosOffDiag hxy), hpt hc, hexp hc (hM.hasPosOffDiag hxy), ← hC_pow]
  linear_combination -((n : ℝ) / (α * (α - 1))) * hc_one
/-- **Centroid Pythagorean identity for $D_\alpha$ ($f$-projection centroid $M_n^f$)**. -/
theorem genAlphaDiv_centroid_pythagorean_f (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Fin n → Matrix X X ℝ}
    (hL : ∀ i, (L i).IsMarkovGenerator) (hL_pos : ∀ i, HasPosOffDiag (L i))
    {M : Matrix X X ℝ} (hM : IsPosReversibleGenerator π M) :
    genFProjCentroidObj π (alphaDivGen α) L M =
      (n : ℝ) * genAlphaDiv π α M (alphaFProjCentroid π α L) +
        genFProjCentroidObj π (alphaDivGen α) L (alphaFProjCentroid π α L) := by
  have hC := isPosRev_alphaFProjCentroid hn hπ hα1 hL hL_pos
  have hdual := genAlphaDiv_centroid_pythagorean_fStar hn hπ (sub_ne_zero.mpr hα1.symm)
    (fun h ↦ hα0 (by linarith)) hL hL_pos hM
  have hobj_M : genFProjCentroidObj π (alphaDivGen α) L M =
      genFStarProjCentroidObj π (alphaDivGen (1 - α)) L M :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [← genAlphaDiv_def]; exact genAlphaDiv_eq_conj π α hM.hasPosOffDiag (hL_pos i)
  have hobj_C : genFProjCentroidObj π (alphaDivGen α) L (alphaFProjCentroid π α L) =
      genFStarProjCentroidObj π (alphaDivGen (1 - α)) L (alphaFStarProjCentroid π (1 - α) L) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [← genAlphaDiv_def]; exact genAlphaDiv_eq_conj π α hC.hasPosOffDiag (hL_pos i)
  have hMC : genAlphaDiv π α M (alphaFProjCentroid π α L) =
      genAlphaDiv π (1 - α) (alphaFStarProjCentroid π (1 - α) L) M :=
    genAlphaDiv_eq_conj π α hM.hasPosOffDiag hC.hasPosOffDiag
  rw [hobj_M, hobj_C, hMC]; linarith
/-- **Unique $f$-projection centroid under $\alpha$-divergence**. -/
theorem isUniqueGenFProjCentroid_alphaDivGen (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Fin n → Matrix X X ℝ}
    (hL : ∀ i, (L i).IsMarkovGenerator) (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFProjCentroid π (alphaDivGen α) L (alphaFProjCentroid π α L) :=
  isUniqueGenFProjCentroid_of_pythagorean hn hπ (alphaDivGen_one α)
    (fun _ ht ht1 ↦ alphaDivGen_pos_of_ne_one hα0 hα1 ht ht1)
    (isPosRev_alphaFProjCentroid hn hπ hα1 hL hL_pos)
    (fun _ hM ↦ by
      simp_rw [← genAlphaDiv_def]
      exact genAlphaDiv_centroid_pythagorean_f hn hπ hα0 hα1 hL hL_pos hM)
/-- **Unique $f^*$-projection centroid under $\alpha$-divergence**. -/
theorem isUniqueGenFStarProjCentroid_alphaDivGen (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) {L : Fin n → Matrix X X ℝ}
    (hL : ∀ i, (L i).IsMarkovGenerator) (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFStarProjCentroid π (alphaDivGen α) L (alphaFStarProjCentroid π α L) :=
  isUniqueGenFStarProjCentroid_of_pythagorean hn hπ (alphaDivGen_one α)
    (fun _ ht ht1 ↦ alphaDivGen_pos_of_ne_one hα0 hα1 ht ht1)
    (isPosRev_alphaFStarProjCentroid hn hπ hα0 hL hL_pos)
    (fun _ hM ↦ by
      simp_rw [← genAlphaDiv_def]
      exact genAlphaDiv_centroid_pythagorean_fStar hn hπ hα0 hα1 hL hL_pos hM)

private lemma genFDiv_const_mul_pos (π : X → ℝ) {f g : ℝ → ℝ} {c : ℝ}
    (hfg : ∀ ⦃t : ℝ⦄, 0 < t → g t = c * f t) {A B : Matrix X X ℝ}
    (hA : HasPosOffDiag A) (hB : HasPosOffDiag B) : genFDiv π g A B = c * genFDiv π f A B := by
  rw [genFDiv_congr_pos π hfg hA hB, genFDiv_def, genFDiv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isUniqueGenFProjCentroid_of_const_mul {π : X → ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hfg : ∀ ⦃t : ℝ⦄, 0 < t → g t = c * f t) {L : Fin n → Matrix X X ℝ}
    (hL_pos : ∀ i, HasPosOffDiag (L i)) {M₀ : Matrix X X ℝ}
    (h : IsUniqueGenFProjCentroid π f L M₀) : IsUniqueGenFProjCentroid π g L M₀ := by
  have hsc : ∀ {M : Matrix X X ℝ}, HasPosOffDiag M →
      genFProjCentroidObj π g L M = c * genFProjCentroidObj π f L M := fun hM ↦ by
    rw [genFProjCentroidObj_def, genFProjCentroidObj_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ genFDiv_const_mul_pos π hfg hM (hL_pos i)
  refine ⟨h.1, fun M hM ↦ ?_⟩; rw [hsc h.1.hasPosOffDiag, hsc hM.hasPosOffDiag]
  exact ⟨mul_le_mul_of_nonneg_left (h.2 M hM).1 hc.le, (mul_right_inj' hc.ne').trans (h.2 M hM).2⟩
private lemma isUniqueGenFStarProjCentroid_of_const_mul {π : X → ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hfg : ∀ ⦃t : ℝ⦄, 0 < t → g t = c * f t) {L : Fin n → Matrix X X ℝ}
    (hL_pos : ∀ i, HasPosOffDiag (L i)) {M₀ : Matrix X X ℝ}
    (h : IsUniqueGenFStarProjCentroid π f L M₀) : IsUniqueGenFStarProjCentroid π g L M₀ := by
  have hsc : ∀ {M : Matrix X X ℝ}, HasPosOffDiag M →
      genFStarProjCentroidObj π g L M = c * genFStarProjCentroidObj π f L M := fun hM ↦ by
    rw [genFStarProjCentroidObj_def, genFStarProjCentroidObj_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ genFDiv_const_mul_pos π hfg (hL_pos i) hM
  refine ⟨h.1, fun M hM ↦ ?_⟩; rw [hsc h.1.hasPosOffDiag, hsc hM.hasPosOffDiag]
  exact ⟨mul_le_mul_of_nonneg_left (h.2 M hM).1 hc.le, (mul_right_inj' hc.ne').trans (h.2 M hM).2⟩
/-- **Unique $f$-projection centroid under $\chi^2$-divergence**. -/
theorem isUniqueGenFProjCentroid_chiSqDiv (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFProjCentroid π chiSqDivGen L (chiSqFProjCentroid π L) := by
  rw [chiSqFProjCentroid_eq_alphaFProjCentroid_two]
  exact isUniqueGenFProjCentroid_of_const_mul two_pos
    (fun _ ht ↦ (alphaDivGen_two_of_pos ht).symm) hL_pos
    (isUniqueGenFProjCentroid_alphaDivGen hn hπ two_ne_zero (by norm_num) hL hL_pos)
/-- **Unique $f^*$-projection centroid under $\chi^2$-divergence**. -/
theorem isUniqueGenFStarProjCentroid_chiSqDiv (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFStarProjCentroid π chiSqDivGen L (chiSqFStarProjCentroid π L) := by
  rw [chiSqFStarProjCentroid_eq_alphaFStarProjCentroid_two]
  exact isUniqueGenFStarProjCentroid_of_const_mul two_pos
    (fun _ ht ↦ (alphaDivGen_two_of_pos ht).symm) hL_pos
    (isUniqueGenFStarProjCentroid_alphaDivGen hn hπ two_ne_zero (by norm_num) hL hL_pos)
/-- **Unique $f$-projection centroid under squared Hellinger distance**. -/
theorem isUniqueGenFProjCentroid_hellingerSq (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFProjCentroid π hellingerSqDivGen L (hellingerProjCentroid π L) := by
  rw [hellingerProjCentroid_eq_alphaFProjCentroid_half]
  exact isUniqueGenFProjCentroid_of_const_mul (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ ht ↦ (alphaDivGen_half_of_pos ht).symm) hL_pos
    (isUniqueGenFProjCentroid_alphaDivGen hn hπ (by norm_num) (by norm_num) hL hL_pos)
/-- **Unique $f^*$-projection centroid under squared Hellinger distance**. -/
theorem isUniqueGenFStarProjCentroid_hellingerSq (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFStarProjCentroid π hellingerSqDivGen L (hellingerProjCentroid π L) := by
  have hsd : hellingerProjCentroid π L = alphaFStarProjCentroid π (1 / 2) L := by
    rw [hellingerProjCentroid_eq_alphaFProjCentroid_half]
    change alphaFStarProjCentroid π (1 - 1 / 2) L = _; norm_num
  rw [hsd]
  exact isUniqueGenFStarProjCentroid_of_const_mul (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ ht ↦ (alphaDivGen_half_of_pos ht).symm) hL_pos
    (isUniqueGenFStarProjCentroid_alphaDivGen hn hπ (by norm_num) (by norm_num) hL hL_pos)
/-- **Centroid Pythagorean identity for $D_{\mathrm{KL}}$ ($f$-projection centroid $M_n^f$)**. -/
theorem genKLDiv_centroid_pythagorean_f (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) {M : Matrix X X ℝ}
    (hM : IsPosReversibleGenerator π M) :
    genFProjCentroidObj π klFun L M = (n : ℝ) * genKLDiv π M (klFProjCentroid π L) +
      genFProjCentroidObj π klFun L (klFProjCentroid π L) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Q : Fin n → Matrix X X ℝ := fun i ↦ powerMeanRev π 0 (L i)
  have hQ_pos := fun i ↦ hasPosOffDiag_powerMeanRev hπ 0 (hL_pos i)
  have hC := isPosRev_klFProjCentroid hn hπ hL hL_pos
  rw [genKLDiv_def]
  refine centroid_pythagorean_f_of_pointwise π klFun
    (fun i ↦ by simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_f hπ (hL i) (hL_pos i) hM)
    (fun i ↦ by simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_f hπ (hL i) (hL_pos i) hC)
    fun x y hxy ↦ ?_
  have hlogC : (n : ℝ) * Real.log (klFProjCentroid π L x y) =
      ∑ i : Fin n, Real.log (Q i x y) := by
    rw [klFProjCentroid_of_ne π L hxy, Real.log_rpow (Finset.prod_pos fun i _ ↦ hQ_pos i hxy),
      Real.log_prod fun i _ ↦ (hQ_pos i hxy).ne']; field_simp [hn_pos.ne']; rfl
  have hpt : ∀ {v : ℝ}, 0 < v → (∑ i : Fin n, Q i x y * klFun (v / Q i x y)) =
      (n : ℝ) * v * Real.log v - v * (∑ i : Fin n, Real.log (Q i x y)) +
        (∑ i : Fin n, Q i x y) - (n : ℝ) * v := fun {v} hv ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ mul_klFun_div_of_pos hv (hQ_pos i hxy)).trans ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hpt (hM.hasPosOffDiag hxy), hpt (hC.hasPosOffDiag hxy),
    mul_klFun_div_of_pos (hM.hasPosOffDiag hxy) (hC.hasPosOffDiag hxy), ← hlogC]; ring
/-- **Centroid Pythagorean identity for $D_{\mathrm{KL}}$ ($f^*$-projection centroid
$M_n^{f^*}$)**. -/
theorem genKLDiv_centroid_pythagorean_fStar (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) {M : Matrix X X ℝ}
    (hM : IsPosReversibleGenerator π M) :
    genFStarProjCentroidObj π klFun L M =
      genFStarProjCentroidObj π klFun L (klFStarProjCentroid π L) +
        (n : ℝ) * genKLDiv π (klFStarProjCentroid π L) M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Q : Fin n → Matrix X X ℝ := fun i ↦ powerMeanRev π 1 (L i)
  have hQ_pos := fun i ↦ hasPosOffDiag_powerMeanRev hπ 1 (hL_pos i)
  have hC := isPosRev_klFStarProjCentroid hn hπ hL hL_pos
  rw [genKLDiv_def]
  refine centroid_pythagorean_fStar_of_pointwise π klFun
    (fun i ↦ by
      simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_fStar hπ (hL i) (hL_pos i) hM)
    (fun i ↦ by
      simp_rw [← genKLDiv_def]; exact genKLDiv_pythagorean_fStar hπ (hL i) (hL_pos i) hC)
    fun x y hxy ↦ ?_
  have hsumC : (n : ℝ) * klFStarProjCentroid π L x y = ∑ i : Fin n, Q i x y := by
    rw [klFStarProjCentroid_of_ne π L hxy]; field_simp [hn_pos.ne']; rfl
  have hpt : ∀ {v : ℝ}, 0 < v → (∑ i : Fin n, v * klFun (Q i x y / v)) =
      (∑ i : Fin n, Q i x y * Real.log (Q i x y)) - (∑ i : Fin n, Q i x y) * Real.log v +
        (n : ℝ) * v - ∑ i : Fin n, Q i x y := fun {v} hv ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ mul_klFun_div_of_pos (hQ_pos i hxy) hv).trans ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  rw [hpt (hM.hasPosOffDiag hxy), hpt (hC.hasPosOffDiag hxy),
    mul_klFun_div_of_pos (hC.hasPosOffDiag hxy) (hM.hasPosOffDiag hxy), ← hsumC]; ring
/-- **Unique $f$-projection centroid under Kullback–Leibler divergence**. -/
theorem isUniqueGenFProjCentroid_klFun (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFProjCentroid π klFun L (klFProjCentroid π L) :=
  isUniqueGenFProjCentroid_of_pythagorean hn hπ klFun_one
    (fun _ ht ht1 ↦ klFun_pos_of_ne_one ht ht1)
    (isPosRev_klFProjCentroid hn hπ hL hL_pos)
    (fun _ hM ↦ by
      simp_rw [← genKLDiv_def]; exact genKLDiv_centroid_pythagorean_f hn hπ hL hL_pos hM)
/-- **Unique $f^*$-projection centroid under Kullback–Leibler divergence**. -/
theorem isUniqueGenFStarProjCentroid_klFun (hn : 0 < n) {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Fin n → Matrix X X ℝ} (hL : ∀ i, (L i).IsMarkovGenerator)
    (hL_pos : ∀ i, HasPosOffDiag (L i)) :
    IsUniqueGenFStarProjCentroid π klFun L (klFStarProjCentroid π L) :=
  isUniqueGenFStarProjCentroid_of_pythagorean hn hπ klFun_one
    (fun _ ht ht1 ↦ klFun_pos_of_ne_one ht ht1)
    (isPosRev_klFStarProjCentroid hn hπ hL hL_pos)
    (fun _ hM ↦ by
      simp_rw [← genKLDiv_def]; exact genKLDiv_centroid_pythagorean_fStar hn hπ hL hL_pos hM)
end ExplicitCentroids

/-! ### 5. Intended-Domain Non-Vacuity Benchmark on `Fin 3` ($n = 2$) -/
section Benchmark
private lemma cyclicGeneratorFinThree_eq : cyclicGeneratorFinThree =
    Matrix.of fun x y : Fin 3 ↦ if x = y then -3 else if y = x + 1 then 2 else 1 := by rfl
/-- Concrete $n = 2$ non-vacuity witness on `Fin 3` with
`L = ![cyclicGeneratorFinThree, posAsymGeneratorFinThree]` and uniform stationary weights $\pi$,
exhibiting unique centroids across $\alpha = 2$, $\chi^2$, Hellinger, and KL divergences and
strict separation among harmonic, geometric, and arithmetic centroids. -/
theorem projectionCentroids_finThree_benchmark :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![cyclicGeneratorFinThree, posAsymGeneratorFinThree]
    IsProbDist π ∧ (∀ i, (L i).IsMarkovGenerator) ∧ (∀ i, HasPosOffDiag (L i)) ∧
      (∀ i, ¬ IsReversibleGenerator π (L i)) ∧
      IsUniqueGenFProjCentroid π (alphaDivGen 2) L (alphaFProjCentroid π 2 L) ∧
      IsUniqueGenFStarProjCentroid π (alphaDivGen 2) L (alphaFStarProjCentroid π 2 L) ∧
      IsUniqueGenFProjCentroid π chiSqDivGen L (chiSqFProjCentroid π L) ∧
      IsUniqueGenFStarProjCentroid π chiSqDivGen L (chiSqFStarProjCentroid π L) ∧
      IsUniqueGenFProjCentroid π hellingerSqDivGen L (hellingerProjCentroid π L) ∧
      IsUniqueGenFStarProjCentroid π hellingerSqDivGen L (hellingerProjCentroid π L) ∧
      IsUniqueGenFProjCentroid π klFun L (klFProjCentroid π L) ∧
      IsUniqueGenFStarProjCentroid π klFun L (klFStarProjCentroid π L) ∧
      chiSqFProjCentroid π L ≠ klFStarProjCentroid π L ∧
      klFProjCentroid π L ≠ klFStarProjCentroid π L := by
  obtain ⟨hprob, hπ, hL0, hpos0, _, hnotrev0, _⟩ := cyclicGeneratorFinThree_properties
  obtain ⟨_, _, hL1, hpos1, _, _, hnotrev1⟩ := posAsymGeneratorFinThree_properties
  let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let L : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![cyclicGeneratorFinThree, posAsymGeneratorFinThree]
  have hL : ∀ i, (L i).IsMarkovGenerator := fun i ↦ by fin_cases i <;> assumption
  have hpos : ∀ i, HasPosOffDiag (L i) := fun i ↦ by fin_cases i <;> assumption
  have hnotrev : ∀ i, ¬ IsReversibleGenerator π (L i) := fun i ↦ by fin_cases i <;> assumption
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hL01 : ∀ i, L i 0 1 = 2 := fun i ↦ by
    fin_cases i <;> simp [L, cyclicGeneratorFinThree_eq, posAsymGeneratorFinThree_def]
  have hLπ01 : ∀ i, piDual π (L i) 0 1 = 1 := fun i ↦ by
    rw [piDual_of_ne π (L i) h01]
    fin_cases i <;> norm_num [π, L, cyclicGeneratorFinThree_eq, posAsymGeneratorFinThree_def]
  have hP1 : ∀ i, powerMeanRev π 1 (L i) 0 1 = 3 / 2 := fun i ↦ by
    rw [powerMeanRev_one_of_ne hπ (hL i) h01, hL01 i, hLπ01 i]; norm_num
  have hklStar01 : klFStarProjCentroid π L 0 1 = 3 / 2 := by
    rw [klFStarProjCentroid_of_ne π L h01, Fin.sum_univ_two, hP1 0, hP1 1]; norm_num
  refine ⟨hprob, hL, hpos, hnotrev,
    isUniqueGenFProjCentroid_alphaDivGen two_pos hπ two_ne_zero (by norm_num) hL hpos,
    isUniqueGenFStarProjCentroid_alphaDivGen two_pos hπ two_ne_zero (by norm_num) hL hpos,
    isUniqueGenFProjCentroid_chiSqDiv two_pos hπ hL hpos,
    isUniqueGenFStarProjCentroid_chiSqDiv two_pos hπ hL hpos,
    isUniqueGenFProjCentroid_hellingerSq two_pos hπ hL hpos,
    isUniqueGenFStarProjCentroid_hellingerSq two_pos hπ hL hpos,
    isUniqueGenFProjCentroid_klFun two_pos hπ hL hpos,
    isUniqueGenFStarProjCentroid_klFun two_pos hπ hL hpos, ?_, ?_⟩
  · intro heq; have hval := congrFun (congrFun heq 0) 1
    have hPm1 : ∀ i, powerMeanRev π (-1) (L i) 0 1 = 4 / 3 := fun i ↦ by
      rw [powerMeanRev_neg_one_of_pos_offDiag hπ (hpos i) h01, hL01 i, hLπ01 i]; norm_num
    rw [chiSqFProjCentroid_of_ne π L h01, Fin.sum_univ_two, hPm1 0, hPm1 1, hklStar01] at hval
    norm_num at hval
  · intro heq; have hval := congrFun (congrFun heq 0) 1
    have hP0 : ∀ i, powerMeanRev π 0 (L i) 0 1 = √2 := fun i ↦ by
      rw [powerMeanRev_zero_of_ne hπ (hL i) h01, hL01 i, hLπ01 i]; simp
    rw [klFProjCentroid_of_ne π L h01, Fin.prod_univ_two, hP0 0, hP0 1,
      Real.mul_self_sqrt zero_le_two, hklStar01] at hval
    have hsq : ((2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = (3 / 2 : ℝ) ^ 2 := congrArg (· ^ 2) hval
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq

/-- Concrete separation between `alphaDivGen 2` ($f_2(t) = \frac{1}{2}(t - 1)^2$) and
`chiSqDivGen` ($(t - 1)^2$) at $t = 2$. -/
theorem alphaDivGen_two_ne_chiSqDivGen :
    alphaDivGen 2 2 = 1 / 2 ∧ chiSqDivGen 2 = 1 ∧ alphaDivGen 2 2 ≠ chiSqDivGen 2 := by
  have h1 : alphaDivGen 2 2 = 1 / 2 := by
    have h := alphaDivGen_two_of_pos (two_pos : (0 : ℝ) < 2)
    rw [chiSqDivGen_def] at h; linarith
  have h2 : chiSqDivGen 2 = 1 := by rw [chiSqDivGen_def]; norm_num
  exact ⟨h1, h2, by linarith⟩
end Benchmark

end Papers.arxiv_2303_03650
