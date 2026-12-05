module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cansu Özdemir, Ilmar Gahramanov, "Algebraic
   Structures Behind the Yang-Baxterization Process", arXiv:2305.03011 (v1),
   https://arxiv.org/abs/2305.03011v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03011.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# Vertex Models, Symmetries, and Inversion Relations

Component expansions, vertex Yang-Baxter equations, overall normalizations, initial conditions,
first and second inversion relations, crossing symmetry over arbitrary fields, C/P/T reflection
invariances, charge conservation, and field-generic and complex asymmetric six-vertex
non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_03011.rMatrixOfComponents`, `Papers.arxiv_2305_03011.vertexCheckR`:
  component-wise $R$-matrix and braid-form vertex operator $\check{R}(u)$ with Kronecker
  tensor-product expansions `rMatrixOfComponents_eq_sum`, `vertexCheckR_eq_sum`, and
  `embedAdjacent_vertexCheckR_eq_sum`.
* `Papers.arxiv_2305_03011.SatisfiesVertexYBE`,
  `Papers.arxiv_2305_03011.satisfiesVertexYBE_iff_braidYBE`,
  `Papers.arxiv_2305_03011.satisfiesVertexYBE_iff_spectralYBE`: vertex Boltzmann-weight
  Yang-Baxter equation and equivalences with braid and spectral matrix forms.
* `Papers.arxiv_2305_03011.braidYBE_smul_norm`,
  `Papers.arxiv_2305_03011.spectralYBE_smul_norm`,
  `Papers.arxiv_2305_03011.yangBaxterOperators_smul_norm`: overall normalization invariance.
* `Papers.arxiv_2305_03011.HasInitialCondition`,
  `Papers.arxiv_2305_03011.HasRInitialCondition`,
  `Papers.arxiv_2305_03011.HasVertexInitialCondition`: standard initial conditions and
  equivalences `hasRInitialCondition_iff_hasInitialCondition`, `hasVertexInitialCondition_iff`.
* `Papers.arxiv_2305_03011.SatisfiesUnitarity`,
  `Papers.arxiv_2305_03011.SatisfiesVertexFirstInversion`,
  `Papers.arxiv_2305_03011.initialCondition_unitarity_sq`,
  `Papers.arxiv_2305_03011.vertexFirstInversion_iff_unitarity`: first inversion / unitarity.
* `Papers.arxiv_2305_03011.HasCrossingSymmetry`,
  `Papers.arxiv_2305_03011.hasCrossingSymmetry_real_iff`,
  `Papers.arxiv_2305_03011.SatisfiesVertexSecondInversion`,
  `Papers.arxiv_2305_03011.crossing_implies_ct`,
  `Papers.arxiv_2305_03011.crossing_secondInversion_identity`,
  `Papers.arxiv_2305_03011.secondInversion_iff_unitarity_of_crossing`,
  `Papers.arxiv_2305_03011.secondInversion_iff_unitarity_of_crossing_real`: field-generic
  crossing symmetry (with real `Real.sqrt` specialization), automatic CT symmetry, and
  equivalence of first and second inversion relations.
* `Papers.arxiv_2305_03011.HasCInvariance`, `Papers.arxiv_2305_03011.HasPInvariance`,
  `Papers.arxiv_2305_03011.HasTInvariance`, `Papers.arxiv_2305_03011.HasChargeConservation`:
  C/P/T reflection invariances and charge conservation with matrix characterizations.
* `Papers.arxiv_2305_03011.sixVertexS`, `Papers.arxiv_2305_03011.complexAsymSixVertexS`:
  field-generic six-vertex and complex asymmetric six-vertex Boltzmann weights jointly
  witnessing the properties above.

## Source correspondence

* `main.tex:96`: `rMatrixOfComponents`, `rMatrixOfComponents_eq_sum` (Eq. 2).
* `main.tex:102,254,289-291`: `HasRInitialCondition`, `HasInitialCondition`,
  `HasVertexInitialCondition` (Fig. 2).
* `main.tex:122`: `SatisfiesVertexYBE`, `satisfiesVertexYBE_iff_braidYBE` (Eq. 7, Fig. 1).
* `main.tex:126`: `vertexCheckR`, `vertexCheckR_eq_sum`, `embedAdjacent_vertexCheckR_eq_sum`
  (Eq. 8).
* `main.tex:245`: `braidYBE_smul_norm`, `spectralYBE_smul_norm` (Eq. 20).
* `main.tex:317-328`: `SatisfiesUnitarity`, `initialCondition_unitarity_sq`,
  `SatisfiesVertexFirstInversion`, `vertexFirstInversion_iff_unitarity` (Fig. 3).
* `main.tex:391-395`: `HasCrossingSymmetry`, `hasCrossingSymmetry_real_iff`,
  `crossing_implies_ct` (Fig. 4).
* `main.tex:457-521`: `SatisfiesVertexSecondInversion`, `crossing_secondInversion_identity`,
  `secondInversion_iff_unitarity_of_crossing`, `secondInversion_iff_unitarity_of_crossing_real`
  (Figs. 5-6).
* `main.tex:582-584`: `HasCInvariance`, `HasPInvariance`, `HasTInvariance` (Fig. 7). Note that
  the text node in Fig. 7 at `main.tex:612` has a typographical subscript slip
  $S^{\bar{i}\bar{k}}_{\bar{j}\bar{k}}(u)$ instead of $S^{\bar{i}\bar{k}}_{\bar{j}\bar{l}}(u)$,
  whereas `main.tex:582` and the external edge labels in `main.tex:624-631` give the intended
  $\bar{l}$ index used in `HasCInvariance`.
* `main.tex:703`: `HasChargeConservation`.
-/

public section

namespace Papers.arxiv_2305_03011

open EllipticDynamicalRMatrix
open scoped BigOperators Kronecker Matrix

/-! ### 1. Component expansion and vertex Yang-Baxter equation -/

section VertexComponents

variable {K : Type*}

/-- $R$-matrix reconstructed from component weights $R^{kl}_{ij}(u)$ as
$(R(u))_{(i, j), (k, l)} = S\,i\,k\,j\,l\,u$. -/
def rMatrixOfComponents {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦ S p.1 q.1 p.2 q.2 u

theorem rMatrixOfComponents_def {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (u : K) :
    rMatrixOfComponents S u = Matrix.of fun p q ↦ S p.1 q.1 p.2 q.2 u := (rfl)

@[simp]
theorem rMatrixOfComponents_apply {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (u : K) (i j k l : Fin N) :
    rMatrixOfComponents S u (i, j) (k, l) = S i k j l u := (rfl)

/-- Braid-form vertex operator $\check{R}(u)$ reconstructed from Boltzmann weights
$S^{km}_{lp}(u)$ with entries $(\check{R}(u))_{(p, m), (k, l)} = S^{km}_{lp}(u)$. -/
def vertexCheckR {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦ S q.1 p.2 q.2 p.1 u

theorem vertexCheckR_def {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    vertexCheckR S u = Matrix.of fun p q ↦ S q.1 p.2 q.2 p.1 u := (rfl)

@[simp]
theorem vertexCheckR_apply {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K)
    (p m k l : Fin N) :
    vertexCheckR S u (p, m) (k, l) = S k m l p u := (rfl)

theorem rMatrixOfComponents_eq_sum [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    rMatrixOfComponents S u =
      ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
        S i k j l u • (Matrix.single i k (1 : K) ⊗ₖ Matrix.single j l (1 : K)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [rMatrixOfComponents_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single b _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rw [Finset.sum_eq_single d _ (fun h ↦ (h (Finset.mem_univ _)).elim)] <;>
          simp_all
      · intro j _ hj; exact Finset.sum_eq_zero fun l _ ↦ by simp [hj]
    · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hk]
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun l _ ↦ by simp [hi]

theorem vertexCheckR_eq_sum [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    vertexCheckR S u =
      ∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N, ∑ p : Fin N,
        S k m l p u • (Matrix.single p k (1 : K) ⊗ₖ Matrix.single m l (1 : K)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vertexCheckR_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
  · rw [Finset.sum_eq_single d _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
    · rw [Finset.sum_eq_single b _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rw [Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ _)).elim)] <;>
          simp_all
      · intro m _ hm; exact Finset.sum_eq_zero fun p _ ↦ by simp [hm]
    · intro l _ hl; exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hl]
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun p _ ↦ by simp [hk]

private theorem embedAdjacent_zero [Semiring K] {m N : ℕ} (i : Fin (m - 1)) :
    embedAdjacent i (0 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 0 := by
  ext p q; simp [embedAdjacent_apply]

private theorem embedAdjacent_finset_sum {ι : Type*} [Semiring K] {m N : ℕ} (i : Fin (m - 1))
    (s : Finset ι) (f : ι → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embedAdjacent i (∑ x ∈ s, f x) = ∑ x ∈ s, embedAdjacent i (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedAdjacent_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedAdjacent_add, ih]

theorem embedAdjacent_vertexCheckR_eq_sum [Semiring K] {n N : ℕ} (i : Fin (n - 1))
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    embedAdjacent i (vertexCheckR S u) =
      ∑ k : Fin N, ∑ l : Fin N, ∑ m : Fin N, ∑ p : Fin N,
        S k m l p u • embedAdjacent i
          (Matrix.single p k (1 : K) ⊗ₖ Matrix.single m l (1 : K)) := by
  rw [vertexCheckR_eq_sum]
  simp_rw [embedAdjacent_finset_sum, embedAdjacent_smul]

/-- Relates the component expansion of $R(u) = P\,\check{R}(u)$ and $\check{R}(u)$: the
index dictionary $R^{kl}_{ij}(u) = S^{ki}_{lj}(u)$ aligns `vertexCheckR S u` with
`checkROfR`. -/
theorem vertexCheckR_eq_checkROfR [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    vertexCheckR S u = checkROfR (rMatrixOfComponents (fun i k j l u ↦ S k i l j u) u) := by
  ext ⟨p, m⟩ ⟨k, l⟩
  simp

theorem rOfCheckR_vertexCheckR [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (u : K) :
    rOfCheckR (vertexCheckR S u) = rMatrixOfComponents (fun i k j l u ↦ S k i l j u) u := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

/-- Yang-Baxter equation in terms of vertex Boltzmann weights $S^{ik}_{jl}(u)$. -/
def SatisfiesVertexYBE [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) : Prop :=
  ∀ u v : K, ∀ i j k p q r : Fin N,
    ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
      S β q γ r v * S α p k γ (u + v) * S i α j β u =
    ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
      S α p β q u * S i α γ r (u + v) * S j β k γ v

theorem satisfiesVertexYBE_def [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    SatisfiesVertexYBE S =
      (∀ u v : K, ∀ i j k p q r : Fin N,
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S β q γ r v * S α p k γ (u + v) * S i α j β u =
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S α p β q u * S i α γ r (u + v) * S j β k γ v) := (rfl)

@[simp]
theorem satisfiesVertexYBE_iff [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    SatisfiesVertexYBE S ↔
      ∀ u v : K, ∀ i j k p q r : Fin N,
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S β q γ r v * S α p k γ (u + v) * S i α j β u =
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S α p β q u * S i α γ r (u + v) * S j β k γ v := by
  rw [satisfiesVertexYBE_def]

private theorem embed12_mul_embed23_mul_embed12_apply [Semiring K] {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed12 A * embed23 B * embed12 C) (a, b, c) (d, e, f) =
      ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
        A (a, b) (β, γ) * B (γ, c) (α, f) * C (β, α) (d, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          embed12 A (a, b, c) (p, q, r) * embed23 B (p, q, r) (x, y, z)) *
          embed12 C (x, y, z) (d, e, f)
      = ∑ x : Fin N, ∑ y : Fin N,
          (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            embed12 A (a, b, c) (p, q, r) * embed23 B (p, q, r) (x, y, f)) *
            C (x, y) (d, e) := Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [Finset.sum_eq_single f _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · simp [embed12_apply]
          · intro z _ hz; simp [embed12_apply, hz]
    _ = ∑ x : Fin N, ∑ y : Fin N,
          (∑ q : Fin N, A (a, b) (x, q) * B (q, c) (y, f)) * C (x, y) (d, e) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) <| by
          rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · simp [embed12_apply, embed23_apply]
            · intro r _ hr; simp [embed12_apply, Ne.symm hr]
          · intro p _ hp
            exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ by
              simp [embed23_apply, hp]
    _ = ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          A (a, b) (β, γ) * B (γ, c) (α, f) * C (β, α) (d, e) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul _ _ _

private theorem embed23_mul_embed12_mul_embed23_apply [Semiring K] {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d e f : Fin N) :
    (embed23 A * embed12 B * embed23 C) (a, b, c) (d, e, f) =
      ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
        A (b, c) (α, β) * B (a, α) (d, γ) * C (γ, β) (e, f) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin N, ∑ y : Fin N, ∑ z : Fin N,
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
          embed23 A (a, b, c) (p, q, r) * embed12 B (p, q, r) (x, y, z)) *
          embed23 C (x, y, z) (d, e, f)
      = ∑ y : Fin N, ∑ z : Fin N,
          (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            embed23 A (a, b, c) (p, q, r) * embed12 B (p, q, r) (d, y, z)) *
            C (y, z) (e, f) := by
          rw [Finset.sum_eq_single d _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by
              simp [embed23_apply]
          · intro x _ hx
            exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by
              simp [embed23_apply, hx]
    _ = ∑ y : Fin N, ∑ z : Fin N,
          (∑ q : Fin N, A (b, c) (q, z) * B (a, q) (d, y)) * C (y, z) (e, f) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ congrArg (· * _) <| by
          rw [Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
          · refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single z _ (fun h ↦ (h (Finset.mem_univ _)).elim)]
            · simp [embed23_apply, embed12_apply]
            · intro r _ hr; simp [embed12_apply, hr]
          · intro p _ hp
            exact Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun r _ ↦ by
              simp [embed23_apply, Ne.symm hp]
    _ = ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          A (b, c) (α, β) * B (a, α) (d, γ) * C (γ, β) (e, f) := by
          simp_rw [Finset.sum_mul]
          refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm) ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm

theorem satisfiesVertexYBE_iff_braidYBE [CommSemiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    SatisfiesVertexYBE S ↔ SatisfiesBraidYBE (vertexCheckR S) := by
  rw [satisfiesVertexYBE_iff, satisfiesBraidYBE_iff]
  have hLHS : ∀ (u v : K) (i j k p q r : Fin N),
      (embed12 (vertexCheckR S v) * embed23 (vertexCheckR S (v + u)) *
          embed12 (vertexCheckR S u)) (r, q, p) (i, j, k) =
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S β q γ r v * S α p k γ (u + v) * S i α j β u := by
    intro u v i j k p q r
    rw [embed12_mul_embed23_mul_embed12_apply]
    simp only [vertexCheckR_apply, add_comm v u]
  have hRHS : ∀ (u v : K) (i j k p q r : Fin N),
      (embed23 (vertexCheckR S u) * embed12 (vertexCheckR S (v + u)) *
          embed23 (vertexCheckR S v)) (r, q, p) (i, j, k) =
        ∑ α : Fin N, ∑ β : Fin N, ∑ γ : Fin N,
          S α p β q u * S i α γ r (u + v) * S j β k γ v := by
    intro u v i j k p q r
    rw [embed23_mul_embed12_mul_embed23_apply]
    simp only [vertexCheckR_apply, add_comm v u]
  constructor
  · intro h u v
    ext ⟨r, q, p⟩ ⟨i, j, k⟩
    rw [hLHS v u i j k p q r, hRHS v u i j k p q r]
    exact h v u i j k p q r
  · intro h u v i j k p q r
    have heq := congrArg (fun M ↦ M (r, q, p) (i, j, k)) (h v u)
    rwa [hLHS u v i j k p q r, hRHS u v i j k p q r] at heq

theorem satisfiesVertexYBE_iff_spectralYBE [CommSemiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    SatisfiesVertexYBE S ↔ SatisfiesSpectralYBE (fun u ↦ rOfCheckR (vertexCheckR S u)) := by
  rw [satisfiesVertexYBE_iff_braidYBE]
  have hr := rYBE_iff_checkRYBE (fun u ↦ rOfCheckR (vertexCheckR S u))
  simpa only [checkROfR_rOfCheckR] using hr.symm

theorem satisfiesVertexYBE_iff_yangBaxterOperators_three [CommSemiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    SatisfiesVertexYBE S ↔ SatisfiesYangBaxterOperators 3 N (vertexCheckR S) := by
  rw [satisfiesVertexYBE_iff_braidYBE, satisfiesYangBaxterOperators_three_iff]

end VertexComponents

/-! ### 2. Overall normalization and standard initial condition -/

section NormalizationAndInitial

variable {K : Type*}

theorem braidYBE_smul_norm [CommSemiring K] {N : ℕ}
    {Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K} (norm : K → K)
    (h : SatisfiesBraidYBE Rc) :
    SatisfiesBraidYBE (fun u ↦ norm u • Rc u) := by
  rw [satisfiesBraidYBE_iff] at h ⊢
  intro u v
  simp only [embed12_smul, embed23_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h u v]
  congr 1
  ring

theorem spectralYBE_smul_norm [CommSemiring K] {N : ℕ}
    {R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K} (norm : K → K)
    (h : SatisfiesSpectralYBE R) :
    SatisfiesSpectralYBE (fun u ↦ norm u • R u) := by
  rw [satisfiesSpectralYBE_iff] at h ⊢
  intro u v
  simp only [embed12_smul, embed13_smul, embed23_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h u v]
  congr 1
  ring

theorem yangBaxterOperators_smul_norm [CommSemiring K] {m N : ℕ}
    {Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K} (norm : K → K)
    (h : SatisfiesYangBaxterOperators m N Rc) :
    SatisfiesYangBaxterOperators m N (fun u ↦ norm u • Rc u) := by
  rw [satisfiesYangBaxterOperators_iff, satisfiesAbstractBraidYBE_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro i j u v hij
    simp only [embedAdjacent_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h.1 u v hij, mul_comm (norm u) (norm v)]
  · intro i j u v hij
    simp only [embedAdjacent_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h.2 u v hij]
    congr 1
    ring

/-- Standard initial condition $\check{R}(0) = C \cdot I$ for a braid-form $R$-matrix. -/
def HasInitialCondition [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) : Prop :=
  Rc 0 = C • 1

theorem hasInitialCondition_def [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) :
    HasInitialCondition Rc C = (Rc 0 = C • 1) := (rfl)

@[simp]
theorem hasInitialCondition_iff [Semiring K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) :
    HasInitialCondition Rc C ↔ Rc 0 = C • 1 := by
  rw [hasInitialCondition_def]

/-- Standard initial condition $R(0) = C \cdot P$ for an $R$-matrix. -/
def HasRInitialCondition [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) : Prop :=
  R 0 = C • flipMatrix N

theorem hasRInitialCondition_def [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) :
    HasRInitialCondition R C = (R 0 = C • flipMatrix N) := (rfl)

@[simp]
theorem hasRInitialCondition_iff [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) :
    HasRInitialCondition R C ↔ R 0 = C • flipMatrix N := by
  rw [hasRInitialCondition_def]

/-- Standard initial condition $S^{ik}_{jl}(0) = C\,\delta_{il}\delta_{jk}$ for vertex
Boltzmann weights. -/
def HasVertexInitialCondition [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (C : K) : Prop :=
  ∀ i k j l : Fin N, S i k j l 0 = if i = l ∧ j = k then C else 0

theorem hasVertexInitialCondition_def [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (C : K) :
    HasVertexInitialCondition S C =
      (∀ i k j l : Fin N, S i k j l 0 = if i = l ∧ j = k then C else 0) := (rfl)

@[simp]
theorem hasVertexInitialCondition_iff [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (C : K) :
    HasVertexInitialCondition S C ↔
      ∀ i k j l : Fin N, S i k j l 0 = if i = l ∧ j = k then C else 0 := by
  rw [hasVertexInitialCondition_def]

private theorem rOfCheckR_smul [Semiring K] {N : ℕ} (c : K)
    (Rc : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    rOfCheckR (c • Rc) = c • rOfCheckR Rc := by
  ext p q; simp

theorem hasRInitialCondition_iff_hasInitialCondition [Semiring K] {N : ℕ}
    (R : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (C : K) :
    HasRInitialCondition R C ↔ HasInitialCondition (fun u ↦ checkROfR (R u)) C := by
  rw [hasRInitialCondition_iff, hasInitialCondition_iff]
  constructor
  · intro h
    ext p q
    simp [checkROfR_apply, h, Prod.swap_injective.eq_iff, Matrix.one_apply]
  · intro h
    have h' := congrArg rOfCheckR h
    simpa only [rOfCheckR_checkROfR, rOfCheckR_smul, rOfCheckR_one] using h'

theorem hasVertexInitialCondition_iff_hasInitialCondition [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (C : K) :
    HasVertexInitialCondition S C ↔ HasInitialCondition (vertexCheckR S) C := by
  rw [hasVertexInitialCondition_iff, hasInitialCondition_iff]
  constructor
  · intro h
    ext ⟨p, m⟩ ⟨k, l⟩
    simp only [vertexCheckR_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
      smul_eq_mul, h k m l p]
    by_cases hpk : p = k <;> by_cases hml : m = l <;> simp [hpk, hml, eq_comm]
  · intro h i k j l
    have heq := congrArg (fun M ↦ M (l, k) (i, j)) h
    simp only [vertexCheckR_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq,
      smul_eq_mul] at heq
    rw [heq]
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    · simp [hil, Ne.symm hil]

end NormalizationAndInitial

/-! ### 3. First inversion relation (unitarity) -/

section FirstInversion

variable {K : Type*}

/-- Unitarity condition (first inversion relation) $\check{R}(-u)\,\check{R}(u) =
\rho(u)\,\rho(-u)\,I$. -/
def SatisfiesUnitarity [Semiring K] [Neg K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (ρ : K → K) : Prop :=
  ∀ u : K, Rc (-u) * Rc u = (ρ u * ρ (-u)) • 1

theorem satisfiesUnitarity_def [Semiring K] [Neg K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (ρ : K → K) :
    SatisfiesUnitarity Rc ρ = (∀ u : K, Rc (-u) * Rc u = (ρ u * ρ (-u)) • 1) := (rfl)

@[simp]
theorem satisfiesUnitarity_iff [Semiring K] [Neg K] {N : ℕ}
    (Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (ρ : K → K) :
    SatisfiesUnitarity Rc ρ ↔ ∀ u : K, Rc (-u) * Rc u = (ρ u * ρ (-u)) • 1 := by
  rw [satisfiesUnitarity_def]

/-- Vertex Boltzmann-weight form of the first inversion (unitarity) relation. -/
def SatisfiesVertexFirstInversion [Semiring K] [Neg K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (ρ : K → K) : Prop :=
  ∀ (u : K) (i j k l : Fin N),
    ∑ p : Fin N, ∑ q : Fin N, S q l p k (-u) * S i p j q u =
      if i = k ∧ j = l then ρ u * ρ (-u) else 0

theorem satisfiesVertexFirstInversion_def [Semiring K] [Neg K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (ρ : K → K) :
    SatisfiesVertexFirstInversion S ρ =
      (∀ (u : K) (i j k l : Fin N),
        ∑ p : Fin N, ∑ q : Fin N, S q l p k (-u) * S i p j q u =
          if i = k ∧ j = l then ρ u * ρ (-u) else 0) := (rfl)

@[simp]
theorem satisfiesVertexFirstInversion_iff [Semiring K] [Neg K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (ρ : K → K) :
    SatisfiesVertexFirstInversion S ρ ↔
      ∀ (u : K) (i j k l : Fin N),
        ∑ p : Fin N, ∑ q : Fin N, S q l p k (-u) * S i p j q u =
          if i = k ∧ j = l then ρ u * ρ (-u) else 0 := by
  rw [satisfiesVertexFirstInversion_def]

theorem initialCondition_unitarity_sq [Ring K] {N : ℕ}
    {Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {C : K} {ρ : K → K}
    (hinit : HasInitialCondition Rc C) (hunit : SatisfiesUnitarity Rc ρ) :
    C ^ 2 • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = (ρ 0 ^ 2) • 1 := by
  rw [hasInitialCondition_iff] at hinit
  rw [satisfiesUnitarity_iff] at hunit
  have h0 := hunit 0
  rw [neg_zero, hinit, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq, ← sq] at h0
  exact h0

theorem initialCondition_unitarity_sq_scalar [Ring K] {N : ℕ} (hN : 0 < N)
    {Rc : K → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {C : K} {ρ : K → K}
    (hinit : HasInitialCondition Rc C) (hunit : SatisfiesUnitarity Rc ρ) :
    C ^ 2 = ρ 0 ^ 2 := by
  have hmat := initialCondition_unitarity_sq hinit hunit
  let z : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have he := congrArg (fun M ↦ M z z) hmat
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he

theorem vertexFirstInversion_iff_unitarity [Semiring K] [Neg K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (ρ : K → K) :
    SatisfiesVertexFirstInversion S ρ ↔ SatisfiesUnitarity (vertexCheckR S) ρ := by
  rw [satisfiesVertexFirstInversion_iff, satisfiesUnitarity_iff]
  have hmul : ∀ (u : K) (i j k l : Fin N),
      (vertexCheckR S (-u) * vertexCheckR S u) (k, l) (i, j) =
        ∑ p : Fin N, ∑ q : Fin N, S q l p k (-u) * S i p j q u := by
    intro u i j k l
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp [vertexCheckR_apply]
  constructor
  · intro h u
    ext ⟨k, l⟩ ⟨i, j⟩
    rw [hmul u i j k l, h u i j k l]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj, eq_comm]
  · intro h u i j k l
    have heq := congrArg (fun M ↦ M (k, l) (i, j)) (h u)
    rw [hmul u i j k l] at heq
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul] at heq
    rw [heq]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]

end FirstInversion

/-! ### 4. Crossing symmetry, second inversion, CPT invariances, and charge conservation -/

section CrossingAndCPT

/-- Crossing symmetry relation for field-valued vertex Boltzmann weights $S^{ik}_{jl}(u)$ with
nonzero crossing multipliers $r$, chosen square roots `sr` satisfying `(sr x)^2 = r x`,
normalization factor $F$, index conjugation $\mathrm{bar}$, and crossing parameter $\lambda$. -/
def HasCrossingSymmetry {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r sr : Fin N → K) (F : K → K) (bar : Fin N → Fin N) (lam : K) : Prop :=
  (∀ x : Fin N, r x ≠ 0) ∧
  (∀ x : Fin N, sr x ^ 2 = r x) ∧
  ∀ (u : K) (i k j l : Fin N),
    S i k j l u = (sr i * sr l / (sr j * sr k)) * F u * S j l (bar k) (bar i) (lam - u)

theorem hasCrossingSymmetry_def {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r sr : Fin N → K) (F : K → K) (bar : Fin N → Fin N) (lam : K) :
    HasCrossingSymmetry S r sr F bar lam =
      ((∀ x : Fin N, r x ≠ 0) ∧
      (∀ x : Fin N, sr x ^ 2 = r x) ∧
      ∀ (u : K) (i k j l : Fin N),
        S i k j l u =
          (sr i * sr l / (sr j * sr k)) * F u * S j l (bar k) (bar i) (lam - u)) := (rfl)

theorem hasCrossingSymmetry_iff {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r sr : Fin N → K) (F : K → K) (bar : Fin N → Fin N) (lam : K) :
    HasCrossingSymmetry S r sr F bar lam ↔
      (∀ x : Fin N, r x ≠ 0) ∧
      (∀ x : Fin N, sr x ^ 2 = r x) ∧
      ∀ (u : K) (i k j l : Fin N),
        S i k j l u =
          (sr i * sr l / (sr j * sr k)) * F u * S j l (bar k) (bar i) (lam - u) := by
  rw [hasCrossingSymmetry_def]

/-- Real square-root specialization of `HasCrossingSymmetry` when `0 < r x` for all `x`. -/
theorem hasCrossingSymmetry_real_iff {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → ℝ → ℝ} {r : Fin N → ℝ}
    (hr_pos : ∀ x, 0 < r x) {F : ℝ → ℝ} {bar : Fin N → Fin N} {lam : ℝ} :
    HasCrossingSymmetry S r (fun x ↦ Real.sqrt (r x)) F bar lam ↔
      ∀ (u : ℝ) (i k j l : Fin N),
        S i k j l u =
          Real.sqrt (r i * r l / (r j * r k)) * F u * S j l (bar k) (bar i) (lam - u) := by
  rw [hasCrossingSymmetry_iff]
  have hr_ne : ∀ x : Fin N, r x ≠ 0 := fun x ↦ (hr_pos x).ne'
  have hsq : ∀ x : Fin N, Real.sqrt (r x) ^ 2 = r x := fun x ↦ Real.sq_sqrt (hr_pos x).le
  have hratio : ∀ i k j l : Fin N,
      Real.sqrt (r i) * Real.sqrt (r l) / (Real.sqrt (r j) * Real.sqrt (r k)) =
        Real.sqrt (r i * r l / (r j * r k)) := fun i k j l ↦ by
    rw [← Real.sqrt_mul (hr_pos i).le, ← Real.sqrt_mul (hr_pos j).le,
      ← Real.sqrt_div (mul_pos (hr_pos i) (hr_pos l)).le]
  constructor
  · intro ⟨_, _, h⟩ u i k j l
    simpa only [hratio] using h u i k j l
  · intro h
    refine ⟨hr_ne, hsq, fun u i k j l ↦ ?_⟩
    simpa only [hratio] using h u i k j l

/-- Second inversion relation for vertex Boltzmann weights $S^{ik}_{jl}(u)$ with nonzero
crossing multipliers $r$. -/
def SatisfiesVertexSecondInversion {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r : Fin N → K) (lam : K) (ρ : K → K) : Prop :=
  (∀ x : Fin N, r x ≠ 0) ∧
  ∀ (u : K) (i j k l : Fin N),
    ∑ p : Fin N, ∑ q : Fin N,
      S k p q l (lam + u) * S j q p i (lam - u) * (r q * r p / (r j * r k)) =
        if i = k ∧ j = l then ρ u * ρ (-u) else 0

theorem satisfiesVertexSecondInversion_def {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r : Fin N → K) (lam : K) (ρ : K → K) :
    SatisfiesVertexSecondInversion S r lam ρ =
      ((∀ x : Fin N, r x ≠ 0) ∧
      ∀ (u : K) (i j k l : Fin N),
        ∑ p : Fin N, ∑ q : Fin N,
          S k p q l (lam + u) * S j q p i (lam - u) * (r q * r p / (r j * r k)) =
            if i = k ∧ j = l then ρ u * ρ (-u) else 0) := (rfl)

theorem satisfiesVertexSecondInversion_iff {K : Type*} [Field K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (r : Fin N → K) (lam : K) (ρ : K → K) :
    SatisfiesVertexSecondInversion S r lam ρ ↔
      (∀ x : Fin N, r x ≠ 0) ∧
      ∀ (u : K) (i j k l : Fin N),
        ∑ p : Fin N, ∑ q : Fin N,
          S k p q l (lam + u) * S j q p i (lam - u) * (r q * r p / (r j * r k)) =
            if i = k ∧ j = l then ρ u * ρ (-u) else 0 := by
  rw [satisfiesVertexSecondInversion_def]

/-- Applying crossing symmetry twice yields automatic CT invariance
$S^{ik}_{jl}(u) = S^{\bar{k}\bar{i}}_{\bar{l}\bar{j}}(u)$. -/
theorem crossing_implies_ct {K : Type*} [Field K] {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K}
    {r sr : Fin N → K} {F : K → K} {bar : Fin N → Fin N} {lam : K}
    (hcross : HasCrossingSymmetry S r sr F bar lam)
    (hsr_bar : ∀ x, sr (bar x) = (sr x)⁻¹)
    (hF : ∀ u, F u * F (lam - u) = 1) :
    ∀ (u : K) (i k j l : Fin N), S i k j l u = S (bar k) (bar i) (bar l) (bar j) u := by
  rw [hasCrossingSymmetry_iff] at hcross
  rcases hcross with ⟨hr_ne, hsr_sq, hcs⟩
  have hsr_ne : ∀ x : Fin N, sr x ≠ 0 := fun x hx ↦
    hr_ne x (by rw [← hsr_sq x, hx, zero_pow two_ne_zero])
  intro u i k j l
  have h1 := hcs u i k j l
  have h2 := hcs (lam - u) j l (bar k) (bar i)
  rw [sub_sub_cancel] at h2
  rw [h1, h2]
  have hsq : (sr i * sr l / (sr j * sr k)) *
      (sr j * sr (bar i) / (sr (bar k) * sr l)) = 1 := by
    rw [hsr_bar i, hsr_bar k]
    have hi : sr i ≠ 0 := hsr_ne i
    have hj : sr j ≠ 0 := hsr_ne j
    have hk : sr k ≠ 0 := hsr_ne k
    have hl : sr l ≠ 0 := hsr_ne l
    field_simp
  calc
    (sr i * sr l / (sr j * sr k)) * F u *
        ((sr j * sr (bar i) / (sr (bar k) * sr l)) * F (lam - u) *
          S (bar k) (bar i) (bar l) (bar j) u)
      = ((sr i * sr l / (sr j * sr k)) * (sr j * sr (bar i) / (sr (bar k) * sr l))) *
          (F u * F (lam - u)) * S (bar k) (bar i) (bar l) (bar j) u := by ring
    _ = S (bar k) (bar i) (bar l) (bar j) u := by rw [hsq, hF u, one_mul, one_mul]

/-- Matrix identity relating the second inversion sum under crossing symmetry to the matrix
product $\check{R}(u)\,\check{R}(-u)$. -/
theorem crossing_secondInversion_identity {K : Type*} [Field K] {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K}
    {r sr : Fin N → K} {F : K → K} {bar : Fin N → Fin N} {lam : K}
    (hcross : HasCrossingSymmetry S r sr F bar lam)
    (hsr_bar : ∀ x, sr (bar x) = (sr x)⁻¹) (hbar : Function.Involutive bar)
    (hF : ∀ u, F u * F (lam - u) = 1) (hF2 : ∀ u, F (lam + u) * F (lam - u) = 1)
    (u : K) (i j k l : Fin N) :
    ∑ p : Fin N, ∑ q : Fin N,
      S k p q l (lam + u) * S j q p i (lam - u) * (r q * r p / (r j * r k)) =
        (sr i * sr l / (sr j * sr k)) *
          (vertexCheckR S u * vertexCheckR S (-u)) (bar j, i) (bar l, k) := by
  have hct := crossing_implies_ct hcross hsr_bar hF
  rw [hasCrossingSymmetry_iff] at hcross
  rcases hcross with ⟨hr_ne, hsr_sq, hcs⟩
  have hsr_ne : ∀ x : Fin N, sr x ≠ 0 := fun x hx ↦
    hr_ne x (by rw [← hsr_sq x, hx, zero_pow two_ne_zero])
  have hr_term : ∀ p q : Fin N,
      (sr k * sr l / (sr q * sr p)) * (sr j * sr i / (sr p * sr q)) *
          (r q * r p / (r j * r k)) =
        (sr i * sr l / (sr j * sr k)) := fun p q ↦ by
    rw [← hsr_sq q, ← hsr_sq p, ← hsr_sq j, ← hsr_sq k]
    have hi : sr i ≠ 0 := hsr_ne i
    have hj : sr j ≠ 0 := hsr_ne j
    have hk : sr k ≠ 0 := hsr_ne k
    have hl : sr l ≠ 0 := hsr_ne l
    have hp : sr p ≠ 0 := hsr_ne p
    have hq : sr q ≠ 0 := hsr_ne q
    field_simp
  have hterm : ∀ p q : Fin N,
      S k p q l (lam + u) * S j q p i (lam - u) * (r q * r p / (r j * r k)) =
        (sr i * sr l / (sr j * sr k)) *
          (S p i (bar q) (bar j) u * S q l (bar p) (bar k) (-u)) := fun p q ↦ by
    have h1 := hcs (lam + u) k p q l
    have h2 := hcs (lam - u) j q p i
    rw [show lam - (lam + u) = -u by ring] at h1
    rw [show lam - (lam - u) = u by ring] at h2
    rw [h1, h2]
    calc
      ((sr k * sr l / (sr q * sr p)) * F (lam + u) * S q l (bar p) (bar k) (-u)) *
          ((sr j * sr i / (sr p * sr q)) * F (lam - u) * S p i (bar q) (bar j) u) *
          (r q * r p / (r j * r k))
        = ((sr k * sr l / (sr q * sr p)) * (sr j * sr i / (sr p * sr q)) *
            (r q * r p / (r j * r k))) * (F (lam + u) * F (lam - u)) *
            (S p i (bar q) (bar j) u * S q l (bar p) (bar k) (-u)) := by ring
      _ = _ := by rw [hr_term p q, hF2 u, mul_one]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let e : Fin N ≃ Fin N := hbar.toPerm
  refine Eq.symm (Fintype.sum_equiv e _ _ fun q ↦ ?_)
  dsimp only [e, Function.Involutive.coe_toPerm]
  simp only [vertexCheckR_apply]
  rw [hbar q]
  have hct_term := hct (-u) (bar l) q k p
  rw [hbar l] at hct_term
  rw [hct_term]

/-- Matrix involution $(A^{\sigma\mathsf{T}})_{(a, b), (c, d)} =
A_{(\bar d, \bar c), (\bar b, \bar a)}$ used to reverse matrix products of CT-invariant
vertex operators without assuming P or T symmetry. -/
def conjSigmaTranspose {K : Type*} {N : ℕ} (bar : Fin N → Fin N)
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦ A (bar q.2, bar q.1) (bar p.2, bar p.1)

theorem conjSigmaTranspose_def {K : Type*} {N : ℕ} (bar : Fin N → Fin N)
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    conjSigmaTranspose bar A = Matrix.of fun p q ↦ A (bar q.2, bar q.1) (bar p.2, bar p.1) :=
  (rfl)

@[simp]
theorem conjSigmaTranspose_apply {K : Type*} {N : ℕ} (bar : Fin N → Fin N)
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a b c d : Fin N) :
    conjSigmaTranspose bar A (a, b) (c, d) = A (bar d, bar c) (bar b, bar a) := (rfl)

theorem conjSigmaTranspose_involutive {K : Type*} {N : ℕ} {bar : Fin N → Fin N}
    (hbar : Function.Involutive bar) :
    Function.Involutive (conjSigmaTranspose bar :
      Matrix (Fin N × Fin N) (Fin N × Fin N) K → _) := fun A ↦ by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [conjSigmaTranspose_apply, hbar a, hbar b, hbar c, hbar d]

theorem conjSigmaTranspose_one {K : Type*} [Semiring K] {N : ℕ} {bar : Fin N → Fin N}
    (hbar : Function.Involutive bar) :
    conjSigmaTranspose bar (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjSigmaTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  have heq : (bar d = bar b ∧ bar c = bar a) ↔ (a = c ∧ b = d) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hbar.injective h2.symm, hbar.injective h1.symm⟩,
     fun ⟨h1, h2⟩ ↦ ⟨congrArg bar h2.symm, congrArg bar h1.symm⟩⟩
  by_cases hab : a = c ∧ b = d <;> simp [hab, heq]

theorem conjSigmaTranspose_smul {K : Type*} [SMul K K] {N : ℕ} (bar : Fin N → Fin N)
    (c : K) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    conjSigmaTranspose bar (c • A) = c • conjSigmaTranspose bar A := by
  ext ⟨a, b⟩ ⟨d, e⟩; simp [conjSigmaTranspose_apply]

theorem conjSigmaTranspose_mul {K : Type*} [CommSemiring K] {N : ℕ} {bar : Fin N → Fin N}
    (hbar : Function.Involutive bar) (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    conjSigmaTranspose bar (A * B) =
      conjSigmaTranspose bar B * conjSigmaTranspose bar A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjSigmaTranspose_apply, Matrix.mul_apply]
  let e : Fin N × Fin N ≃ Fin N × Fin N :=
    ⟨fun x ↦ (bar x.2, bar x.1), fun x ↦ (bar x.2, bar x.1),
      fun ⟨x, y⟩ ↦ Prod.ext (hbar x) (hbar y), fun ⟨x, y⟩ ↦ Prod.ext (hbar x) (hbar y)⟩
  refine Eq.symm (Fintype.sum_equiv e _ _ fun ⟨x, y⟩ ↦ ?_)
  simp [e, mul_comm]

theorem conjSigmaTranspose_vertexCheckR_of_ct {K : Type*} {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K} {bar : Fin N → Fin N}
    (hct : ∀ (u : K) (i k j l : Fin N), S i k j l u = S (bar k) (bar i) (bar l) (bar j) u)
    (u : K) :
    conjSigmaTranspose bar (vertexCheckR S u) = vertexCheckR S u := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [conjSigmaTranspose_apply, vertexCheckR_apply]
  exact (hct u c b d a).symm

/-- Under crossing symmetry, the second inversion relation is equivalent to the first inversion
(unitarity) relation, proved without assuming P or T symmetry via `conjSigmaTranspose`. -/
theorem secondInversion_iff_unitarity_of_crossing {K : Type*} [Field K] {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K}
    {r sr : Fin N → K} {F : K → K} {bar : Fin N → Fin N} {lam : K}
    (hcross : HasCrossingSymmetry S r sr F bar lam)
    (hsr_bar : ∀ x, sr (bar x) = (sr x)⁻¹) (hbar : Function.Involutive bar)
    (hF : ∀ u, F u * F (lam - u) = 1) (hF2 : ∀ u, F (lam + u) * F (lam - u) = 1)
    (ρ : K → K) :
    SatisfiesVertexSecondInversion S r lam ρ ↔ SatisfiesVertexFirstInversion S ρ := by
  rw [vertexFirstInversion_iff_unitarity, satisfiesUnitarity_iff,
    satisfiesVertexSecondInversion_iff]
  have hct := crossing_implies_ct hcross hsr_bar hF
  have hr_ne : ∀ x : Fin N, r x ≠ 0 := hcross.1
  have hsr_sq : ∀ x : Fin N, sr x ^ 2 = r x := hcross.2.1
  have hsr_ne : ∀ x : Fin N, sr x ≠ 0 := fun x hx ↦
    hr_ne x (by rw [← hsr_sq x, hx, zero_pow two_ne_zero])
  have hconj_flip : ∀ u : K,
      vertexCheckR S (-u) * vertexCheckR S u = (ρ u * ρ (-u)) • 1 ↔
        vertexCheckR S u * vertexCheckR S (-u) = (ρ u * ρ (-u)) • 1 := fun u ↦ by
    have hfix1 := conjSigmaTranspose_vertexCheckR_of_ct hct u
    have hfix2 := conjSigmaTranspose_vertexCheckR_of_ct hct (-u)
    constructor <;> intro h <;> have h' := congrArg (conjSigmaTranspose bar) h <;>
      rwa [conjSigmaTranspose_mul hbar, hfix1, hfix2, conjSigmaTranspose_smul,
        conjSigmaTranspose_one hbar] at h'
  have hsr_term_ne : ∀ i j k l : Fin N, sr i * sr l / (sr j * sr k) ≠ 0 := fun i j k l ↦
    div_ne_zero (mul_ne_zero (hsr_ne i) (hsr_ne l)) (mul_ne_zero (hsr_ne j) (hsr_ne k))
  have hsr_diag : ∀ i j : Fin N, sr i * sr j / (sr j * sr i) = 1 := fun i j ↦ by
    have hi : sr i ≠ 0 := hsr_ne i
    have hj : sr j ≠ 0 := hsr_ne j
    field_simp
  constructor
  · intro ⟨_, h⟩ u
    rw [hconj_flip u]
    ext ⟨a, b⟩ ⟨c, d⟩
    have hid := crossing_secondInversion_identity hcross hsr_bar hbar hF hF2 u b (bar a)
      d (bar c)
    rw [hbar a, hbar c] at hid
    have hsec := h u b (bar a) d (bar c)
    rw [hid] at hsec
    have heq_idx : (b = d ∧ bar a = bar c) ↔ (a = c ∧ b = d) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨hbar.injective h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, congrArg bar h1⟩⟩
    by_cases hab : a = c ∧ b = d
    · have hbd : b = d ∧ bar a = bar c := heq_idx.mpr hab
      rw [ite_eq_left_iff.mpr (fun hne ↦ (hne hbd).elim)] at hsec
      rcases hab with ⟨rfl, rfl⟩
      rw [hsr_diag b (bar a), one_mul] at hsec
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hsec
    · have hbd : ¬(b = d ∧ bar a = bar c) := fun hh ↦ hab (heq_idx.mp hh)
      rw [ite_eq_right_iff.mpr (fun hhh ↦ (hbd hhh).elim)] at hsec
      have hzero := (mul_eq_zero.mp hsec).resolve_left (hsr_term_ne b (bar a) d (bar c))
      rw [hzero]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact (ite_eq_right_iff.mpr fun hhh ↦ (hab (Prod.ext_iff.mp hhh)).elim).symm
  · intro h
    refine ⟨hr_ne, fun u i j k l ↦ ?_⟩
    have hu := (hconj_flip u).mp (h u)
    rw [crossing_secondInversion_identity hcross hsr_bar hbar hF hF2 u i j k l, hu]
    simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl; simp [hsr_diag i j]
      · have hbar_ne : bar j ≠ bar l := fun hh ↦ hjl (hbar.injective hh)
        simp [hjl, hbar_ne]
    · simp [hik]

/-- Real square-root specialization of `secondInversion_iff_unitarity_of_crossing`. -/
theorem secondInversion_iff_unitarity_of_crossing_real {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → ℝ → ℝ}
    {r : Fin N → ℝ} {F : ℝ → ℝ} {bar : Fin N → Fin N} {lam : ℝ}
    (hcross : ∀ (u : ℝ) (i k j l : Fin N),
      S i k j l u =
        Real.sqrt (r i * r l / (r j * r k)) * F u * S j l (bar k) (bar i) (lam - u))
    (hr_pos : ∀ x, 0 < r x) (hr_bar : ∀ x, r (bar x) = (r x)⁻¹)
    (hbar : Function.Involutive bar)
    (hF : ∀ u, F u * F (lam - u) = 1) (hF2 : ∀ u, F (lam + u) * F (lam - u) = 1)
    (ρ : ℝ → ℝ) :
    SatisfiesVertexSecondInversion S r lam ρ ↔ SatisfiesVertexFirstInversion S ρ := by
  have hcross' := (hasCrossingSymmetry_real_iff hr_pos).mpr hcross
  have hsr_bar : ∀ x, Real.sqrt (r (bar x)) = (Real.sqrt (r x))⁻¹ := fun x ↦ by
    rw [hr_bar x, Real.sqrt_inv]
  exact secondInversion_iff_unitarity_of_crossing hcross' hsr_bar hbar hF hF2 ρ

/-- Charge conjugation invariance $S^{ik}_{jl}(u) = S^{\bar{i}\bar{k}}_{\bar{j}\bar{l}}(u)$. -/
def HasCInvariance {K : Type*} {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K)
    (bar : Fin N → Fin N) : Prop :=
  ∀ (u : K) (i k j l : Fin N), S i k j l u = S (bar i) (bar k) (bar j) (bar l) u

theorem hasCInvariance_def {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (bar : Fin N → Fin N) :
    HasCInvariance S bar =
      (∀ (u : K) (i k j l : Fin N), S i k j l u = S (bar i) (bar k) (bar j) (bar l) u) := (rfl)

@[simp]
theorem hasCInvariance_iff {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (bar : Fin N → Fin N) :
    HasCInvariance S bar ↔
      ∀ (u : K) (i k j l : Fin N), S i k j l u = S (bar i) (bar k) (bar j) (bar l) u := by
  rw [hasCInvariance_def]

/-- Parity invariance $S^{ik}_{jl}(u) = S^{jl}_{ik}(u)$. -/
def HasPInvariance {K : Type*} {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) : Prop :=
  ∀ (u : K) (i k j l : Fin N), S i k j l u = S j l i k u

theorem hasPInvariance_def {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasPInvariance S = (∀ (u : K) (i k j l : Fin N), S i k j l u = S j l i k u) := (rfl)

@[simp]
theorem hasPInvariance_iff {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasPInvariance S ↔ ∀ (u : K) (i k j l : Fin N), S i k j l u = S j l i k u := by
  rw [hasPInvariance_def]

/-- Time-reversal invariance $S^{ik}_{jl}(u) = S^{ki}_{lj}(u)$. -/
def HasTInvariance {K : Type*} {N : ℕ} (S : Fin N → Fin N → Fin N → Fin N → K → K) : Prop :=
  ∀ (u : K) (i k j l : Fin N), S i k j l u = S k i l j u

theorem hasTInvariance_def {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasTInvariance S = (∀ (u : K) (i k j l : Fin N), S i k j l u = S k i l j u) := (rfl)

@[simp]
theorem hasTInvariance_iff {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasTInvariance S ↔ ∀ (u : K) (i k j l : Fin N), S i k j l u = S k i l j u := by
  rw [hasTInvariance_def]

theorem hasCInvariance_iff_vertexCheckR {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) (bar : Fin N → Fin N) :
    HasCInvariance S bar ↔
      ∀ u : K, (vertexCheckR S u).submatrix (Prod.map bar bar) (Prod.map bar bar) =
        vertexCheckR S u := by
  rw [hasCInvariance_iff]
  refine ⟨fun h u ↦ by ext ⟨p, m⟩ ⟨k, l⟩; exact (h u k m l p).symm, fun h u i k j l ↦ ?_⟩
  have heq := congrArg (fun M ↦ M (l, k) (i, j)) (h u)
  simpa only [Matrix.submatrix_apply, Prod.map_apply, vertexCheckR_apply] using heq.symm

theorem hasPInvariance_iff_swapLeg {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasPInvariance S ↔ ∀ u : K, swapLeg (vertexCheckR S u) = vertexCheckR S u := by
  rw [hasPInvariance_iff]
  refine ⟨fun h u ↦ by ext ⟨p, m⟩ ⟨k, l⟩; exact (h u k m l p).symm, fun h u i k j l ↦ ?_⟩
  have heq := congrArg (fun M ↦ M (l, k) (i, j)) (h u)
  simpa only [swapLeg_apply, Prod.swap_prod_mk, vertexCheckR_apply] using heq.symm

theorem hasTInvariance_iff_swapLeg_transpose {K : Type*} {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasTInvariance S ↔ ∀ u : K, (swapLeg (vertexCheckR S u))ᵀ = vertexCheckR S u := by
  rw [hasTInvariance_iff]
  refine ⟨fun h u ↦ by ext ⟨p, m⟩ ⟨k, l⟩; exact (h u k m l p).symm, fun h u i k j l ↦ ?_⟩
  have heq := congrArg (fun M ↦ M (l, k) (i, j)) (h u)
  simpa only [Matrix.transpose_apply, swapLeg_apply, Prod.swap_prod_mk,
    vertexCheckR_apply] using heq.symm

theorem hasTInvariance_iff_rOfCheckR_transpose {K : Type*} [Semiring K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasTInvariance S ↔
      ∀ u : K, (rOfCheckR (vertexCheckR S u))ᵀ = rOfCheckR (vertexCheckR S u) := by
  rw [hasTInvariance_iff]
  refine ⟨fun h u ↦ by ext ⟨i, j⟩ ⟨k, l⟩; simpa using (h u k i l j).symm, fun h u i k j l ↦ ?_⟩
  have heq := congrArg (fun M ↦ M (i, j) (k, l)) (h u)
  simpa only [Matrix.transpose_apply, rOfCheckR_apply, Prod.swap_prod_mk,
    vertexCheckR_apply] using heq

theorem vertexCheckR_transpose_of_p_t {K : Type*} {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K}
    (hp : HasPInvariance S) (ht : HasTInvariance S) (u : K) :
    (vertexCheckR S u)ᵀ = vertexCheckR S u := by
  have hp' := (hasPInvariance_iff_swapLeg S).mp hp u
  have ht' := (hasTInvariance_iff_swapLeg_transpose S).mp ht u
  rwa [hp'] at ht'

/-- Charge conservation condition $S^{ik}_{jl}(u) = 0$ whenever $i + j \neq k + l$. -/
def HasChargeConservation {K : Type*} [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) : Prop :=
  ∀ (u : K) (i k j l : Fin N), (i : ℕ) + j ≠ k + l → S i k j l u = 0

theorem hasChargeConservation_def {K : Type*} [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasChargeConservation S =
      (∀ (u : K) (i k j l : Fin N), (i : ℕ) + j ≠ k + l → S i k j l u = 0) := (rfl)

@[simp]
theorem hasChargeConservation_iff {K : Type*} [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasChargeConservation S ↔
      ∀ (u : K) (i k j l : Fin N), (i : ℕ) + j ≠ k + l → S i k j l u = 0 := by
  rw [hasChargeConservation_def]

theorem hasChargeConservation_iff_vertexCheckR {K : Type*} [Zero K] {N : ℕ}
    (S : Fin N → Fin N → Fin N → Fin N → K → K) :
    HasChargeConservation S ↔
      ∀ (u : K) (p m k l : Fin N),
        (p : ℕ) + m ≠ k + l → vertexCheckR S u (p, m) (k, l) = 0 := by
  rw [hasChargeConservation_iff]
  exact ⟨fun h u p m k l hne ↦ h u k m l p (by omega), fun h u i k j l hne ↦ h u l k i j (by omega)⟩

theorem vertexCheckR_charge_eq_of_ne_zero {K : Type*} [Zero K] {N : ℕ}
    {S : Fin N → Fin N → Fin N → Fin N → K → K} (hc : HasChargeConservation S)
    {u : K} {a b : Fin N × Fin N} (hne : vertexCheckR S u a b ≠ 0) :
    (a.1 : ℕ) + a.2 = b.1 + b.2 := by
  by_contra hneq
  exact hne ((hasChargeConservation_iff_vertexCheckR S).mp hc u a.1 a.2 b.1 b.2 hneq)

theorem vertexCheckR_mul_eq_zero_of_charge_ne {K : Type*} [Semiring K] {N : ℕ}
    {S T : Fin N → Fin N → Fin N → Fin N → K → K}
    (hcS : HasChargeConservation S) (hcT : HasChargeConservation T)
    (u v : K) {a b : Fin N × Fin N} (hne : (a.1 : ℕ) + a.2 ≠ b.1 + b.2) :
    (vertexCheckR S u * vertexCheckR T v) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases h1 : (a.1 : ℕ) + a.2 = r.1 + r.2
  · have h2 : (r.1 : ℕ) + r.2 ≠ b.1 + b.2 := by omega
    rw [(hasChargeConservation_iff_vertexCheckR T).mp hcT v r.1 r.2 b.1 b.2 h2, mul_zero]
  · rw [(hasChargeConservation_iff_vertexCheckR S).mp hcS u a.1 a.2 r.1 r.2 h1, zero_mul]

end CrossingAndCPT

/-! ### 5. Six-vertex and complex asymmetric six-vertex joint non-vacuity witnesses -/

section SixVertexWitness

/-- Rational six-vertex Boltzmann weights $S^{ik}_{jl}(u)$ on $\mathrm{Fin}\,2$ over a ring $K$
with $a(u) = 1 - u$, $b(u) = 1$, and $c(u) = u$. -/
def sixVertexS {K : Type*} [Ring K] (i k j l : Fin 2) (u : K) : K :=
  if i = k ∧ j = l ∧ i = j then 1 - u
  else if i = l ∧ j = k ∧ i ≠ j then 1
  else if i = k ∧ j = l ∧ i ≠ j then u
  else 0

theorem sixVertexS_def {K : Type*} [Ring K] (i k j l : Fin 2) (u : K) :
    sixVertexS i k j l u =
      if i = k ∧ j = l ∧ i = j then 1 - u
      else if i = l ∧ j = k ∧ i ≠ j then 1
      else if i = k ∧ j = l ∧ i ≠ j then u
      else 0 := (rfl)

@[simp]
theorem sixVertexS_apply {K : Type*} [Ring K] (i k j l : Fin 2) (u : K) :
    sixVertexS i k j l u =
      if i = k ∧ j = l ∧ i = j then 1 - u
      else if i = l ∧ j = k ∧ i ≠ j then 1
      else if i = k ∧ j = l ∧ i ≠ j then u
      else 0 := (rfl)

theorem sixVertexS_chargeConservation {K : Type*} [Ring K] :
    HasChargeConservation (sixVertexS (K := K)) := by
  rw [hasChargeConservation_iff]
  intro u i k j l hne
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp_all [sixVertexS_apply]

theorem sixVertexS_initialCondition {K : Type*} [Ring K] :
    HasVertexInitialCondition (sixVertexS (K := K)) (1 : K) := by
  rw [hasVertexInitialCondition_iff]
  intro i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [sixVertexS_apply]

theorem sixVertexS_cInvariance {K : Type*} [Ring K] :
    HasCInvariance (sixVertexS (K := K)) (fun x : Fin 2 ↦ 1 - x) := by
  rw [hasCInvariance_iff]
  intro u i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [sixVertexS_apply]

theorem sixVertexS_pInvariance {K : Type*} [Ring K] :
    HasPInvariance (sixVertexS (K := K)) := by
  rw [hasPInvariance_iff]
  intro u i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [sixVertexS_apply]

theorem sixVertexS_tInvariance {K : Type*} [Ring K] :
    HasTInvariance (sixVertexS (K := K)) := by
  rw [hasTInvariance_iff]
  intro u i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [sixVertexS_apply]

theorem sixVertexS_crossingSymmetry {K : Type*} [Field K] :
    HasCrossingSymmetry (sixVertexS (K := K)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun x : Fin 2 ↦ 1 - x) 1 := by
  rw [hasCrossingSymmetry_iff]
  refine ⟨fun _ ↦ one_ne_zero, fun _ ↦ one_pow 2, fun u i k j l ↦ ?_⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [sixVertexS_apply]

theorem sixVertexS_firstInversion {K : Type*} [Ring K] :
    SatisfiesVertexFirstInversion (sixVertexS (K := K)) (fun u ↦ 1 - u) := by
  rw [satisfiesVertexFirstInversion_iff]
  intro u i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, sixVertexS_apply,
      Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, ne_eq,
      not_true_eq_false, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add] <;>
    noncomm_ring

theorem sixVertexS_secondInversion {K : Type*} [Field K] :
    SatisfiesVertexSecondInversion (sixVertexS (K := K)) (fun _ ↦ 1) 1 (fun u ↦ 1 - u) := by
  have hiff := secondInversion_iff_unitarity_of_crossing
    (sixVertexS_crossingSymmetry (K := K))
    (fun _ ↦ inv_one.symm) (fun x : Fin 2 ↦ by fin_cases x <;> rfl)
    (fun _ ↦ one_mul 1) (fun _ ↦ one_mul 1) (fun u ↦ 1 - u)
  exact hiff.mpr (sixVertexS_firstInversion (K := K))

theorem sixVertexS_vertexYBE {K : Type*} [CommRing K] :
    SatisfiesVertexYBE (sixVertexS (K := K)) := by
  rw [satisfiesVertexYBE_iff]
  intro u v i j k p q r
  by_cases hsum : (i : ℕ) + j + k = p + q + r
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> fin_cases q <;>
      fin_cases r <;> first | (exfalso; revert hsum; decide) |
      (simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, sixVertexS_apply,
        Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, ne_eq,
        not_true_eq_false, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add];
        ring)
  · have hcc := (hasChargeConservation_iff (sixVertexS (K := K))).mp
      sixVertexS_chargeConservation
    have hL : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        sixVertexS β q γ r v * sixVertexS α p k γ (u + v) * sixVertexS i α j β u) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        by_cases h1 : (β : ℕ) + γ = q + r
        · by_cases h2 : (α : ℕ) + k = p + γ
          · rw [hcc u i α j β (by omega), mul_zero]
          · rw [hcc (u + v) α p k γ h2, mul_zero, zero_mul]
        · rw [hcc v β q γ r h1, zero_mul, zero_mul]
    have hR : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        sixVertexS α p β q u * sixVertexS i α γ r (u + v) * sixVertexS j β k γ v) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        by_cases h1 : (α : ℕ) + β = p + q
        · by_cases h2 : (i : ℕ) + γ = α + r
          · rw [hcc v j β k γ (by omega), mul_zero]
          · rw [hcc (u + v) i α γ r h2, mul_zero, zero_mul]
        · rw [hcc u α p β q h1, zero_mul, zero_mul]
    rw [hL, hR]

theorem sixVertexS_joint_witness {K : Type*} [Field K] :
    SatisfiesVertexYBE (sixVertexS (K := K)) ∧
      HasVertexInitialCondition (sixVertexS (K := K)) (1 : K) ∧
      SatisfiesVertexFirstInversion (sixVertexS (K := K)) (fun u ↦ 1 - u) ∧
      HasCrossingSymmetry (sixVertexS (K := K)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun x : Fin 2 ↦ 1 - x) 1 ∧
      SatisfiesVertexSecondInversion (sixVertexS (K := K)) (fun _ ↦ 1) 1 (fun u ↦ 1 - u) ∧
      HasCInvariance (sixVertexS (K := K)) (fun x : Fin 2 ↦ 1 - x) ∧
      HasPInvariance (sixVertexS (K := K)) ∧
      HasTInvariance (sixVertexS (K := K)) ∧
      HasChargeConservation (sixVertexS (K := K)) :=
  ⟨sixVertexS_vertexYBE, sixVertexS_initialCondition, sixVertexS_firstInversion,
    sixVertexS_crossingSymmetry, sixVertexS_secondInversion, sixVertexS_cInvariance,
    sixVertexS_pInvariance, sixVertexS_tInvariance, sixVertexS_chargeConservation⟩

/-- Complex asymmetric six-vertex Boltzmann weights $S^{ik}_{jl}(u)$ on $\mathrm{Fin}\,2$ with
$S^{00}_{00}(u) = S^{11}_{11}(u) = 1 - u$, $S^{01}_{10}(u) = e^{iu}$,
$S^{10}_{01}(u) = e^{-iu}$, and $S^{00}_{11}(u) = S^{11}_{00}(u) = u$, satisfying YBE, initial
condition, crossing symmetry (with nontrivial complex multipliers $r = [e^{i/2}, e^{-i/2}]$),
and both inversion relations without C, P, or T invariance. -/
noncomputable def complexAsymSixVertexS (i k j l : Fin 2) (u : ℂ) : ℂ :=
  if i = k ∧ j = l ∧ i = j then 1 - u
  else if i = 0 ∧ k = 1 ∧ j = 1 ∧ l = 0 then Complex.exp (Complex.I * u)
  else if i = 1 ∧ k = 0 ∧ j = 0 ∧ l = 1 then Complex.exp (-Complex.I * u)
  else if i = k ∧ j = l ∧ i ≠ j then u
  else 0

theorem complexAsymSixVertexS_def (i k j l : Fin 2) (u : ℂ) :
    complexAsymSixVertexS i k j l u =
      if i = k ∧ j = l ∧ i = j then 1 - u
      else if i = 0 ∧ k = 1 ∧ j = 1 ∧ l = 0 then Complex.exp (Complex.I * u)
      else if i = 1 ∧ k = 0 ∧ j = 0 ∧ l = 1 then Complex.exp (-Complex.I * u)
      else if i = k ∧ j = l ∧ i ≠ j then u
      else 0 := (rfl)

@[simp]
theorem complexAsymSixVertexS_apply (i k j l : Fin 2) (u : ℂ) :
    complexAsymSixVertexS i k j l u =
      if i = k ∧ j = l ∧ i = j then 1 - u
      else if i = 0 ∧ k = 1 ∧ j = 1 ∧ l = 0 then Complex.exp (Complex.I * u)
      else if i = 1 ∧ k = 0 ∧ j = 0 ∧ l = 1 then Complex.exp (-Complex.I * u)
      else if i = k ∧ j = l ∧ i ≠ j then u
      else 0 := (rfl)

theorem complexAsymSixVertexS_chargeConservation :
    HasChargeConservation complexAsymSixVertexS := by
  rw [hasChargeConservation_iff]
  intro u i k j l hne
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp_all [complexAsymSixVertexS_apply]

theorem complexAsymSixVertexS_initialCondition :
    HasVertexInitialCondition complexAsymSixVertexS (1 : ℂ) := by
  rw [hasVertexInitialCondition_iff]
  intro i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [complexAsymSixVertexS_apply]

theorem complexAsymSixVertexS_firstInversion :
    SatisfiesVertexFirstInversion complexAsymSixVertexS (fun u ↦ 1 - u) := by
  rw [satisfiesVertexFirstInversion_iff]
  intro u i j k l
  have ha : Complex.exp (Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, complexAsymSixVertexS_apply,
      Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, ne_eq,
      not_true_eq_false, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
      mul_neg, neg_mul, neg_neg, Complex.exp_neg] <;>
    (revert ha; generalize Complex.exp (Complex.I * u) = a; intro ha; field)

theorem complexAsymSixVertexS_crossingSymmetry :
    HasCrossingSymmetry complexAsymSixVertexS
      ![Complex.exp (Complex.I / 2), Complex.exp (-Complex.I / 2)]
      ![Complex.exp (Complex.I / 4), Complex.exp (-Complex.I / 4)]
      (fun _ ↦ 1) (fun x : Fin 2 ↦ 1 - x) 1 := by
  rw [hasCrossingSymmetry_iff]
  refine ⟨fun x ↦ by fin_cases x <;> exact Complex.exp_ne_zero _, ?_, ?_⟩
  · intro x
    fin_cases x <;> dsimp <;> rw [sq, ← Complex.exp_add] <;> congr 1 <;> ring
  · intro u i k j l
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp only [complexAsymSixVertexS_apply, Fin.isValue, Fin.reduceFinMk,
        Fin.reduceEq, Fin.reduceSub, Matrix.cons_val_zero, Matrix.cons_val_one,
        and_self, and_true, and_false, ↓reduceIte, ne_eq, not_true_eq_false,
        not_false_eq_true, mul_one, mul_zero, sub_sub_cancel]
    all_goals first
      | (rw [← Complex.exp_add, div_self (Complex.exp_ne_zero _), one_mul])
      | (rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub];
          exact (one_mul u).symm.trans
            (congrArg (· * u) (by rw [← Complex.exp_zero]; congr 1; ring)).symm)
      | (rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add];
          congr 1; ring)

theorem complexAsymSixVertexS_secondInversion :
    SatisfiesVertexSecondInversion complexAsymSixVertexS
      ![Complex.exp (Complex.I / 2), Complex.exp (-Complex.I / 2)] 1 (fun u ↦ 1 - u) := by
  have hsr_bar : ∀ x : Fin 2,
      ![Complex.exp (Complex.I / 4), Complex.exp (-Complex.I / 4)] (1 - x) =
        (![Complex.exp (Complex.I / 4), Complex.exp (-Complex.I / 4)] x)⁻¹ := fun x ↦ by
    fin_cases x <;> simp [neg_div, ← Complex.exp_neg]
  have hiff := secondInversion_iff_unitarity_of_crossing
    complexAsymSixVertexS_crossingSymmetry hsr_bar
    (fun x : Fin 2 ↦ by fin_cases x <;> rfl)
    (fun _ ↦ one_mul 1) (fun _ ↦ one_mul 1) (fun u ↦ 1 - u)
  exact hiff.mpr complexAsymSixVertexS_firstInversion

theorem complexAsymSixVertexS_vertexYBE : SatisfiesVertexYBE complexAsymSixVertexS := by
  rw [satisfiesVertexYBE_iff]
  intro u v i j k p q r
  by_cases hsum : (i : ℕ) + j + k = p + q + r
  · have ha : Complex.exp (Complex.I * u) ≠ 0 := Complex.exp_ne_zero _
    have hb : Complex.exp (Complex.I * v) ≠ 0 := Complex.exp_ne_zero _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases p <;> fin_cases q <;>
      fin_cases r <;> first | (exfalso; revert hsum; decide) |
      (simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, complexAsymSixVertexS_apply,
        Fin.reduceEq, and_self, and_true, and_false, ↓reduceIte, ne_eq,
        not_true_eq_false, not_false_eq_true, mul_zero, zero_mul, add_zero, zero_add,
        mul_add, neg_mul, Complex.exp_add, Complex.exp_neg];
        revert ha hb;
        generalize Complex.exp (Complex.I * u) = a;
        generalize Complex.exp (Complex.I * v) = b;
        intro ha hb;
        field)
  · have hcc := (hasChargeConservation_iff complexAsymSixVertexS).mp
      complexAsymSixVertexS_chargeConservation
    have hL : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        complexAsymSixVertexS β q γ r v * complexAsymSixVertexS α p k γ (u + v) *
          complexAsymSixVertexS i α j β u) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        by_cases h1 : (β : ℕ) + γ = q + r
        · by_cases h2 : (α : ℕ) + k = p + γ
          · rw [hcc u i α j β (by omega), mul_zero]
          · rw [hcc (u + v) α p k γ h2, mul_zero, zero_mul]
        · rw [hcc v β q γ r h1, zero_mul, zero_mul]
    have hR : (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2,
        complexAsymSixVertexS α p β q u * complexAsymSixVertexS i α γ r (u + v) *
          complexAsymSixVertexS j β k γ v) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ by
        by_cases h1 : (α : ℕ) + β = p + q
        · by_cases h2 : (i : ℕ) + γ = α + r
          · rw [hcc v j β k γ (by omega), mul_zero]
          · rw [hcc (u + v) i α γ r h2, mul_zero, zero_mul]
        · rw [hcc u α p β q h1, zero_mul, zero_mul]
    rw [hL, hR]

theorem complexAsymSixVertexS_joint_witness :
    SatisfiesVertexYBE complexAsymSixVertexS ∧
      HasVertexInitialCondition complexAsymSixVertexS (1 : ℂ) ∧
      SatisfiesVertexFirstInversion complexAsymSixVertexS (fun u ↦ 1 - u) ∧
      HasCrossingSymmetry complexAsymSixVertexS
        ![Complex.exp (Complex.I / 2), Complex.exp (-Complex.I / 2)]
        ![Complex.exp (Complex.I / 4), Complex.exp (-Complex.I / 4)]
        (fun _ ↦ 1) (fun x : Fin 2 ↦ 1 - x) 1 ∧
      SatisfiesVertexSecondInversion complexAsymSixVertexS
        ![Complex.exp (Complex.I / 2), Complex.exp (-Complex.I / 2)] 1 (fun u ↦ 1 - u) ∧
      HasChargeConservation complexAsymSixVertexS :=
  ⟨complexAsymSixVertexS_vertexYBE, complexAsymSixVertexS_initialCondition,
    complexAsymSixVertexS_firstInversion, complexAsymSixVertexS_crossingSymmetry,
    complexAsymSixVertexS_secondInversion, complexAsymSixVertexS_chargeConservation⟩

end SixVertexWitness

end Papers.arxiv_2305_03011
