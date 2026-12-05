module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Guthrie, "A Differentiable Signed
   Distance Representation for Continuous Collision Avoidance in Optimization-Based Motion
   Planning", arXiv:2302.09704 (v1), https://arxiv.org/abs/2302.09704, DOI:
   https://doi.org/10.1109/CDC51059.2022.9992439. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09704.ContinuousCollisionAvoidance
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $\mathcal{C}^2$ Smoothness and Realizations of Signed Distance Constraints

Formalizes the $\mathcal{C}^2$ constraint-map guarantees and feasibility realizations for Problems 1
and 2 of James Guthrie, "A Differentiable Signed Distance Representation for Continuous Collision
Avoidance in Optimization-Based Motion Planning" (`arXiv:2302.09704v1`, Sections IV-A–IV-C):

- `generalDiscreteConstraints` (Problem 1),
  `contDiff_generalDiscreteConstraints`, `problem1_general_discrete_iff`.
- `polytopeDiscreteConstraints` (Problem 1),
  `contDiff_polytopeDiscreteConstraints`, `problem1_polytope_discrete_iff`.
- `ellipsoidDiscreteConstraints` (Section IV-B.2, Eq. 21), `problem1_ellipsoid_discrete_iff`.
- `ellipsoidSmoothedConstraints` (Remark 4), `contDiff_ellipsoidSmoothedConstraints`,
  `lt_signedDist_ellipsoid_of_smoothed_constraints`.
- `polytopeContinuousConstraints` (Problem 2, Theorem 2),
  `contDiff_polytopeContinuousConstraints`, `problem2_polytope_continuous_sufficient`.
- `ellipsoidContinuousConstraints`, `ellipsoidSmoothedContinuousConstraints` (Problem 2),
  `contDiff_ellipsoidSmoothedContinuousConstraints`,
  `problem2_ellipsoid_continuous_sufficient`, `problem2_ellipsoid_smoothed_continuous_sufficient`.
- Non-degenerate $\mathbb{R}^2$ joint-hypothesis witnesses (`witness_problem1_polytope_r2`,
  `witness_problem1_ellipsoid_r2`, `witness_problem2_polytope_r2`,
  `witness_problem2_ellipsoid_r2`).

## Formalization notes

See `Papers/arxiv_2302_09704/README.md` (`## Formalization Notes`) for formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2302_09704

open Set Metric
open scoped Matrix Pointwise RealInnerProductSpace

/-! ### $\mathcal{C}^2$ smoothness and realizations of signed distance constraint maps -/

section SmoothConstraints

private def ofLpCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
  ⟨{ toFun := fun x ↦ x.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

private def toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨{ toFun := fun x ↦ WithLp.toLp 2 x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    LinearMap.continuous_of_finiteDimensional _⟩

private def appendCLM (m k : ℕ) : (Fin m → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (m + k) → ℝ) :=
  ⟨{ toFun := fun v ↦ Fin.append v.1 v.2
     map_add' := fun _ _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
     map_smul' := fun _ _ ↦ by ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp },
    LinearMap.continuous_of_finiteDimensional _⟩

private lemma append_nonpos_iff {m k : ℕ} (u : Fin m → ℝ) (v : Fin k → ℝ) :
    (∀ i : Fin (m + k), Fin.append u v i ≤ 0) ↔ (∀ i, u i ≤ 0) ∧ (∀ j, v j ≤ 0) :=
  ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd k i), fun j ↦ by simpa using h (Fin.natAdd m j)⟩,
   fun ⟨hu, hv⟩ i ↦ Fin.addCases (fun j ↦ by simpa using hu j) (fun j ↦ by simpa using hv j) i⟩

private lemma tail3_nonpos_iff {n : ℕ} (g : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin 3, (![g, ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2] : Fin 3 → ℝ) k ≤ 0) ↔ g ≤ 0 ∧ ‖c‖ = 1 := by
  rw [Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  refine ⟨fun ⟨hg, h1, h2⟩ ↦ ⟨hg, ?_⟩, fun ⟨hg, hc⟩ ↦ by rw [hc]; norm_num [hg]⟩
  nlinarith [norm_nonneg c, show ‖c‖ ^ 2 = 1 by linarith]

private lemma contDiff_inner_euclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {n : ℕ} {f g : E → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) : ContDiff ℝ m (fun x ↦ inner ℝ (f x) (g x)) := by
  simp_rw [show ∀ u v : EuclideanSpace ℝ (Fin n), inner ℝ u v = ∑ i : Fin n, u.ofLp i * v.ofLp i
    from fun _ _ ↦ by simp [PiLp.inner_apply, mul_comm]]
  exact ContDiff.sum fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (ofLpCLM n)).contDiff.comp
      hf).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (ofLpCLM n)).contDiff.comp hg)

private lemma contDiff_toEuclideanLin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {k n : ℕ} {M : E → Matrix (Fin k) (Fin n) ℝ}
    {v : E → EuclideanSpace ℝ (Fin n)} (hM : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j))
    (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (fun x ↦ Matrix.toEuclideanLin (M x) (v x)) := by
  have heq : (fun x ↦ Matrix.toEuclideanLin (M x) (v x)) =
      fun x ↦ toLpCLM k (fun i ↦ ∑ j : Fin n, M x i j * (v x).ofLp j) := by
    ext x i
    change ((Matrix.toLpLin 2 2 (M x)) (v x)).ofLp i = ∑ j : Fin n, M x i j * (v x).ofLp j
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact (toLpCLM k).contDiff.comp (contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦ (hM i j).mul
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp (ofLpCLM n)).contDiff.comp hv))

private lemma cdFst {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {m : WithTop ℕ∞} :
    ContDiff ℝ m (Prod.fst : A × B → A) := (ContinuousLinearMap.fst ℝ A B).contDiff

private lemma cdSnd {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {m : WithTop ℕ∞} :
    ContDiff ℝ m (Prod.snd : A × B → B) := (ContinuousLinearMap.snd ℝ A B).contDiff

private lemma contDiff_unitNormTail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {n : ℕ} {g : E → ℝ} {c : E → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ m g) (hc : ContDiff ℝ m c) :
    ContDiff ℝ m (fun z ↦ ![g z, ‖c z‖ ^ 2 - 1, 1 - ‖c z‖ ^ 2]) := by
  have hnsq : ContDiff ℝ m (fun z ↦ ‖c z‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]; exact contDiff_inner_euclidean hc hc
  refine contDiff_pi.mpr fun k ↦ ?_; fin_cases k
  · exact hg
  · exact hnsq.sub contDiff_const
  · exact contDiff_const.sub hnsq

/-- Constraint map $h(x, c) \in \mathbb{R}^3$ for general $\mathcal{C}^2$ cost and support
functions $\mu_{\mathcal{A}}, \sigma_{\mathcal{B}}$ in discrete collision avoidance
(**Problem 1**, Section IV-A). -/
noncomputable def generalDiscreteConstraints {n nx : ℕ}
    (μA σB : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3) :=
  fun ⟨x, c⟩ ↦ WithLp.toLp 2
    ![γ - (μA (Matrix.toEuclideanLin (R x)ᵀ c) - σB (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p x - d)),
      ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2]

/-- If `R`, `p`, `μA`, and `σB` are $\mathcal{C}^2$, then `generalDiscreteConstraints` is
$\mathcal{C}^2$. -/
theorem contDiff_generalDiscreteConstraints {n nx : ℕ}
    {μA σB : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμA : ContDiff ℝ 2 μA) (hσB : ContDiff ℝ 2 σB)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p) :
    ContDiff ℝ 2 (generalDiscreteConstraints μA σB S d γ R p) := by
  let E := EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n)
  have hRT : ContDiff ℝ 2 (fun z : E ↦ Matrix.toEuclideanLin (R z.1)ᵀ z.2) :=
    contDiff_toEuclideanLin_apply (fun i j ↦ (hR j i).comp cdFst) cdSnd
  have hST : ContDiff ℝ 2 (fun z : E ↦ Matrix.toEuclideanLin Sᵀ z.2) :=
    contDiff_toEuclideanLin_apply (fun _ _ ↦ contDiff_const) cdSnd
  exact (toLpCLM 3).contDiff.comp (contDiff_unitNormTail
    (contDiff_const.sub (((hμA.comp hRT).sub (hσB.comp hST)).add
      (contDiff_inner_euclidean cdSnd ((hp.comp cdFst).sub contDiff_const)))) cdSnd)

private lemma generalDiscreteConstraints_nonpos_iff {n nx : ℕ}
    (μA σB : EuclideanSpace ℝ (Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin nx)) (c : EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin 3, (generalDiscreteConstraints μA σB S d γ R p (x, c)).ofLp k ≤ 0) ↔
      ‖c‖ = 1 ∧ γ ≤ μA (Matrix.toEuclideanLin (R x)ᵀ c) - σB (Matrix.toEuclideanLin Sᵀ c) +
        inner ℝ c (p x - d) := by
  simp only [generalDiscreteConstraints]
  rw [tail3_nonpos_iff]
  exact ⟨fun ⟨h0, hc⟩ ↦ ⟨hc, by linarith⟩, fun ⟨hc, hle⟩ ↦ ⟨by linarith, hc⟩⟩

/-- **Problem 1 (`\label{prob:dca}`, general $\mathcal{C}^2$ cost/support realization)**:
For $\mathcal{C}^2$ pose maps `R, p` and $\mathcal{C}^2$ realizations `μA, σB` of
`costFun A` and `supportFun B`, `generalDiscreteConstraints` is $\mathcal{C}^2$ and its
elementwise nonpositivity characterizes
$\mathrm{sd}(R(x)\mathcal{A} + p(x), S\mathcal{B} + d) \ge \gamma$. -/
theorem problem1_general_discrete_iff {n nx : ℕ} [NeZero n]
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAcpt : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A)
    (hBcpt : IsCompact B) (hBne : B.Nonempty) (hBconv : Convex ℝ B)
    {μA σB : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμA_eq : ∀ u, μA u = costFun A u) (hσB_eq : ∀ u, σB u = supportFun B u)
    (hμA : ContDiff ℝ 2 μA) (hσB : ContDiff ℝ 2 σB)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin nx))
    (hreg : (interior (poseSet S B d)).Nonempty ∨
      Disjoint (poseSet (R x) A (p x)) (poseSet S B d)) :
    ContDiff ℝ 2 (generalDiscreteConstraints μA σB S d γ R p) ∧
      (γ ≤ signedDist (poseSet (R x) A (p x)) (poseSet S B d) ↔
        ∃ c : EuclideanSpace ℝ (Fin n), ∀ k : Fin 3,
          (generalDiscreteConstraints μA σB S d γ R p (x, c)).ofLp k ≤ 0) := by
  refine ⟨contDiff_generalDiscreteConstraints hμA hσB S d γ hR hp, ?_⟩
  rw [le_signedDist_poseSet_iff_exists_unit hAcpt hAne hAconv hBcpt hBne hBconv hreg γ]
  exact exists_congr fun c ↦ by
    rw [generalDiscreteConstraints_nonpos_iff, hμA_eq, hσB_eq]

/-- Constraint map $h(x, c, \alpha, \beta) \in \mathbb{R}^{n_{\mathcal{A}} + n_{\mathcal{B}} + 3}$
for polyhedral discrete collision avoidance (**Problem 1**). -/
noncomputable def polytopeDiscreteConstraints {n nx nA nB : ℕ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ →
      EuclideanSpace ℝ (Fin (nA + nB + 3)) :=
  fun ⟨x, c, α, β⟩ ↦
    WithLp.toLp 2 (Fin.append
      (Fin.append (fun i ↦ α - inner ℝ c (Matrix.toEuclideanLin (R x) (a i)))
        (fun j ↦ inner ℝ c (Matrix.toEuclideanLin S (b j)) - β))
      ![γ - (α - β + inner ℝ c (p x - d)), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2])

/-- If `R` and `p` are $\mathcal{C}^2$, then `polytopeDiscreteConstraints` is $\mathcal{C}^2$. -/
theorem contDiff_polytopeDiscreteConstraints {n nx nA nB : ℕ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p) :
    ContDiff ℝ 2 (polytopeDiscreteConstraints a b S d γ R p) := by
  let E := EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ
  have hx : ContDiff ℝ 2 (fun z : E ↦ z.1) := cdFst
  have hc : ContDiff ℝ 2 (fun z : E ↦ z.2.1) := cdFst.comp cdSnd
  have hα : ContDiff ℝ 2 (fun z : E ↦ z.2.2.1) := cdFst.comp (cdSnd.comp cdSnd)
  have hβ : ContDiff ℝ 2 (fun z : E ↦ z.2.2.2) := cdSnd.comp (cdSnd.comp cdSnd)
  have h1 : ContDiff ℝ 2 (fun z : E ↦ fun i : Fin nA ↦
      z.2.2.1 - inner ℝ z.2.1 (Matrix.toEuclideanLin (R z.1) (a i))) :=
    contDiff_pi.mpr fun _ ↦ hα.sub (contDiff_inner_euclidean hc
      (contDiff_toEuclideanLin_apply (fun r s ↦ (hR r s).comp hx) contDiff_const))
  have h2 : ContDiff ℝ 2 (fun z : E ↦ fun j : Fin nB ↦
      inner ℝ z.2.1 (Matrix.toEuclideanLin S (b j)) - z.2.2.2) :=
    contDiff_pi.mpr fun _ ↦ (contDiff_inner_euclidean hc contDiff_const).sub hβ
  have h3 := contDiff_unitNormTail ((contDiff_const (c := γ)).sub ((hα.sub hβ).add
    (contDiff_inner_euclidean hc ((hp.comp hx).sub (contDiff_const (c := d)))))) hc
  exact (toLpCLM _).contDiff.comp ((appendCLM (nA + nB) 3).contDiff.comp
    (((appendCLM nA nB).contDiff.comp (h1.prodMk h2)).prodMk h3))

/-- Elementwise nonpositivity of `polytopeDiscreteConstraints` characterizes unit norm of `c`
and the polyhedral separation inequalities. -/
theorem polytopeDiscreteConstraints_nonpos_iff {n nx nA nB : ℕ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin nx)) (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    (∀ k : Fin (nA + nB + 3),
      (polytopeDiscreteConstraints a b S d γ R p (x, c, α, β)).ofLp k ≤ 0) ↔
      ‖c‖ = 1 ∧ (∀ i, α ≤ inner ℝ c (Matrix.toEuclideanLin (R x) (a i))) ∧
      (∀ j, inner ℝ c (Matrix.toEuclideanLin S (b j)) ≤ β) ∧
      γ ≤ α - β + inner ℝ c (p x - d) := by
  simp only [polytopeDiscreteConstraints, append_nonpos_iff, tail3_nonpos_iff, sub_nonpos]
  tauto

/-- **Problem 1 (`\label{prob:dca}`, polyhedral realization)**: For $\mathcal{C}^2$ pose maps `R`
and `p`, `polytopeDiscreteConstraints` is $\mathcal{C}^2$ and its elementwise nonpositivity
characterizes $\mathrm{sd}(R(x)\mathrm{co}(a) + p(x), S\mathrm{co}(b) + d) \ge \gamma$. -/
theorem problem1_polytope_discrete_iff {n nx nA nB : ℕ} [NeZero n] [NeZero nA] [NeZero nB]
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p)
    (x : EuclideanSpace ℝ (Fin nx))
    (hreg : (interior (poseSet S (convexHull ℝ (Set.range b)) d)).Nonempty ∨
      Disjoint (poseSet (R x) (convexHull ℝ (Set.range a)) (p x))
        (poseSet S (convexHull ℝ (Set.range b)) d)) :
    ContDiff ℝ 2 (polytopeDiscreteConstraints a b S d γ R p) ∧
      (γ ≤ signedDist (poseSet (R x) (convexHull ℝ (Set.range a)) (p x))
        (poseSet S (convexHull ℝ (Set.range b)) d) ↔
        ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ∀ k : Fin (nA + nB + 3),
          (polytopeDiscreteConstraints a b S d γ R p (x, c, α, β)).ofLp k ≤ 0) := by
  refine ⟨contDiff_polytopeDiscreteConstraints a b S d γ hR hp, ?_⟩
  rw [le_signedDist_polytope_iff a b hreg γ]
  exact exists_congr fun c ↦ exists_congr fun α ↦ exists_congr fun β ↦
    (polytopeDiscreteConstraints_nonpos_iff a b S d γ R p x c α β).symm

/-- Unsmoothed ($\varepsilon = 0$) ellipsoidal signed distance margin function
(Section IV-B.2, Eq. 21). -/
noncomputable def ellipsoidDiscreteMargin {n nx : ℕ}
    (P Q S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun ⟨x, c⟩ ↦
    γ + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c)) +
      Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c)) - inner ℝ c (p x - d)

/-- Unsmoothed ($\varepsilon = 0$) ellipsoidal constraint map
$(h_0, \|c\|^2 - 1, 1 - \|c\|^2) \in \mathbb{R}^3$ (Section IV-B.2, Eq. 21). -/
noncomputable def ellipsoidDiscreteConstraints {n nx : ℕ}
    (P Q S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3) :=
  fun ⟨x, c⟩ ↦
    WithLp.toLp 2 ![ellipsoidDiscreteMargin P Q S d γ R p (x, c), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2]

/-- Elementwise nonpositivity of `ellipsoidDiscreteConstraints` characterizes unit norm of `c`
and the unsmoothed ellipsoidal separation inequality (Section IV-B.2, Eq. 21). -/
theorem ellipsoidDiscreteConstraints_nonpos_iff {n nx : ℕ}
    (P Q S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin nx)) (c : EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin 3, (ellipsoidDiscreteConstraints P Q S d γ R p (x, c)).ofLp k ≤ 0) ↔
      ‖c‖ = 1 ∧
        γ ≤ -Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c)) -
          Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c)) + inner ℝ c (p x - d) := by
  simp only [ellipsoidDiscreteConstraints]
  rw [tail3_nonpos_iff]
  simp only [ellipsoidDiscreteMargin]
  exact ⟨fun ⟨h0, hnorm⟩ ↦ ⟨hnorm, by linarith⟩, fun ⟨hnorm, hle⟩ ↦ ⟨by linarith, hnorm⟩⟩

/-- **Section IV-B.2, Eq. (21) (Exact ellipsoidal realization)**: For $P, Q \in \mathbb{S}^n_{++}$
and $S \in O(n)$ ($n \ge 1$), $\mathrm{sd}(R(x)\mathcal{E}(P) + p(x), S\mathcal{E}(Q) + d) \ge
\gamma$ if and only if there exists $c \in \mathbb{R}^n$ with
`ellipsoidDiscreteConstraints P Q S d γ R p (x, c) ≤ 0`. -/
theorem problem1_ellipsoid_discrete_iff {n nx : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_orth : S ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin nx)) :
    γ ≤ signedDist (poseSet (R x) (ellipsoidSet P) (p x)) (poseSet S (ellipsoidSet Q) d) ↔
      ∃ c : EuclideanSpace ℝ (Fin n), ∀ k : Fin 3,
        (ellipsoidDiscreteConstraints P Q S d γ R p (x, c)).ofLp k ≤ 0 := by
  rw [le_signedDist_ellipsoid_iff hS_orth hP hQ (p x) d γ]
  exact exists_congr fun c ↦ (ellipsoidDiscreteConstraints_nonpos_iff P Q S d γ R p x c).symm

/-- Smoothed ellipsoidal signed distance margin function (**Remark 4**). -/
noncomputable def ellipsoidSmoothedMargin {n nx : ℕ}
    (P Q S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) → ℝ :=
  fun ⟨x, c⟩ ↦
    γ + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c) + ε) +
      Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c) + ε) - inner ℝ c (p x - d)

/-- Smoothed ellipsoidal constraint map $(h_0, \|c\|^2 - 1, 1 - \|c\|^2) \in \mathbb{R}^3$. -/
noncomputable def ellipsoidSmoothedConstraints {n nx : ℕ}
    (P Q S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 3) :=
  fun ⟨x, c⟩ ↦
    WithLp.toLp 2 ![ellipsoidSmoothedMargin P Q S d γ ε R p (x, c), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2]

private lemma quadForm_nonneg_of_posDef {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (c : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ c (Matrix.toEuclideanLin (M * P * Mᵀ) c) := by
  rw [mul_toEuclideanLin_apply, mul_toEuclideanLin_apply, inner_toEuclideanLin_left,
    Matrix.inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using
    hP.posSemidef.dotProduct_mulVec_nonneg (Matrix.toEuclideanLin Mᵀ c).ofLp

private lemma contDiff_quadSqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {ε : ℝ} (hε : 0 < ε)
    (M : E → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, ContDiff ℝ 2 (fun z ↦ M z i j))
    {c : E → EuclideanSpace ℝ (Fin n)} (hc : ContDiff ℝ 2 c) :
    ContDiff ℝ 2 (fun z ↦
      Real.sqrt (inner ℝ (c z) (Matrix.toEuclideanLin (M z * P * (M z)ᵀ) (c z)) + ε)) := by
  have hMP : ∀ i j, ContDiff ℝ 2 (fun z ↦ (M z * P) i j) := fun i j ↦ by
    simp only [Matrix.mul_apply]; exact ContDiff.sum fun k _ ↦ (hM i k).mul contDiff_const
  have hMPM : ∀ i j, ContDiff ℝ 2 (fun z ↦ (M z * P * (M z)ᵀ) i j) := fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun k _ ↦ (hMP i k).mul (hM j k)
  exact ((contDiff_inner_euclidean hc (contDiff_toEuclideanLin_apply hMPM hc)).add
    contDiff_const).sqrt fun z ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (quadForm_nonneg_of_posDef hP (c z)) hε)

/-- For $P, Q \succ 0$ and $\varepsilon > 0$, `ellipsoidSmoothedMargin` and
`ellipsoidSmoothedConstraints` are $\mathcal{C}^2$ everywhere (including at $c = 0$). -/
theorem contDiff_ellipsoidSmoothedConstraints {n nx : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (S : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p) :
    ContDiff ℝ 2 (ellipsoidSmoothedMargin P Q S d γ ε R p) ∧
      ContDiff ℝ 2 (ellipsoidSmoothedConstraints P Q S d γ ε R p) := by
  let E := EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin n)
  have hm : ContDiff ℝ 2 (ellipsoidSmoothedMargin P Q S d γ ε R p) := by
    rw [show ellipsoidSmoothedMargin P Q S d γ ε R p = fun z : E ↦
        γ + Real.sqrt (inner ℝ z.2 (Matrix.toEuclideanLin (R z.1 * P * (R z.1)ᵀ) z.2) + ε) +
          Real.sqrt (inner ℝ z.2 (Matrix.toEuclideanLin (S * Q * Sᵀ) z.2) + ε) -
          inner ℝ z.2 (p z.1 - d) from funext fun ⟨_, _⟩ ↦ rfl]
    exact ((contDiff_const.add
      (contDiff_quadSqrt hP hε (fun z : E ↦ R z.1) (fun i j ↦ (hR i j).comp cdFst) cdSnd)).add
      (contDiff_quadSqrt hQ hε (fun _ : E ↦ S) (fun _ _ ↦ contDiff_const) cdSnd)).sub
      (contDiff_inner_euclidean cdSnd ((hp.comp cdFst).sub contDiff_const))
  exact ⟨hm, (toLpCLM 3).contDiff.comp (contDiff_unitNormTail hm cdSnd)⟩

/-- Feasibility of `ellipsoidSmoothedConstraints ≤ 0` strictly certifies
$\mathrm{sd}(R(x)\mathcal{E}(P) + p(x), S\mathcal{E}(Q) + d) > \gamma$ (**Remark 4**). -/
theorem lt_signedDist_ellipsoid_of_smoothed_constraints {n nx : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin nx))
    (hex : ∃ c : EuclideanSpace ℝ (Fin n), ∀ k : Fin 3,
      (ellipsoidSmoothedConstraints P Q S d γ ε R p (x, c)).ofLp k ≤ 0) :
    γ < signedDist (poseSet (R x) (ellipsoidSet P) (p x)) (poseSet S (ellipsoidSet Q) d) := by
  obtain ⟨c, hc⟩ := hex
  obtain ⟨h0, hnorm⟩ := (tail3_nonpos_iff _ c).mp fun k ↦ by
    simpa [ellipsoidSmoothedConstraints] using hc k
  rw [ellipsoidSmoothedMargin] at h0
  exact lt_signedDist_ellipsoid_of_smoothed hP hQ hε ⟨c, hnorm, by linarith⟩

/-- Constraint map for polyhedral continuous collision avoidance (**Problem 2**,
and **Theorem 2**). -/
noncomputable def polytopeContinuousConstraints {n nx nu nA nB : ℕ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (d₀ d₁ : EuclideanSpace ℝ (Fin n)) (w γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin n) × ℝ × ℝ →
      EuclideanSpace ℝ (Fin ((nA + nA) + (nB + nB) + 3)) :=
  fun ⟨x, u, c, α, β⟩ ↦
    WithLp.toLp 2 (Fin.append
      (Fin.append
        (Fin.append (fun i ↦ α - inner ℝ c (Matrix.toEuclideanLin (R x) (a i)))
          (fun i ↦ α - (inner ℝ c (Matrix.toEuclideanLin (R (fDT x u)) (a i)) +
            inner ℝ c (p (fDT x u) - p x))))
        (Fin.append (fun j ↦ inner ℝ c (Matrix.toEuclideanLin S₀ (b j)) - β)
          (fun j ↦ inner ℝ c (Matrix.toEuclideanLin S₁ (b j)) + inner ℝ c (d₁ - d₀) - β)))
      ![γ - (α - β + inner ℝ c (p x - d₀) - r x u - w), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2])

/-- If `R`, `p`, `fDT`, and `r` are $\mathcal{C}^2$, then `polytopeContinuousConstraints` is
$\mathcal{C}^2$. -/
theorem contDiff_polytopeContinuousConstraints {n nx nu nA nB : ℕ}
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n))
    (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (d₀ d₁ : EuclideanSpace ℝ (Fin n)) (w γ : ℝ)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p)
    (hfDT : ContDiff ℝ 2 (Function.uncurry fDT)) (hr : ContDiff ℝ 2 (Function.uncurry r)) :
    ContDiff ℝ 2 (polytopeContinuousConstraints a b S₀ S₁ d₀ d₁ w γ R p fDT r) := by
  let E := EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
    EuclideanSpace ℝ (Fin n) × ℝ × ℝ
  have hx : ContDiff ℝ 2 (fun z : E ↦ z.1) := cdFst
  have hu : ContDiff ℝ 2 (fun z : E ↦ z.2.1) := cdFst.comp cdSnd
  have hc : ContDiff ℝ 2 (fun z : E ↦ z.2.2.1) := cdFst.comp (cdSnd.comp cdSnd)
  have hα : ContDiff ℝ 2 (fun z : E ↦ z.2.2.2.1) := cdFst.comp (cdSnd.comp (cdSnd.comp cdSnd))
  have hβ : ContDiff ℝ 2 (fun z : E ↦ z.2.2.2.2) := cdSnd.comp (cdSnd.comp (cdSnd.comp cdSnd))
  have hx₁ := hfDT.comp (hx.prodMk hu)
  have ha₀ : ContDiff ℝ 2 (fun z : E ↦ fun i : Fin nA ↦
      z.2.2.2.1 - inner ℝ z.2.2.1 (Matrix.toEuclideanLin (R z.1) (a i))) :=
    contDiff_pi.mpr fun _ ↦ hα.sub (contDiff_inner_euclidean hc
      (contDiff_toEuclideanLin_apply (fun r s ↦ (hR r s).comp hx) contDiff_const))
  have ha₁ : ContDiff ℝ 2 (fun z : E ↦ fun i : Fin nA ↦ z.2.2.2.1 -
      (inner ℝ z.2.2.1 (Matrix.toEuclideanLin (R (fDT z.1 z.2.1)) (a i)) +
        inner ℝ z.2.2.1 (p (fDT z.1 z.2.1) - p z.1))) :=
    contDiff_pi.mpr fun _ ↦ hα.sub ((contDiff_inner_euclidean hc
      (contDiff_toEuclideanLin_apply (fun r s ↦ (hR r s).comp hx₁) contDiff_const)).add
      (contDiff_inner_euclidean hc ((hp.comp hx₁).sub (hp.comp hx))))
  have hb₀ : ContDiff ℝ 2 (fun z : E ↦ fun j : Fin nB ↦
      inner ℝ z.2.2.1 (Matrix.toEuclideanLin S₀ (b j)) - z.2.2.2.2) :=
    contDiff_pi.mpr fun _ ↦ (contDiff_inner_euclidean hc contDiff_const).sub hβ
  have hb₁ : ContDiff ℝ 2 (fun z : E ↦ fun j : Fin nB ↦
      inner ℝ z.2.2.1 (Matrix.toEuclideanLin S₁ (b j)) +
        inner ℝ z.2.2.1 (d₁ - d₀) - z.2.2.2.2) :=
    contDiff_pi.mpr fun _ ↦ ((contDiff_inner_euclidean hc contDiff_const).add
      (contDiff_inner_euclidean hc contDiff_const)).sub hβ
  have htail := contDiff_unitNormTail ((contDiff_const (c := γ)).sub (((((hα.sub hβ).add
    (contDiff_inner_euclidean hc ((hp.comp hx).sub (contDiff_const (c := d₀))))).sub
    (hr.comp (hx.prodMk hu))).sub (contDiff_const (c := w))))) hc
  exact (toLpCLM _).contDiff.comp ((appendCLM ((nA + nA) + (nB + nB)) 3).contDiff.comp
    (((appendCLM (nA + nA) (nB + nB)).contDiff.comp
      (((appendCLM nA nA).contDiff.comp (ha₀.prodMk ha₁)).prodMk
        ((appendCLM nB nB).contDiff.comp (hb₀.prodMk hb₁)))).prodMk htail))

/-- **Problem 2 (`\label{prob:cca}`, polyhedral realization)**: Feasibility of the $\mathcal{C}^2$
map `polytopeContinuousConstraints` certifies continuous collision avoidance over $[t_0, t_1]$. -/
theorem problem2_polytope_continuous_sufficient {n nx nu nA nB : ℕ} [NeZero n] [NeZero nA]
    [NeZero nB]
    (a : Fin nA → EuclideanSpace ℝ (Fin n)) (b : Fin nB → EuclideanSpace ℝ (Fin n)) (w γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    {x : EuclideanSpace ℝ (Fin nx)} {u : EuclideanSpace ℝ (Fin nu)}
    {φ : ℝ → EuclideanSpace ℝ (Fin nx)} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hx₀ : φ t₀ = x)
    (hx₁ : φ t₁ = fDT x u)
    (hVeh : VehSweptOuterApprox R p (convexHull ℝ (Set.range a)) φ t₀ t₁ (r x u))
    (hObs : ObsSweptOuterApprox S d (convexHull ℝ (Set.range b)) t₀ t₁ w)
    (hex : ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ∀ k : Fin ((nA + nA) + (nB + nB) + 3),
      (polytopeContinuousConstraints a b (S t₀) (S t₁) (d t₀) (d t₁) w γ R p fDT r
        (x, u, c, α, β)).ofLp k ≤ 0) :
    γ ≤ signedDist (vehSweptVolume R p (convexHull ℝ (Set.range a)) φ t₀ t₁)
      (obsSweptVolume S d (convexHull ℝ (Set.range b)) t₀ t₁) := by
  rw [show Set.range a = ⋃ i : Fin nA, ({a i} : Set (EuclideanSpace ℝ (Fin n))) from
    by ext z; simp [eq_comm]] at hVeh ⊢
  rw [show Set.range b = ⋃ j : Fin nB, ({b j} : Set (EuclideanSpace ℝ (Fin n))) from
    by ext z; simp [eq_comm]] at hObs ⊢
  obtain ⟨c, α, β, hc⟩ := hex
  simp only [polytopeContinuousConstraints, append_nonpos_iff] at hc
  obtain ⟨hsep, hnorm⟩ := (tail3_nonpos_iff _ c).mp hc.2
  refine le_signedDist_sweptVolume_of_exists_cert
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _)
    (fun _ ↦ isCompact_singleton) (fun _ ↦ singleton_nonempty _)
    ht hVeh hObs ⟨c, α, β, hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hx₀, costFun_singleton, ← inner_toEuclideanLin_left]; linarith [hc.1.1.1 i]
  · intro i; rw [hx₁, hx₀, costFun_singleton, ← inner_toEuclideanLin_left]; linarith [hc.1.1.2 i]
  · intro j; rw [supportFun_singleton, ← inner_toEuclideanLin_left]; linarith [hc.1.2.1 j]
  · intro j; rw [supportFun_singleton, ← inner_toEuclideanLin_left]; linarith [hc.1.2.2 j]
  · rw [hx₀]; linarith

/-- Constraint map $h(x, u, c, \alpha, \beta) \in \mathbb{R}^7$ for ellipsoidal continuous
collision avoidance (**Problem 2**, **Theorem 2**, and
Section IV-B.2) with vehicle ellipsoid $\mathcal{E}(P)$ and obstacle ellipsoid $\mathcal{E}(Q)$.
-/
noncomputable def ellipsoidContinuousConstraints {n nx nu : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (d₀ d₁ : EuclideanSpace ℝ (Fin n)) (w γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin n) × ℝ × ℝ →
      EuclideanSpace ℝ (Fin (4 + 3)) :=
  fun ⟨x, u, c, α, β⟩ ↦
    WithLp.toLp 2 (Fin.append
      ![α + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c)),
        α + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R (fDT x u) * P * (R (fDT x u))ᵀ) c)) -
          inner ℝ c (p (fDT x u) - p x),
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S₀ * Q * S₀ᵀ) c)) - β,
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S₁ * Q * S₁ᵀ) c)) +
          inner ℝ c (d₁ - d₀) - β]
      ![γ - (α - β + inner ℝ c (p x - d₀) - r x u - w), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2])

/-- Smoothed ($\varepsilon > 0$) constraint map $h_\varepsilon(x, u, c, \alpha, \beta) \in
\mathbb{R}^7$ for ellipsoidal continuous collision avoidance (**Problem 2**,
**Theorem 2**, and **Remark 4**). -/
noncomputable def ellipsoidSmoothedContinuousConstraints {n nx nu : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (d₀ d₁ : EuclideanSpace ℝ (Fin n)) (w γ ε : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
      EuclideanSpace ℝ (Fin n) × ℝ × ℝ →
      EuclideanSpace ℝ (Fin (4 + 3)) :=
  fun ⟨x, u, c, α, β⟩ ↦
    WithLp.toLp 2 (Fin.append
      ![α + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c) + ε),
        α + Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (R (fDT x u) * P * (R (fDT x u))ᵀ) c) + ε) -
          inner ℝ c (p (fDT x u) - p x),
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S₀ * Q * S₀ᵀ) c) + ε) - β,
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (S₁ * Q * S₁ᵀ) c) + ε) +
          inner ℝ c (d₁ - d₀) - β]
      ![γ - (α - β + inner ℝ c (p x - d₀) - r x u - w), ‖c‖ ^ 2 - 1, 1 - ‖c‖ ^ 2])

/-- For $P, Q \succ 0$ and $\varepsilon > 0$, if `R`, `p`, `fDT`, and `r` are $\mathcal{C}^2$,
then `ellipsoidSmoothedContinuousConstraints` is $\mathcal{C}^2$ everywhere (including at
$c = 0$). -/
theorem contDiff_ellipsoidSmoothedContinuousConstraints {n nx nu : ℕ}
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (d₀ d₁ : EuclideanSpace ℝ (Fin n))
    (w γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ}
    {p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n)}
    {fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx)}
    {r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hR : ∀ i j, ContDiff ℝ 2 (fun x ↦ R x i j)) (hp : ContDiff ℝ 2 p)
    (hfDT : ContDiff ℝ 2 (Function.uncurry fDT)) (hr : ContDiff ℝ 2 (Function.uncurry r)) :
    ContDiff ℝ 2 (ellipsoidSmoothedContinuousConstraints P Q S₀ S₁ d₀ d₁ w γ ε R p fDT r) := by
  let E := EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ×
    EuclideanSpace ℝ (Fin n) × ℝ × ℝ
  have hx : ContDiff ℝ 2 (fun z : E ↦ z.1) := cdFst
  have hu : ContDiff ℝ 2 (fun z : E ↦ z.2.1) := cdFst.comp cdSnd
  have hc : ContDiff ℝ 2 (fun z : E ↦ z.2.2.1) := cdFst.comp (cdSnd.comp cdSnd)
  have hα : ContDiff ℝ 2 (fun z : E ↦ z.2.2.2.1) := cdFst.comp (cdSnd.comp (cdSnd.comp cdSnd))
  have hβ : ContDiff ℝ 2 (fun z : E ↦ z.2.2.2.2) := cdSnd.comp (cdSnd.comp (cdSnd.comp cdSnd))
  have hx₁ := hfDT.comp (hx.prodMk hu)
  have hs0 := contDiff_quadSqrt hP hε (fun z : E ↦ R z.1) (fun i j ↦ (hR i j).comp hx) hc
  have hs1 := contDiff_quadSqrt hP hε (fun z : E ↦ R (fDT z.1 z.2.1))
    (fun i j ↦ (hR i j).comp hx₁) hc
  have hs2 := contDiff_quadSqrt hQ hε (fun _ : E ↦ S₀) (fun _ _ ↦ contDiff_const) hc
  have hs3 := contDiff_quadSqrt hQ hε (fun _ : E ↦ S₁) (fun _ _ ↦ contDiff_const) hc
  have hfront : ContDiff ℝ 2 (fun z : E ↦
      ![z.2.2.2.1 +
          Real.sqrt (inner ℝ z.2.2.1 (Matrix.toEuclideanLin (R z.1 * P * (R z.1)ᵀ) z.2.2.1) + ε),
        z.2.2.2.1 +
          Real.sqrt (inner ℝ z.2.2.1
            (Matrix.toEuclideanLin (R (fDT z.1 z.2.1) * P * (R (fDT z.1 z.2.1))ᵀ) z.2.2.1) + ε) -
          inner ℝ z.2.2.1 (p (fDT z.1 z.2.1) - p z.1),
        Real.sqrt (inner ℝ z.2.2.1 (Matrix.toEuclideanLin (S₀ * Q * S₀ᵀ) z.2.2.1) + ε) - z.2.2.2.2,
        Real.sqrt (inner ℝ z.2.2.1 (Matrix.toEuclideanLin (S₁ * Q * S₁ᵀ) z.2.2.1) + ε) +
          inner ℝ z.2.2.1 (d₁ - d₀) - z.2.2.2.2]) := by
    refine contDiff_pi.mpr fun k ↦ ?_; fin_cases k
    · exact hα.add hs0
    · exact (hα.add hs1).sub (contDiff_inner_euclidean hc ((hp.comp hx₁).sub (hp.comp hx)))
    · exact hs2.sub hβ
    · exact (hs3.add (contDiff_inner_euclidean hc contDiff_const)).sub hβ
  have htail := contDiff_unitNormTail ((contDiff_const (c := γ)).sub (((((hα.sub hβ).add
    (contDiff_inner_euclidean hc ((hp.comp hx).sub (contDiff_const (c := d₀))))).sub
    (hr.comp (hx.prodMk hu))).sub (contDiff_const (c := w))))) hc
  exact (toLpCLM _).contDiff.comp ((appendCLM 4 3).contDiff.comp (hfront.prodMk htail))

/-- **Problem 2 (`\label{prob:cca}`, ellipsoidal realization)**: For $P, Q \in \mathbb{S}^n_{++}$,
feasibility of `ellipsoidContinuousConstraints ≤ 0` certifies continuous collision avoidance
$\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f}, \mathrm{sv}_{\mathcal{O}}) \ge \gamma$ over
$[t_0, t_1]$. -/
theorem problem2_ellipsoid_continuous_sufficient {n nx nu : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (w γ : ℝ)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    {x : EuclideanSpace ℝ (Fin nx)} {u : EuclideanSpace ℝ (Fin nu)}
    {φ : ℝ → EuclideanSpace ℝ (Fin nx)} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hx₀ : φ t₀ = x)
    (hx₁ : φ t₁ = fDT x u)
    (hVeh : VehSweptOuterApprox R p (ellipsoidSet P) φ t₀ t₁ (r x u))
    (hObs : ObsSweptOuterApprox S d (ellipsoidSet Q) t₀ t₁ w)
    (hex : ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ∀ k : Fin (4 + 3),
      (ellipsoidContinuousConstraints P Q (S t₀) (S t₁) (d t₀) (d t₁) w γ R p fDT r
        (x, u, c, α, β)).ofLp k ≤ 0) :
    γ ≤ signedDist (vehSweptVolume R p (ellipsoidSet P) φ t₀ t₁)
      (obsSweptVolume S d (ellipsoidSet Q) t₀ t₁) := by
  obtain ⟨hPne, hPcpt, hPconv, _⟩ := ellipsoidSet_props hP
  obtain ⟨hQne, hQcpt, hQconv, _⟩ := ellipsoidSet_props hQ
  rw [← show convexHull ℝ (⋃ _ : Fin 1, ellipsoidSet P) = ellipsoidSet P from
      (congrArg (convexHull ℝ) (by ext z; simp)).trans hPconv.convexHull_eq] at hVeh ⊢
  rw [← show convexHull ℝ (⋃ _ : Fin 1, ellipsoidSet Q) = ellipsoidSet Q from
      (congrArg (convexHull ℝ) (by ext z; simp)).trans hQconv.convexHull_eq] at hObs ⊢
  obtain ⟨c, α, β, hc⟩ := hex
  simp only [ellipsoidContinuousConstraints, append_nonpos_iff] at hc
  obtain ⟨hsep, hnorm⟩ := (tail3_nonpos_iff _ c).mp hc.2
  have hc1 := hc.1
  rw [Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ] at hc1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff,
    and_true] at hc1
  obtain ⟨h0, h1, h2, h3⟩ := hc1
  have hquad : ∀ U (M : Matrix (Fin n) (Fin n) ℝ),
      inner ℝ c (Matrix.toEuclideanLin (U * M * Uᵀ) c) =
        inner ℝ (Matrix.toEuclideanLin Uᵀ c)
          (Matrix.toEuclideanLin M (Matrix.toEuclideanLin Uᵀ c)) := fun U M ↦ by
    rw [inner_toEuclideanLin_right, Matrix.transpose_transpose,
      mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
  refine le_signedDist_sweptVolume_of_exists_cert
    (fun _ ↦ hPcpt) (fun _ ↦ hPne) (fun _ ↦ hQcpt) (fun _ ↦ hQne)
    ht hVeh hObs ⟨c, α, β, hnorm, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
  · rw [hx₀, costFun_ellipsoidSet hP, ← hquad (R x) P]; linarith
  · rw [hx₁, hx₀, costFun_ellipsoidSet hP, ← hquad (R (fDT x u)) P]; linarith
  · rw [supportFun_ellipsoidSet hQ, ← hquad (S t₀) Q]; linarith
  · rw [supportFun_ellipsoidSet hQ, ← hquad (S t₁) Q]; linarith
  · rw [hx₀]; linarith

/-- **Problem 2 + Remark 4 (Smoothed $\mathcal{C}^2$ ellipsoidal continuous realization)**:
For $P, Q \in \mathbb{S}^n_{++}$ and $\varepsilon > 0$, feasibility of the $\mathcal{C}^2$ map
`ellipsoidSmoothedContinuousConstraints ≤ 0` implies `ellipsoidContinuousConstraints ≤ 0` and
certifies $\mathrm{sd}(\mathrm{sv}_{\mathcal{V}, f}, \mathrm{sv}_{\mathcal{O}}) \ge \gamma$
over $[t_0, t_1]$. -/
theorem problem2_ellipsoid_smoothed_continuous_sufficient {n nx nu : ℕ} [NeZero n]
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (w γ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (R : EuclideanSpace ℝ (Fin nx) → Matrix (Fin n) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin n))
    (fDT : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nx))
    (r : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    {x : EuclideanSpace ℝ (Fin nx)} {u : EuclideanSpace ℝ (Fin nu)}
    {φ : ℝ → EuclideanSpace ℝ (Fin nx)} (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : ℝ → EuclideanSpace ℝ (Fin n)) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hx₀ : φ t₀ = x)
    (hx₁ : φ t₁ = fDT x u)
    (hVeh : VehSweptOuterApprox R p (ellipsoidSet P) φ t₀ t₁ (r x u))
    (hObs : ObsSweptOuterApprox S d (ellipsoidSet Q) t₀ t₁ w)
    (hex : ∃ (c : EuclideanSpace ℝ (Fin n)) (α β : ℝ), ∀ k : Fin (4 + 3),
      (ellipsoidSmoothedContinuousConstraints P Q (S t₀) (S t₁) (d t₀) (d t₁) w γ ε R p fDT r
        (x, u, c, α, β)).ofLp k ≤ 0) :
    γ ≤ signedDist (vehSweptVolume R p (ellipsoidSet P) φ t₀ t₁)
      (obsSweptVolume S d (ellipsoidSet Q) t₀ t₁) := by
  obtain ⟨c, α, β, hc⟩ := hex
  simp only [ellipsoidSmoothedContinuousConstraints, append_nonpos_iff] at hc
  have hle : ∀ U (M : Matrix (Fin n) (Fin n) ℝ),
      Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (U * M * Uᵀ) c)) ≤
        Real.sqrt (inner ℝ c (Matrix.toEuclideanLin (U * M * Uᵀ) c) + ε) :=
    fun U M ↦ Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
  have hs0 := hle (R x) P; have hs1 := hle (R (fDT x u)) P
  have hs2 := hle (S t₀) Q; have hs3 := hle (S t₁) Q
  have hc1 := hc.1
  rw [Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ] at hc1
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff,
    and_true] at hc1
  obtain ⟨h0, h1, h2, h3⟩ := hc1
  refine problem2_ellipsoid_continuous_sufficient hP hQ w γ R p fDT r S d ht hx₀ hx₁ hVeh hObs
    ⟨c, α, β, ?_⟩
  simp only [ellipsoidContinuousConstraints, append_nonpos_iff]
  refine ⟨?_, hc.2⟩
  rw [Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end SmoothConstraints

/-! ### Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witnesses -/

section Witnesses

private lemma norm_e1_r2 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

private lemma norm_e2_r2 : ‖(WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

/-- Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witness for
`problem1_polytope_discrete_iff`. -/
theorem witness_problem1_polytope_r2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : EuclideanSpace ℝ (Fin 2) := 0
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    ContDiff ℝ 2 (polytopeDiscreteConstraints a b S d 3 R p) ∧
      ((3 : ℝ) ≤ signedDist (poseSet (R x) (convexHull ℝ (Set.range a)) (p x))
        (poseSet S (convexHull ℝ (Set.range b)) d) ↔
        ∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin (2 + 2 + 3),
          (polytopeDiscreteConstraints a b S d 3 R p (x, c, α, β)).ofLp k ≤ 0) ∧
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin (2 + 2 + 3),
        (polytopeDiscreteConstraints a b S d 3 R p (x, c, α, β)).ofLp k ≤ 0 := by
  intro a b S d R p x
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hcert : ∀ k : Fin (2 + 2 + 3),
      (polytopeDiscreteConstraints a b S d 3 R p (x, c, -1, 1)).ofLp k ≤ 0 := by
    rw [polytopeDiscreteConstraints_nonpos_iff]
    refine ⟨norm_e1_r2, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases i <;>
        · rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
          simp [R, a, c, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;>
        · rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
          simp [S, b, c, dotProduct, Fin.sum_univ_two]
    · dsimp only [c, p, x, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hdisj : Disjoint (poseSet (R x) (convexHull ℝ (Set.range a)) (p x))
      (poseSet S (convexHull ℝ (Set.range b)) d) := by
    rw [disjoint_left]
    rintro y ⟨xa, hxa, w1, hw1, rfl⟩ ⟨xb, hxb, w2, hw2, hxy⟩
    rw [mem_singleton_iff] at hw1 hw2; subst w1 w2
    obtain ⟨ua, hua, rfl⟩ := hxa; obtain ⟨ub, hub, rfl⟩ := hxb
    have hcoord : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (s t : ℝ),
        ((s • u + t • v).ofLp 0) = s * u.ofLp 0 + t * v.ofLp 0 := fun _ _ _ _ ↦ rfl
    have hua0 : (-1 : ℝ) ≤ ua.ofLp 0 :=
      convexHull_min (s := Set.range a)
        (t := {z : EuclideanSpace ℝ (Fin 2) | (-1 : ℝ) ≤ z.ofLp 0})
        (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [a])
        (fun u hu v hv s t hs ht _ ↦ by
          change (-1 : ℝ) ≤ (s • u + t • v).ofLp 0
          rw [hcoord]
          have hu' : (-1 : ℝ) ≤ u.ofLp 0 := hu
          have hv' : (-1 : ℝ) ≤ v.ofLp 0 := hv
          nlinarith)
        hua
    have hub0 : ub.ofLp 0 ≤ 1 :=
      convexHull_min (s := Set.range b)
        (t := {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 ≤ 1})
        (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [b])
        (fun u hu v hv s t hs ht _ ↦ by
          change (s • u + t • v).ofLp 0 ≤ 1
          rw [hcoord]
          have hu' : u.ofLp 0 ≤ 1 := hu
          have hv' : v.ofLp 0 ≤ 1 := hv
          nlinarith)
        hub
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hxy
    simp [R, S, p, x, d] at h0; linarith
  have hmain := problem1_polytope_discrete_iff a b S d 3 R p
    (fun _ _ ↦ contDiff_const) contDiff_id x (Or.inr hdisj)
  exact ⟨hmain.1, hmain.2, ⟨c, -1, 1, hcert⟩⟩

/-- Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witness for
`problem1_ellipsoid_discrete_iff`, `contDiff_ellipsoidSmoothedConstraints`, and
`lt_signedDist_ellipsoid_of_smoothed_constraints` (`\label{prob:dca}`, Eq. 21, Remark 4). -/
theorem witness_problem1_ellipsoid_r2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : EuclideanSpace ℝ (Fin 2) := 0
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    P.PosDef ∧ Q.PosDef ∧ S ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ((3 : ℝ) ≤ signedDist (poseSet (R x) (ellipsoidSet P) (p x))
        (poseSet S (ellipsoidSet Q) d) ↔
        ∃ c : EuclideanSpace ℝ (Fin 2), ∀ k : Fin 3,
          (ellipsoidDiscreteConstraints P Q S d 3 R p (x, c)).ofLp k ≤ 0) ∧
      ContDiff ℝ 2 (ellipsoidSmoothedConstraints P Q S d 1 1 R p) ∧
      (1 : ℝ) < signedDist (poseSet (R x) (ellipsoidSet P) (p x))
        (poseSet S (ellipsoidSet Q) d) := by
  intro P Q S d R p x
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hPq : inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c) = 1 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [R, P, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hQq : inner ℝ c (Matrix.toEuclideanLin (S * Q * Sᵀ) c) = 4 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [S, Q, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hpd : inner ℝ c (p x - d) = 6 := by
    dsimp only [c, p, x, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hsm_feas : ∃ c' : EuclideanSpace ℝ (Fin 2), ∀ k : Fin 3,
      (ellipsoidSmoothedConstraints P Q S d 1 1 R p (x, c')).ofLp k ≤ 0 := by
    refine ⟨c, ?_⟩
    dsimp only [ellipsoidSmoothedConstraints]
    rw [tail3_nonpos_iff]
    refine ⟨?_, norm_e1_r2⟩
    dsimp only [ellipsoidSmoothedMargin]
    rw [hPq, hQq, hpd]
    have hs1 : Real.sqrt (1 + 1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have hs2 : Real.sqrt (4 + 1) ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hR : ∀ i j, ContDiff ℝ 2 (fun z ↦ R z i j) := fun _ _ ↦ contDiff_const
  have hp : ContDiff ℝ 2 p := contDiff_id
  have hcd := (contDiff_ellipsoidSmoothedConstraints hP hQ S d 1 zero_lt_one hR hp).2
  exact ⟨hP, hQ, hS, problem1_ellipsoid_discrete_iff hP hQ hS d 3 R p x, hcd,
    lt_signedDist_ellipsoid_of_smoothed_constraints hP hQ S d 1 zero_lt_one R p x hsm_feas⟩

private lemma linear_poseSet_subset_hull_r2 (K : Set (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (hq : ∀ t, q t = (1 - t) • q 0 + t • q 1) :
    (⋃ t ∈ Set.Icc (0 : ℝ) 1, poseSet (1 : Matrix (Fin 2) (Fin 2) ℝ) K (q t)) ⊆
      convexHull ℝ (poseSet 1 K (q 0) ∪ poseSet 1 K (q 1)) + Metric.closedBall 0 0 := by
  intro y hy
  simp only [mem_iUnion, exists_prop, mem_poseSet_iff, one_toEuclideanLin_apply] at hy
  obtain ⟨t, ht, z, hzK, rfl⟩ := hy
  have h0 : z + q 0 ∈ convexHull ℝ (poseSet 1 K (q 0) ∪ poseSet 1 K (q 1)) :=
    subset_convexHull ℝ _ (Or.inl (mem_poseSet_iff.mpr ⟨z, hzK, by simp⟩))
  have h1 : z + q 1 ∈ convexHull ℝ (poseSet 1 K (q 0) ∪ poseSet 1 K (q 1)) :=
    subset_convexHull ℝ _ (Or.inr (mem_poseSet_iff.mpr ⟨z, hzK, by simp⟩))
  have hcomb : z + q t = (1 - t) • (z + q 0) + t • (z + q 1) := by
    rw [hq t]
    calc z + ((1 - t) • q 0 + t • q 1)
        = ((1 - t) + t) • z + ((1 - t) • q 0 + t • q 1) := by rw [sub_add_cancel, one_smul]
      _ = (1 - t) • (z + q 0) + t • (z + q 1) := by simp only [add_smul, smul_add]; abel
  exact ⟨_, hcomb ▸ (convex_convexHull ℝ _) h0 h1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t),
    0, Metric.mem_closedBall_self le_rfl, add_zero _⟩

/-- Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witness for
`contDiff_polytopeContinuousConstraints` and `problem2_polytope_continuous_sufficient`
(`\label{prob:cca}`, Theorem 2) with 2-vertex vehicle and obstacle segments. -/
theorem witness_problem2_polytope_r2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0]]
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, 6 + t]
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let fDT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ x + u
    let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • u
    ContDiff ℝ 2 (polytopeContinuousConstraints a b (S 0) (S 1) (d 0) (d 1) 0 6 R p fDT r) ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin ((2 + 2) + (2 + 2) + 3),
        (polytopeContinuousConstraints a b (S 0) (S 1) (d 0) (d 1) 0 6 R p fDT r
          (x, u, c, α, β)).ofLp k ≤ 0) ∧
      (6 : ℝ) ≤ signedDist (vehSweptVolume R p (convexHull ℝ (Set.range a)) φ 0 1)
        (obsSweptVolume S d (convexHull ℝ (Set.range b)) 0 1) := by
  intro a b S d R p fDT r x u φ
  have hR : ∀ i j, ContDiff ℝ 2 (fun z ↦ R z i j) := fun _ _ ↦ contDiff_const
  have hp : ContDiff ℝ 2 p := contDiff_id
  have hfDT : ContDiff ℝ 2 (Function.uncurry fDT) := cdFst.add cdSnd
  have hr : ContDiff ℝ 2 (Function.uncurry r) := contDiff_const
  have hcd := contDiff_polytopeContinuousConstraints a b (S 0) (S 1) (d 0) (d 1) 0 6 hR hp hfDT hr
  have hVeh : VehSweptOuterApprox R p (convexHull ℝ (Set.range a)) φ 0 1 (r x u) :=
    ⟨le_rfl, by
      simpa [vehSweptVolume_def, R, r] using
        linear_poseSet_subset_hull_r2 (convexHull ℝ (Set.range a)) (fun t ↦ p (φ t))
          (fun t ↦ by simp [p, φ])⟩
  have hObs : ObsSweptOuterApprox S d (convexHull ℝ (Set.range b)) 0 1 0 :=
    ⟨le_rfl, by
      simpa [obsSweptVolume_def, S] using
        linear_poseSet_subset_hull_r2 (convexHull ℝ (Set.range b)) d
          (fun t ↦ by ext i; fin_cases i <;> simp [d]; ring)⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hex : ∃ (c' : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin ((2 + 2) + (2 + 2) + 3),
      (polytopeContinuousConstraints a b (S 0) (S 1) (d 0) (d 1) 0 6 R p fDT r
        (x, u, c', α, β)).ofLp k ≤ 0 := by
    refine ⟨c, 0, 0, ?_⟩
    simp only [polytopeContinuousConstraints]
    rw [append_nonpos_iff, append_nonpos_iff, append_nonpos_iff, append_nonpos_iff,
      tail3_nonpos_iff]
    refine ⟨⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩, ?_, norm_e2_r2⟩
    · fin_cases i <;>
        · rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
          simp [a, R, c, dotProduct, Fin.sum_univ_two]
    · have hp_diff : inner ℝ c (p (fDT x u) - p x) = 0 := by
        dsimp only [c, p, fDT, x, u]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
      fin_cases i <;>
        · rw [hp_diff, Matrix.inner_toEuclideanLin_eq_dotProduct]
          simp [a, R, c, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;>
        · dsimp only [S]; rw [one_toEuclideanLin_apply, PiLp.inner_apply, Fin.sum_univ_two]
          simp [b, c]
    · have hd_diff : inner ℝ c (d 1 - d 0) = -1 := by
        dsimp only [c, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
      fin_cases j <;>
        · dsimp only [S]; rw [hd_diff, one_toEuclideanLin_apply, PiLp.inner_apply, Fin.sum_univ_two]
          simp [b, c]
    · have hpd : inner ℝ c (p x - d 0) = 6 := by
        dsimp only [c, p, x, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
      dsimp only [r]; rw [hpd]; norm_num
  exact ⟨hcd, hex, problem2_polytope_continuous_sufficient a b 0 6 R p fDT r S d zero_le_one
    (by simp [φ, x]) (by simp [φ, fDT, x, u]) hVeh hObs hex⟩

/-- Unconditional non-degenerate $\mathbb{R}^2$ joint-hypothesis witness for
`contDiff_ellipsoidSmoothedContinuousConstraints`, `problem2_ellipsoid_continuous_sufficient`,
and `problem2_ellipsoid_smoothed_continuous_sufficient` (`\label{prob:cca}`, Theorem 2, Remark 4)
with anisotropic $2 \times 2$ positive definite matrices. -/
theorem witness_problem2_ellipsoid_r2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![0, 6 + t]
    let R : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    let fDT : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ x + u
    let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • u
    P.PosDef ∧ Q.PosDef ∧
      VehSweptOuterApprox R p (ellipsoidSet P) φ 0 1 (r x u) ∧
      ObsSweptOuterApprox S d (ellipsoidSet Q) 0 1 0 ∧
      ContDiff ℝ 2
        (ellipsoidSmoothedContinuousConstraints P Q (S 0) (S 1) (d 0) (d 1) 0 1 1 R p fDT r) ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin (4 + 3),
        (ellipsoidSmoothedContinuousConstraints P Q (S 0) (S 1) (d 0) (d 1) 0 1 1 R p fDT r
          (x, u, c, α, β)).ofLp k ≤ 0) ∧
      (1 : ℝ) ≤ signedDist (vehSweptVolume R p (ellipsoidSet P) φ 0 1)
        (obsSweptVolume S d (ellipsoidSet Q) 0 1) := by
  intro P Q S d R p fDT r x u φ
  have hP : P.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Q.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hR : ∀ i j, ContDiff ℝ 2 (fun z ↦ R z i j) := fun _ _ ↦ contDiff_const
  have hp : ContDiff ℝ 2 p := contDiff_id
  have hfDT : ContDiff ℝ 2 (Function.uncurry fDT) := cdFst.add cdSnd
  have hr : ContDiff ℝ 2 (Function.uncurry r) := contDiff_const
  have hcd := contDiff_ellipsoidSmoothedContinuousConstraints hP hQ (S 0) (S 1) (d 0) (d 1) 0 1
    zero_lt_one hR hp hfDT hr
  have hVeh : VehSweptOuterApprox R p (ellipsoidSet P) φ 0 1 (r x u) :=
    ⟨le_rfl, by
      simpa [vehSweptVolume_def, R, r] using
        linear_poseSet_subset_hull_r2 (ellipsoidSet P) (fun t ↦ p (φ t))
          (fun t ↦ by simp [p, φ])⟩
  have hObs : ObsSweptOuterApprox S d (ellipsoidSet Q) 0 1 0 :=
    ⟨le_rfl, by
      simpa [obsSweptVolume_def, S] using
        linear_poseSet_subset_hull_r2 (ellipsoidSet Q) d
          (fun t ↦ by ext i; fin_cases i <;> simp [d]; ring)⟩
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  have hPc : inner ℝ c (Matrix.toEuclideanLin (R x * P * (R x)ᵀ) c) = 4 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [R, P, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hPc1 : inner ℝ c (Matrix.toEuclideanLin (R (fDT x u) * P * (R (fDT x u))ᵀ) c) = 4 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [R, P, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hQc0 : inner ℝ c (Matrix.toEuclideanLin (S 0 * Q * (S 0)ᵀ) c) = 1 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [S, Q, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hQc1 : inner ℝ c (Matrix.toEuclideanLin (S 1 * Q * (S 1)ᵀ) c) = 1 := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simp [S, Q, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hp_diff : inner ℝ c (p (fDT x u) - p x) = 0 := by
    dsimp only [c, p, fDT, x, u]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hd_diff : inner ℝ c (d 1 - d 0) = -1 := by
    dsimp only [c, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hpd : inner ℝ c (p x - d 0) = 6 := by
    dsimp only [c, p, x, d]; rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hsm_feas : ∃ (c' : EuclideanSpace ℝ (Fin 2)) (α β : ℝ), ∀ k : Fin (4 + 3),
      (ellipsoidSmoothedContinuousConstraints P Q (S 0) (S 1) (d 0) (d 1) 0 1 1 R p fDT r
        (x, u, c', α, β)).ofLp k ≤ 0 := by
    refine ⟨c, -3, 2, ?_⟩
    simp only [ellipsoidSmoothedContinuousConstraints]
    rw [append_nonpos_iff, tail3_nonpos_iff]
    have hs5 : Real.sqrt (4 + 1) ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
    have hs2 : Real.sqrt (1 + 1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    refine ⟨?_, ?_, norm_e2_r2⟩
    · rw [Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ, Fin.forall_iff_succ]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff,
        and_true, hPc, hPc1, hQc0, hQc1, hp_diff, hd_diff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · dsimp only [r]; rw [hpd]; norm_num
  exact ⟨hP, hQ, hVeh, hObs, hcd, hsm_feas,
    problem2_ellipsoid_smoothed_continuous_sufficient hP hQ 0 1 zero_lt_one R p fDT r S d
      zero_le_one (by simp [φ, x]) (by simp [φ, fDT, x, u]) hVeh hObs hsm_feas⟩

end Witnesses

end Papers.arxiv_2302_09704
