module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Théo Guyard, Gilles Monnoyer, Clément Elvira, Cédric Herzet,
"Safe Peeling for L0-Regularized Least-Squares with supplementary material",
arXiv:2302.14471 (v4), https://arxiv.org/abs/2302.14471. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Safe Peeling for $\ell_0$-Regularized Least-Squares: Core Definitions

Core definitions for the branch-and-bound safe peeling framework of Guyard, Monnoyer, Elvira,
and Herzet (`arXiv:2302.14471v4`).

## Main declarations
- `posPart`, `indicator`: positive-part operator $[\cdot]_+$ and extended-real indicator $\eta$.
- `BnbNode`: branch-and-bound search node $\nu = (\nu_0, \nu_1)$ with disjoint zero and nonzero
  index sets and feasible region $\mathcal{X}^\nu$.
- `primalObj`, `primalOptVal`, `minimizerSet`: the $\ell_0$-regularized least-squares objective
  $\mathrm{P}(\mathbf{x})$, optimal value $p^\star$, and minimizer set $\mathcal{X}^\star$.
- `nodePrimalVal`, `nodeBoxPrimalVal`, `nodeRelaxedVal`: exact and convex-relaxed node subproblem
  values $p^\nu$, $p^\nu(\mathbf{l}, \mathbf{u})$, and $r^\nu(\mathbf{l}, \mathbf{u})$.
- `IsSafePeeledInterval`, `perturbedNodeBoxPrimalVal`, `peelUpperCoord`: safe box-tightening
  conditions and coordinate-wise upper-bound peeling.
- `dualPeelObj`, `peelOffset`, `peelThreshold`: dual peeling bound
  $\mathrm{D}^\nu(\mathbf{w}; \mathbf{l}, \mathbf{u}) + \psi_j(\mathbf{w}; \mathbf{l}, \mathbf{u})$
  and critical threshold $\bar{\alpha}$.
- `scalarConj`: extended-real 1D Fenchel convex conjugate $g^\star$.

## Source correspondence
- `sections/intro.tex`, `sections/notations.tex`,
  `sections/bnb.tex`, `sections/peeling.tex`, `sections/app_proof.tex`.
-/

public section

namespace Papers.arxiv_2302_14471

/-- The positive-part function $[x]_+ = \max(x, 0)$ (`sections/notations.tex`). -/
@[expose] def posPart (r : ℝ) : ℝ := max r 0

lemma posPart_def (r : ℝ) : posPart r = max r 0 := rfl

@[simp]
lemma posPart_nonneg (r : ℝ) : 0 ≤ posPart r := le_max_right r 0

lemma posPart_zero : posPart 0 = 0 := max_self 0

@[simp]
lemma posPart_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart r = r := max_eq_left hr

@[simp]
lemma posPart_of_nonpos {r : ℝ} (hr : r ≤ 0) : posPart r = 0 := max_eq_right hr

lemma posPart_neg_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart (-r) = 0 :=
  posPart_of_nonpos (neg_nonpos.mpr hr)

lemma posPart_neg_of_nonpos {r : ℝ} (hr : r ≤ 0) : posPart (-r) = -r :=
  posPart_of_nonneg (neg_nonneg.mpr hr)

lemma mul_posPart_of_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : c * posPart r = posPart (c * r) := by
  simp only [posPart_def, mul_max_of_nonneg _ _ hc, mul_zero]

lemma neg_mul_posPart_neg_of_nonpos {c : ℝ} (hc : c ≤ 0) (r : ℝ) :
    -(c * posPart (-r)) = posPart (c * r) := by
  have hc' : 0 ≤ -c := neg_nonneg.mpr hc
  calc
    -(c * posPart (-r)) = (-c) * posPart (-r) := by ring
    _ = posPart ((-c) * (-r)) := mul_posPart_of_nonneg hc' (-r)
    _ = posPart (c * r) := by ring_nf

/-- Extended-real indicator function $\eta(P)$ equal to $0$ when $P$ holds and $+\infty$
otherwise (`sections/notations.tex`). -/
noncomputable def indicator (P : Prop) : EReal := by
  classical
  exact if P then 0 else ⊤

@[simp]
lemma indicator_of_true {P : Prop} (hP : P) : indicator P = 0 := by
  classical
  simp [indicator, hP]

@[simp]
lemma indicator_of_false {P : Prop} (hP : ¬P) : indicator P = ⊤ := by
  classical
  simp [indicator, hP]

lemma indicator_nonneg (P : Prop) : (0 : EReal) ≤ indicator P := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

lemma indicator_mono {P Q : Prop} (h : Q → P) : indicator P ≤ indicator Q := by
  by_cases hQ : Q
  · simp [hQ, h hQ]
  · simp [hQ]

/-- A branch-and-bound decision-tree node $\nu = (\nu_0, \nu_1)$ consisting of two disjoint
subsets of coordinates $\{0, \dots, n - 1\}$ (`sections/bnb.tex`). -/
@[ext]
structure BnbNode (n : ℕ) where
  /-- Indices constrained to be zero at node $\nu$. -/
  zeroSet : Finset (Fin n)
  /-- Indices constrained to be nonzero at node $\nu$. -/
  oneSet : Finset (Fin n)
  /-- Disjointness of $\nu_0$ and $\nu_1$. -/
  disjoint : Disjoint zeroSet oneSet

namespace BnbNode

variable {n : ℕ}

/-- The undecided index set $\nu_\bullet = \llbracket 1, n \rrbracket \setminus (\nu_0 \cup \nu_1)$
(`sections/bnb.tex`). -/
@[expose] def freeSet (nu : BnbNode n) : Finset (Fin n) :=
  Finset.univ \ (nu.zeroSet ∪ nu.oneSet)

lemma freeSet_def (nu : BnbNode n) :
    nu.freeSet = Finset.univ \ (nu.zeroSet ∪ nu.oneSet) := rfl

@[simp]
lemma mem_freeSet {nu : BnbNode n} {i : Fin n} :
    i ∈ nu.freeSet ↔ i ∉ nu.zeroSet ∧ i ∉ nu.oneSet := by
  simp [freeSet, not_or]

/-- The node search subspace
$\mathcal{X}^\nu = \{ \mathbf{x} \in \mathbb{R}^n \mid
\mathbf{x}_{\nu_0} = \mathbf{0},\ \mathbf{x}_{\nu_1} \neq \mathbf{0} \}$
(`sections/bnb.tex`). -/
@[expose] def feasibleSet (nu : BnbNode n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i ∈ nu.zeroSet, x i = 0) ∧ (∀ i ∈ nu.oneSet, x i ≠ 0)}

lemma mem_feasibleSet_iff {nu : BnbNode n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nu.feasibleSet ↔ (∀ i ∈ nu.zeroSet, x i = 0) ∧ (∀ i ∈ nu.oneSet, x i ≠ 0) :=
  Iff.rfl

/-- Descendant relation $\nu' \preceq \nu$ in the branch-and-bound tree ($\nu_0 \subseteq \nu'_0$
and $\nu_1 \subseteq \nu'_1$). -/
@[expose] def IsDescendantOf (nu' nu : BnbNode n) : Prop :=
  nu.zeroSet ⊆ nu'.zeroSet ∧ nu.oneSet ⊆ nu'.oneSet

/-- Child relation in the branch-and-bound tree obtained by branching on an undecided coordinate
$b \in \nu_\bullet$ (`sections/peeling.tex`, `sections/app_proof.tex`). -/
@[expose] def IsChildOf (nu' nu : BnbNode n) : Prop :=
  ∃ b ∈ nu.freeSet,
    (nu'.zeroSet = insert b nu.zeroSet ∧ nu'.oneSet = nu.oneSet) ∨
    (nu'.zeroSet = nu.zeroSet ∧ nu'.oneSet = insert b nu.oneSet)

end BnbNode

/-- Matrix-vector product $\mathbf{A}\mathbf{x}$ on Euclidean spaces. -/
@[expose] noncomputable def mulVecEuclid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (A.mulVec x.ofLp)

lemma mulVecEuclid_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mulVecEuclid A x = WithLp.toLp 2 (A.mulVec x.ofLp) := rfl

@[simp]
lemma mulVecEuclid_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    mulVecEuclid A x r = ∑ i : Fin n, A r i * x i := rfl

/-- The $i$-th column $\mathbf{a}_i \in \mathbb{R}^m$ of a matrix
$\mathbf{A} \in \mathbb{R}^{m \times n}$ (`sections/notations.tex`). -/
@[expose] noncomputable def colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m ↦ A r i)

lemma colVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    colVec A i = WithLp.toLp 2 (fun r : Fin m ↦ A r i) := rfl

@[simp]
lemma colVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) (r : Fin m) :
    colVec A i r = A r i := rfl

/-- The $\ell_0$-regularized least-squares objective function
$\mathrm{P}(\mathbf{x}) =
\frac{1}{2}\|\mathbf{y} - \mathbf{A}\mathbf{x}\|_2^2 + \lambda\|\mathbf{x}\|_0$
(`sections/intro.tex`). -/
@[expose] noncomputable def primalObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 + lam * (EuclideanSpace.l0Norm x : ℝ)

lemma primalObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    primalObj A y lam x =
      (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 + lam * (EuclideanSpace.l0Norm x : ℝ) := rfl

/-- The optimal value $p^\star = \inf_{\mathbf{x} \in \mathbb{R}^n} \mathrm{P}(\mathbf{x})$
of the $\ell_0$-regularized least-squares problem. -/
@[expose] noncomputable def primalOptVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : EReal :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ (primalObj A y lam x : EReal))

/-- The set of global minimizers $\mathcal{X}^\star$ of $\mathrm{P}$ on $\mathbb{R}^n$
(`sections/bnb.tex`). -/
@[expose] def minimizerSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ z : EuclideanSpace ℝ (Fin n), primalObj A y lam x ≤ primalObj A y lam z}

/-- The node subproblem objective
$\mathrm{P}^\nu(\mathbf{x}) = \mathrm{P}(\mathbf{x}) + \eta(\mathbf{x} \in \mathcal{X}^\nu)$
(`sections/bnb.tex`). -/
@[expose] noncomputable def nodePrimalFun {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (primalObj A y lam x : EReal) + indicator (x ∈ nu.feasibleSet)

lemma nodePrimalFun_def {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nodePrimalFun nu A y lam x =
      (primalObj A y lam x : EReal) + indicator (x ∈ nu.feasibleSet) := rfl

/-- The node subproblem infimum
$p^\nu = \inf_{\mathbf{x} \in \mathbb{R}^n} \mathrm{P}^\nu(\mathbf{x})$
(`sections/bnb.tex`). -/
@[expose] noncomputable def nodePrimalVal {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : EReal :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ nodePrimalFun nu A y lam x)

/-- The box-constrained node subproblem objective
$\mathrm{P}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u}) =
\mathrm{P}^\nu(\mathbf{x}) + \eta(\mathbf{x} \in [\mathbf{l}, \mathbf{u}])$
(`sections/bnb.tex`). -/
@[expose]
noncomputable def nodeBoxPrimalFun {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) : EReal :=
  nodePrimalFun nu A y lam x + indicator (x ∈ Set.Icc l u)

lemma nodeBoxPrimalFun_def {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    nodeBoxPrimalFun nu A y lam l u x =
      nodePrimalFun nu A y lam x + indicator (x ∈ Set.Icc l u) := rfl

/-- The box-constrained node subproblem optimal value
$p^\nu(\mathbf{l}, \mathbf{u}) =
\inf_{\mathbf{x} \in \mathbb{R}^n} \mathrm{P}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u})$
(`sections/bnb.tex`). -/
@[expose]
noncomputable def nodeBoxPrimalVal {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ nodeBoxPrimalFun nu A y lam l u x)

/-- The convex-relaxed node objective $\mathrm{R}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u})$
(`sections/bnb.tex`). -/
@[expose] noncomputable def nodeRelaxedFun {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 +
      lam * ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) +
      lam * (nu.oneSet.card : ℝ) : ℝ) : EReal) +
    indicator (∀ i ∈ nu.zeroSet, x i = 0) +
    indicator (x ∈ Set.Icc l u)

lemma nodeRelaxedFun_def {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxedFun nu A y lam l u x =
      (((1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 +
          lam * ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) +
          lam * (nu.oneSet.card : ℝ) : ℝ) : EReal) +
        indicator (∀ i ∈ nu.zeroSet, x i = 0) +
        indicator (x ∈ Set.Icc l u) := rfl

/-- The convex-relaxed node value
$r^\nu(\mathbf{l}, \mathbf{u}) =
\inf_{\mathbf{x} \in \mathbb{R}^n} \mathrm{R}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u})$
(`sections/bnb.tex`). -/
@[expose] noncomputable def nodeRelaxedVal {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) : EReal :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ nodeRelaxedFun nu A y lam l u x)

/-- Safe peeling validity of a tightened box $[\mathbf{l}', \mathbf{u}']$ relative to
$[\mathbf{l}, \mathbf{u}]$ at node $\nu$ with upper bound $\bar{p}$
(`sections/peeling.tex`). -/
@[expose] def IsSafePeeledInterval {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam pBar : ℝ)
    (l u l' u' : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ x ∈ Set.Icc l u \ Set.Icc l' u', nodeBoxPrimalFun nu A y lam l u x > (pBar : EReal)) ∧
    Set.Icc l' u' ⊆ Set.Icc l u

lemma isSafePeeledInterval_iff {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam pBar : ℝ)
    (l u l' u' : EuclideanSpace ℝ (Fin n)) :
    IsSafePeeledInterval nu A y lam pBar l u l' u' ↔
      (∀ x ∈ Set.Icc l u \ Set.Icc l' u', nodeBoxPrimalFun nu A y lam l u x > (pBar : EReal)) ∧
        Set.Icc l' u' ⊆ Set.Icc l u :=
  by rfl

/-- Perturbed node problem value
$p^\nu_\alpha(\mathbf{l}, \mathbf{u}) =
\inf_{\mathbf{x} \in \mathbb{R}^n} (\mathrm{P}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u}) +
\eta(x_j > \alpha))$ (`sections/peeling.tex`). -/
@[expose] noncomputable def perturbedNodeBoxPrimalVal {m n : ℕ} (nu : BnbNode n)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) (α : ℝ) : EReal :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
    nodeBoxPrimalFun nu A y lam l u x + indicator (x j > α))

/-- Coordinate-wise peeled upper bound $\mathbf{u}'$ replacing $u_j$ by $\alpha$
(`sections/peeling.tex`). -/
@[expose] noncomputable def peelUpperCoord {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (j : Fin n) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update u.ofLp j α)

lemma peelUpperCoord_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (j : Fin n) (α : ℝ) :
    peelUpperCoord u j α = WithLp.toLp 2 (Function.update u.ofLp j α) := rfl

@[simp]
lemma peelUpperCoord_apply_self {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (j : Fin n) (α : ℝ) :
    peelUpperCoord u j α j = α := by
  simp [peelUpperCoord]

@[simp]
lemma peelUpperCoord_apply_of_ne {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    {j i : Fin n} (hij : i ≠ j) (α : ℝ) :
    peelUpperCoord u j α i = u i := by
  simp [peelUpperCoord, Function.update_of_ne hij]

/-- Auxiliary piecewise-linear conjugate term
$\mu_{\rho, i}(v) = [u_i v - \rho]_+ + [l_i v - \rho]_+$ (`sections/peeling.tex`). -/
@[expose] def peelSlopeTerm {n : ℕ} (l u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (ρ v : ℝ) : ℝ :=
  posPart (u i * v - ρ) + posPart (l i * v - ρ)

lemma peelSlopeTerm_def {n : ℕ} (l u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (ρ v : ℝ) :
    peelSlopeTerm l u i ρ v = posPart (u i * v - ρ) + posPart (l i * v - ρ) := rfl

/-- The dual lower-bound objective $\mathrm{D}^\nu(\mathbf{w}; \mathbf{l}, \mathbf{u})$
(`sections/peeling.tex`). -/
@[expose] noncomputable def dualPeelObj {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖y - w‖ ^ 2 + lam * (nu.oneSet.card : ℝ) -
    ∑ i ∈ nu.oneSet, peelSlopeTerm l u i 0 (inner ℝ (colVec A i) w) -
    ∑ i ∈ nu.freeSet, peelSlopeTerm l u i lam (inner ℝ (colVec A i) w)

lemma dualPeelObj_def {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    dualPeelObj nu A y lam l u w =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖y - w‖ ^ 2 + lam * (nu.oneSet.card : ℝ) -
        ∑ i ∈ nu.oneSet, peelSlopeTerm l u i 0 (inner ℝ (colVec A i) w) -
        ∑ i ∈ nu.freeSet, peelSlopeTerm l u i lam (inner ℝ (colVec A i) w) := rfl

/-- The peeling offset $\psi_j(\mathbf{w}; \mathbf{l}, \mathbf{u})$ for coordinate $j$
(`sections/peeling.tex`). -/
@[expose] noncomputable def peelOffset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (j : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  peelSlopeTerm l u j lam (inner ℝ (colVec A j) w) -
    u j * posPart (inner ℝ (colVec A j) w) + lam

lemma peelOffset_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (j : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) :
    peelOffset A l u lam j w =
      peelSlopeTerm l u j lam (inner ℝ (colVec A j) w) -
        u j * posPart (inner ℝ (colVec A j) w) + lam := rfl

/-- The critical peeling threshold $\bar{\alpha}$ (`sections/peeling.tex`). -/
@[expose] noncomputable def peelThreshold {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam pBar : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (pBar - dualPeelObj nu A y lam l u w - peelOffset A l u lam j w) /
    posPart (-inner ℝ (colVec A j) w)

lemma peelThreshold_def {m n : ℕ} (nu : BnbNode n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam pBar : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) (w : EuclideanSpace ℝ (Fin m)) :
    peelThreshold nu A y lam pBar l u j w =
      (pBar - dualPeelObj nu A y lam l u w - peelOffset A l u lam j w) /
        posPart (-inner ℝ (colVec A j) w) := rfl

/-- One-dimensional Fenchel convex conjugate $g^\star(v) = \sup_{x \in \mathbb{R}} (v x - g(x))$
(`sections/app_proof.tex`). -/
@[expose] noncomputable def scalarConj (g : ℝ → EReal) (v : ℝ) : EReal :=
  sSup (Set.range fun x : ℝ ↦ ((v * x : ℝ) : EReal) - g x)

lemma scalarConj_def (g : ℝ → EReal) (v : ℝ) :
    scalarConj g v = sSup (Set.range fun x : ℝ ↦ ((v * x : ℝ) : EReal) - g x) := rfl

end Papers.arxiv_2302_14471
