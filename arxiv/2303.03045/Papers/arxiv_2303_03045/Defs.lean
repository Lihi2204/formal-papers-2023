module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.Sym

/-!
# Ising Model with Competing Interactions and External Field on a Cayley Tree: Core Definitions

Core structures, Hamiltonians, unit-ball spectra, parameter regions, and periodicity notions for
the Ising model with nearest-neighbor coupling $J_1$, second-nearest-neighbor coupling $J_2$, and
constant or $G_k^{(2)}$-periodic external field on the Cayley tree $\Gamma^k$ of order $k \ge 1$.

## Main declarations

* `Papers.arxiv_2303_03045.CayleyGroup`, `Papers.arxiv_2303_03045.cayleyTree`,
  `Papers.arxiv_2303_03045.cayleyGen`, `Papers.arxiv_2303_03045.cayleyWordLen`,
  `Papers.arxiv_2303_03045.directNeighbors`, `Papers.arxiv_2303_03045.directSuccessors`,
  `Papers.arxiv_2303_03045.cayleyPred`, `Papers.arxiv_2303_03045.cayleyBall`,
  `Papers.arxiv_2303_03045.cayleySphere`, `Papers.arxiv_2303_03045.cayleyAncestor`,
  `Papers.arxiv_2303_03045.unitBall`, `Papers.arxiv_2303_03045.unitBallCenter`.
* `Papers.arxiv_2303_03045.paritySubgroup`, `Papers.arxiv_2303_03045.evenCayleySubgroup`,
  `Papers.arxiv_2303_03045.IsGroupPeriodic`, `Papers.arxiv_2303_03045.IsPeriodicConfig`,
  `Papers.arxiv_2303_03045.IsTransInvariant`, `Papers.arxiv_2303_03045.IsWeaklyPeriodic`.
* `Papers.arxiv_2303_03045.sym2SpinProd`, `Papers.arxiv_2303_03045.sym2Dist`,
  `Papers.arxiv_2303_03045.competingRelativeHam`, `Papers.arxiv_2303_03045.ballEnergy`,
  `Papers.arxiv_2303_03045.constFieldBallEnergy`, `Papers.arxiv_2303_03045.energyLevel`,
  `Papers.arxiv_2303_03045.minEnergyLevel`, `Papers.arxiv_2303_03045.IsGroundState`,
  `Papers.arxiv_2303_03045.paramRegion`.
* `Papers.arxiv_2303_03045.alternatingField`, `Papers.arxiv_2303_03045.altFieldBallEnergy`,
  `Papers.arxiv_2303_03045.altFieldEnergyLevel`,
  `Papers.arxiv_2303_03045.minAltFieldEnergyLevel`,
  `Papers.arxiv_2303_03045.IsAltFieldGroundState`, `Papers.arxiv_2303_03045.altParamRegion`.

## Source correspondence

Corresponds to Section 1, the definitional setup of Section 2, and the periodic-field setup of
Section 3 of Rahmatullaev, Rasulova, and Asqarov (`arXiv:2303.03045v1`):
* Tree and group representation ($\Gamma^k$, $G_k$, $W_n$, $V_n$, $x \prec y$, $S(x)$, $S_1(x)$,
  $x_\downarrow$): `CayleyGroup`, `cayleyTree`, `cayleyGen`, `cayleyWordLen`, `cayleySphere`,
  `cayleyBall`, `cayleyAncestor`, `directSuccessors`, `directNeighbors`, `cayleyPred`.
* Definitions 1--3 and $H_A$: `IsGroupPeriodic`, `IsPeriodicConfig`, `IsTransInvariant`,
  `IsWeaklyPeriodic`, `paritySubgroup`.
* Equations (1)--(3) and (6): `competingRelativeHam`, `constFieldBallEnergy`, `energyLevel`,
  `minEnergyLevel`, `IsGroundState` (Definition 4), `paramRegion`.
* Equations (9)--(14) and Definition 5: `alternatingField`, `evenCayleySubgroup`,
  `altFieldBallEnergy`, `altFieldEnergyLevel`, `minAltFieldEnergyLevel`, `IsAltFieldGroundState`,
  `altParamRegion`.

## Formalization Notes

None for these definitions (guarded predecessor `cayleyPred` requires `x ≠ 1` since
$S_1(1) \setminus S(1) = \emptyset$).
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section CayleyTreeGeometry

/-- Vertex group $G_k = *_{i=0}^k (\mathbb{Z}/2\mathbb{Z})$ of the Cayley tree of order $k$. -/
abbrev CayleyGroup (k : ℕ) : Type := Group.InvolutionFreeProduct (Fin (k + 1))

/-- Canonical involutive generator $a_i \in G_k$ for $i \in \{0, \dots, k\}$. -/
def cayleyGen (k : ℕ) (i : Fin (k + 1)) : CayleyGroup k :=
  Group.involutionGen i

/-- Definitional unfolding of `cayleyGen`. -/
theorem cayleyGen_def (k : ℕ) (i : Fin (k + 1)) :
    cayleyGen k i = Group.involutionGen i := rfl

/-- Each generator satisfies $a_i^2 = 1$. -/
@[simp, grind =] theorem cayleyGen_sq (k : ℕ) (i : Fin (k + 1)) :
    cayleyGen k i * cayleyGen k i = 1 :=
  Group.involutionGen_sq i

/-- Each generator is self-inverse: $a_i^{-1} = a_i$. -/
@[simp, grind =] theorem cayleyGen_inv (k : ℕ) (i : Fin (k + 1)) :
    (cayleyGen k i)⁻¹ = cayleyGen k i :=
  Group.involutionGen_inv i

/-- Every canonical generator is nontrivial. -/
@[simp] theorem cayleyGen_ne_one (k : ℕ) (i : Fin (k + 1)) :
    cayleyGen k i ≠ 1 :=
  Group.involutionGen_ne_one i

/-- Generator equality holds iff indices match. -/
@[simp] theorem cayleyGen_inj {k : ℕ} {i j : Fin (k + 1)} :
    cayleyGen k i = cayleyGen k j ↔ i = j :=
  Group.involutionGen_inj

/-- Cayley tree $\Gamma^k$ of order $k$ realized on vertex set $G_k$. -/
def cayleyTree (k : ℕ) : SimpleGraph (CayleyGroup k) :=
  SimpleGraph.involutionCayleyTree (Fin (k + 1))

/-- Definitional unfolding of `cayleyTree`. -/
theorem cayleyTree_def (k : ℕ) :
    cayleyTree k = SimpleGraph.involutionCayleyTree (Fin (k + 1)) := rfl

/-- Adjacency in $\Gamma^k$: $u \sim v$ iff $v = u a_i$ for some generator $a_i$. -/
@[simp, grind =] theorem cayleyTree_adj {k : ℕ} {u v : CayleyGroup k} :
    (cayleyTree k).Adj u v ↔ ∃ i : Fin (k + 1), v = u * cayleyGen k i :=
  SimpleGraph.involutionCayleyTree_adj

/-- $\Gamma^k$ is a combinatorial tree for every $k$. -/
theorem cayleyTree_isTree (k : ℕ) : (cayleyTree k).IsTree :=
  SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1))

/-- $\Gamma^k$ is connected for every $k$. -/
theorem cayleyTree_connected (k : ℕ) : (cayleyTree k).Connected :=
  (cayleyTree_isTree k).connected

/-- $\Gamma^k$ is acyclic for every $k$. -/
theorem cayleyTree_isAcyclic (k : ℕ) : (cayleyTree k).IsAcyclic :=
  (cayleyTree_isTree k).isAcyclic

/-- Local finiteness of $\Gamma^k$. -/
noncomputable instance instLocallyFiniteCayleyTree (k : ℕ) : (cayleyTree k).LocallyFinite :=
  SimpleGraph.instLocallyFiniteInvolutionCayleyTree (α := Fin (k + 1))

/-- $\Gamma^k$ is regular of degree $k + 1$. -/
theorem cayleyTree_isRegularOfDegree (k : ℕ) : (cayleyTree k).IsRegularOfDegree (k + 1) := by
  simpa [cayleyTree_def] using SimpleGraph.isRegularOfDegree_involutionCayleyTree (α := Fin (k + 1))

/-- Graph distance in $\Gamma^k$ equals reduced word length of $u^{-1} v$. -/
theorem cayleyTree_dist_eq_wordLen {k : ℕ} (u v : CayleyGroup k) :
    (cayleyTree k).dist u v = Monoid.CoprodI.wordLen (u⁻¹ * v) :=
  SimpleGraph.dist_involutionCayleyTree_eq_wordLen u v

/-- Left multiplication by $\gamma \in G_k$ preserves distance in $\Gamma^k$. -/
@[simp, grind =] theorem cayleyTree_dist_mul_left {k : ℕ} (γ u v : CayleyGroup k) :
    (cayleyTree k).dist (γ * u) (γ * v) = (cayleyTree k).dist u v :=
  SimpleGraph.dist_involutionCayleyTree_mul_left γ u v

/-- Distance from root $1$ in $\Gamma^k$, denoted $|x| = d(x, x^0)$. -/
noncomputable def cayleyWordLen {k : ℕ} (x : CayleyGroup k) : ℕ :=
  Monoid.CoprodI.wordLen x

/-- Definitional unfolding of `cayleyWordLen`. -/
theorem cayleyWordLen_def {k : ℕ} (x : CayleyGroup k) :
    cayleyWordLen x = Monoid.CoprodI.wordLen x := rfl

/-- The root $1$ has norm $0$. -/
@[simp, grind =] theorem cayleyWordLen_one (k : ℕ) : cayleyWordLen (1 : CayleyGroup k) = 0 := by
  simp [cayleyWordLen_def]

/-- Norm $|x|$ vanishes iff $x = 1$. -/
@[simp, grind =] theorem cayleyWordLen_eq_zero_iff {k : ℕ} {x : CayleyGroup k} :
    cayleyWordLen x = 0 ↔ x = 1 :=
  Monoid.CoprodI.wordLen_eq_zero_iff

/-- Norm $|x|$ equals graph distance $d(1, x)$ from the root $x^0 = 1$. -/
theorem cayleyWordLen_eq_dist {k : ℕ} (x : CayleyGroup k) :
    cayleyWordLen x = (cayleyTree k).dist 1 x := by
  rw [cayleyTree_dist_eq_wordLen, inv_one, one_mul, cayleyWordLen_def]

/-- Graph distance $d(x, y)$ equals $|x^{-1} y|$. -/
theorem cayleyTree_dist_eq_cayleyWordLen {k : ℕ} (x y : CayleyGroup k) :
    (cayleyTree k).dist x y = cayleyWordLen (x⁻¹ * y) :=
  cayleyTree_dist_eq_wordLen x y

/-- Every edge $u \sim v$ satisfies $|v| = |u| + 1$ or $|v| + 1 = |u|$. -/
theorem cayleyTree_adj_wordLen_cases {k : ℕ} {u v : CayleyGroup k}
    (hadj : (cayleyTree k).Adj u v) :
    cayleyWordLen v = cayleyWordLen u + 1 ∨ cayleyWordLen v + 1 = cayleyWordLen u :=
  SimpleGraph.adj_involutionCayleyTree_wordLen_cases hadj

/-- Set of all nearest neighbors $S_1(x)$ of a vertex $x \in G_k$. -/
def directNeighbors (k : ℕ) (x : CayleyGroup k) : Finset (CayleyGroup k) :=
  Finset.univ.image fun i : Fin (k + 1) ↦ x * cayleyGen k i

/-- Definitional unfolding of `directNeighbors`. -/
theorem directNeighbors_def (k : ℕ) (x : CayleyGroup k) :
    directNeighbors k x = Finset.univ.image fun i : Fin (k + 1) ↦ x * cayleyGen k i := rfl

/-- Membership in $S_1(x)$ characterizes adjacency in $\Gamma^k$. -/
@[simp, grind =] theorem mem_directNeighbors_iff {k : ℕ} {x y : CayleyGroup k} :
    y ∈ directNeighbors k x ↔ (cayleyTree k).Adj x y := by
  simp only [directNeighbors_def, Finset.mem_image, Finset.mem_univ, true_and, cayleyTree_adj]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Each vertex in $\Gamma^k$ has exactly $k + 1$ nearest neighbors. -/
@[simp, grind =] theorem card_directNeighbors (k : ℕ) (x : CayleyGroup k) :
    (directNeighbors k x).card = k + 1 := by
  rw [directNeighbors_def, Finset.card_image_of_injective _ fun i j h ↦
    cayleyGen_inj.mp (mul_left_cancel h), Finset.card_fin]

/-- Set of direct successors $S(x) = \{y \in S_1(x) : |y| > |x|\}$ of $x \in G_k$. -/
noncomputable def directSuccessors (k : ℕ) (x : CayleyGroup k) : Finset (CayleyGroup k) :=
  (directNeighbors k x).filter fun y ↦ cayleyWordLen x < cayleyWordLen y

/-- Definitional unfolding of `directSuccessors`. -/
theorem directSuccessors_def (k : ℕ) (x : CayleyGroup k) :
    directSuccessors k x =
      (directNeighbors k x).filter fun y ↦ cayleyWordLen x < cayleyWordLen y := rfl

/-- Membership in $S(x)$ holds iff $x \sim y$ and $|x| < |y|$. -/
@[simp, grind =] theorem mem_directSuccessors_iff {k : ℕ} {x y : CayleyGroup k} :
    y ∈ directSuccessors k x ↔ (cayleyTree k).Adj x y ∧ cayleyWordLen x < cayleyWordLen y := by
  simp [directSuccessors_def]

/-- At the root $x^0 = 1$, every neighbor is a direct successor: $S(1) = S_1(1)$. -/
@[simp] theorem directSuccessors_one (k : ℕ) :
    directSuccessors k 1 = directNeighbors k 1 := by
  ext y
  rw [mem_directSuccessors_iff, mem_directNeighbors_iff, and_iff_left_iff_imp]
  intro hadj
  rcases cayleyTree_adj_wordLen_cases hadj with h | h <;> simp only [cayleyWordLen_one] at h ⊢ <;>
    omega

/-- Unique predecessor $x_\downarrow \in S_1(x) \setminus S(x)$ of a non-root vertex $x \ne 1$. -/
noncomputable def cayleyPred {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) : CayleyGroup k :=
  (SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one hx).exists.choose

/-- The predecessor $x_\downarrow$ is adjacent to $x$ and satisfies $|x_\downarrow| + 1 = |x|$. -/
theorem cayleyPred_spec {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    (cayleyTree k).Adj x (cayleyPred hx) ∧ cayleyWordLen (cayleyPred hx) + 1 = cayleyWordLen x := by
  have h := (SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one hx).exists.choose_spec
  refine ⟨h.1, ?_⟩
  rcases cayleyTree_adj_wordLen_cases h.1 with hgt | hlt
  · dsimp only [cayleyWordLen_def] at hgt
    exact absurd h.2 (by rw [hgt]; omega)
  · exact hlt

/-- The predecessor $x_\downarrow$ is adjacent to $x$. -/
theorem cayleyPred_adj {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    (cayleyTree k).Adj x (cayleyPred hx) :=
  (cayleyPred_spec hx).1

/-- Word length satisfies $|x_\downarrow| + 1 = |x|$. -/
@[simp] theorem cayleyPred_wordLen_add_one {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    cayleyWordLen (cayleyPred hx) + 1 = cayleyWordLen x :=
  (cayleyPred_spec hx).2

/-- Uniqueness of the predecessor: any neighbor $v$ of $x$ with $|v| < |x|$ equals
$x_\downarrow$. -/
theorem eq_cayleyPred_of_adj_wordLen_lt {k : ℕ} {x v : CayleyGroup k} (hx : x ≠ 1)
    (hadj : (cayleyTree k).Adj x v) (hlt : cayleyWordLen v < cayleyWordLen x) :
    v = cayleyPred hx := by
  have hu := SimpleGraph.existsUnique_adj_wordLen_lt_of_ne_one hx
  have hpred_lt : Monoid.CoprodI.wordLen (cayleyPred hx) < Monoid.CoprodI.wordLen x := by
    have := cayleyPred_wordLen_add_one hx
    rw [cayleyWordLen_def, cayleyWordLen_def] at this
    omega
  exact hu.unique ⟨hadj, hlt⟩ ⟨cayleyPred_adj hx, hpred_lt⟩

/-- For $x \ne 1$, removing direct successors leaves the singleton $\{x_\downarrow\}$. -/
theorem directNeighbors_sdiff_directSuccessors {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    directNeighbors k x \ directSuccessors k x = {cayleyPred hx} := by
  ext v
  simp only [Finset.mem_sdiff, mem_directNeighbors_iff, mem_directSuccessors_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hadj, hnot⟩
    rcases cayleyTree_adj_wordLen_cases hadj with hinc | hdec
    · exact absurd ⟨hadj, by omega⟩ hnot
    · exact eq_cayleyPred_of_adj_wordLen_lt hx hadj (by omega)
  · rintro rfl
    have hlt := cayleyPred_wordLen_add_one hx
    exact ⟨cayleyPred_adj hx, fun ⟨_, h⟩ ↦ by omega⟩

/-- For $x \ne 1$, the neighbor set splits disjointly into $x_\downarrow$ and $S(x)$. -/
theorem insert_cayleyPred_directSuccessors {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    insert (cayleyPred hx) (directSuccessors k x) = directNeighbors k x := by
  rw [Finset.insert_eq, ← directNeighbors_sdiff_directSuccessors hx,
    Finset.sdiff_union_self_eq_union, Finset.union_eq_left]
  intro y hy
  exact mem_directNeighbors_iff.mpr (mem_directSuccessors_iff.mp hy).1

/-- Every non-root vertex $x \ne 1$ has exactly $k$ direct successors. -/
theorem card_directSuccessors_of_ne_one {k : ℕ} {x : CayleyGroup k} (hx : x ≠ 1) :
    (directSuccessors k x).card = k := by
  have hdisj : cayleyPred hx ∉ directSuccessors k x := by
    intro h
    have := cayleyPred_wordLen_add_one hx
    have := (mem_directSuccessors_iff.mp h).2
    omega
  have hcard := congrArg Finset.card (insert_cayleyPred_directSuccessors hx)
  rw [Finset.card_insert_of_notMem hdisj, card_directNeighbors] at hcard
  omega

/-- Finite tree ball $V_n = \{x \in G_k : |x| \le n\}$. -/
def cayleyBall (k : ℕ) : ℕ → Finset (CayleyGroup k)
  | 0 => {1}
  | n + 1 => cayleyBall k n ∪ (cayleyBall k n).biUnion (directNeighbors k)

/-- Root vertex $1$ belongs to every ball $V_n$. -/
theorem one_mem_cayleyBall (k n : ℕ) : (1 : CayleyGroup k) ∈ cayleyBall k n := by
  induction n with
  | zero => simp [cayleyBall]
  | succ n ih =>
    simp only [cayleyBall, Finset.mem_union]
    exact Or.inl ih

/-- Membership in $V_n$ holds iff $|x| \le n$. -/
@[simp, grind =] theorem mem_cayleyBall_iff {k n : ℕ} {x : CayleyGroup k} :
    x ∈ cayleyBall k n ↔ cayleyWordLen x ≤ n := by
  induction n generalizing x with
  | zero => simp [cayleyBall]
  | succ n ih =>
    simp only [cayleyBall, Finset.mem_union, Finset.mem_biUnion, ih, mem_directNeighbors_iff]
    constructor
    · rintro (hle | ⟨y, hy, hadj⟩)
      · omega
      · rcases cayleyTree_adj_wordLen_cases hadj with hinc | hdec <;> omega
    · intro hle
      by_cases hn : cayleyWordLen x ≤ n
      · exact Or.inl hn
      · have hx1 : x ≠ 1 := by
          intro h1
          subst h1
          simp at hn
        right
        refine ⟨cayleyPred hx1, ?_, (cayleyPred_adj hx1).symm⟩
        have hlen := cayleyPred_wordLen_add_one hx1
        omega

/-- Inclusion $V_m \subseteq V_n$ for $m \le n$. -/
theorem cayleyBall_mono {k m n : ℕ} (hmn : m ≤ n) : cayleyBall k m ⊆ cayleyBall k n :=
  fun _ hx ↦ mem_cayleyBall_iff.mpr ((mem_cayleyBall_iff.mp hx).trans hmn)

/-- Finite sphere $W_n = \{x \in G_k : |x| = n\}$. -/
noncomputable def cayleySphere (k n : ℕ) : Finset (CayleyGroup k) :=
  (cayleyBall k n).filter fun x ↦ cayleyWordLen x = n

/-- Definitional unfolding of `cayleySphere`. -/
theorem cayleySphere_def (k n : ℕ) :
    cayleySphere k n = (cayleyBall k n).filter fun x ↦ cayleyWordLen x = n := rfl

/-- Membership in $W_n$ holds iff $|x| = n$. -/
@[simp, grind =] theorem mem_cayleySphere_iff {k n : ℕ} {x : CayleyGroup k} :
    x ∈ cayleySphere k n ↔ cayleyWordLen x = n := by
  simp only [cayleySphere_def, Finset.mem_filter, mem_cayleyBall_iff, and_iff_right_iff_imp]
  intro heq
  exact heq.le

/-- Ancestor relation $x \prec y$: the unique path from $1$ to $y$ passes through $x$, expressed
equivalently as $|x| + d(x, y) = |y|$. -/
def cayleyAncestor {k : ℕ} (x y : CayleyGroup k) : Prop :=
  cayleyWordLen x + (cayleyTree k).dist x y = cayleyWordLen y

/-- Definitional unfolding of `cayleyAncestor`. -/
theorem cayleyAncestor_def {k : ℕ} (x y : CayleyGroup k) :
    cayleyAncestor x y = (cayleyWordLen x + (cayleyTree k).dist x y = cayleyWordLen y) := rfl

private lemma isPath_length_eq_dist_of_isTree {k : ℕ} {u v : CayleyGroup k}
    {p : (cayleyTree k).Walk u v} (hp : p.IsPath) :
    p.length = (cayleyTree k).dist u v := by
  obtain ⟨q, hq_path, hq_len⟩ := (cayleyTree_connected k).exists_path_of_dist u v
  rw [((cayleyTree_isTree k).existsUnique_path u v).unique hp hq_path, hq_len]

/-- Characterization of $x \prec y$ via metric additivity and via the unique tree path from $1$ to
$y$. -/
theorem cayleyAncestor_iff_mem_uniquePath {k : ℕ} (x y : CayleyGroup k) :
    cayleyAncestor x y ↔
      ∃ p : (cayleyTree k).Path 1 y, x ∈ p.1.support := by
  constructor
  · intro hanc
    obtain ⟨p1x, -, hp1x_len⟩ := (cayleyTree_connected k).exists_path_of_dist 1 x
    obtain ⟨pxy, -, hpxy_len⟩ := (cayleyTree_connected k).exists_path_of_dist x y
    let p_app := p1x.append pxy
    have hlen_app : p_app.length = (cayleyTree k).dist 1 y := by
      rw [SimpleGraph.Walk.length_append, hp1x_len, hpxy_len, ← cayleyWordLen_eq_dist x,
        ← cayleyWordLen_eq_dist y, (cayleyAncestor_def x y).mp hanc]
    refine ⟨⟨p_app, p_app.isPath_of_length_eq_dist hlen_app⟩, ?_⟩
    rw [SimpleGraph.Walk.support_append]
    exact List.mem_append.mpr (Or.inl p1x.end_mem_support)
  · rintro ⟨p, hxmem⟩
    let p1 := p.1.takeUntil x hxmem
    let p2 := p.1.dropUntil x hxmem
    have hp1_eq : p1.length = (cayleyTree k).dist 1 x :=
      isPath_length_eq_dist_of_isTree (p.isPath.takeUntil hxmem)
    have hp2_eq : p2.length = (cayleyTree k).dist x y :=
      isPath_length_eq_dist_of_isTree (p.isPath.dropUntil hxmem)
    have hp_eq : p.1.length = (cayleyTree k).dist 1 y :=
      isPath_length_eq_dist_of_isTree p.isPath
    have hsplit : p1.length + p2.length = p.1.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    rw [cayleyAncestor_def, cayleyWordLen_eq_dist, cayleyWordLen_eq_dist, ← hp1_eq, ← hp2_eq,
      ← hp_eq, hsplit]

/-- Closed unit ball $b_c = \{c\} \cup S_1(c)$ centered at vertex $c \in G_k$. -/
def unitBall (k : ℕ) (c : CayleyGroup k) : Finset (CayleyGroup k) :=
  insert c (directNeighbors k c)

/-- Definitional unfolding of `unitBall`. -/
theorem unitBall_def (k : ℕ) (c : CayleyGroup k) :
    unitBall k c = insert c (directNeighbors k c) := rfl

/-- Center $c$ belongs to $b_c$. -/
@[simp] theorem self_mem_unitBall (k : ℕ) (c : CayleyGroup k) : c ∈ unitBall k c :=
  Finset.mem_insert_self c _

/-- Every neighbor $y \in S_1(c)$ lies in $b_c$. -/
theorem adj_mem_unitBall {k : ℕ} {c y : CayleyGroup k} (hadj : (cayleyTree k).Adj c y) :
    y ∈ unitBall k c :=
  Finset.mem_insert_of_mem (mem_directNeighbors_iff.mpr hadj)

/-- Membership in $b_c$ characterizes vertices at graph distance at most $1$ from $c$. -/
@[simp, grind =] theorem mem_unitBall_iff {k : ℕ} {c x : CayleyGroup k} :
    x ∈ unitBall k c ↔ (cayleyTree k).dist c x ≤ 1 := by
  rw [unitBall_def, Finset.mem_insert, mem_directNeighbors_iff]
  constructor
  · rintro (rfl | hadj)
    · simp
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with h0 | h1
    · left
      have hd0 : (cayleyTree k).dist x c = 0 := by rw [SimpleGraph.dist_comm]; omega
      exact ((cayleyTree_connected k).dist_eq_zero_iff).mp hd0
    · right
      exact SimpleGraph.dist_eq_one_iff_adj.mp h1

/-- Every unit ball in $\Gamma^k$ has cardinality $k + 2$. -/
@[simp, grind =] theorem card_unitBall (k : ℕ) (c : CayleyGroup k) :
    (unitBall k c).card = k + 2 := by
  have hnot : c ∉ directNeighbors k c := by
    rw [mem_directNeighbors_iff]
    exact (cayleyTree k).loopless.irrefl c
  rw [unitBall_def, Finset.card_insert_of_notMem hnot, card_directNeighbors]

/-- Removing center $c$ from $b_c$ leaves $S_1(c)$. -/
theorem unitBall_erase_center (k : ℕ) (c : CayleyGroup k) :
    (unitBall k c).erase c = directNeighbors k c := by
  have hnot : c ∉ directNeighbors k c := by
    rw [mem_directNeighbors_iff]
    exact (cayleyTree k).loopless.irrefl c
  exact Finset.erase_insert hnot

/-- For $k \ge 1$, distinct vertices have distinct unit balls: $b_{c_1} = b_{c_2}$ iff
$c_1 = c_2$. -/
theorem unitBall_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (unitBall k) := by
  intro c₁ c₂ heq
  by_contra hne
  have h1c2 : c₂ ∈ unitBall k c₁ := by
    rw [heq]
    exact self_mem_unitBall k c₂
  have hd12 : (cayleyTree k).dist c₁ c₂ ≤ 1 := mem_unitBall_iff.mp h1c2
  have hadj12 : (cayleyTree k).Adj c₁ c₂ := by
    rw [← SimpleGraph.dist_eq_one_iff_adj]
    have hdpos : 0 < (cayleyTree k).dist c₁ c₂ :=
      Nat.pos_of_ne_zero fun hz ↦ hne ((cayleyTree_connected k).dist_eq_zero_iff.mp hz)
    omega
  obtain ⟨i₀, hi₀⟩ := cayleyTree_adj.mp hadj12
  have hi₁ : ∃ j : Fin (k + 1), j ≠ i₀ := by
    refine ⟨if i₀ = 0 then ⟨1, by omega⟩ else 0, ?_⟩
    split_ifs with h
    · intro h'
      have := congrArg Fin.val h'
      simp [h] at this
    · exact Ne.symm h
  obtain ⟨j, hj⟩ := hi₁
  let z : CayleyGroup k := c₁ * cayleyGen k j
  have hadj1z : (cayleyTree k).Adj c₁ z := cayleyTree_adj.mpr ⟨j, rfl⟩
  have hz_mem : z ∈ unitBall k c₂ := by
    rw [← heq]
    exact adj_mem_unitBall hadj1z
  have hz_ne_c₂ : z ≠ c₂ := by
    intro h
    rw [hi₀] at h
    exact hj (cayleyGen_inj.mp (mul_left_cancel h))
  have hadj2z : (cayleyTree k).Adj c₂ z := by
    rw [unitBall_def, Finset.mem_insert, mem_directNeighbors_iff] at hz_mem
    exact hz_mem.resolve_left hz_ne_c₂
  let p₁ : (cayleyTree k).Walk c₁ c₂ := SimpleGraph.Walk.cons hadj12 SimpleGraph.Walk.nil
  let p₂ : (cayleyTree k).Walk c₁ c₂ :=
    SimpleGraph.Walk.cons hadj1z (SimpleGraph.Walk.cons hadj2z.symm SimpleGraph.Walk.nil)
  have hp₁ : p₁.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p₁, hne])
  have hp₂ : p₂.IsPath := SimpleGraph.Walk.IsPath.mk' (by simp [p₂, hadj1z.ne, hne, hz_ne_c₂])
  have huniq := congrArg SimpleGraph.Walk.length
    (((cayleyTree_isTree k).existsUnique_path c₁ c₂).unique hp₁ hp₂)
  simp [p₁, p₂] at huniq

/-- Canonical collection $M = \{b_c : c \in G_k\}$ of all unit balls in $\Gamma^k$. -/
def unitBallSet (k : ℕ) : Set (Finset (CayleyGroup k)) :=
  Set.range (unitBall k)

/-- Definitional unfolding of `unitBallSet`. -/
theorem unitBallSet_def (k : ℕ) : unitBallSet k = Set.range (unitBall k) := rfl

/-- Membership in $M$ iff $b = b_c$ for some vertex $c \in G_k$. -/
@[simp, grind =] theorem mem_unitBallSet_iff {k : ℕ} {b : Finset (CayleyGroup k)} :
    b ∈ unitBallSet k ↔ ∃ c : CayleyGroup k, b = unitBall k c := by
  simp [unitBallSet_def, eq_comm]

/-- Canonical center $c_b \in G_k$ of a unit ball $b \in M$ (unique for $k \ge 1$). -/
noncomputable def unitBallCenter {k : ℕ} (b : unitBallSet k) : CayleyGroup k :=
  b.2.choose

/-- A unit ball $b \in M$ equals `unitBall k (unitBallCenter b)`. -/
@[simp] theorem unitBall_unitBallCenter {k : ℕ} (b : unitBallSet k) :
    unitBall k (unitBallCenter b) = b.1 :=
  b.2.choose_spec

/-- For $k \ge 1$, `unitBallCenter (⟨unitBall k c, _⟩) = c`. -/
@[simp] theorem unitBallCenter_unitBall {k : ℕ} (hk : 1 ≤ k) (c : CayleyGroup k) :
    unitBallCenter (⟨unitBall k c, ⟨c, rfl⟩⟩ : unitBallSet k) = c :=
  unitBall_injective hk (unitBall_unitBallCenter ⟨unitBall k c, ⟨c, rfl⟩⟩)

/-- Canonical bijection $G_k \simeq M$ sending $c \mapsto b_c$ (for $k \ge 1$). -/
noncomputable def unitBallEquiv {k : ℕ} (hk : 1 ≤ k) : CayleyGroup k ≃ unitBallSet k where
  toFun c := ⟨unitBall k c, c, rfl⟩
  invFun := unitBallCenter
  left_inv c := unitBallCenter_unitBall hk c
  right_inv b := Subtype.ext (unitBall_unitBallCenter b)

@[simp] theorem unitBallEquiv_coe {k : ℕ} (hk : 1 ≤ k) (c : CayleyGroup k) :
    ((unitBallEquiv hk c : unitBallSet k) : Finset (CayleyGroup k)) = unitBall k c := rfl

@[simp] theorem unitBallEquiv_symm_apply {k : ℕ} (hk : 1 ≤ k) (b : unitBallSet k) :
    (unitBallEquiv hk).symm b = unitBallCenter b := rfl

end CayleyTreeGeometry

section ParityAndPeriodicity

variable {k : ℕ}

/-- Normal parity subgroup $H_A = \{x \in G_k : \sum_{j \in A} w_j(x) \text{ is even}\}$ for
$A \subseteq \{0, \dots, k\}$. -/
noncomputable def paritySubgroup (k : ℕ) (A : Set (Fin (k + 1))) : Subgroup (CayleyGroup k) :=
  Group.subsetParitySubgroup A

/-- Definitional unfolding of `paritySubgroup`. -/
theorem paritySubgroup_def (k : ℕ) (A : Set (Fin (k + 1))) :
    paritySubgroup k A = Group.subsetParitySubgroup A := rfl

/-- Every parity subgroup $H_A$ is normal in $G_k$. -/
instance instNormalParitySubgroup (k : ℕ) (A : Set (Fin (k + 1))) :
    (paritySubgroup k A).Normal :=
  Group.instNormalSubsetParitySubgroup A

/-- For nonempty $A$, $H_A$ has index $2$ in $G_k$. -/
theorem index_paritySubgroup_of_nonempty {A : Set (Fin (k + 1))} (hA : A.Nonempty) :
    (paritySubgroup k A).index = 2 :=
  Group.index_subsetParitySubgroup_of_nonempty hA

/-- Every parity subgroup $H_A$ has finite index (either $1$ or $2$). -/
instance instFiniteIndexParitySubgroup (k : ℕ) (A : Set (Fin (k + 1))) :
    (paritySubgroup k A).FiniteIndex := by
  classical
  by_cases hA : A.Nonempty
  · exact ⟨by rw [index_paritySubgroup_of_nonempty hA]; decide⟩
  · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst he
    exact ⟨by rw [paritySubgroup_def, Group.index_subsetParitySubgroup_empty]; decide⟩

/-- Index-$2$ normal subgroup $G_k^{(2)} = \{x \in G_k : |x| \text{ is even}\}$. -/
noncomputable def evenCayleySubgroup (k : ℕ) : Subgroup (CayleyGroup k) :=
  Group.evenParitySubgroup (Fin (k + 1))

/-- Definitional unfolding of `evenCayleySubgroup`. -/
theorem evenCayleySubgroup_def (k : ℕ) :
    evenCayleySubgroup k = Group.evenParitySubgroup (Fin (k + 1)) := rfl

/-- $G_k^{(2)}$ is normal in $G_k$. -/
instance instNormalEvenCayleySubgroup (k : ℕ) : (evenCayleySubgroup k).Normal :=
  Group.instNormalSubsetParitySubgroup Set.univ

/-- Membership in $G_k^{(2)}$ holds iff word length $|x|$ is even. -/
@[simp, grind =] theorem mem_evenCayleySubgroup_iff {x : CayleyGroup k} :
    x ∈ evenCayleySubgroup k ↔ Even (cayleyWordLen x) :=
  Group.mem_evenParitySubgroup_iff_even_wordLen

/-- $G_k^{(2)}$ has index $2$ in $G_k$. -/
theorem index_evenCayleySubgroup (k : ℕ) : (evenCayleySubgroup k).index = 2 :=
  Group.index_subsetParitySubgroup_of_nonempty ⟨0, Set.mem_univ _⟩

/-- Every edge $u \sim v$ of $\Gamma^k$ toggles membership in $G_k^{(2)}$. -/
theorem adj_evenCayleySubgroup_iff {u v : CayleyGroup k} (hadj : (cayleyTree k).Adj u v) :
    v ∈ evenCayleySubgroup k ↔ u ∉ evenCayleySubgroup k := by
  obtain ⟨i, rfl⟩ := cayleyTree_adj.mp hadj
  exact Group.not_mem_evenParitySubgroup_mul_involutionGen_iff u i

/-- Definition 1: configuration $\sigma$ is $H$-periodic if $\sigma(y x) = \sigma(x)$ for all
$y \in H$ and $x \in G_k$. -/
def IsGroupPeriodic (H : Subgroup (CayleyGroup k)) (σ : CayleyGroup k → Bool) : Prop :=
  ∀ y ∈ H, ∀ x : CayleyGroup k, σ (y * x) = σ x

/-- Definitional unfolding of `IsGroupPeriodic`. -/
theorem isGroupPeriodic_def (H : Subgroup (CayleyGroup k)) (σ : CayleyGroup k → Bool) :
    IsGroupPeriodic H σ = (∀ y ∈ H, ∀ x : CayleyGroup k, σ (y * x) = σ x) := rfl

/-- Characterization of `IsGroupPeriodic`. -/
@[simp, grind =] theorem isGroupPeriodic_iff {H : Subgroup (CayleyGroup k)}
    {σ : CayleyGroup k → Bool} :
    IsGroupPeriodic H σ ↔ ∀ y ∈ H, ∀ x : CayleyGroup k, σ (y * x) = σ x := Iff.rfl

/-- Periodic configuration: invariant under some finite-index subgroup $H \le G_k$. -/
def IsPeriodicConfig (σ : CayleyGroup k → Bool) : Prop :=
  ∃ H : Subgroup (CayleyGroup k), H.FiniteIndex ∧ IsGroupPeriodic H σ

/-- Characterization of `IsPeriodicConfig`. -/
@[simp, grind =] theorem isPeriodicConfig_iff {σ : CayleyGroup k → Bool} :
    IsPeriodicConfig σ ↔ ∃ H : Subgroup (CayleyGroup k), H.FiniteIndex ∧ IsGroupPeriodic H σ :=
  Iff.rfl

/-- Definition 2: translation-invariant configuration, i.e., invariant under all shifts. -/
def IsTransInvariant (σ : CayleyGroup k → Bool) : Prop :=
  ∀ y x : CayleyGroup k, σ (y * x) = σ x

/-- Definitional unfolding of `IsTransInvariant`. -/
theorem isTransInvariant_def (σ : CayleyGroup k → Bool) :
    IsTransInvariant σ = (∀ y x : CayleyGroup k, σ (y * x) = σ x) := rfl

/-- A configuration is translation-invariant iff it is constant. -/
@[simp, grind =] theorem isTransInvariant_iff_const {σ : CayleyGroup k → Bool} :
    IsTransInvariant σ ↔ ∃ b : Bool, σ = fun _ ↦ b := by
  constructor
  · intro h
    refine ⟨σ 1, funext fun x ↦ ?_⟩
    simpa only [mul_one] using h x 1
  · rintro ⟨b, rfl⟩ _ _
    rfl

/-- Constant configurations are translation-invariant. -/
theorem isTransInvariant_const (k : ℕ) (b : Bool) :
    IsTransInvariant (fun _ : CayleyGroup k ↦ b) :=
  isTransInvariant_iff_const.mpr ⟨b, rfl⟩

/-- Translation-invariant configurations are $H$-periodic for every subgroup $H \le G_k$. -/
theorem IsTransInvariant.isGroupPeriodic {σ : CayleyGroup k → Bool} (h : IsTransInvariant σ)
    (H : Subgroup (CayleyGroup k)) : IsGroupPeriodic H σ :=
  fun y _ x ↦ h y x

/-- Definition 3: configuration $\sigma$ is $H$-weakly periodic for a subgroup $H \le G_k$ if
$\sigma(x)$ depends only on the cosets $(x_\downarrow H, x H)$ for all non-root $x \ne 1$. -/
def IsWeaklyPeriodic (H : Subgroup (CayleyGroup k))
    (σ : CayleyGroup k → Bool) : Prop :=
  ∃ f : (CayleyGroup k ⧸ H) → (CayleyGroup k ⧸ H) → Bool,
    ∀ (x : CayleyGroup k) (hx : x ≠ 1),
      σ x = f (QuotientGroup.mk (cayleyPred hx)) (QuotientGroup.mk x)

/-- Characterization of `IsWeaklyPeriodic`. -/
@[simp, grind =] theorem isWeaklyPeriodic_iff {H : Subgroup (CayleyGroup k)}
    {σ : CayleyGroup k → Bool} :
    IsWeaklyPeriodic H σ ↔
      ∃ f : (CayleyGroup k ⧸ H) → (CayleyGroup k ⧸ H) → Bool,
        ∀ (x : CayleyGroup k) (hx : x ≠ 1),
          σ x = f (QuotientGroup.mk (cayleyPred hx)) (QuotientGroup.mk x) := Iff.rfl

/-- Translation-invariant configurations are $H$-weakly periodic for every subgroup. -/
theorem IsTransInvariant.isWeaklyPeriodic {σ : CayleyGroup k → Bool} (h : IsTransInvariant σ)
    (H : Subgroup (CayleyGroup k)) : IsWeaklyPeriodic H σ := by
  obtain ⟨b, rfl⟩ := isTransInvariant_iff_const.mp h
  exact ⟨fun _ _ ↦ b, fun _ _ ↦ rfl⟩

end ParityAndPeriodicity

section HamiltoniansAndSpectra

/-- Product of Ising spins $\sigma(x)\sigma(y) \in \{-1, +1\}$ over an unordered vertex pair
`s(x, y) : Sym2 V`. -/
def sym2SpinProd {V : Type*} (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ isingSpin (σ x) * isingSpin (σ y), fun _ _ ↦ mul_comm _ _⟩

/-- Evaluation of `sym2SpinProd` on an unordered pair `s(x, y)`. -/
@[simp, grind =] theorem sym2SpinProd_mk {V : Type*} (σ : V → Bool) (x y : V) :
    sym2SpinProd σ s(x, y) = isingSpin (σ x) * isingSpin (σ y) := rfl

/-- Graph distance lifted symmetrically to unordered vertex pairs `Sym2 (CayleyGroup k)`. -/
noncomputable def sym2Dist {k : ℕ} : Sym2 (CayleyGroup k) → ℕ :=
  Sym2.lift ⟨fun x y ↦ (cayleyTree k).dist x y, fun _ _ ↦ SimpleGraph.dist_comm⟩

/-- Evaluation of `sym2Dist` on `s(x, y)`. -/
@[simp, grind =] theorem sym2Dist_mk {k : ℕ} (x y : CayleyGroup k) :
    sym2Dist s(x, y) = (cayleyTree k).dist x y := rfl

/-- Relative Hamiltonian (Eq. 2) $H(\sigma, \varphi)$ of the competing-interaction Ising model on
$\Gamma^k$ with couplings $(J_1, J_2, \alpha)$. -/
noncomputable def competingRelativeHam (k : ℕ) (J₁ J₂ α : ℝ)
    (σ φ : CayleyGroup k → Bool) : ℝ :=
  J₁ * ∑ᶠ e ∈ (cayleyTree k).edgeSet, (sym2SpinProd σ e - sym2SpinProd φ e) +
    J₂ * ∑ᶠ p ∈ {p : Sym2 (CayleyGroup k) | sym2Dist p = 2},
      (sym2SpinProd σ p - sym2SpinProd φ p) +
    α * ∑ᶠ x : CayleyGroup k, (isingSpin (σ x) - isingSpin (φ x))

/-- Definitional unfolding of `competingRelativeHam`. -/
theorem competingRelativeHam_def (k : ℕ) (J₁ J₂ α : ℝ) (σ φ : CayleyGroup k → Bool) :
    competingRelativeHam k J₁ J₂ α σ φ =
      J₁ * ∑ᶠ e ∈ (cayleyTree k).edgeSet, (sym2SpinProd σ e - sym2SpinProd φ e) +
        J₂ * ∑ᶠ p ∈ {p : Sym2 (CayleyGroup k) | sym2Dist p = 2},
          (sym2SpinProd σ p - sym2SpinProd φ p) +
        α * ∑ᶠ x : CayleyGroup k, (isingSpin (σ x) - isingSpin (φ x)) := rfl

/-- Unit-ball energy (Eqs. 3 and 11) $U(\sigma_b)$ at center $c$ with position-dependent external
field $\alpha_{\mathrm{fn}} : G_k \to \mathbb{R}$. -/
noncomputable def ballEnergy (k : ℕ) (J₁ J₂ : ℝ) (αFn : CayleyGroup k → ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) : ℝ :=
  (1 / 2 : ℝ) * J₁ * ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) +
    J₂ * ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p +
    αFn c * isingSpin (σ c)

/-- Definitional unfolding of `ballEnergy`. -/
theorem ballEnergy_def (k : ℕ) (J₁ J₂ : ℝ) (αFn : CayleyGroup k → ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    ballEnergy k J₁ J₂ αFn σ c =
      (1 / 2 : ℝ) * J₁ * ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) +
        J₂ * ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p +
        αFn c * isingSpin (σ c) := rfl

/-- Constant-field unit-ball energy (Eq. 3) at center $c$. -/
noncomputable def constFieldBallEnergy (k : ℕ) (J₁ J₂ α : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) : ℝ :=
  ballEnergy k J₁ J₂ (fun _ ↦ α) σ c

/-- Definitional unfolding of `constFieldBallEnergy`. -/
theorem constFieldBallEnergy_def (k : ℕ) (J₁ J₂ α : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    constFieldBallEnergy k J₁ J₂ α σ c = ballEnergy k J₁ J₂ (fun _ ↦ α) σ c := rfl

/-- Exact energy formula $U_{\pm, i}$ (Lemma 1): `s = true` gives $U_{+, i}$, `s = false` gives
$U_{-, i}$. -/
noncomputable def energyLevel (k : ℕ) (J₁ J₂ α : ℝ) (s : Bool) (i : ℕ) : ℝ :=
  ((k + 1 : ℝ) / 2 - i) * J₁ +
    ((k * (k + 1) : ℝ) / 2 + 2 * (i : ℝ) * ((i : ℝ) - k - 1)) * J₂ +
    isingSpin s * α

/-- Definitional unfolding of `energyLevel`. -/
theorem energyLevel_def (k : ℕ) (J₁ J₂ α : ℝ) (s : Bool) (i : ℕ) :
    energyLevel k J₁ J₂ α s i =
      ((k + 1 : ℝ) / 2 - i) * J₁ +
        ((k * (k + 1) : ℝ) / 2 + 2 * (i : ℝ) * ((i : ℝ) - k - 1)) * J₂ +
        isingSpin s * α := rfl

/-- Minimum of the $2(k + 2)$ possible unit-ball energies $\{U_{\pm, 0}, \dots, U_{\pm, k+1}\}$. -/
noncomputable def minEnergyLevel (k : ℕ) (J₁ J₂ α : ℝ) : ℝ :=
  ((Finset.univ : Finset (Bool × Fin (k + 2))).image
    fun p ↦ energyLevel k J₁ J₂ α p.1 p.2.1).min'
    ((Finset.univ_nonempty : (Finset.univ : Finset (Bool × Fin (k + 2))).Nonempty).image _)

/-- Every `energyLevel k J₁ J₂ α s i` with $i \le k + 1$ bounds `minEnergyLevel` from above. -/
theorem minEnergyLevel_le (k : ℕ) (J₁ J₂ α : ℝ) (s : Bool) {i : ℕ} (hi : i ≤ k + 1) :
    minEnergyLevel k J₁ J₂ α ≤ energyLevel k J₁ J₂ α s i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s, (⟨i, by omega⟩ : Fin (k + 2))),
    Finset.mem_univ _, rfl⟩)

/-- `minEnergyLevel` equals `U_{\pm, m}` iff `U_{\pm, m} ≤ U_{\pm, i}` for all $s', i \le k + 1$. -/
theorem energyLevel_eq_minEnergyLevel_iff {k : ℕ} {J₁ J₂ α : ℝ} {s : Bool} {m : ℕ}
    (hm : m ≤ k + 1) :
    energyLevel k J₁ J₂ α s m = minEnergyLevel k J₁ J₂ α ↔
      ∀ (s' : Bool) (i : ℕ), i ≤ k + 1 →
        energyLevel k J₁ J₂ α s m ≤ energyLevel k J₁ J₂ α s' i := by
  constructor
  · intro heq s' i hi
    rw [heq]
    exact minEnergyLevel_le k J₁ J₂ α s' hi
  · intro hle
    refine le_antisymm ?_ (minEnergyLevel_le k J₁ J₂ α s hm)
    rw [minEnergyLevel, Finset.le_min'_iff]
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨s', ⟨i, hi⟩⟩, -, rfl⟩
    exact hle s' i (by omega)

/-- Number of neighbors $x \in S_1(c)$ whose spin differs from the center spin $\sigma(c)$. -/
def flippedNeighborCount (k : ℕ) (σ : CayleyGroup k → Bool) (c : CayleyGroup k) : ℕ :=
  ((directNeighbors k c).filter fun x ↦ σ x ≠ σ c).card

/-- Definitional unfolding of `flippedNeighborCount`. -/
theorem flippedNeighborCount_def (k : ℕ) (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    flippedNeighborCount k σ c = ((directNeighbors k c).filter fun x ↦ σ x ≠ σ c).card := rfl

/-- The flipped neighbor count at any center lies in $\{0, \dots, k + 1\}$. -/
theorem flippedNeighborCount_le (k : ℕ) (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    flippedNeighborCount k σ c ≤ k + 1 :=
  (Finset.card_filter_le _ _).trans_eq (card_directNeighbors k c)

/-- Definition 4: a configuration $\varphi$ is a ground state for the constant-field Hamiltonian
(1) if $U(\varphi_b) = \min \{U_{\pm, i}\}$ for every unit ball $b \in M$. -/
def IsGroundState (k : ℕ) (J₁ J₂ α : ℝ) (φ : CayleyGroup k → Bool) : Prop :=
  ∀ c : CayleyGroup k, constFieldBallEnergy k J₁ J₂ α φ c = minEnergyLevel k J₁ J₂ α

/-- Definitional unfolding of `IsGroundState`. -/
theorem isGroundState_def (k : ℕ) (J₁ J₂ α : ℝ) (φ : CayleyGroup k → Bool) :
    IsGroundState k J₁ J₂ α φ =
      (∀ c : CayleyGroup k, constFieldBallEnergy k J₁ J₂ α φ c = minEnergyLevel k J₁ J₂ α) :=
  rfl

/-- Parameter region $A_{\pm, m} \subseteq \mathbb{R}^3$ (Eq. 6) where $U_{\pm, m}$ achieves
the minimum unit-ball energy. -/
def paramRegion (k : ℕ) (s : Bool) (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {J : ℝ × ℝ × ℝ | energyLevel k J.1 J.2.1 J.2.2 s m = minEnergyLevel k J.1 J.2.1 J.2.2}

/-- Membership in $A_{\pm, m}$ characterizes equality `energyLevel = minEnergyLevel`. -/
@[simp, grind =] theorem mem_paramRegion_iff {k m : ℕ} {s : Bool} {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion k s m ↔
      energyLevel k J.1 J.2.1 J.2.2 s m = minEnergyLevel k J.1 J.2.1 J.2.2 := Iff.rfl

/-- $G_k^{(2)}$-periodic external field (Eq. 10) taking value $\alpha_0$ on even word-length
vertices and $\alpha_1$ on odd word-length vertices. -/
noncomputable def alternatingField (α₀ α₁ : ℝ) {k : ℕ} (x : CayleyGroup k) : ℝ :=
  @ite ℝ (x ∈ evenCayleySubgroup k) (Classical.propDecidable _) α₀ α₁

/-- Definitional unfolding of `alternatingField`. -/
theorem alternatingField_def (α₀ α₁ : ℝ) {k : ℕ} (x : CayleyGroup k) :
    alternatingField α₀ α₁ x =
      @ite ℝ (x ∈ evenCayleySubgroup k) (Classical.propDecidable _) α₀ α₁ := rfl

@[simp, grind =] theorem alternatingField_of_even {α₀ α₁ : ℝ} {k : ℕ} {x : CayleyGroup k}
    (hx : x ∈ evenCayleySubgroup k) : alternatingField α₀ α₁ x = α₀ := by
  simp [alternatingField_def, hx]

@[simp, grind =] theorem alternatingField_of_odd {α₀ α₁ : ℝ} {k : ℕ} {x : CayleyGroup k}
    (hx : x ∉ evenCayleySubgroup k) : alternatingField α₀ α₁ x = α₁ := by
  simp [alternatingField_def, hx]

/-- Unit-ball energy (Eq. 11) under the $G_k^{(2)}$-periodic external field. -/
noncomputable def altFieldBallEnergy (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) : ℝ :=
  ballEnergy k J₁ J₂ (alternatingField α₀ α₁) σ c

/-- Definitional unfolding of `altFieldBallEnergy`. -/
theorem altFieldBallEnergy_def (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    altFieldBallEnergy k J₁ J₂ α₀ α₁ σ c = ballEnergy k J₁ J₂ (alternatingField α₀ α₁) σ c := rfl

/-- Exact energy level $U_{\pm, i}^{(j)}$ (Eq. 12): `j = true` corresponds to sublattice index
$0$ ($\alpha_0$), and `j = false` corresponds to sublattice index $1$ ($\alpha_1$). -/
noncomputable def altFieldEnergyLevel (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) (s j : Bool) (i : ℕ) : ℝ :=
  energyLevel k J₁ J₂ (if j then α₀ else α₁) s i

/-- Definitional unfolding of `altFieldEnergyLevel`. -/
theorem altFieldEnergyLevel_def (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) (s j : Bool) (i : ℕ) :
    altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j i =
      energyLevel k J₁ J₂ (if j then α₀ else α₁) s i := rfl

/-- Minimum of the $4(k + 2)$ possible unit-ball energies $\{U_{\pm, i}^{(j)}\}$ (Eq. 13). -/
noncomputable def minAltFieldEnergyLevel (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) : ℝ :=
  ((Finset.univ : Finset (Bool × Bool × Fin (k + 2))).image
    fun p ↦ altFieldEnergyLevel k J₁ J₂ α₀ α₁ p.1 p.2.1 p.2.2.1).min'
    ((Finset.univ_nonempty : (Finset.univ : Finset (Bool × Bool × Fin (k + 2))).Nonempty).image _)

/-- Upper bound for `minAltFieldEnergyLevel` by each `altFieldEnergyLevel`. -/
theorem minAltFieldEnergyLevel_le (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) (s j : Bool) {i : ℕ}
    (hi : i ≤ k + 1) :
    minAltFieldEnergyLevel k J₁ J₂ α₀ α₁ ≤ altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(s, j, (⟨i, by omega⟩ : Fin (k + 2))),
    Finset.mem_univ _, rfl⟩)

/-- Characterization of `altFieldEnergyLevel = minAltFieldEnergyLevel`. -/
theorem altFieldEnergyLevel_eq_min_iff {k : ℕ} {J₁ J₂ α₀ α₁ : ℝ} {s j : Bool} {m : ℕ}
    (hm : m ≤ k + 1) :
    altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j m = minAltFieldEnergyLevel k J₁ J₂ α₀ α₁ ↔
      ∀ (s' j' : Bool) (i : ℕ), i ≤ k + 1 →
        altFieldEnergyLevel k J₁ J₂ α₀ α₁ s j m ≤
          altFieldEnergyLevel k J₁ J₂ α₀ α₁ s' j' i := by
  constructor
  · intro heq s' j' i hi
    rw [heq]
    exact minAltFieldEnergyLevel_le k J₁ J₂ α₀ α₁ s' j' hi
  · intro hle
    refine le_antisymm ?_ (minAltFieldEnergyLevel_le k J₁ J₂ α₀ α₁ s j hm)
    rw [minAltFieldEnergyLevel, Finset.le_min'_iff]
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨⟨s', j', ⟨i, hi⟩⟩, -, rfl⟩
    exact hle s' j' i (by omega)

/-- Definition 5: a configuration $\varphi$ is a ground state for the alternating-field
Hamiltonian (9) if $U(\varphi_b) = \min \{U_{\pm, i}^{(j)}\}$ for all $b \in M$. -/
def IsAltFieldGroundState (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) (φ : CayleyGroup k → Bool) : Prop :=
  ∀ c : CayleyGroup k, altFieldBallEnergy k J₁ J₂ α₀ α₁ φ c = minAltFieldEnergyLevel k J₁ J₂ α₀ α₁

/-- Definitional unfolding of `IsAltFieldGroundState`. -/
theorem isAltFieldGroundState_def (k : ℕ) (J₁ J₂ α₀ α₁ : ℝ) (φ : CayleyGroup k → Bool) :
    IsAltFieldGroundState k J₁ J₂ α₀ α₁ φ =
      (∀ c : CayleyGroup k,
        altFieldBallEnergy k J₁ J₂ α₀ α₁ φ c = minAltFieldEnergyLevel k J₁ J₂ α₀ α₁) := rfl

/-- Parameter region $A_{\pm, m}^{(j)} \subseteq \mathbb{R}^4$ (Eq. 14) where $U_{\pm, m}^{(j)}$
achieves the minimum energy under the alternating external field. -/
def altParamRegion (k : ℕ) (s j : Bool) (m : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {J : ℝ × ℝ × ℝ × ℝ |
    altFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 s j m =
      minAltFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2}

/-- Membership in $A_{\pm, m}^{(j)}$ characterizes `altFieldEnergyLevel = minAltFieldEnergyLevel`.
-/
@[simp, grind =] theorem mem_altParamRegion_iff {k m : ℕ} {s j : Bool} {J : ℝ × ℝ × ℝ × ℝ} :
    J ∈ altParamRegion k s j m ↔
      altFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 s j m =
        minAltFieldEnergyLevel k J.1 J.2.1 J.2.2.1 J.2.2.2 := Iff.rfl

end HamiltoniansAndSpectra

end Papers.arxiv_2303_03045
