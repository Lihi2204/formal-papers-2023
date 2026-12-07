module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh A. Taylor, "Information Structures in
   AC/DC Grids", arXiv:2307.09922, https://arxiv.org/abs/2307.09922. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Poset-Causality, Block Incidence Algebras, and Special Information Structures

Formalizes Section 2 (*Poset-causality*) of Josh A. Taylor, *Information Structures in AC/DC
Grids* (`arXiv:2307.09922`):

1. **Posets, upstream sets, and incidence algebras**: upstream cones `Set.Iic a`, Mathlib's
   `IncidenceAlgebra R P`, matrix representations `M(j, i) = σ(g(i), g(j))`, and the graph-poset
   bridge: every acyclic digraph specifies a partial order (`dag_induces_partialOrder`, Result 1)
   and every simple undirected graph admits an acyclic orientation
   (`exists_acyclicOrientation`, Result 2).
2. **Nonlinear poset-causality**: subsystem-partitioned vector fields and output maps whose $i$-th
   block depends only on upstream subsystems $j \in \uparrow i$ (`IsNonlinearPosetCausal`),
   together with affine specialization.
3. **Block incidence algebras and LTI poset-causality**: `InBlockIncidenceAlgebra M gR gC`,
   closure under addition, scaling, multiplication, powers, and matrix inversion, transfer
   matrices $P_{11}, P_{12}, P_{21}, P_{22}$, closed-loop transfer matrix $T_{zw}$, and
   poset-causality ($A \in I_A(\Psi)$, $B \in I_B(\Psi) \implies P_{22} \in I_{P_{22}}(\Psi)$,
   `lti_posetCausal_of_blockIncidence`, Result 3).
4. **Special information structures**: hierarchical (`IsDirectedTree`, `IsHierarchicalPoset`),
   coordinated (`IsCoordinatedPoset`), dual coordinated (`IsDualCoordinatedPoset`), and
   leader-follower (`IsLeaderFollowerPoset`) posets.

## Main declarations

- `Papers.arxiv_2307_09922.upstreamSet`, `Papers.arxiv_2307_09922.dag_induces_partialOrder`,
  `Papers.arxiv_2307_09922.exists_acyclicOrientation`
- `Papers.arxiv_2307_09922.IsNonlinearPosetCausal`
- `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra`,
  `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra.mul`,
  `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra.inv`,
  `Papers.arxiv_2307_09922.lti_posetCausal_of_blockIncidence`,
  `Papers.arxiv_2307_09922.closedLoopTransfer_eq`
- `Papers.arxiv_2307_09922.IsDirectedTree`,
  `Papers.arxiv_2307_09922.IsHierarchicalPoset`,
  `Papers.arxiv_2307_09922.IsCoordinatedPoset`,
  `Papers.arxiv_2307_09922.IsDualCoordinatedPoset`,
  `Papers.arxiv_2307_09922.IsLeaderFollowerPoset`

## Source correspondence

- `ACDCPSCC.tex` Section 2: `upstreamSet`,
  `incidenceAlgebra_matrix_mem`, `dag_induces_partialOrder`,
  `acyclicOrientationPoset`, `exists_acyclicOrientation`.
- `ACDCPSCC.tex` Section 2.1 (eq. (1)): `IsNonlinearPosetCausal`,
  `isNonlinearPosetCausal_linear_iff`.
- `ACDCPSCC.tex` Section 2.2 (eqs. (2), (3)):
  `InBlockIncidenceAlgebra`, `InBlockIncidenceAlgebra.inv`, `transferP11`, `transferP12`,
  `transferP21`, `transferP22`, `closedLoopTransfer`, `lti_posetCausal_of_blockIncidence`,
  `closedLoopTransfer_eq`.
- `ACDCPSCC.tex` Section 2.3:
  `IsDirectedTree`, `IsHierarchicalPoset`, `IsDirectedTree.isAcyclic`,
  `IsDirectedTree.isHierarchicalPoset`, `IsCoordinatedPoset`, `IsDualCoordinatedPoset`,
  `IsLeaderFollowerPoset`, `IsCoordinatedPoset.toIsHierarchicalPoset`,
  `IsHierarchicalPoset.toIsCoordinatedPoset_of_depth_le_one`,
  `IsLeaderFollowerPoset.toIsCoordinatedPoset`, `IsHierarchicalPoset.blockTriangular`,
  `IsCoordinatedPoset.blockTriangular`.

## Formalization Notes

None.
-/

public section

open Function Matrix Relation

namespace Papers.arxiv_2307_09922

/-! ### Section 2: Posets, Graph-Poset Correspondence, and Incidence Algebras -/

section PosetsAndGraphs

/-- The upstream cone $\uparrow a = \{b \in P \mid b \le a\}$ of an element $a$ in a poset $P$. -/
@[expose] def upstreamSet {P : Type*} [PartialOrder P] (a : P) : Set P := Set.Iic a

/-- Membership characterization for the upstream cone $\uparrow a$. -/
@[simp] theorem mem_upstreamSet_iff {P : Type*} [PartialOrder P] {a b : P} :
    b ∈ upstreamSet a ↔ b ≤ a := Iff.rfl

/-- Result 1: Every directed acyclic graph `D` induces a canonical partial order
on its vertex set via reflexive-transitive directed reachability `Relation.ReflTransGen D.Adj`. -/
theorem dag_induces_partialOrder {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    IsPartialOrder V (ReflTransGen D.Adj) :=
  hD.isPartialOrder_reflTransGen

/-- Every acyclic orientation `ρ` of a simple graph `G` induces a canonical poset
`ρ.InducedPoset` on the vertex carrier `V`. -/
@[expose] def acyclicOrientationPoset {V : Type*} {G : SimpleGraph V}
    (ρ : G.AcyclicOrientation) : Type _ :=
  ρ.InducedPoset

/-- Result 2: Every simple undirected graph admits at least one acyclic
orientation. -/
theorem exists_acyclicOrientation {V : Type*} (G : SimpleGraph V) :
    Nonempty G.AcyclicOrientation :=
  SimpleGraph.nonempty_acyclicOrientation G

end PosetsAndGraphs

/-! ### Section 2.1: Nonlinear Poset-Causal Systems -/

section NonlinearPosetCausal

/-- A subsystem-partitioned nonlinear dynamical system $\dot{x} = f(x, u)$, $z = h(x, u)$ is
poset-causal with respect to a partial order `(P, ≤)` if for every subsystem `p : P`, the state
derivatives $\dot{x}_r$ and outputs $z_q$ belonging to `p` depend only on state components $x_s$
and input components $u_l$ in upstream subsystems $\uparrow p = \{b \in P \mid b \le p\}$. -/
@[expose] def IsNonlinearPosetCausal {P ιX ιU ιZ R : Type*} [PartialOrder P]
    (idxX : ιX → P) (idxU : ιU → P) (idxZ : ιZ → P)
    (f : (ιX → R) → (ιU → R) → (ιX → R))
    (h : (ιX → R) → (ιU → R) → (ιZ → R)) : Prop :=
  ∀ (p : P) (x x' : ιX → R) (u u' : ιU → R),
    (∀ s, idxX s ≤ p → x s = x' s) →
    (∀ l, idxU l ≤ p → u l = u' l) →
    (∀ r, idxX r = p → f x u r = f x' u' r) ∧
      (∀ q, idxZ q = p → h x u q = h x' u' q)

/-- Definitional characterization of `IsNonlinearPosetCausal`. -/
theorem isNonlinearPosetCausal_def {P ιX ιU ιZ R : Type*} [PartialOrder P]
    (idxX : ιX → P) (idxU : ιU → P) (idxZ : ιZ → P)
    (f : (ιX → R) → (ιU → R) → (ιX → R))
    (h : (ιX → R) → (ιU → R) → (ιZ → R)) :
    IsNonlinearPosetCausal idxX idxU idxZ f h =
      (∀ (p : P) (x x' : ιX → R) (u u' : ιU → R),
        (∀ s, idxX s ≤ p → x s = x' s) →
        (∀ l, idxU l ≤ p → u l = u' l) →
        (∀ r, idxX r = p → f x u r = f x' u' r) ∧
          (∀ q, idxZ q = p → h x u q = h x' u' q)) := rfl

/-- Composition of a poset-causal vector field with a poset-causal static state-feedback law
$u = \kappa(x)$ preserves nonlinear poset-causality. -/
theorem IsNonlinearPosetCausal.compFeedback {P ιX ιU ιZ R : Type*} [PartialOrder P]
    {idxX : ιX → P} {idxU : ιU → P} {idxZ : ιZ → P}
    {f : (ιX → R) → (ιU → R) → (ιX → R)}
    {h : (ιX → R) → (ιU → R) → (ιZ → R)}
    {κ : (ιX → R) → (ιU → R)}
    (hsys : IsNonlinearPosetCausal idxX idxU idxZ f h)
    (hfb : ∀ (p : P) (x x' : ιX → R),
      (∀ s, idxX s ≤ p → x s = x' s) → ∀ l, idxU l = p → κ x l = κ x' l) :
    IsNonlinearPosetCausal idxX idxU idxZ
      (fun x _ ↦ f x (κ x)) (fun x _ ↦ h x (κ x)) := by
  intro p x x' u u' hx _
  refine hsys p x x' (κ x) (κ x') hx fun l hlp ↦ ?_
  exact hfb (idxU l) x x' (fun s hsp ↦ hx s (hsp.trans hlp)) l rfl

end NonlinearPosetCausal

/-! ### Section 2.2: Block Incidence Algebras and LTI Poset-Causality -/

section BlockIncidenceAlgebra

/-- A matrix `M : Matrix ιR ιC R` belongs to the block incidence algebra `I_M(Ψ)` of a partial
order `(P, ≤)` under row assignment `gR : ιR → P` and column assignment `gC : ιC → P` if
`M r c = 0` whenever `¬ (gC c ≤ gR r)` (i.e., column block `gC c` is not upstream of row block
`gR r`). -/
@[expose] def InBlockIncidenceAlgebra {P ιR ιC R : Type*} [PartialOrder P] [Zero R]
    (M : Matrix ιR ιC R) (gR : ιR → P) (gC : ιC → P) : Prop :=
  ∀ r c, ¬ (gC c ≤ gR r) → M r c = 0

/-- Definitional characterization of `InBlockIncidenceAlgebra`. -/
theorem inBlockIncidenceAlgebra_def {P ιR ιC R : Type*} [PartialOrder P] [Zero R]
    (M : Matrix ιR ιC R) (gR : ιR → P) (gC : ιC → P) :
    InBlockIncidenceAlgebra M gR gC = ∀ r c, ¬ (gC c ≤ gR r) → M r c = 0 := rfl

/-- Any incidence-algebra element `σ : IncidenceAlgebra R P` induces a matrix
`M r c = σ (gC c) (gR r)` in `InBlockIncidenceAlgebra M gR gC`. -/
theorem incidenceAlgebra_matrix_mem {P ιR ιC R : Type*} [PartialOrder P] [Zero R]
    (σ : IncidenceAlgebra R P) (gR : ιR → P) (gC : ιC → P) :
    InBlockIncidenceAlgebra (Matrix.of fun r c ↦ σ (gC c) (gR r)) gR gC :=
  fun _ _ hnot ↦ IncidenceAlgebra.apply_eq_zero_of_not_le hnot σ

/-- The zero matrix belongs to every block incidence algebra. -/
@[simp] theorem inBlockIncidenceAlgebra_zero {P ιR ιC R : Type*} [PartialOrder P] [Zero R]
    (gR : ιR → P) (gC : ιC → P) :
    InBlockIncidenceAlgebra (0 : Matrix ιR ιC R) gR gC :=
  fun _ _ _ ↦ rfl

/-- The identity matrix belongs to every square block incidence algebra. -/
@[simp] theorem inBlockIncidenceAlgebra_one {P ι R : Type*} [PartialOrder P]
    [DecidableEq ι] [Zero R] [One R] (g : ι → P) :
    InBlockIncidenceAlgebra (1 : Matrix ι ι R) g g := by
  intro r c hnot
  have hne : r ≠ c := fun heq ↦ hnot (heq ▸ le_rfl)
  exact Matrix.one_apply_ne hne

/-- Block diagonal matrices indexed by `P` belong to `InBlockIncidenceAlgebra` under `Sigma.fst`.
-/
theorem inBlockIncidenceAlgebra_blockDiagonal' {P R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {m : P → Type*} (d : ∀ p : P, Matrix (m p) (m p) R) :
    InBlockIncidenceAlgebra (Matrix.blockDiagonal' d) Sigma.fst Sigma.fst := by
  rintro ⟨p, i⟩ ⟨q, j⟩ hnot
  have hpq : p ≠ q := fun heq ↦ hnot (by dsimp only; rw [heq])
  exact Matrix.blockDiagonal'_apply_ne d i j hpq

/-- Block incidence algebras are closed under addition. -/
theorem InBlockIncidenceAlgebra.add {P ιR ιC R : Type*} [PartialOrder P] [AddZeroClass R]
    {M N : Matrix ιR ιC R} {gR : ιR → P} {gC : ιC → P}
    (hM : InBlockIncidenceAlgebra M gR gC) (hN : InBlockIncidenceAlgebra N gR gC) :
    InBlockIncidenceAlgebra (M + N) gR gC :=
  fun r c hnot ↦ by simp [hM r c hnot, hN r c hnot]

/-- Block incidence algebras are closed under negation. -/
theorem InBlockIncidenceAlgebra.neg {P ιR ιC R : Type*} [PartialOrder P] [NegZeroClass R]
    {M : Matrix ιR ιC R} {gR : ιR → P} {gC : ιC → P}
    (hM : InBlockIncidenceAlgebra M gR gC) :
    InBlockIncidenceAlgebra (-M) gR gC :=
  fun r c hnot ↦ by simp [hM r c hnot]

/-- Block incidence algebras are closed under subtraction. -/
theorem InBlockIncidenceAlgebra.sub {P ιR ιC R : Type*} [PartialOrder P] [SubNegZeroMonoid R]
    {M N : Matrix ιR ιC R} {gR : ιR → P} {gC : ιC → P}
    (hM : InBlockIncidenceAlgebra M gR gC) (hN : InBlockIncidenceAlgebra N gR gC) :
    InBlockIncidenceAlgebra (M - N) gR gC :=
  fun r c hnot ↦ by simp [hM r c hnot, hN r c hnot]

/-- Block incidence algebras are closed under left scalar multiplication. -/
theorem InBlockIncidenceAlgebra.smul {P ιR ιC R S : Type*} [PartialOrder P]
    [Monoid R] [AddMonoid S] [DistribMulAction R S]
    {M : Matrix ιR ιC S} {gR : ιR → P} {gC : ιC → P}
    (a : R) (hM : InBlockIncidenceAlgebra M gR gC) :
    InBlockIncidenceAlgebra (a • M) gR gC :=
  fun r c hnot ↦ by simp [hM r c hnot]

/-- Block incidence algebras are closed under compatible matrix multiplication (via transitivity
of the partial order). -/
theorem InBlockIncidenceAlgebra.mul {P ι₁ ι₂ ι₃ R : Type*} [PartialOrder P]
    [Fintype ι₂] [NonUnitalNonAssocSemiring R]
    {M : Matrix ι₁ ι₂ R} {N : Matrix ι₂ ι₃ R}
    {g₁ : ι₁ → P} {g₂ : ι₂ → P} {g₃ : ι₃ → P}
    (hM : InBlockIncidenceAlgebra M g₁ g₂) (hN : InBlockIncidenceAlgebra N g₂ g₃) :
    InBlockIncidenceAlgebra (M * N) g₁ g₃ := by
  intro r c hnot
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hck : g₃ c ≤ g₂ k
  · have hkr : ¬ (g₂ k ≤ g₁ r) := fun hkr ↦ hnot (hck.trans hkr)
    rw [hM r k hkr, zero_mul]
  · rw [hN k c hck, mul_zero]

/-- Block incidence algebras are closed under natural powers. -/
theorem InBlockIncidenceAlgebra.pow {P ι R : Type*} [PartialOrder P]
    [Fintype ι] [DecidableEq ι] [Semiring R]
    {M : Matrix ι ι R} {g : ι → P} (hM : InBlockIncidenceAlgebra M g g) (k : ℕ) :
    InBlockIncidenceAlgebra (M ^ k) g g := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hM

/-- Every matrix in `InBlockIncidenceAlgebra M g g` is `Matrix.BlockTriangular` with respect to
the `Bool`-valued downset indicator `fun i ↦ decide (g i ≤ p)` for any `p : P`. -/
theorem InBlockIncidenceAlgebra.blockTriangular_downset {P ι R : Type*} [PartialOrder P]
    [DecidableRel (· ≤ · : P → P → Prop)] [Zero R]
    {M : Matrix ι ι R} {g : ι → P} (hM : InBlockIncidenceAlgebra M g g) (p : P) :
    M.BlockTriangular (fun i ↦ decide (g i ≤ p)) := by
  intro i j hij
  dsimp only at hij
  have hj : ¬ (g j ≤ p) := by
    intro hjp
    have h1 : decide (g j ≤ p) = true := decide_eq_true hjp
    rw [h1] at hij
    cases hi' : decide (g i ≤ p) <;> rw [hi'] at hij <;> exact absurd hij (by decide)
  have hi : g i ≤ p := by
    by_contra hni
    have h2 : decide (g i ≤ p) = false := decide_eq_false hni
    rw [h2] at hij
    cases hj' : decide (g j ≤ p) <;> rw [hj'] at hij <;> exact absurd hij (by decide)
  exact hM i j fun hji ↦ hj (hji.trans hi)

/-- Block incidence algebras of invertible square matrices over a commutative ring are closed
under matrix inversion. -/
theorem InBlockIncidenceAlgebra.inv {P ι R : Type*} [PartialOrder P]
    [Fintype ι] [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} [Invertible M] {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    InBlockIncidenceAlgebra M⁻¹ g g := by
  let _ : DecidableRel (· ≤ · : P → P → Prop) := Classical.decRel _
  intro r c hnot
  have hbt : M⁻¹.BlockTriangular (fun i ↦ decide (g i ≤ g r)) :=
    Matrix.blockTriangular_inv_of_blockTriangular (hM.blockTriangular_downset (g r))
  refine hbt ?_
  dsimp only
  simp [hnot]

/-- Equivalence between `InBlockIncidenceAlgebra` for an affine LTI map `(x, u) ↦ A *ᵥ x + B *ᵥ u`
and `IsNonlinearPosetCausal`. -/
theorem isNonlinearPosetCausal_linear_iff {P ιX ιU ιZ R : Type*} [PartialOrder P]
    [Fintype ιX] [Fintype ιU] [CommRing R]
    (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (C : Matrix ιZ ιX R) (D : Matrix ιZ ιU R)
    (gX : ιX → P) (gU : ιU → P) (gZ : ιZ → P) :
    IsNonlinearPosetCausal gX gU gZ
      (fun x u ↦ A.mulVec x + B.mulVec u) (fun x u ↦ C.mulVec x + D.mulVec u) ↔
      InBlockIncidenceAlgebra A gX gX ∧ InBlockIncidenceAlgebra B gX gU ∧
        InBlockIncidenceAlgebra C gZ gX ∧ InBlockIncidenceAlgebra D gZ gU := by
  classical
  constructor
  · intro hnl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r s hnot
      have h := (hnl (gX r) (Pi.single s 1) 0 0 0
        (fun k hkp ↦ by
          by_cases hks : k = s
          · subst hks; exact False.elim (hnot hkp)
          · simp [Pi.single_eq_of_ne hks])
        (fun _ _ ↦ rfl)).1 r rfl
      simpa [Matrix.mulVec_single] using h
    · intro r l hnot
      have h := (hnl (gX r) 0 0 (Pi.single l 1) 0
        (fun _ _ ↦ rfl)
        (fun k hkp ↦ by
          by_cases hkl : k = l
          · subst hkl; exact False.elim (hnot hkp)
          · simp [Pi.single_eq_of_ne hkl])).1 r rfl
      simpa [Matrix.mulVec_single] using h
    · intro q s hnot
      have h := (hnl (gZ q) (Pi.single s 1) 0 0 0
        (fun k hkp ↦ by
          by_cases hks : k = s
          · subst hks; exact False.elim (hnot hkp)
          · simp [Pi.single_eq_of_ne hks])
        (fun _ _ ↦ rfl)).2 q rfl
      simpa [Matrix.mulVec_single] using h
    · intro q l hnot
      have h := (hnl (gZ q) 0 0 (Pi.single l 1) 0
        (fun _ _ ↦ rfl)
        (fun k hkp ↦ by
          by_cases hkl : k = l
          · subst hkl; exact False.elim (hnot hkp)
          · simp [Pi.single_eq_of_ne hkl])).2 q rfl
      simpa [Matrix.mulVec_single] using h
  · rintro ⟨hA, hB, hC, hD⟩ p x x' u u' hx hu
    refine ⟨fun r hrp ↦ ?_, fun q hqp ↦ ?_⟩
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hsp : gX s ≤ p
        · rw [hx s hsp]
        · rw [hA r s (hrp ▸ hsp), zero_mul, zero_mul]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlp : gU l ≤ p
        · rw [hu l hlp]
        · rw [hB r l (hrp ▸ hlp), zero_mul, zero_mul]
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      congr 1
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hsp : gX s ≤ p
        · rw [hx s hsp]
        · rw [hC q s (hqp ▸ hsp), zero_mul, zero_mul]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlp : gU l ≤ p
        · rw [hu l hlp]
        · rw [hD q l (hqp ▸ hlp), zero_mul, zero_mul]

/-! #### Transfer Matrices and Closed-Loop Transfer Formula -/

section TransferMatrices

variable {ιX ιU ιW ιZ R : Type*} [Fintype ιX] [DecidableEq ιX] [CommRing R]

/-- The resolvent matrix $\mathcal{A}(s) = (sI - A)^{-1}$. -/
@[expose] noncomputable def resolvent (A : Matrix ιX ιX R) (s : R) : Matrix ιX ιX R :=
  (s • (1 : Matrix ιX ιX R) - A)⁻¹

/-- Open-loop transfer block $P_{11}(s) = C \mathcal{A}(s) F$ from disturbance $w$ to output $z$. -/
@[expose] noncomputable def transferP11 (A : Matrix ιX ιX R) (C : Matrix ιZ ιX R)
    (F : Matrix ιX ιW R) (s : R) : Matrix ιZ ιW R :=
  C * resolvent A s * F

/-- Open-loop transfer block $P_{12}(s) = C \mathcal{A}(s) B + D$ from input $u$ to output $z$. -/
@[expose] noncomputable def transferP12 (A : Matrix ιX ιX R) (B : Matrix ιX ιU R)
    (C : Matrix ιZ ιX R) (D : Matrix ιZ ιU R) (s : R) : Matrix ιZ ιU R :=
  C * resolvent A s * B + D

/-- Open-loop transfer block $P_{21}(s) = \mathcal{A}(s) F$ from disturbance $w$ to state $x$. -/
@[expose] noncomputable def transferP21 (A : Matrix ιX ιX R) (F : Matrix ιX ιW R) (s : R) :
    Matrix ιX ιW R :=
  resolvent A s * F

/-- Open-loop transfer block $P_{22}(s) = \mathcal{A}(s) B$ from input $u$ to state $x$. -/
@[expose] noncomputable def transferP22 (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (s : R) :
    Matrix ιX ιU R :=
  resolvent A s * B

/-- Closed-loop transfer matrix $T_{zw}(s) = P_{11} + P_{12} K (I - P_{22} K)^{-1} P_{21}$ under
static state feedback $u = K x$. -/
@[expose] noncomputable def closedLoopTransfer [Fintype ιU]
    (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (C : Matrix ιZ ιX R)
    (D : Matrix ιZ ιU R) (F : Matrix ιX ιW R) (K : Matrix ιU ιX R) (s : R) :
    Matrix ιZ ιW R :=
  transferP11 A C F s +
    transferP12 A B C D s * K * (1 - transferP22 A B s * K)⁻¹ * transferP21 A F s

/-- Result 3: If $A \in I_A(\Psi)$ and $B \in I_B(\Psi)$, then the plant
transfer matrix $P_{22}(s) = (sI - A)^{-1} B$ belongs to $I_{P_{22}}(\Psi)$, i.e., the LTI
system (eq. (2)) is poset-causal. -/
theorem lti_posetCausal_of_blockIncidence {P : Type*} [PartialOrder P]
    (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (s : R) {gX : ιX → P} {gU : ιU → P}
    [Invertible (s • (1 : Matrix ιX ιX R) - A)]
    (hA : InBlockIncidenceAlgebra A gX gX) (hB : InBlockIncidenceAlgebra B gX gU) :
    InBlockIncidenceAlgebra (transferP22 A B s) gX gU := by
  have hsI : InBlockIncidenceAlgebra (s • (1 : Matrix ιX ιX R)) gX gX :=
    (inBlockIncidenceAlgebra_one gX).smul s
  have hres : InBlockIncidenceAlgebra (resolvent A s) gX gX :=
    (hsI.sub hA).inv
  exact hres.mul hB

omit [Fintype ιX] [DecidableEq ιX] in
/-- Closed-loop feedback invariance: if $A \in I_A(\Psi)$, $B \in I_B(\Psi)$, and $K \in I_K(\Psi)$,
then the closed-loop state matrix $A + B K$ remains in $I_A(\Psi)$. -/
theorem closedLoop_stateMatrix_inBlockIncidence {P : Type*} [PartialOrder P] [Fintype ιU]
    {A : Matrix ιX ιX R} {B : Matrix ιX ιU R} {K : Matrix ιU ιX R}
    {gX : ιX → P} {gU : ιU → P}
    (hA : InBlockIncidenceAlgebra A gX gX)
    (hB : InBlockIncidenceAlgebra B gX gU)
    (hK : InBlockIncidenceAlgebra K gU gX) :
    InBlockIncidenceAlgebra (A + B * K) gX gX :=
  hA.add (hB.mul hK)

/-- Algebraic equivalence between the closed-loop state-space transfer matrix
$(C + D K)(sI - (A + B K))^{-1} F$ and eq. (3)
$P_{11} + P_{12} K (I - P_{22} K)^{-1} P_{21}$. -/
theorem closedLoopTransfer_eq [Fintype ιU]
    (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (C : Matrix ιZ ιX R)
    (D : Matrix ιZ ιU R) (F : Matrix ιX ιW R) (K : Matrix ιU ιX R) (s : R)
    [Invertible (s • (1 : Matrix ιX ιX R) - A)]
    [Invertible (s • (1 : Matrix ιX ιX R) - (A + B * K))]
    [Invertible (1 - transferP22 A B s * K)] :
    (C + D * K) * resolvent (A + B * K) s * F = closedLoopTransfer A B C D F K s := by
  classical
  set M := s • (1 : Matrix ιX ιX R) - A
  set Mcl := s • (1 : Matrix ιX ιX R) - (A + B * K)
  set Q := 1 - transferP22 A B s * K
  have hM : M * resolvent A s = 1 := mul_inv_of_invertible M
  have hMcl : resolvent (A + B * K) s * Mcl = 1 := inv_mul_of_invertible Mcl
  have hQ : Q * Q⁻¹ = 1 := mul_inv_of_invertible Q
  have hMQ : M * Q = Mcl := by
    calc M * Q = M * (1 - resolvent A s * B * K) := rfl
      _ = M * 1 - M * (resolvent A s * B * K) := Matrix.mul_sub _ _ _
      _ = M - (M * resolvent A s) * (B * K) := by
          rw [Matrix.mul_one, Matrix.mul_assoc (resolvent A s) B K,
            ← Matrix.mul_assoc M (resolvent A s) (B * K)]
      _ = M - B * K := by rw [hM, Matrix.one_mul]
      _ = Mcl := by simp only [M, Mcl]; abel
  have hRcl_eq : resolvent (A + B * K) s = Q⁻¹ * resolvent A s := by
    have h1 : resolvent (A + B * K) s * M * Q = 1 := by
      rw [Matrix.mul_assoc, hMQ, hMcl]
    have h2 : resolvent (A + B * K) s * M = Q⁻¹ := by
      calc resolvent (A + B * K) s * M
          = resolvent (A + B * K) s * M * (Q * Q⁻¹) := by rw [hQ, Matrix.mul_one]
        _ = (resolvent (A + B * K) s * M * Q) * Q⁻¹ := by
            rw [← Matrix.mul_assoc (resolvent (A + B * K) s * M) Q Q⁻¹]
        _ = Q⁻¹ := by rw [h1, Matrix.one_mul]
    calc resolvent (A + B * K) s
        = resolvent (A + B * K) s * (M * resolvent A s) := by rw [hM, Matrix.mul_one]
      _ = (resolvent (A + B * K) s * M) * resolvent A s := by rw [← Matrix.mul_assoc]
      _ = Q⁻¹ * resolvent A s := by rw [h2]
  have hQinv : Q⁻¹ = 1 + resolvent A s * B * K * Q⁻¹ := by
    have hsub : Q⁻¹ - transferP22 A B s * K * Q⁻¹ = 1 := by
      calc Q⁻¹ - transferP22 A B s * K * Q⁻¹
          = (1 - transferP22 A B s * K) * Q⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = Q * Q⁻¹ := rfl
        _ = 1 := hQ
    calc Q⁻¹ = (Q⁻¹ - transferP22 A B s * K * Q⁻¹) + transferP22 A B s * K * Q⁻¹ :=
          (sub_add_cancel _ _).symm
      _ = 1 + resolvent A s * B * K * Q⁻¹ := by rw [hsub]; rfl
  have hleft : (C + D * K) * resolvent (A + B * K) s =
      C * resolvent A s + transferP12 A B C D s * K * Q⁻¹ * resolvent A s := by
    rw [hRcl_eq, Matrix.add_mul, Matrix.mul_assoc D K (Q⁻¹ * resolvent A s),
      ← Matrix.mul_assoc K Q⁻¹ (resolvent A s)]
    nth_rw 1 [hQinv]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      ← Matrix.mul_assoc C (resolvent A s * B * K * Q⁻¹) (resolvent A s),
      ← Matrix.mul_assoc C (resolvent A s * B * K) Q⁻¹,
      ← Matrix.mul_assoc C (resolvent A s * B) K,
      ← Matrix.mul_assoc C (resolvent A s) B,
      ← Matrix.mul_assoc D (K * Q⁻¹) (resolvent A s),
      ← Matrix.mul_assoc D K Q⁻¹,
      add_assoc, ← Matrix.add_mul, ← Matrix.add_mul]
    simp only [transferP12, Matrix.add_mul, Matrix.mul_assoc]
  calc (C + D * K) * resolvent (A + B * K) s * F
      = (C * resolvent A s + transferP12 A B C D s * K * Q⁻¹ * resolvent A s) * F := by
        rw [hleft]
    _ = C * resolvent A s * F + transferP12 A B C D s * K * Q⁻¹ * (resolvent A s * F) := by
        rw [Matrix.add_mul, Matrix.mul_assoc (transferP12 A B C D s * K * Q⁻¹)]
    _ = closedLoopTransfer A B C D F K s := rfl

end TransferMatrices

end BlockIncidenceAlgebra

/-! ### Section 2.3: Special Cases (Hierarchical, Coordinated, Leader-Follower) -/

section SpecialCases

/-- Section 2.3.1 (Hierarchical systems): a directed graph `D : Digraph P` is a single directed
tree rooted at `r : P` if `D` is oriented (asymmetric), its underlying simple graph
`D.toSimpleGraphInclusive` is a tree (`SimpleGraph.IsTree`), and every vertex is reachable from
the root `r` along directed arcs. -/
@[expose] def IsDirectedTree {P : Type*} (D : Digraph P) (r : P) : Prop :=
  D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree ∧ ∀ v : P, ReflTransGen D.Adj r v

/-- A poset `(P, ≤)` is *hierarchical* with root `r : P` if `r` is the unique minimum element
(`∀ i, r ≤ i`) and every upstream cone `Set.Iic i` is linearly ordered (`∀ a b, a ≤ i → b ≤ i →
a ≤ b ∨ b ≤ a`), corresponding to the reachability poset of a directed tree rooted at `r`. -/
@[expose] def IsHierarchicalPoset {P : Type*} [PartialOrder P] (r : P) : Prop :=
  (∀ i : P, r ≤ i) ∧ (∀ i a b : P, a ≤ i → b ≤ i → a ≤ b ∨ b ≤ a)

private theorem adj_toSimpleGraphInclusive {P : Type*} {D : Digraph P} (hloop : D.IsLoopless)
    {u v : P} (h : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  ⟨hloop.ne_of_adj h, Or.inl h⟩

private def arrowWalkToSimpleWalk {P : Type*} {D : Digraph P} (hloop : D.IsLoopless)
    {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t) : D.toSimpleGraphInclusive.Walk s t :=
  @Quiver.Path.rec P ⟨D.AdjHom⟩ s (fun t _ ↦ D.toSimpleGraphInclusive.Walk s t)
    .nil (fun _ e ih ↦ ih.concat (adj_toSimpleGraphInclusive hloop e.down)) t p

private theorem arrowWalkToSimpleWalk_nil {P : Type*} {D : Digraph P} (hloop : D.IsLoopless)
    (s : P) : arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.nil s) = .nil := rfl

private theorem arrowWalkToSimpleWalk_cons {P : Type*} {D : Digraph P} (hloop : D.IsLoopless)
    {s b c : P} (p : TauCeti.ArrowWalk D.AdjHom s b) (e : D.AdjHom b c) :
    arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e) =
      (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive hloop e.down) := rfl

private theorem arrowWalkToSimpleWalk_support {P : Type*} {D : Digraph P}
    (hloop : D.IsLoopless) {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkToSimpleWalk hloop p).support = p.vertices := by
  let : Quiver P := ⟨D.AdjHom⟩
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [arrowWalkToSimpleWalk_cons, SimpleGraph.Walk.support_concat, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private theorem mem_edges_arrowWalkToSimpleWalk {P : Type*} {D : Digraph P}
    (hloop : D.IsLoopless) {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t)
    {e : Sym2 P} (he : e ∈ (arrowWalkToSimpleWalk hloop p).edges) :
    ∃ a b : P, ∃ h : D.Adj a b, ⟨a, b, ⟨h⟩⟩ ∈ p.arrows ∧ e = s(a, b) := by
  let : Quiver P := ⟨D.AdjHom⟩
  induction p with
  | nil => simp [arrowWalkToSimpleWalk_nil] at he
  | @cons b c p f ih =>
    rw [arrowWalkToSimpleWalk_cons, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨x, y, hxy, hmem, rfl⟩ := ih he
      exact ⟨x, y, hxy, by rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl hmem,
        rfl⟩
    · exact ⟨b, c, f.down, by
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
        exact Or.inr rfl, rfl⟩

private theorem source_mem_arrowWalk_vertices {P : Type*} {D : Digraph P}
    {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t) : s ∈ p.vertices := by
  let : Quiver P := ⟨D.AdjHom⟩
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl ih

private theorem reflTransGen_to_target_of_mem_vertices {P : Type*} {D : Digraph P}
    {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t) {z : P} (hz : z ∈ p.vertices) :
    ReflTransGen D.Adj z t := by
  let : Quiver P := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz
    exact .refl
  | @cons x y p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact (ih hz).tail e.down
    · exact .refl

private theorem reflTransGen_of_mem_arrowWalk_vertices {P : Type*} {D : Digraph P}
    {s t : P} (p : TauCeti.ArrowWalk D.AdjHom s t) {a b : P}
    (ha : a ∈ p.vertices) (hb : b ∈ p.vertices) :
    ReflTransGen D.Adj a b ∨ ReflTransGen D.Adj b a := by
  let : Quiver P := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at ha hb
    subst ha hb
    exact Or.inl .refl
  | @cons x y p e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact ih ha hb
    · exact Or.inl ((reflTransGen_to_target_of_mem_vertices p ha).tail e.down)
    · exact Or.inr ((reflTransGen_to_target_of_mem_vertices p hb).tail e.down)
    · exact Or.inl .refl

/-- Every directed tree is an acyclic digraph. -/
theorem IsDirectedTree.isAcyclic {P : Type*} {D : Digraph P} {r : P}
    (hT : IsDirectedTree D r) : D.IsAcyclic := by
  intro v hvv
  rcases Relation.TransGen.head'_iff.mp hvv with ⟨u, hvu, huv⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huv
  obtain ⟨q, hq_path, -⟩ := p.exists_isPath_arrows_subset
  let w := arrowWalkToSimpleWalk hT.1.isLoopless q
  have hnot_edge : s(v, u) ∉ w.edges := by
    intro hmem
    obtain ⟨a, b, hab, hmem_arr, heq⟩ :=
      mem_edges_arrowWalkToSimpleWalk hT.1.isLoopless q hmem
    rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq_path.source_ne_target_of_mem_arrows hmem_arr rfl
    · exact hT.1.not_adj_symm hvu hab
  have hadjG : D.toSimpleGraphInclusive.Adj v u :=
    adj_toSimpleGraphInclusive hT.1.isLoopless hvu
  have hbridge : D.toSimpleGraphInclusive.IsBridge s(v, u) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.2.1.isAcyclic) hadjG
  have hreach_del : (D.toSimpleGraphInclusive.deleteEdges {s(v, u)}).Reachable u v :=
    ⟨w.toDeleteEdge s(v, u) hnot_edge⟩
  exact (SimpleGraph.isBridge_iff.mp hbridge) hreach_del.symm

/-- Every directed tree `D` rooted at `r` induces a hierarchical poset on `P` (where `a ≤ b`
means `ReflTransGen D.Adj a b`): `r` reaches every vertex and the upstream cone of every vertex is
a chain. -/
theorem IsDirectedTree.isHierarchicalPoset {P : Type*} {D : Digraph P} {r : P}
    (hT : IsDirectedTree D r) :
    let _ : PartialOrder P :=
      { le := ReflTransGen D.Adj
        le_refl := fun _ ↦ .refl
        le_trans := fun _ _ _ ↦ .trans
        le_antisymm := fun _ _ ↦ hT.isAcyclic.eq_of_reflTransGen }
    IsHierarchicalPoset r := by
  intro _
  refine ⟨hT.2.2, fun i a b hai hbi ↦ ?_⟩
  obtain ⟨p₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hT.2.2 a)
  obtain ⟨p₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hai
  obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hT.2.2 b)
  obtain ⟨q₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hbi
  let p := p₁.comp p₂
  let q := q₁.comp q₂
  have hp_path : p.IsPath := hT.isAcyclic.isPath_arrowWalk p
  have hq_path : q.IsPath := hT.isAcyclic.isPath_arrowWalk q
  let wp := arrowWalkToSimpleWalk hT.1.isLoopless p
  let wq := arrowWalkToSimpleWalk hT.1.isLoopless q
  have hwp_path : wp.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, arrowWalkToSimpleWalk_support]
    exact (TauCeti.ArrowWalk.isPath_def p).mp hp_path
  have hwq_path : wq.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, arrowWalkToSimpleWalk_support]
    exact (TauCeti.ArrowWalk.isPath_def q).mp hq_path
  have hw_eq : wp = wq :=
    (hT.2.1.existsUnique_path r i).unique hwp_path hwq_path
  have hsupp_eq : p.vertices = q.vertices := by
    have h1 : wp.support = wq.support := congrArg SimpleGraph.Walk.support hw_eq
    rwa [arrowWalkToSimpleWalk_support, arrowWalkToSimpleWalk_support] at h1
  have ha_mem : a ∈ p.vertices := by
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact Or.inr (source_mem_arrowWalk_vertices p₂)
  have hb_mem : b ∈ p.vertices := by
    rw [hsupp_eq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact Or.inr (source_mem_arrowWalk_vertices q₂)
  exact reflTransGen_of_mem_arrowWalk_vertices p ha_mem hb_mem

/-- A poset `(P, ≤)` is *coordinated* with coordinator `c : P` if `c` is
the unique minimum element (`∀ i, c ≤ i`) and all non-coordinator elements `i ≠ c` are mutually
incomparable (`∀ i j, i ≠ c → j ≠ c → i ≤ j → i = j`). -/
@[expose] def IsCoordinatedPoset {P : Type*} [PartialOrder P] (c : P) : Prop :=
  (∀ i : P, c ≤ i) ∧ (∀ i j : P, i ≠ c → j ≠ c → i ≤ j → i = j)

/-- A poset `(P, ≤)` is *dual-coordinated* with central downstream subsystem `s : P` if `s` is the
unique maximum element (`∀ i, i ≤ s`) and all upstream coordinators `i ≠ s` are mutually
incomparable (`∀ i j, i ≠ s → j ≠ s → i ≤ j → i = j`). -/
@[expose] def IsDualCoordinatedPoset {P : Type*} [PartialOrder P] (s : P) : Prop :=
  (∀ i : P, i ≤ s) ∧ (∀ i j : P, i ≠ s → j ≠ s → i ≤ j → i = j)

/-- A poset `(P, ≤)` is a *leader-follower* poset with leader `l` and
follower `f` if `l < f` and every element of `P` equals `l` or `f`. -/
@[expose] def IsLeaderFollowerPoset {P : Type*} [PartialOrder P] (l f : P) : Prop :=
  l < f ∧ ∀ x : P, x = l ∨ x = f

/-- Section 2.3.2: every coordinated poset is a hierarchical poset of depth at most one. -/
theorem IsCoordinatedPoset.toIsHierarchicalPoset {P : Type*} [PartialOrder P] {c : P}
    (hc : IsCoordinatedPoset c) :
    IsHierarchicalPoset c ∧ ∀ a b : P, c < a → ¬ a < b := by
  refine ⟨⟨hc.1, fun i a b hai hbi ↦ ?_⟩, fun a b hca hab ↦ ?_⟩
  · by_cases hac : a = c
    · subst hac; exact Or.inl (hc.1 b)
    · by_cases hbc : b = c
      · subst hbc; exact Or.inr (hc.1 a)
      · have hic : i ≠ c := fun h ↦ hac (le_antisymm (h ▸ hai) (hc.1 a))
        rw [hc.2 a i hac hic hai, hc.2 b i hbc hic hbi]
        exact Or.inl le_rfl
  · exact hab.ne (hc.2 a b hca.ne' (hca.trans hab).ne' hab.le)

/-- Section 2.3.2: conversely, every hierarchical poset of depth at most one is a coordinated
poset. -/
theorem IsHierarchicalPoset.toIsCoordinatedPoset_of_depth_le_one {P : Type*} [PartialOrder P]
    {r : P} (hr : IsHierarchicalPoset r) (hdepth : ∀ a b : P, r < a → ¬ a < b) :
    IsCoordinatedPoset r := by
  refine ⟨hr.1, fun i j hir _ hij ↦ ?_⟩
  have hri : r < i := lt_of_le_of_ne (hr.1 i) (Ne.symm hir)
  exact eq_of_le_of_not_lt hij (hdepth i j hri)

/-- Every leader-follower poset is a coordinated poset with coordinator `l`. -/
theorem IsLeaderFollowerPoset.toIsCoordinatedPoset {P : Type*} [PartialOrder P] {l f : P}
    (hlf : IsLeaderFollowerPoset l f) : IsCoordinatedPoset l := by
  refine ⟨fun i ↦ ?_, fun i j hil hjl _ ↦ ?_⟩
  · rcases hlf.2 i with rfl | rfl
    · exact le_rfl
    · exact hlf.1.le
  · have hi : i = f := (hlf.2 i).resolve_left hil
    have hj : j = f := (hlf.2 j).resolve_left hjl
    exact hi.trans hj.symm

/-- Reversing the order on a coordinated poset yields a dual-coordinated poset. -/
theorem IsCoordinatedPoset.dual {P : Type*} [PartialOrder P] {c : P}
    (hc : IsCoordinatedPoset c) : IsDualCoordinatedPoset (OrderDual.toDual c) :=
  ⟨fun i ↦ hc.1 (OrderDual.ofDual i),
   fun i j hi hj hij ↦ OrderDual.ofDual_inj.mp
     (hc.2 (OrderDual.ofDual j) (OrderDual.ofDual i)
       (fun h ↦ hj (OrderDual.ofDual_inj.mp h))
       (fun h ↦ hi (OrderDual.ofDual_inj.mp h))
       hij).symm⟩

/-- In a hierarchical poset with root `r`, every matrix in `InBlockIncidenceAlgebra M g g` is
`Matrix.BlockTriangular` with respect to the root indicator `fun i ↦ decide (g i = r)`. -/
theorem IsHierarchicalPoset.blockTriangular {P ι R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {r : P} (hr : IsHierarchicalPoset r) {M : Matrix ι ι R} {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    M.BlockTriangular (fun i ↦ decide (g i = r)) := by
  intro i j hij
  dsimp only at hij
  have hj : g j ≠ r := by
    intro hjr
    have h1 : decide (g j = r) = true := decide_eq_true hjr
    rw [h1] at hij
    cases hi' : decide (g i = r) <;> rw [hi'] at hij <;> exact absurd hij (by decide)
  have hi : g i = r := by
    by_contra hir
    have h2 : decide (g i = r) = false := decide_eq_false hir
    rw [h2] at hij
    cases hj' : decide (g j = r) <;> rw [hj'] at hij <;> exact absurd hij (by decide)
  refine hM i j fun hji ↦ hj ?_
  rw [hi] at hji
  exact le_antisymm hji (hr.1 (g j))

/-- In a coordinated poset with coordinator `c`, every matrix in `InBlockIncidenceAlgebra M g g`
is `Matrix.BlockTriangular` with respect to the indicator `fun i ↦ decide (g i = c)` (putting
the coordinator block first). -/
theorem IsCoordinatedPoset.blockTriangular {P ι R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {c : P} (hc : IsCoordinatedPoset c) {M : Matrix ι ι R} {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    M.BlockTriangular (fun i ↦ decide (g i = c)) :=
  hc.toIsHierarchicalPoset.1.blockTriangular hM

/-- In a leader-follower poset `l < f`, every matrix in `InBlockIncidenceAlgebra M g g` is
`Matrix.BlockTriangular` with respect to `fun i ↦ decide (g i = l)`. -/
theorem IsLeaderFollowerPoset.blockTriangular {P ι R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {l f : P} (hlf : IsLeaderFollowerPoset l f) {M : Matrix ι ι R} {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    M.BlockTriangular (fun i ↦ decide (g i = l)) :=
  hlf.toIsCoordinatedPoset.blockTriangular hM

end SpecialCases

end Papers.arxiv_2307_09922
