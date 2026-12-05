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
4. **Special information structures**: hierarchical, coordinated (`IsCoordinatedPoset`), dual
   coordinated (`IsDualCoordinatedPoset`), and leader-follower (`IsLeaderFollowerPoset`) posets.

## Main declarations

- `Papers.arxiv_2307_09922.upstreamSet`, `Papers.arxiv_2307_09922.dag_induces_partialOrder`,
  `Papers.arxiv_2307_09922.exists_acyclicOrientation`
- `Papers.arxiv_2307_09922.IsNonlinearPosetCausal`
- `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra`,
  `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra.mul`,
  `Papers.arxiv_2307_09922.InBlockIncidenceAlgebra.inv`,
  `Papers.arxiv_2307_09922.lti_posetCausal_of_blockIncidence`,
  `Papers.arxiv_2307_09922.closedLoopTransfer_eq`
- `Papers.arxiv_2307_09922.IsCoordinatedPoset`,
  `Papers.arxiv_2307_09922.IsDualCoordinatedPoset`,
  `Papers.arxiv_2307_09922.IsLeaderFollowerPoset`

## Source correspondence

- `ACDCPSCC.tex` Section 2: `upstreamSet`,
  `incidenceMatrix_inBlockIncidenceAlgebra`, `dag_induces_partialOrder`,
  `acyclicOrientation_induces_poset`, `exists_acyclicOrientation`.
- `ACDCPSCC.tex` Section 2.1 (`\label{PCNL}`, eq. `\ref{SysNL}`): `IsNonlinearPosetCausal`,
  `isNonlinearPosetCausal_affine_iff`.
- `ACDCPSCC.tex` Section 2.2 (`\label{PCLTI}`, eqs. `\ref{SysLin}`, `\ref{Tzw}`):
  `InBlockIncidenceAlgebra`, `InBlockIncidenceAlgebra.inv`, `transferP11`, `transferP12`,
  `transferP21`, `transferP22`, `closedLoopTransfer`, `lti_posetCausal_of_blockIncidence`,
  `closedLoopTransfer_eq`.
- `ACDCPSCC.tex` Section 2.3:
  `IsCoordinatedPoset`, `IsDualCoordinatedPoset`, `IsLeaderFollowerPoset`,
  `IsLeaderFollowerPoset.toIsCoordinatedPoset`, `IsCoordinatedPoset.blockTriangular`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Matrix Relation

namespace Papers.arxiv_2307_09922

/-! ### Section 2: Posets, Graph-Poset Correspondence, and Incidence Algebras -/

section PosetsAndGraphs

/-- The upstream cone $\uparrow a = \{b \in P \mid b \le a\}$ of an element $a$ in a poset $P$. -/
def upstreamSet {P : Type*} [PartialOrder P] (a : P) : Set P := Set.Iic a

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
def acyclicOrientationPoset {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation) :
    Type _ :=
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
def IsNonlinearPosetCausal {P ιX ιU ιZ R : Type*} [PartialOrder P]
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
def InBlockIncidenceAlgebra {P ιR ιC R : Type*} [PartialOrder P] [Zero R]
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
noncomputable def resolvent (A : Matrix ιX ιX R) (s : R) : Matrix ιX ιX R :=
  (s • (1 : Matrix ιX ιX R) - A)⁻¹

/-- Open-loop transfer block $P_{11}(s) = C \mathcal{A}(s) F$ from disturbance $w$ to output $z$. -/
noncomputable def transferP11 (A : Matrix ιX ιX R) (C : Matrix ιZ ιX R)
    (F : Matrix ιX ιW R) (s : R) : Matrix ιZ ιW R :=
  C * resolvent A s * F

/-- Open-loop transfer block $P_{12}(s) = C \mathcal{A}(s) B + D$ from input $u$ to output $z$. -/
noncomputable def transferP12 (A : Matrix ιX ιX R) (B : Matrix ιX ιU R)
    (C : Matrix ιZ ιX R) (D : Matrix ιZ ιU R) (s : R) : Matrix ιZ ιU R :=
  C * resolvent A s * B + D

/-- Open-loop transfer block $P_{21}(s) = \mathcal{A}(s) F$ from disturbance $w$ to state $x$. -/
noncomputable def transferP21 (A : Matrix ιX ιX R) (F : Matrix ιX ιW R) (s : R) :
    Matrix ιX ιW R :=
  resolvent A s * F

/-- Open-loop transfer block $P_{22}(s) = \mathcal{A}(s) B$ from input $u$ to state $x$. -/
noncomputable def transferP22 (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (s : R) :
    Matrix ιX ιU R :=
  resolvent A s * B

/-- Closed-loop transfer matrix $T_{zw}(s) = P_{11} + P_{12} K (I - P_{22} K)^{-1} P_{21}$ under
static state feedback $u = K x$. -/
noncomputable def closedLoopTransfer [Fintype ιU]
    (A : Matrix ιX ιX R) (B : Matrix ιX ιU R) (C : Matrix ιZ ιX R)
    (D : Matrix ιZ ιU R) (F : Matrix ιX ιW R) (K : Matrix ιU ιX R) (s : R) :
    Matrix ιZ ιW R :=
  transferP11 A C F s +
    transferP12 A B C D s * K * (1 - transferP22 A B s * K)⁻¹ * transferP21 A F s

/-- Result 3: If $A \in I_A(\Psi)$ and $B \in I_B(\Psi)$, then the plant
transfer matrix $P_{22}(s) = (sI - A)^{-1} B$ belongs to $I_{P_{22}}(\Psi)$, i.e., the LTI
system (`\ref{SysLin}`) is poset-causal. -/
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
$(C + D K)(sI - (A + B K))^{-1} F$ and eq. (`\ref{Tzw}`)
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

/-- A poset `(P, ≤)` is *coordinated* with coordinator `c : P` if `c` is
the unique minimum element (`∀ i, c ≤ i`) and all non-coordinator elements `i ≠ c` are mutually
incomparable (`∀ i j, i ≠ c → j ≠ c → i ≤ j → i = j`). -/
def IsCoordinatedPoset {P : Type*} [PartialOrder P] (c : P) : Prop :=
  (∀ i : P, c ≤ i) ∧ (∀ i j : P, i ≠ c → j ≠ c → i ≤ j → i = j)

/-- A poset `(P, ≤)` is *dual-coordinated* with central downstream subsystem `s : P` if `s` is the
unique maximum element (`∀ i, i ≤ s`) and all upstream coordinators `i ≠ s` are mutually
incomparable (`∀ i j, i ≠ s → j ≠ s → i ≤ j → i = j`). -/
def IsDualCoordinatedPoset {P : Type*} [PartialOrder P] (s : P) : Prop :=
  (∀ i : P, i ≤ s) ∧ (∀ i j : P, i ≠ s → j ≠ s → i ≤ j → i = j)

/-- A poset `(P, ≤)` is a *leader-follower* poset with leader `l` and
follower `f` if `l < f` and every element of `P` equals `l` or `f`. -/
def IsLeaderFollowerPoset {P : Type*} [PartialOrder P] (l f : P) : Prop :=
  l < f ∧ ∀ x : P, x = l ∨ x = f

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

/-- In a coordinated poset with coordinator `c`, every matrix in `InBlockIncidenceAlgebra M g g`
is `Matrix.BlockTriangular` with respect to the indicator `fun i ↦ decide (g i = c)` (putting
the coordinator block first). -/
theorem IsCoordinatedPoset.blockTriangular {P ι R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {c : P} (hc : IsCoordinatedPoset c) {M : Matrix ι ι R} {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    M.BlockTriangular (fun i ↦ decide (g i = c)) := by
  intro i j hij
  dsimp only at hij
  have hj : g j ≠ c := by
    intro hjc
    have h1 : decide (g j = c) = true := decide_eq_true hjc
    rw [h1] at hij
    cases hi' : decide (g i = c) <;> rw [hi'] at hij <;> exact absurd hij (by decide)
  have hi : g i = c := by
    by_contra hic
    have h2 : decide (g i = c) = false := decide_eq_false hic
    rw [h2] at hij
    cases hj' : decide (g j = c) <;> rw [hj'] at hij <;> exact absurd hij (by decide)
  refine hM i j fun hji ↦ hj ?_
  rw [hi] at hji
  exact le_antisymm hji (hc.1 (g j))

/-- In a leader-follower poset `l < f`, every matrix in `InBlockIncidenceAlgebra M g g` is
`Matrix.BlockTriangular` with respect to `fun i ↦ decide (g i = l)`. -/
theorem IsLeaderFollowerPoset.blockTriangular {P ι R : Type*} [PartialOrder P] [DecidableEq P]
    [Zero R] {l f : P} (hlf : IsLeaderFollowerPoset l f) {M : Matrix ι ι R} {g : ι → P}
    (hM : InBlockIncidenceAlgebra M g g) :
    M.BlockTriangular (fun i ↦ decide (g i = l)) := by
  intro i j hij
  dsimp only at hij
  have hj : g j ≠ l := by
    intro hjl
    have h1 : decide (g j = l) = true := decide_eq_true hjl
    rw [h1] at hij
    cases hi' : decide (g i = l) <;> rw [hi'] at hij <;> exact absurd hij (by decide)
  have hi : g i = l := by
    by_contra hil
    have h2 : decide (g i = l) = false := decide_eq_false hil
    rw [h2] at hij
    cases hj' : decide (g j = l) <;> rw [hj'] at hij <;> exact absurd hij (by decide)
  have hjf : g j = f := (hlf.2 (g j)).resolve_left hj
  refine hM i j fun hji ↦ hlf.1.not_ge ?_
  rwa [hi, hjf] at hji

end SpecialCases

end Papers.arxiv_2307_09922
