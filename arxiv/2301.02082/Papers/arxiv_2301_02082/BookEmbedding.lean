module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2

/-!
# Circular Book Embeddings, Monotonic Cycles, and Linking Numbers

This module formalizes the circular book embedding model of complete graphs $K_N$
(`(⊤ : SimpleGraph (Fin N))`), interior and exterior edges, crossing signs in circular
diagrams, monotonic oriented cycles, and the linking number $\ell(P \cup Q)$ of two disjoint
oriented cycles.

## Main declarations

- `cycDist`, `cycNext`, `cycPrev`, `cycShift`: clockwise cyclic step distance and cyclic shifts
  on `Fin N`.
- `IsExteriorEdge`, `IsInteriorEdge`: exterior spine edges versus interior chord edges of $K_N$.
- `InteriorEdge`: subtype of interior edges of `(⊤ : SimpleGraph (Fin N))`, with cardinality
  $\binom{N}{2} - N$.
- `CrossesPosDir`, `CrossesNegDir`, `dirCrossingSign`: circular crossing predicates and signed
  crossings under a height permutation `σ : Equiv.Perm (InteriorEdge N)`.
- `OrientedCycle`, `IsStrictlyIncreasing`, `IsStrictlyDecreasing`, `IsMonotonic`: oriented
  cycles in $K_N$ and monotonicity with respect to the cyclic spine ordering.
- `DisjointCycles`, `crossingSum`, `linkingNumber`, `even_crossingSum`: disjointness, signed
  crossing sum, parity of crossings, and linking number $\ell(P \cup Q) \in \mathbb{Z}$.

## Source correspondence

- Section 2 (`rev4.tex` lines 144–181): circular diagram of a book embedding of $K_N$, exterior
  and interior edges (`card_interiorEdge`), and random book embeddings as uniform permutations
  of interior edges.
- Section 3 (`rev4.tex` lines 182–274, Definition 1, Figures 1–2): positive and negative
  crossing signs, strictly increasing, strictly decreasing, and monotonic cycles, and linking
  number $\ell(P \cup Q)$.
- Section 4 (`rev4.tex` lines 469–549, Figure 3, Table 1): Solomon's link witness in $K_6$ with
  linking number $-2$.

## Formalization Notes

None in this foundational module.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

/-! ### Cyclic distance, cyclic shifts, and exterior vs. interior edges on `Fin N` -/

section CircularGeometry

variable {N : ℕ}

/-- Clockwise cyclic step distance from `u` to `v` along `Fin N`. -/
def cycDist (N : ℕ) (u v : Fin N) : ℕ :=
  (v.val + N - u.val) % N

/-- Definitional formula for `cycDist`. -/
theorem cycDist_def (N : ℕ) (u v : Fin N) :
    cycDist N u v = (v.val + N - u.val) % N := rfl

/-- One-step clockwise successor on `Fin N`. -/
def cycNext (N : ℕ) (u : Fin N) : Fin N :=
  ⟨(u.val + 1) % N, Nat.mod_lt _ (Fin.pos u)⟩

/-- Definitional formula for `cycNext`. -/
theorem cycNext_def (N : ℕ) (u : Fin N) :
    cycNext N u = ⟨(u.val + 1) % N, Nat.mod_lt _ (Fin.pos u)⟩ := rfl

/-- `r`-step clockwise shift on `Fin N`. -/
def cycShift (N : ℕ) (u : Fin N) (r : ℕ) : Fin N :=
  ⟨(u.val + r) % N, Nat.mod_lt _ (Fin.pos u)⟩

/-- Definitional formula for `cycShift`. -/
theorem cycShift_def (N : ℕ) (u : Fin N) (r : ℕ) :
    cycShift N u r = ⟨(u.val + r) % N, Nat.mod_lt _ (Fin.pos u)⟩ := rfl

/-- `cycShift` by `0` is the identity. -/
@[simp, grind =]
theorem cycShift_zero (u : Fin N) : cycShift N u 0 = u := by
  ext
  simp [cycShift, Nat.mod_eq_of_lt u.isLt]

/-- `cycShift` by `r + 1` steps once via `cycNext` after `cycShift` by `r`. -/
theorem cycShift_succ (u : Fin N) (r : ℕ) :
    cycShift N u (r + 1) = cycNext N (cycShift N u r) := by
  ext
  simp only [cycShift, cycNext, ← Nat.add_assoc, Nat.mod_add_mod]

/-- `cycShift` by `N` returns to the starting vertex. -/
@[simp, grind =]
theorem cycShift_self (u : Fin N) : cycShift N u N = u := by
  ext
  simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]

/-- `cycNext` is injective on `Fin N`. -/
theorem cycNext_injective (N : ℕ) : Function.Injective (cycNext N) := by
  intro u v h
  have hval : (u.val + 1) % N = (v.val + 1) % N := congrArg Fin.val h
  have hu := u.isLt
  have hv := v.isLt
  by_cases hu1 : u.val + 1 = N <;> by_cases hv1 : v.val + 1 = N
  · ext; omega
  · rw [hu1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [hv1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    ext; omega

/-- Right inverse of `cycNext` on `Fin N`. -/
def cycPrev (N : ℕ) (u : Fin N) : Fin N :=
  ⟨(u.val + N - 1) % N, Nat.mod_lt _ (Fin.pos u)⟩

/-- Definitional formula for `cycPrev`. -/
theorem cycPrev_def (N : ℕ) (u : Fin N) :
    cycPrev N u = ⟨(u.val + N - 1) % N, Nat.mod_lt _ (Fin.pos u)⟩ := rfl

/-- `cycNext (cycPrev u) = u`. -/
@[simp, grind =]
theorem cycNext_cycPrev (u : Fin N) : cycNext N (cycPrev N u) = u := by
  ext
  simp only [cycNext, cycPrev]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hu := u.isLt
  have h1 : u.val + N - 1 + 1 = u.val + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

/-- `cycPrev (cycNext u) = u`. -/
@[simp, grind =]
theorem cycPrev_cycNext (u : Fin N) : cycPrev N (cycNext N u) = u :=
  cycNext_injective N (cycNext_cycPrev (cycNext N u))

/-- Reversing `cycNext r` gives `cycPrev r.rev`. -/
theorem rev_cycNext (r : Fin N) : (cycNext N r).rev = cycPrev N r.rev := by
  have hrlt := r.isLt
  ext
  simp only [cycNext, cycPrev, Fin.val_rev]
  by_cases hlast : r.val + 1 = N
  · rw [hlast, Nat.mod_self]
    have h1 : N - (0 + 1) = N - 1 := by omega
    have h2 : N - N + N - 1 = N - 1 := by omega
    rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  · have hlt : r.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : N - (r.val + 1) + N - 1 = (N - (r.val + 1 + 1)) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `cycNext (cycNext r).rev = r.rev`. -/
@[simp, grind =]
theorem cycNext_rev_cycNext (r : Fin N) : cycNext N (cycNext N r).rev = r.rev := by
  rw [rev_cycNext, cycNext_cycPrev]

/-- `cycDist` from a vertex to itself is `0`. -/
@[simp, grind =]
theorem cycDist_self (u : Fin N) : cycDist N u u = 0 := by
  simp [cycDist_def]

/-- `cycDist` is strictly less than `N` whenever `u : Fin N` exists. -/
theorem cycDist_lt (u v : Fin N) : cycDist N u v < N :=
  Nat.mod_lt _ (Fin.pos u)

/-- `cycDist N u v = 0` if and only if `u = v`. -/
@[simp, grind =]
theorem cycDist_eq_zero_iff {u v : Fin N} : cycDist N u v = 0 ↔ u = v := by
  constructor
  · intro h
    dsimp only [cycDist] at h
    have hu := u.isLt
    have hv := v.isLt
    by_cases hlt : u.val ≤ v.val
    · have h1 : v.val + N - u.val = (v.val - u.val) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      ext; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl; simp

/-- `cycDist N u v` is positive if and only if `u ≠ v`. -/
theorem cycDist_pos_iff {u v : Fin N} : 0 < cycDist N u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cycDist_eq_zero_iff]

/-- For distinct `u, v : Fin N`, the clockwise and counterclockwise distances sum to `N`. -/
theorem cycDist_add_symm {u v : Fin N} (huv : u ≠ v) :
    cycDist N u v + cycDist N v u = N := by
  have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
  dsimp only [cycDist]
  have hu := u.isLt
  have hv := v.isLt
  by_cases hlt : u.val < v.val
  · have h1 : (v.val + N - u.val) % N = v.val - u.val := by
      have : v.val + N - u.val = (v.val - u.val) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (u.val + N - v.val) % N = u.val + N - v.val :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have hgt : v.val < u.val := by omega
    have h1 : (v.val + N - u.val) % N = v.val + N - u.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (u.val + N - v.val) % N = u.val - v.val := by
      have : u.val + N - v.val = (u.val - v.val) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Stepping one unit clockwise via `cycNext` gives `cycDist = 1` when `2 ≤ N`. -/
theorem cycDist_cycNext (hN : 2 ≤ N) (u : Fin N) :
    cycDist N u (cycNext N u) = 1 := by
  dsimp only [cycDist, cycNext]
  have hu := u.isLt
  by_cases hlast : u.val + 1 = N
  · rw [hlast, Nat.mod_self]
    have : 0 + N - u.val = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hlt : u.val + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : u.val + 1 + N - u.val = 1 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `cycDist N u (cycShift N u r) = r % N`. -/
theorem cycDist_cycShift (u : Fin N) (r : ℕ) :
    cycDist N u (cycShift N u r) = r % N := by
  dsimp only [cycDist, cycShift]
  have hu := u.isLt
  have hmod := Nat.div_add_mod (u.val + r) N
  have hlt : (u.val + r) % N < N := Nat.mod_lt _ (Fin.pos u)
  have h1 : ((u.val + r) % N + N - u.val) % N =
      ((u.val + r) % N + N - u.val + N * ((u.val + r) / N)) % N := by
    rw [mul_comm, Nat.add_mul_mod_self_right]
  rw [h1]
  have heq : (u.val + r) % N + N - u.val + N * ((u.val + r) / N) = r + N := by omega
  rw [heq, Nat.add_mod_right]

/-- An undirected pair `{u, v}` of distinct vertices on the circular spine of $K_N$ is an
exterior edge if `u` and `v` are adjacent along the outer circle. -/
def IsExteriorEdge (N : ℕ) (u v : Fin N) : Prop :=
  u ≠ v ∧ (cycDist N u v = 1 ∨ cycDist N v u = 1)

/-- Characterization of `IsExteriorEdge`. -/
theorem isExteriorEdge_iff (N : ℕ) (u v : Fin N) :
    IsExteriorEdge N u v ↔ u ≠ v ∧ (cycDist N u v = 1 ∨ cycDist N v u = 1) := Iff.rfl

/-- Symmetric characterization of `IsExteriorEdge`. -/
theorem isExteriorEdge_symm {u v : Fin N} :
    IsExteriorEdge N u v ↔ IsExteriorEdge N v u := by
  unfold IsExteriorEdge
  grind

/-- An undirected pair `{u, v}` of distinct vertices of $K_N$ is an interior edge if it is not
an exterior spine edge. -/
def IsInteriorEdge (N : ℕ) (u v : Fin N) : Prop :=
  u ≠ v ∧ ¬ IsExteriorEdge N u v

/-- Characterization of `IsInteriorEdge`. -/
theorem isInteriorEdge_iff (N : ℕ) (u v : Fin N) :
    IsInteriorEdge N u v ↔ u ≠ v ∧ ¬ IsExteriorEdge N u v := Iff.rfl

/-- Symmetric characterization of `IsInteriorEdge`. -/
theorem isInteriorEdge_symm {u v : Fin N} :
    IsInteriorEdge N u v ↔ IsInteriorEdge N v u := by
  unfold IsInteriorEdge
  rw [ne_comm, isExteriorEdge_symm]

/-- For `3 ≤ N`, an edge `{u, v}` (`u ≠ v`) is interior iff `2 ≤ cycDist N u v` and
`cycDist N u v ≤ N - 2`. -/
theorem isInteriorEdge_iff_two_le_cycDist (hN : 3 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    IsInteriorEdge N u v ↔ 2 ≤ cycDist N u v ∧ cycDist N u v ≤ N - 2 := by
  have hsum := cycDist_add_symm huv
  have hpos1 := cycDist_pos_iff.mpr huv
  have hpos2 := cycDist_pos_iff.mpr huv.symm
  unfold IsInteriorEdge IsExteriorEdge
  omega

/-- Sym2-lifted interior edge predicate on edges of `(⊤ : SimpleGraph (Fin N))`. -/
def IsInteriorSym2 (N : ℕ) : Sym2 (Fin N) → Prop :=
  Sym2.lift ⟨IsInteriorEdge N, fun _ _ ↦ propext isInteriorEdge_symm⟩

/-- Sym2-lifted exterior edge predicate on edges of `(⊤ : SimpleGraph (Fin N))`. -/
def IsExteriorSym2 (N : ℕ) : Sym2 (Fin N) → Prop :=
  Sym2.lift ⟨IsExteriorEdge N, fun _ _ ↦ propext isExteriorEdge_symm⟩

/-- Evaluation of `IsInteriorSym2` on `s(u, v)`. -/
@[simp, grind =]
theorem isInteriorSym2_mk (u v : Fin N) :
    IsInteriorSym2 N s(u, v) ↔ IsInteriorEdge N u v := Iff.rfl

/-- Evaluation of `IsExteriorSym2` on `s(u, v)`. -/
@[simp, grind =]
theorem isExteriorSym2_mk (u v : Fin N) :
    IsExteriorSym2 N s(u, v) ↔ IsExteriorEdge N u v := Iff.rfl

/-- Decidability of `IsExteriorEdge`. -/
@[instance_reducible]
def instDecidableIsExteriorEdge (N : ℕ) (u v : Fin N) : Decidable (IsExteriorEdge N u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (cycDist N u v = 1 ∨ cycDist N v u = 1)))

/-- Decidability of `IsInteriorEdge`. -/
@[instance_reducible]
def instDecidableIsInteriorEdge (N : ℕ) (u v : Fin N) : Decidable (IsInteriorEdge N u v) :=
  let _ := instDecidableIsExteriorEdge N u v
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ IsExteriorEdge N u v))

/-- Decidability of `IsInteriorSym2`. -/
@[instance_reducible]
def instDecidableIsInteriorSym2 (N : ℕ) : DecidablePred (IsInteriorSym2 N) :=
  fun e ↦ e.recOnSubsingleton fun u v ↦ instDecidableIsInteriorEdge N u v

/-- Decidability of `IsExteriorSym2`. -/
@[instance_reducible]
def instDecidableIsExteriorSym2 (N : ℕ) : DecidablePred (IsExteriorSym2 N) :=
  fun e ↦ e.recOnSubsingleton fun u v ↦ instDecidableIsExteriorEdge N u v

attribute [local instance] instDecidableIsExteriorEdge instDecidableIsInteriorEdge
  instDecidableIsInteriorSym2 instDecidableIsExteriorSym2

/-- The finite type of interior edges of the complete graph `(⊤ : SimpleGraph (Fin N))`. -/
abbrev InteriorEdge (N : ℕ) : Type :=
  { e : Sym2 (Fin N) // IsInteriorSym2 N e }

/-- `Fintype` instance on `InteriorEdge N`. -/
@[instance_reducible]
noncomputable def instFintypeInteriorEdge (N : ℕ) : Fintype (InteriorEdge N) :=
  @Subtype.fintype (Sym2 (Fin N)) (IsInteriorSym2 N) (instDecidableIsInteriorSym2 N) _

attribute [local instance] instFintypeInteriorEdge

/-- Construct an `InteriorEdge N` from two vertices `u, v : Fin N` with `IsInteriorEdge N u v`. -/
def InteriorEdge.mk {u v : Fin N} (h : IsInteriorEdge N u v) : InteriorEdge N :=
  ⟨s(u, v), h⟩

/-- Every `InteriorEdge N` belongs to `(⊤ : SimpleGraph (Fin N)).edgeSet`. -/
theorem InteriorEdge.mem_top_edgeSet (e : InteriorEdge N) :
    e.1 ∈ (⊤ : SimpleGraph (Fin N)).edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact he.1

/-- The number of exterior edges on `Fin N` (`3 ≤ N`) is `N`. -/
theorem card_exteriorEdges (hN : 3 ≤ N) :
    (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsExteriorSym2 N e).card = N := by
  have hbij : (Finset.univ : Finset (Fin N)).card =
      (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsExteriorSym2 N e).card := by
    refine Finset.card_bij (fun (u : Fin N) _ ↦ s(u, cycNext N u)) ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExteriorSym2_mk, IsExteriorEdge]
      refine ⟨?_, Or.inl (cycDist_cycNext (by omega) u)⟩
      intro heq
      have := cycDist_cycNext (by omega) u
      rw [← heq, cycDist_self] at this
      omega
    · intro u₁ _ u₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have d1 := cycDist_cycNext (by omega) u₁
        have d2 := cycDist_cycNext (by omega) u₂
        rw [h2] at d1
        rw [← h1] at d2
        have hne : u₁ ≠ u₂ := by
          intro h; rw [h] at d1; simp at d1
        have hsum := cycDist_add_symm hne
        omega
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [isExteriorSym2_mk, IsExteriorEdge] at he
        rcases he with ⟨huv, h1 | h2⟩
        · refine ⟨u, Finset.mem_univ u, ?_⟩
          congr 1
          dsimp only [cycDist] at h1
          ext
          dsimp only [cycNext]
          have hu := u.isLt; have hv := v.isLt
          by_cases hlt : u.val ≤ v.val
          · have : v.val + N - u.val = (v.val - u.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1
            have : u.val + 1 = N := by omega
            rw [this, Nat.mod_self]; omega
        · refine ⟨v, Finset.mem_univ v, ?_⟩
          rw [Sym2.eq_swap]
          congr 1
          dsimp only [cycDist] at h2
          ext
          dsimp only [cycNext]
          have hu := u.isLt; have hv := v.isLt
          by_cases hlt : v.val ≤ u.val
          · have : u.val + N - v.val = (u.val - v.val) + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2
            have : v.val + 1 = N := by omega
            rw [this, Nat.mod_self]; omega
  rw [← hbij]
  simp

/-- For `3 ≤ N`, the complete graph $K_N$ has $\binom{N}{2} - N$ interior edges. -/
theorem card_interiorEdge (hN : 3 ≤ N) :
    Fintype.card (InteriorEdge N) = N.choose 2 - N := by
  classical
  have hall : (Finset.univ.filter fun e : Sym2 (Fin N) ↦ ¬ e.IsDiag).card = N.choose 2 := by
    have hcomp := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin N)
    have hset : (⊤ : SimpleGraph (Fin N)).edgeFinset =
        Finset.univ.filter fun e : Sym2 (Fin N) ↦ ¬ e.IsDiag := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp
    rw [hset, Fintype.card_fin] at hcomp
    exact hcomp
  have hpart : (Finset.univ.filter fun e : Sym2 (Fin N) ↦ ¬ e.IsDiag) =
      (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsInteriorSym2 N e) ∪
      (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsExteriorSym2 N e) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Sym2.mk_isDiag_iff, isInteriorSym2_mk, isExteriorSym2_mk, IsInteriorEdge, IsExteriorEdge]
      by_cases huv : u = v <;>
        by_cases hext : cycDist N u v = 1 ∨ cycDist N v u = 1 <;>
        simp [huv, hext]
  have hdisj : Disjoint
      (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsInteriorSym2 N e)
      (Finset.univ.filter fun e : Sym2 (Fin N) ↦ IsExteriorSym2 N e) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    induction e using Sym2.ind with
    | _ u v => exact h1.2 h2
  rw [Fintype.card_subtype]
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_exteriorEdges hN] at hall
  omega

end CircularGeometry

/-! ### Circular crossings and crossing signs -/

section Crossings

variable {N : ℕ}

/-- `x` lies in the strict clockwise open cyclic arc from `a` to `b`. -/
def InOpenArc (N : ℕ) (a b x : Fin N) : Prop :=
  0 < cycDist N a x ∧ cycDist N a x < cycDist N a b

/-- Characterization of `InOpenArc`. -/
theorem inOpenArc_iff (N : ℕ) (a b x : Fin N) :
    InOpenArc N a b x ↔ 0 < cycDist N a x ∧ cycDist N a x < cycDist N a b := Iff.rfl

/-- Directed edge `(u, v)` crosses directed edge `(w, z)` positively in the circular diagram
(`u, w, v, z` appear in strict clockwise cyclic order). -/
def CrossesPosDir (N : ℕ) (u v w z : Fin N) : Prop :=
  0 < cycDist N u w ∧ cycDist N u w < cycDist N u v ∧ cycDist N u v < cycDist N u z

/-- Directed edge `(u, v)` crosses directed edge `(w, z)` negatively in the circular diagram
(`u, z, v, w` appear in strict clockwise cyclic order). -/
def CrossesNegDir (N : ℕ) (u v w z : Fin N) : Prop :=
  CrossesPosDir N u v z w

/-- Helper relating `cycDist N w x` to `cycDist N u x - cycDist N u w` when
`cycDist N u w ≤ cycDist N u x`. -/
theorem cycDist_sub_of_le {u w x : Fin N} (hle : cycDist N u w ≤ cycDist N u x) :
    cycDist N w x = cycDist N u x - cycDist N u w := by
  dsimp only [cycDist] at hle ⊢
  have hu := u.isLt
  have hw := w.isLt
  have hx := x.isLt
  have hlt1 : (w.val + N - u.val) % N < N := Nat.mod_lt _ (Fin.pos u)
  have hlt2 : (x.val + N - w.val) % N < N := Nat.mod_lt _ (Fin.pos u)
  have hmod : ((w.val + N - u.val) % N + (x.val + N - w.val) % N) % N =
      (x.val + N - u.val) % N := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : (w.val + N - u.val) + (x.val + N - w.val) = (x.val + N - u.val) + N := by omega
    rw [hadd, Nat.add_mod_right]
  have hlt : (x.val + N - u.val) % N < N := Nat.mod_lt _ (Fin.pos u)
  by_cases hsmall : (w.val + N - u.val) % N + (x.val + N - w.val) % N < N
  · rw [Nat.mod_eq_of_lt hsmall] at hmod; omega
  · have hlarge : N ≤ (w.val + N - u.val) % N + (x.val + N - w.val) % N := by omega
    have hsub : ((w.val + N - u.val) % N + (x.val + N - w.val) % N) - N < N := by omega
    have hmod2 : ((w.val + N - u.val) % N + (x.val + N - w.val) % N) % N =
        ((w.val + N - u.val) % N + (x.val + N - w.val) % N) - N := by
      rw [Nat.mod_eq_sub_mod hlarge, Nat.mod_eq_of_lt hsub]
    omega

/-- Swapping the two directed edges turns `CrossesPosDir` into `CrossesNegDir`. -/
theorem crossesPosDir_symm {u v w z : Fin N} :
    CrossesPosDir N u v w z ↔ CrossesNegDir N w z u v := by
  suffices h : ∀ a b c d : Fin N, CrossesPosDir N a b c d → CrossesNegDir N c d a b from
    ⟨h u v w z, fun h' ↦ h z w u v (h v u z w (h w z v u h'))⟩
  intro a b c d ⟨h1, h2, h3⟩
  have hac : a ≠ c := cycDist_pos_iff.mp h1
  have hcb : cycDist N c b = cycDist N a b - cycDist N a c := cycDist_sub_of_le (le_of_lt h2)
  have hcd : cycDist N c d = cycDist N a d - cycDist N a c :=
    cycDist_sub_of_le (le_of_lt (lt_trans h2 h3))
  have hca : cycDist N c a = N - cycDist N a c := by
    have := cycDist_add_symm hac; omega
  have hlt : cycDist N a d < N := cycDist_lt a d
  dsimp only [CrossesNegDir, CrossesPosDir]
  omega

/-- `CrossesPosDir` and `CrossesNegDir` are mutually exclusive. -/
theorem not_crossesPosDir_and_crossesNegDir {u v w z : Fin N} :
    ¬ (CrossesPosDir N u v w z ∧ CrossesNegDir N u v w z) := by
  rintro ⟨⟨_, h2, h3⟩, ⟨_, h2', h3'⟩⟩
  omega

/-- Exterior edges never cross any edge in the circular diagram. -/
theorem not_crossesPosDir_of_isExteriorEdge_left {u v w z : Fin N}
    (hext : IsExteriorEdge N u v) : ¬ CrossesPosDir N u v w z := by
  rintro ⟨h1, h2, h3⟩
  have hlt := cycDist_lt u z
  rcases hext with ⟨_, h | h⟩
  · omega
  · have hsum := cycDist_add_symm (cycDist_pos_iff.mp (lt_trans h1 h2))
    omega

/-- Exterior edges on the right never cross any edge in the circular diagram. -/
theorem not_crossesPosDir_of_isExteriorEdge_right {u v w z : Fin N}
    (hext : IsExteriorEdge N w z) : ¬ CrossesPosDir N u v w z := by
  rw [crossesPosDir_symm]
  exact not_crossesPosDir_of_isExteriorEdge_left hext

/-- A directed pair `(u, v)` with `IsInteriorEdge N u v` packaged as `InteriorEdge N`. -/
def dirToInteriorEdge {u v : Fin N} (h : IsInteriorEdge N u v) : InteriorEdge N :=
  ⟨s(u, v), h⟩

/-- Height rank of an interior edge under a permutation `σ : Equiv.Perm (InteriorEdge N)`. -/
noncomputable def edgeHeight (σ : Equiv.Perm (InteriorEdge N)) (e : InteriorEdge N) :
    Fin (@Fintype.card (InteriorEdge N) (instFintypeInteriorEdge N)) :=
  @Fintype.equivFin (InteriorEdge N) (instFintypeInteriorEdge N) (σ e)

/-- `edgeHeight σ` is injective. -/
theorem edgeHeight_injective (σ : Equiv.Perm (InteriorEdge N)) :
    Function.Injective (edgeHeight σ) :=
  (@Fintype.equivFin (InteriorEdge N) (instFintypeInteriorEdge N)).injective.comp σ.injective

/-- Signed crossing between two directed edges `(u, v)` and `(w, z)` in a random book
embedding `σ : Equiv.Perm (InteriorEdge N)`. -/
noncomputable def dirCrossingSign (σ : Equiv.Perm (InteriorEdge N)) (u v w z : Fin N) : ℤ := by
  classical
  exact if h1 : IsInteriorEdge N u v then
    if h2 : IsInteriorEdge N w z then
      if CrossesPosDir N u v w z then
        if edgeHeight σ (dirToInteriorEdge h2) < edgeHeight σ (dirToInteriorEdge h1) then -1 else 1
      else if CrossesNegDir N u v w z then
        if edgeHeight σ (dirToInteriorEdge h1) < edgeHeight σ (dirToInteriorEdge h2) then -1 else 1
      else 0
    else 0
  else 0

/-- `dirCrossingSign` is symmetric in the two directed edges. -/
theorem dirCrossingSign_symm (σ : Equiv.Perm (InteriorEdge N)) (u v w z : Fin N) :
    dirCrossingSign σ u v w z = dirCrossingSign σ w z u v := by
  classical
  dsimp only [dirCrossingSign]
  by_cases h1 : IsInteriorEdge N u v <;> by_cases h2 : IsInteriorEdge N w z
  · simp only [h1, h2, ↓reduceDIte]
    by_cases hp : CrossesPosDir N u v w z
    · have hn : CrossesNegDir N w z u v := crossesPosDir_symm.mp hp
      have hnp : ¬ CrossesPosDir N w z u v := fun h ↦ not_crossesPosDir_and_crossesNegDir ⟨h, hn⟩
      simp only [hp, hn, hnp, ↓reduceIte]
    · by_cases hn : CrossesNegDir N u v w z
      · have hp2 : CrossesPosDir N w z u v := crossesPosDir_symm.mpr hn
        simp only [hp, hn, hp2, ↓reduceIte]
      · have hp2 : ¬ CrossesPosDir N w z u v := fun h ↦ hn (crossesPosDir_symm.mp h)
        have hn2 : ¬ CrossesNegDir N w z u v := fun h ↦ hp (crossesPosDir_symm.mpr h)
        simp only [hp, hn, hp2, hn2, ↓reduceIte]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Reversing the second directed edge negates `dirCrossingSign`. -/
theorem dirCrossingSign_neg_right (σ : Equiv.Perm (InteriorEdge N)) (u v w z : Fin N) :
    dirCrossingSign σ u v z w = - dirCrossingSign σ u v w z := by
  classical
  dsimp only [dirCrossingSign]
  by_cases h1 : IsInteriorEdge N u v <;> by_cases h2 : IsInteriorEdge N w z
  · have h2' : IsInteriorEdge N z w := isInteriorEdge_symm.mp h2
    have he : dirToInteriorEdge h2' = dirToInteriorEdge h2 := by
      ext; simp [dirToInteriorEdge, Sym2.eq_swap]
    simp only [h1, h2, h2', he, ↓reduceDIte]
    by_cases hp : CrossesPosDir N u v w z
    · have hn' : CrossesNegDir N u v z w := hp
      have hp' : ¬ CrossesPosDir N u v z w := fun h ↦ not_crossesPosDir_and_crossesNegDir ⟨h, hn'⟩
      simp only [hp, hn', hp', ↓reduceIte]
      by_cases hlt : edgeHeight σ (dirToInteriorEdge h2) < edgeHeight σ (dirToInteriorEdge h1)
      · have hgt : ¬ edgeHeight σ (dirToInteriorEdge h1) < edgeHeight σ (dirToInteriorEdge h2) :=
          not_lt_of_gt hlt
        simp [hlt, hgt]
      · have hne : edgeHeight σ (dirToInteriorEdge h1) ≠ edgeHeight σ (dirToInteriorEdge h2) := by
          intro h
          have heq := edgeHeight_injective σ h
          have hsub : s(u, v) = s(w, z) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hsub
          rcases hsub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [CrossesPosDir] at hp
        have hgt : edgeHeight σ (dirToInteriorEdge h1) < edgeHeight σ (dirToInteriorEdge h2) :=
          lt_of_le_of_ne (le_of_not_gt hlt) hne
        simp [hlt, hgt]
    · by_cases hn : CrossesNegDir N u v w z
      · have hp' : CrossesPosDir N u v z w := hn
        simp only [hp, hn, hp', ↓reduceIte]
        by_cases hlt : edgeHeight σ (dirToInteriorEdge h1) < edgeHeight σ (dirToInteriorEdge h2)
        · have hgt : ¬ edgeHeight σ (dirToInteriorEdge h2) < edgeHeight σ (dirToInteriorEdge h1) :=
            not_lt_of_gt hlt
          simp [hlt, hgt]
        · have hne : edgeHeight σ (dirToInteriorEdge h1) ≠ edgeHeight σ (dirToInteriorEdge h2) := by
            intro h
            have heq := edgeHeight_injective σ h
            have hsub : s(u, v) = s(w, z) := congrArg Subtype.val heq
            rw [Sym2.eq_iff] at hsub
            rcases hsub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [CrossesNegDir, CrossesPosDir] at hn
          have hgt : edgeHeight σ (dirToInteriorEdge h2) < edgeHeight σ (dirToInteriorEdge h1) :=
            lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          simp [hlt, hgt]
      · have hp' : ¬ CrossesPosDir N u v z w := hn
        simp [hp, hp', CrossesNegDir]
  · have hn2' : ¬ IsInteriorEdge N z w := fun h ↦ h2 (isInteriorEdge_symm.mp h)
    simp [h1, h2, hn2']
  · simp [h1]
  · simp [h1]

/-- If `u, v ∉ {w, z}` and `w ≠ z`, `(u, v)` crosses `(w, z)` iff `InOpenArc N w z u` and
`InOpenArc N w z v` have opposite truth values. -/
theorem crosses_iff_inOpenArc_xor {w z u v : Fin N}
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) :
    (CrossesPosDir N u v w z ∨ CrossesNegDir N u v w z) ↔
      (InOpenArc N w z u ↔ ¬ InOpenArc N w z v) := by
  have h1 : CrossesPosDir N u v w z ↔ CrossesNegDir N w z u v := crossesPosDir_symm
  have h2 : CrossesNegDir N u v w z ↔ CrossesPosDir N w z u v :=
    (crossesPosDir_symm (u := w) (v := z) (w := u) (z := v)).symm
  rw [h1, h2, or_comm]
  dsimp only [CrossesPosDir, CrossesNegDir, InOpenArc]
  have hdu_pos : 0 < cycDist N w u := cycDist_pos_iff.mpr huw.symm
  have hdv_pos : 0 < cycDist N w v := cycDist_pos_iff.mpr hvw.symm
  have hdu_ne : cycDist N w u ≠ cycDist N w z := by
    intro h
    have : cycDist N u z = 0 := by rw [cycDist_sub_of_le (le_of_eq h), h, Nat.sub_self]
    exact huz (cycDist_eq_zero_iff.mp this)
  have hdv_ne : cycDist N w v ≠ cycDist N w z := by
    intro h
    have : cycDist N v z = 0 := by rw [cycDist_sub_of_le (le_of_eq h), h, Nat.sub_self]
    exact hvz (cycDist_eq_zero_iff.mp this)
  omega

end Crossings

/-! ### Oriented cycles, monotonicity, parity of crossings, and linking number -/

section CyclesAndLinking

/-- An oriented `k`-cycle (`3 ≤ k`) in the complete graph $K_N$ (`(⊤ : SimpleGraph (Fin N))`),
represented by its cyclic sequence of `k` distinct vertices. -/
@[ext]
structure OrientedCycle (N k : ℕ) where
  /-- The cyclic sequence of vertices of the cycle. -/
  verts : Fin k → Fin N
  /-- Length lower bound ensuring a simple cycle. -/
  three_le : 3 ≤ k
  /-- All `k` vertices in the cycle are pairwise distinct. -/
  injective : Function.Injective verts

namespace OrientedCycle

variable {N k : ℕ}

/-- The `r`-th directed edge `(verts r, verts (cycNext k r))` of an oriented `k`-cycle. -/
def dirEdge (C : OrientedCycle N k) (r : Fin k) : Fin N × Fin N :=
  (C.verts r, C.verts (cycNext k r))

/-- Definitional formula for `OrientedCycle.dirEdge`. -/
theorem dirEdge_def (C : OrientedCycle N k) (r : Fin k) :
    C.dirEdge r = (C.verts r, C.verts (cycNext k r)) := rfl

/-- First endpoint of `C.dirEdge r`. -/
@[simp, grind =]
theorem dirEdge_fst (C : OrientedCycle N k) (r : Fin k) :
    (C.dirEdge r).1 = C.verts r := rfl

/-- Second endpoint of `C.dirEdge r`. -/
@[simp, grind =]
theorem dirEdge_snd (C : OrientedCycle N k) (r : Fin k) :
    (C.dirEdge r).2 = C.verts (cycNext k r) := rfl

/-- Distinctness of endpoints of `C.dirEdge r`. -/
theorem dirEdge_ne (C : OrientedCycle N k) (r : Fin k) :
    (C.dirEdge r).1 ≠ (C.dirEdge r).2 := by
  intro h
  have hr := C.injective h
  have hk := C.three_le
  have hd := cycDist_cycNext (by omega : 2 ≤ k) r
  rw [← hr, cycDist_self] at hd
  omega

/-- Reversing the orientation of an oriented `k`-cycle. -/
def reverse (C : OrientedCycle N k) : OrientedCycle N k where
  verts := fun r ↦ C.verts r.rev
  three_le := C.three_le
  injective := C.injective.comp Fin.rev_injective

/-- Vertex sequence of `C.reverse`. -/
@[simp, grind =]
theorem reverse_verts (C : OrientedCycle N k) (r : Fin k) :
    C.reverse.verts r = C.verts r.rev := rfl

/-- Number of interior edges of an oriented `k`-cycle in $K_N$. -/
noncomputable def interiorEdgeCount (C : OrientedCycle N k) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : Fin k ↦ IsInteriorEdge N (C.dirEdge r).1 (C.dirEdge r).2).card

/-- Characterization of `OrientedCycle.interiorEdgeCount` as a filtered cardinality. -/
theorem interiorEdgeCount_eq_card_filter (C : OrientedCycle N k)
    [DecidablePred fun r : Fin k ↦ IsInteriorEdge N (C.dirEdge r).1 (C.dirEdge r).2] :
    C.interiorEdgeCount =
      (Finset.univ.filter fun r : Fin k ↦
        IsInteriorEdge N (C.dirEdge r).1 (C.dirEdge r).2).card := by
  classical
  dsimp only [interiorEdgeCount]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Reversing a cycle preserves its number of interior edges. -/
theorem interiorEdgeCount_reverse (C : OrientedCycle N k) :
    C.reverse.interiorEdgeCount = C.interiorEdgeCount := by
  classical
  dsimp only [interiorEdgeCount]
  refine Finset.card_bij (fun (r : Fin k) _ ↦ (cycNext k r).rev) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    dsimp only [dirEdge, reverse]
    rw [cycNext_rev_cycNext, isInteriorEdge_symm]
    exact hr
  · intro r₁ _ r₂ _ heq
    exact cycNext_injective k (Fin.rev_injective heq)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine ⟨cycPrev k s.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have hrev : (cycPrev k s.rev).rev = cycNext k s := by
      rw [← rev_cycNext, Fin.rev_rev]
    dsimp only [dirEdge, reverse] at hs ⊢
    rw [cycNext_cycPrev, Fin.rev_rev, hrev, isInteriorEdge_symm]
    exact hs

/-- An oriented `k`-cycle is strictly increasing if some cyclic shift of its vertex indices in
`Fin N` is strictly increasing. -/
def IsStrictlyIncreasing (C : OrientedCycle N k) : Prop :=
  ∃ s : Fin k, ∀ r : Fin (k - 1),
    C.verts (cycShift k s r.val) < C.verts (cycShift k s (r.val + 1))

/-- An oriented `k`-cycle is strictly decreasing if some cyclic shift of its vertex indices in
`Fin N` is strictly decreasing. -/
def IsStrictlyDecreasing (C : OrientedCycle N k) : Prop :=
  ∃ s : Fin k, ∀ r : Fin (k - 1),
    C.verts (cycShift k s (r.val + 1)) < C.verts (cycShift k s r.val)

/-- An oriented `k`-cycle is monotonic if it is either strictly increasing or strictly
decreasing. -/
def IsMonotonic (C : OrientedCycle N k) : Prop :=
  C.IsStrictlyIncreasing ∨ C.IsStrictlyDecreasing

/-- Reversing a strictly decreasing cycle produces a strictly increasing cycle. -/
theorem isStrictlyIncreasing_reverse_iff {C : OrientedCycle N k} :
    C.reverse.IsStrictlyIncreasing ↔ C.IsStrictlyDecreasing := by
  have hk := C.three_le
  have hrev_shift : ∀ (s : Fin k) (j : ℕ), j ≤ k - 1 →
      (cycShift k (cycShift k s (k - 1)).rev j).rev = cycShift k s (k - 1 - j) := by
    intro s j hj
    induction j with
    | zero =>
      simp
    | succ j ih =>
      rw [cycShift_succ, rev_cycNext, ih (by omega)]
      have hstep : cycNext k (cycShift k s (k - 1 - (j + 1))) = cycShift k s (k - 1 - j) := by
        rw [← cycShift_succ]
        congr 1
        omega
      rw [← hstep, cycPrev_cycNext]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(cycShift k s (k - 1)).rev, fun r ↦ ?_⟩
    have hr := r.isLt
    dsimp only [reverse] at hs
    let r' : Fin (k - 1) := ⟨k - 2 - r.val, by omega⟩
    have hspec := hs r'
    have h1 := hrev_shift (cycShift k s (k - 1)).rev r'.val (by dsimp [r']; omega)
    have h2 := hrev_shift (cycShift k s (k - 1)).rev (r'.val + 1) (by dsimp [r']; omega)
    have hbase : (cycShift k (cycShift k s (k - 1)).rev (k - 1)).rev = s := by
      simpa using hrev_shift s (k - 1) (le_refl _)
    rw [hbase] at h1 h2
    have heq1 : k - 1 - r'.val = r.val + 1 := by dsimp [r']; omega
    have heq2 : k - 1 - (r'.val + 1) = r.val := by dsimp [r']; omega
    rw [heq1] at h1
    rw [heq2] at h2
    rw [h1, h2] at hspec
    exact hspec
  · rintro ⟨s, hs⟩
    refine ⟨(cycShift k s (k - 1)).rev, fun r ↦ ?_⟩
    have hr := r.isLt
    dsimp only [reverse]
    rw [hrev_shift s r.val (by omega), hrev_shift s (r.val + 1) (by omega)]
    let r' : Fin (k - 1) := ⟨k - 2 - r.val, by omega⟩
    have heq1 : k - 1 - r.val = r'.val + 1 := by dsimp [r']; omega
    have heq2 : k - 1 - (r.val + 1) = r'.val := by dsimp [r']; omega
    rw [heq1, heq2]
    exact hs r'

/-- Every oriented `3`-cycle is automatically monotonic. -/
theorem isMonotonic_of_three (C : OrientedCycle N 3) : C.IsMonotonic := by
  have h01 : C.verts 0 ≠ C.verts 1 := fun h ↦ absurd (C.injective h) (by decide)
  have h02 : C.verts 0 ≠ C.verts 2 := fun h ↦ absurd (C.injective h) (by decide)
  have h12 : C.verts 1 ≠ C.verts 2 := fun h ↦ absurd (C.injective h) (by decide)
  have hv01 : (C.verts 0).val ≠ (C.verts 1).val := Fin.val_ne_of_ne h01
  have hv02 : (C.verts 0).val ≠ (C.verts 2).val := Fin.val_ne_of_ne h02
  have hv12 : (C.verts 1).val ≠ (C.verts 2).val := Fin.val_ne_of_ne h12
  have htwo : ∀ r : Fin (3 - 1), r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ := by
    rintro ⟨_ | _ | _, hr⟩ <;> [left; right; exfalso] <;> simp at hr ⊢
  rcases lt_trichotomy (C.verts 0).val (C.verts 1).val with h1 | h1 | h1 <;>
    rcases lt_trichotomy (C.verts 1).val (C.verts 2).val with h2 | h2 | h2 <;>
    rcases lt_trichotomy (C.verts 0).val (C.verts 2).val with h3 | h3 | h3
  all_goals try omega
  · left; refine ⟨0, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega
  · right; refine ⟨1, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega
  · left; refine ⟨2, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega
  · right; refine ⟨2, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega
  · left; refine ⟨1, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega
  · right; refine ⟨0, fun r ↦ ?_⟩; rcases htwo r with rfl | rfl <;> simp [cycShift] <;> omega

end OrientedCycle

/-- Two oriented cycles in $K_N$ are vertex-disjoint. -/
def DisjointCycles {N m n : ℕ} (P : OrientedCycle N m) (Q : OrientedCycle N n) : Prop :=
  Disjoint (Set.range P.verts) (Set.range Q.verts)

/-- Characterization of `DisjointCycles`. -/
theorem disjointCycles_iff {N m n : ℕ} (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    DisjointCycles P Q ↔ Disjoint (Set.range P.verts) (Set.range Q.verts) := Iff.rfl

/-- Sum of signed crossings between two oriented cycles `P` and `Q` in a book embedding
`σ : Equiv.Perm (InteriorEdge N)`. -/
noncomputable def crossingSum {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) : ℤ :=
  ∑ r : Fin m, ∑ s : Fin n,
    dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2

/-- Definitional formula for `crossingSum`. -/
theorem crossingSum_def {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    crossingSum σ P Q =
      ∑ r : Fin m, ∑ s : Fin n,
        dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2 :=
  rfl

/-- Linking number $\ell(P \cup Q) = \frac{1}{2} \sum \mathrm{sign}(c)$ of two oriented cycles
in a book embedding `σ : Equiv.Perm (InteriorEdge N)`. -/
noncomputable def linkingNumber {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) : ℤ :=
  crossingSum σ P Q / 2

/-- Definitional formula for `linkingNumber`. -/
theorem linkingNumber_def {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    linkingNumber σ P Q = crossingSum σ P Q / 2 := rfl

private lemma even_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Parity of crossings: any chord `(w, z)` (`w ≠ z`) disjoint from a closed cycle `P` crosses
an even number of edges of `P`, so the row sum of `dirCrossingSign` along `P` is even. -/
theorem even_sum_dirCrossingSign_cycle {N m : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) {w z : Fin N} (hwz : w ≠ z)
    (hw : w ∉ Set.range P.verts) (hz : z ∉ Set.range P.verts) :
    Even (∑ r : Fin m, dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 w z) := by
  classical
  let b : Fin m → Bool := fun r ↦ decide (InOpenArc N w z (P.verts r))
  have hstep : ∀ r : Fin m,
      ∃ k : ℤ, dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 w z =
        (if b r ≠ b (cycNext m r) then 1 else 0) + 2 * k := by
    intro r
    have hne_w1 : P.verts r ≠ w := fun h ↦ hw ⟨r, h⟩
    have hne_z1 : P.verts r ≠ z := fun h ↦ hz ⟨r, h⟩
    have hne_w2 : P.verts (cycNext m r) ≠ w := fun h ↦ hw ⟨cycNext m r, h⟩
    have hne_z2 : P.verts (cycNext m r) ≠ z := fun h ↦ hz ⟨cycNext m r, h⟩
    have hcross := crosses_iff_inOpenArc_xor hne_w1 hne_z1 hne_w2 hne_z2
    have hb_iff : (b r ≠ b (cycNext m r)) ↔
        (InOpenArc N w z (P.verts r) ↔ ¬ InOpenArc N w z (P.verts (cycNext m r))) := by
      dsimp only [b]
      by_cases hp1 : InOpenArc N w z (P.verts r) <;>
        by_cases hp2 : InOpenArc N w z (P.verts (cycNext m r)) <;>
        simp [hp1, hp2]
    dsimp only [dirCrossingSign, OrientedCycle.dirEdge]
    by_cases h1 : IsInteriorEdge N (P.verts r) (P.verts (cycNext m r)) <;>
      by_cases h2 : IsInteriorEdge N w z
    · simp only [h1, h2, ↓reduceDIte]
      by_cases hp : CrossesPosDir N (P.verts r) (P.verts (cycNext m r)) w z
      · have htrue : b r ≠ b (cycNext m r) := hb_iff.mpr (hcross.mp (Or.inl hp))
        simp only [hp, ↓reduceIte]
        split_ifs
        · exact ⟨-1, by omega⟩
        · exact ⟨0, by omega⟩
      · by_cases hn : CrossesNegDir N (P.verts r) (P.verts (cycNext m r)) w z
        · have htrue : b r ≠ b (cycNext m r) := hb_iff.mpr (hcross.mp (Or.inr hn))
          simp only [hp, hn, ↓reduceIte]
          split_ifs
          · exact ⟨-1, by omega⟩
          · exact ⟨0, by omega⟩
        · have hfalse : ¬ (b r ≠ b (cycNext m r)) := by
            rw [hb_iff, ← hcross]; grind
          simp [hp, hn, hfalse]
    · have hext2 : IsExteriorEdge N w z := by
        dsimp only [IsInteriorEdge] at h2; grind
      have hfalse : ¬ (b r ≠ b (cycNext m r)) := by
        rw [hb_iff, ← hcross]
        rintro (hp | hn)
        · exact not_crossesPosDir_of_isExteriorEdge_right hext2 hp
        · exact not_crossesPosDir_of_isExteriorEdge_right (isExteriorEdge_symm.mp hext2) hn
      simp only [h1, h2, ↓reduceDIte, hfalse, ↓reduceIte]
      exact ⟨0, rfl⟩
    · have hext1 : IsExteriorEdge N (P.verts r) (P.verts (cycNext m r)) := by
        have hne := P.dirEdge_ne r
        dsimp only [IsInteriorEdge, OrientedCycle.dirEdge] at h1 hne; grind
      have hfalse : ¬ (b r ≠ b (cycNext m r)) := by
        rw [hb_iff, ← hcross]
        rintro (hp | hn)
        · exact not_crossesPosDir_of_isExteriorEdge_left hext1 hp
        · exact not_crossesPosDir_of_isExteriorEdge_left hext1 hn
      simp [h1, hfalse]
    · have hext1 : IsExteriorEdge N (P.verts r) (P.verts (cycNext m r)) := by
        have hne := P.dirEdge_ne r
        dsimp only [IsInteriorEdge, OrientedCycle.dirEdge] at h1 hne; grind
      have hfalse : ¬ (b r ≠ b (cycNext m r)) := by
        rw [hb_iff, ← hcross]
        rintro (hp | hn)
        · exact not_crossesPosDir_of_isExteriorEdge_left hext1 hp
        · exact not_crossesPosDir_of_isExteriorEdge_left hext1 hn
      simp [h1, hfalse]
  choose k hk using hstep
  have hsum_eq : (∑ r : Fin m, dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 w z) =
      (∑ r : Fin m, (if b r ≠ b (cycNext m r) then (1 : ℤ) else 0)) +
      2 * (∑ r : Fin m, k r) := by
    have h2 : (∑ r : Fin m, 2 * k r) = 2 * ∑ r : Fin m, k r := by
      simp [two_mul, Finset.sum_add_distrib]
    calc (∑ r : Fin m, dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 w z)
        = ∑ r : Fin m, ((if b r ≠ b (cycNext m r) then (1 : ℤ) else 0) + 2 * k r) :=
          Finset.sum_congr rfl fun r _ ↦ hk r
      _ = (∑ r : Fin m, (if b r ≠ b (cycNext m r) then (1 : ℤ) else 0)) +
          2 * (∑ r : Fin m, k r) := by
          rw [Finset.sum_add_distrib, h2]
  have heven_flips : Even (∑ r : Fin m, (if b r ≠ b (cycNext m r) then (1 : ℤ) else 0)) := by
    have hprod : (∏ r : Fin m, (if b r ≠ b (cycNext m r) then (-1 : ℤ) else 1)) = 1 := by
      have htel : ∀ r : Fin m,
          (if b r ≠ b (cycNext m r) then (-1 : ℤ) else 1) =
            (if b r then -1 else 1) * (if b (cycNext m r) then -1 else 1) := by
        intro r; cases b r <;> cases b (cycNext m r) <;> decide
      simp_rw [htel, Finset.prod_mul_distrib]
      have hperm : (∏ r : Fin m, (if b (cycNext m r) then (-1 : ℤ) else 1)) =
          ∏ r : Fin m, (if b r then (-1 : ℤ) else 1) :=
        Fintype.prod_bijective (cycNext m)
          ⟨cycNext_injective m, fun y ↦ ⟨cycPrev m y, cycNext_cycPrev y⟩⟩
          _ _ (fun _ ↦ rfl)
      rw [hperm, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      cases b r <;> decide
    have hpow : (∏ r : Fin m, (if b r ≠ b (cycNext m r) then (-1 : ℤ) else 1)) =
        (-1 : ℤ) ^ (Finset.univ.filter fun r : Fin m ↦ b r ≠ b (cycNext m r)).card := by
      rw [← Finset.prod_const, ← Finset.prod_filter]
    rw [hpow] at hprod
    have hev_card : Even (Finset.univ.filter fun r : Fin m ↦ b r ≠ b (cycNext m r)).card :=
      (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp hprod
    have hcard_eq : (∑ r : Fin m, (if b r ≠ b (cycNext m r) then (1 : ℤ) else 0)) =
        ((Finset.univ.filter fun r : Fin m ↦ b r ≠ b (cycNext m r)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_eq]
    rcases hev_card with ⟨c, hc⟩
    exact ⟨c, by omega⟩
  rw [hsum_eq]
  exact heven_flips.add (even_two_mul _)

/-- For any two vertex-disjoint oriented cycles `P` and `Q`, the total signed crossing sum is
always even, so `2 * linkingNumber σ P Q = crossingSum σ P Q`. -/
theorem even_crossingSum {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {P : OrientedCycle N m} {Q : OrientedCycle N n} (hdisj : DisjointCycles P Q) :
    Even (crossingSum σ P Q) := by
  dsimp only [crossingSum]
  rw [Finset.sum_comm]
  refine even_finset_sum Finset.univ _ fun s _ ↦ ?_
  have hw : (Q.dirEdge s).1 ∉ Set.range P.verts :=
    Set.disjoint_right.mp hdisj ⟨s, rfl⟩
  have hz : (Q.dirEdge s).2 ∉ Set.range P.verts :=
    Set.disjoint_right.mp hdisj ⟨cycNext n s, rfl⟩
  exact even_sum_dirCrossingSign_cycle σ P (Q.dirEdge_ne s) hw hz

/-- Exact doubling identity `2 * linkingNumber σ P Q = crossingSum σ P Q` for disjoint cycles. -/
theorem two_mul_linkingNumber {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {P : OrientedCycle N m} {Q : OrientedCycle N n} (hdisj : DisjointCycles P Q) :
    2 * linkingNumber σ P Q = crossingSum σ P Q := by
  rcases even_crossingSum σ hdisj with ⟨k, hk⟩
  dsimp only [linkingNumber]
  omega

/-- Symmetry of the linking number: $\ell(P \cup Q) = \ell(Q \cup P)$. -/
theorem linkingNumber_symm {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) :
    linkingNumber σ P Q = linkingNumber σ Q P := by
  dsimp only [linkingNumber, crossingSum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact dirCrossingSign_symm σ _ _ _ _

/-- Reversing the orientation of `Q` negates the linking number of disjoint cycles. -/
theorem linkingNumber_reverse_right {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {P : OrientedCycle N m} {Q : OrientedCycle N n} (hdisj : DisjointCycles P Q) :
    linkingNumber σ P Q.reverse = - linkingNumber σ P Q := by
  have hsum : crossingSum σ P Q.reverse = - crossingSum σ P Q := by
    dsimp only [crossingSum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun (s : Fin n) _ ↦ (cycNext n s).rev) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro s₁ _ s₂ _ heq; exact cycNext_injective n (Fin.rev_injective heq)
    · intro t _; exact ⟨cycPrev n t.rev, Finset.mem_univ _, by simp⟩
    · intro s _
      dsimp only [OrientedCycle.dirEdge, OrientedCycle.reverse]
      rw [cycNext_rev_cycNext]
      exact dirCrossingSign_neg_right σ _ _ _ _
  rcases even_crossingSum σ hdisj with ⟨k, hk⟩
  dsimp only [linkingNumber]
  rw [hsum]
  omega

/-- Reversing the orientation of `P` negates the linking number of disjoint cycles. -/
theorem linkingNumber_reverse_left {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {P : OrientedCycle N m} {Q : OrientedCycle N n} (hdisj : DisjointCycles P Q) :
    linkingNumber σ P.reverse Q = - linkingNumber σ P Q := by
  rw [linkingNumber_symm, linkingNumber_reverse_right σ hdisj.symm, linkingNumber_symm]

end CyclesAndLinking

end Papers.arxiv_2301_02082
