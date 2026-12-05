module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.FinCases

/-!
# Digital Images, $c_u$-Adjacency, Connectedness, and Digital Continuity

This module formalizes Section 2.1 of Laurence Boxer, *Remarks on Fixed Point Assertions in
Digital Topology, 7* (`arXiv:2307.04969`), modeling digital images $(X, \kappa)$ on Mathlib's
`SimpleGraph` carrier.

## Main declarations

- `Papers.arxiv_2307_04969.AdjOrEq`: reflexive adjacency relation $x \leftrightarroweq_\kappa y$.
- `Papers.arxiv_2307_04969.cuGraph`: $c_u$-adjacency on $\mathbb{Z}^n$ (Definition 2.1).
- `Papers.arxiv_2307_04969.IsDigitalPath`,
  `Papers.arxiv_2307_04969.IsDigitalConnected`: $\kappa$-paths and $\kappa$-connectedness
  (Definitions 2.2 and 2.3).
- `Papers.arxiv_2307_04969.IsDigitallyContinuous`,
  `Papers.arxiv_2307_04969.isDigitallyContinuous_iff`: $(\kappa, \lambda)$-continuity and its
  characterization via $x \leftrightarrow_\kappa y \implies f(x) \leftrightarroweq_\lambda f(y)$
  (Definition 2.4 and Theorem 2.5).
- `Papers.arxiv_2307_04969.IsDigitalPath.interval_continuous`,
  `Papers.arxiv_2307_04969.exists_isDigitalPath_of_interval_continuous`: correspondence between
  $\kappa$-paths and $(c_1, \kappa)$-continuous functions on $[0, n]_{\mathbb{Z}}$ (Remark 2.6).
- `Papers.arxiv_2307_04969.digitalContSet`, `Papers.arxiv_2307_04969.digitalFixedPoints`,
  `Papers.arxiv_2307_04969.coordProj`: $C(X, \kappa)$, $\mathrm{Fix}(f)$, and coordinate
  projections.

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Section 2.1):
  - Lines 170–179: `AdjOrEq` ($x \leftrightarrow_\kappa y$ and $x \leftrightarroweq_\kappa y$).
  - Definition 2.1 (lines 182–191): `cuGraph` ($c_u$-adjacency on $\mathbb{Z}^n$).
  - Definition 2.2 (`\label{path}`, lines 193–203): `IsDigitalPath`,
    `exists_isDigitalPath_iff_reachable`.
  - Definition 2.3 (lines 205–211): `IsDigitalConnected`, `isDigitalConnected_iff_connected`.
  - Definition 2.4 (lines 213–223) and Theorem 2.5 (lines 225–232): `IsDigitallyContinuous`,
    `isDigitallyContinuous_iff`.
  - Remark 2.6 (lines 234–241): `IsDigitalPath.interval_continuous`,
    `exists_isDigitalPath_of_interval_continuous`.
  - Lines 254–268: `digitalContSet`, `digitalFixedPoints`, `coordProj`.

## Formalization Notes

None in Section 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section Adjacency

variable {X : Type*} (G : SimpleGraph X)

/-- Reflexive adjacency $x \leftrightarroweq_\kappa y$ in a digital image $(X, \kappa)$, meaning
either $x$ and $y$ are $\kappa$-adjacent or $x = y$. -/
def AdjOrEq (x y : X) : Prop :=
  G.Adj x y ∨ x = y

/-- Definitional unfolding of `AdjOrEq`. -/
lemma adjOrEq_def (x y : X) : AdjOrEq G x y = (G.Adj x y ∨ x = y) := rfl

/-- `AdjOrEq` is reflexive. -/
@[simp]
lemma adjOrEq_refl (x : X) : AdjOrEq G x x := Or.inr rfl

/-- `AdjOrEq` is symmetric. -/
lemma AdjOrEq.symm {x y : X} (h : AdjOrEq G x y) : AdjOrEq G y x :=
  h.elim (fun hadj ↦ Or.inl hadj.symm) (fun heq ↦ Or.inr heq.symm)

/-- Adjacency implies reflexive adjacency. -/
lemma AdjOrEq.of_adj {x y : X} (h : G.Adj x y) : AdjOrEq G x y := Or.inl h

end Adjacency

section CuAdjacency

/-- The $c_u$-adjacency graph on $\mathbb{Z}^n$ (Definition 2.1): distinct points
$x, y \in \mathbb{Z}^n$ are $c_u$-adjacent iff for at most $u$ indices $i$ we have
$|x_i - y_i| = 1$, and for every index $j$ with $|x_j - y_j| \ne 1$ we have $x_j = y_j$. -/
def cuGraph (n u : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj x y :=
    x ≠ y ∧
      (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
      ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j
  symm := ⟨fun x y h ↦ by
    refine ⟨h.1.symm, ?_, ?_⟩
    · have hset :
          (Finset.univ.filter fun i : Fin n ↦ |y i - x i| = 1) =
            (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1) := by
        ext i
        simp [abs_sub_comm]
      rw [hset]
      exact h.2.1
    · intro j hj
      rw [abs_sub_comm] at hj
      exact (h.2.2 j hj).symm⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

/-- Definitional characterization of `cuGraph` adjacency. -/
lemma cuGraph_adj_iff (n u : ℕ) (x y : Fin n → ℤ) :
    (cuGraph n u).Adj x y ↔
      x ≠ y ∧
      (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
      ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j := Iff.rfl

/-- Every coordinate difference of $c_u$-adjacent points in $\mathbb{Z}^n$ is at most $1$. -/
lemma abs_sub_le_one_of_cuGraph_adj {n u : ℕ} {x y : Fin n → ℤ}
    (hadj : (cuGraph n u).Adj x y) (i : Fin n) : |x i - y i| ≤ 1 := by
  rw [cuGraph_adj_iff] at hadj
  by_cases hi : |x i - y i| = 1
  · exact le_of_eq hi
  · have hEq := hadj.2.2 i hi
    simp [hEq]

/-- Equivalent characterization of $c_u$-adjacency via $|x_i - y_i| \le 1$ on all coordinates
and at most $u$ coordinates differing by $1$. -/
lemma cuGraph_adj_iff_abs_le_one (n u : ℕ) (x y : Fin n → ℤ) :
    (cuGraph n u).Adj x y ↔
      x ≠ y ∧
      (∀ i : Fin n, |x i - y i| ≤ 1) ∧
      (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u := by
  rw [cuGraph_adj_iff]
  refine ⟨fun h ↦ ⟨h.1, abs_sub_le_one_of_cuGraph_adj h, h.2.1⟩, fun ⟨hne, hle, hcard⟩ ↦ ?_⟩
  refine ⟨hne, hcard, fun j hj ↦ ?_⟩
  have h1 := hle j
  have hnn : 0 ≤ |x j - y j| := abs_nonneg _
  have h0 : |x j - y j| = 0 := by omega
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- Monotonicity of $c_u$-adjacency in the parameter $u$. -/
lemma cuGraph_le_of_le {n u v : ℕ} (huv : u ≤ v) : cuGraph n u ≤ cuGraph n v := by
  intro x y h
  rw [cuGraph_adj_iff] at h ⊢
  exact ⟨h.1, h.2.1.trans huv, h.2.2⟩

/-- In $\mathbb{Z}^1$, $c_1$-adjacency holds iff $|x_0 - y_0| = 1$. -/
lemma cuGraph_one_one_adj_iff (x y : Fin 1 → ℤ) :
    (cuGraph 1 1).Adj x y ↔ |x 0 - y 0| = 1 := by
  rw [cuGraph_adj_iff_abs_le_one]
  refine ⟨fun ⟨hne, hle, _⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have h0 : x 0 ≠ y 0 := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
    have hle0 := hle 0
    have hnn : 0 ≤ |x 0 - y 0| := abs_nonneg _
    have hpos : |x 0 - y 0| ≠ 0 := fun h ↦ h0 (sub_eq_zero.mp (abs_eq_zero.mp h))
    omega
  · refine ⟨fun h ↦ by simp [h] at h1, fun i ↦ ?_, ?_⟩
    · fin_cases i; exact le_of_eq h1
    · exact (Finset.card_le_univ _).trans (by simp)

end CuAdjacency

section PathsAndConnectedness

variable {X : Type*} (G : SimpleGraph X)

/-- A $\kappa$-path in $(X, \kappa)$ from $x$ to $y$ of length $n$ (Definition 2.2): a sequence
$x_0, x_1, \ldots, x_n \in X$ with $x_0 = x$, $x_n = y$, and $x_i \leftrightarrow_\kappa x_{i+1}$
for all $0 \le i < n$. -/
def IsDigitalPath (x y : X) (n : ℕ) (p : Fin (n + 1) → X) : Prop :=
  p 0 = x ∧ p (Fin.last n) = y ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

/-- Definitional unfolding of `IsDigitalPath`. -/
lemma isDigitalPath_def (x y : X) (n : ℕ) (p : Fin (n + 1) → X) :
    IsDigitalPath G x y n p =
      (p 0 = x ∧ p (Fin.last n) = y ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) := rfl

/-- Reversing a $\kappa$-path of length $n$ yields a $\kappa$-path from $y$ to $x$. -/
lemma IsDigitalPath.reverse {x y : X} {n : ℕ} {p : Fin (n + 1) → X}
    (hp : IsDigitalPath G x y n p) :
    IsDigitalPath G y x n (fun i ↦ p i.rev) := by
  refine ⟨by simpa using hp.2.1, by simpa using hp.1, fun i ↦ ?_⟩
  have hadj := hp.2.2 i.rev
  have h1 : i.rev.castSucc = i.succ.rev := by ext; simp
  have h2 : i.rev.succ = i.castSucc.rev := by ext; simp; have := i.2; omega
  rw [h1, h2] at hadj
  exact hadj.symm

/-- Conversion of a `SimpleGraph.Walk` of length $n$ into a `IsDigitalPath`. -/
lemma isDigitalPath_of_walk {x y : X} (w : G.Walk x y) :
    IsDigitalPath G x y w.length (fun i ↦ w.getVert i.1) := by
  refine ⟨by simp, by simp, fun i ↦ w.adj_getVert_succ i.2⟩

/-- Conversion of a `IsDigitalPath` of length $n$ into a `SimpleGraph.Walk` of length $n$. -/
def walkOfDigitalPath {x y : X} :
    ∀ {n : ℕ} {p : Fin (n + 1) → X}, IsDigitalPath G x y n p → G.Walk x y
  | 0, p, hp => by
      have hxy : x = y := hp.1.symm.trans hp.2.1
      subst hxy
      exact SimpleGraph.Walk.nil
  | n + 1, p, hp => by
      have h0 : G.Adj x (p 1) := by
        simpa [hp.1] using hp.2.2 0
      have htail : IsDigitalPath G (p 1) y n (fun i ↦ p i.succ) := by
        refine ⟨rfl, hp.2.1, fun i ↦ ?_⟩
        simpa using hp.2.2 i.succ
      exact SimpleGraph.Walk.cons h0 (walkOfDigitalPath htail)

/-- Length of `walkOfDigitalPath` equals $n$. -/
lemma walkOfDigitalPath_length {x y : X} :
    ∀ {n : ℕ} {p : Fin (n + 1) → X} (hp : IsDigitalPath G x y n p),
      (walkOfDigitalPath G hp).length = n
  | 0, p, hp => by
      have hxy : x = y := hp.1.symm.trans hp.2.1
      subst hxy
      rfl
  | n + 1, p, hp => by
      simp only [walkOfDigitalPath, SimpleGraph.Walk.length_cons]
      exact congrArg (· + 1) (walkOfDigitalPath_length _)

/-- Existence of a $\kappa$-path from $x$ to $y$ is equivalent to `G.Reachable x y`. -/
lemma exists_isDigitalPath_iff_reachable (x y : X) :
    (∃ (n : ℕ) (p : Fin (n + 1) → X), IsDigitalPath G x y n p) ↔ G.Reachable x y := by
  refine ⟨fun ⟨_, _, hp⟩ ↦ ⟨walkOfDigitalPath G hp⟩,
    fun ⟨w⟩ ↦ ⟨w.length, _, isDigitalPath_of_walk G w⟩⟩

/-- A digital image $(X, \kappa)$ is $\kappa$-connected (Definition 2.3) if for all $x, y \in X$
there is a $\kappa$-path in $X$ from $x$ to $y$. -/
def IsDigitalConnected : Prop :=
  ∀ x y : X, ∃ (n : ℕ) (p : Fin (n + 1) → X), IsDigitalPath G x y n p

/-- Definitional unfolding of `IsDigitalConnected`. -/
lemma isDigitalConnected_def :
    IsDigitalConnected G =
      (∀ x y : X, ∃ (n : ℕ) (p : Fin (n + 1) → X), IsDigitalPath G x y n p) := rfl

/-- On a nonempty digital image, `IsDigitalConnected G` is equivalent to `G.Connected`. -/
lemma isDigitalConnected_iff_connected [Nonempty X] :
    IsDigitalConnected G ↔ G.Connected := by
  refine ⟨fun h ↦ ⟨fun x y ↦ (exists_isDigitalPath_iff_reachable G x y).mp (h x y)⟩,
    fun h x y ↦ (exists_isDigitalPath_iff_reachable G x y).mpr (h x y)⟩

end PathsAndConnectedness

section Continuity

variable {X Y : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)

/-- A function $f : X \to Y$ between digital images $(X, \kappa)$ and $(Y, \lambda)$ is
$(\kappa, \lambda)$-continuous (Definition 2.4) if for every $\kappa$-connected subset $X'$ of $X$,
the image $f(X')$ is a $\lambda$-connected subset of $Y$. -/
def IsDigitallyContinuous (f : X → Y) : Prop :=
  ∀ X' : Set X, IsDigitalConnected (G.induce X') → IsDigitalConnected (H.induce (f '' X'))

/-- Definitional unfolding of `IsDigitallyContinuous`. -/
lemma isDigitallyContinuous_def (f : X → Y) :
    IsDigitallyContinuous G H f =
      (∀ X' : Set X, IsDigitalConnected (G.induce X') → IsDigitalConnected (H.induce (f '' X'))) :=
  rfl

/-- Theorem 2.5 (`\cite{Bx99}`): A function $f : X \to Y$ between digital images $(X, \kappa)$
and $(Y, \lambda)$ is $(\kappa, \lambda)$-continuous if and only if for every $x, y \in X$,
$x \leftrightarrow_\kappa y$ implies $f(x) \leftrightarroweq_\lambda f(y)$. -/
theorem isDigitallyContinuous_iff (f : X → Y) :
    IsDigitallyContinuous G H f ↔ ∀ x y : X, G.Adj x y → AdjOrEq H (f x) (f y) := by
  refine ⟨fun hcont x y hadj ↦ ?_, fun hadj X' hconn y₁ y₂ ↦ ?_⟩
  · have hconn : IsDigitalConnected (G.induce ({x, y} : Set X)) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨0, fun _ ↦ ⟨_, by simp⟩, rfl, rfl, fun i ↦ Fin.elim0 i⟩
      · refine ⟨1, fun i ↦ if i = 0 then ⟨_, by simp⟩ else ⟨_, by simp⟩, rfl, rfl, fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0]
        simpa [SimpleGraph.comap_adj] using hadj
      · refine ⟨1, fun i ↦ if i = 0 then ⟨_, by simp⟩ else ⟨_, by simp⟩, rfl, rfl, fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0]
        simpa [SimpleGraph.comap_adj] using hadj.symm
      · exact ⟨0, fun _ ↦ ⟨_, by simp⟩, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    have himg := hcont ({x, y} : Set X) hconn
      ⟨f x, ⟨x, by simp, rfl⟩⟩ ⟨f y, ⟨y, by simp, rfl⟩⟩
    obtain ⟨n, p, hp0, hpn, hstep⟩ := himg
    have hreach : (H.induce (f '' ({x, y} : Set X))).Reachable
        ⟨f x, ⟨x, by simp, rfl⟩⟩ ⟨f y, ⟨y, by simp, rfl⟩⟩ :=
      (exists_isDigitalPath_iff_reachable _ _ _).mp ⟨n, p, hp0, hpn, hstep⟩
    generalize htarget :
      (⟨f y, ⟨y, by simp, rfl⟩⟩ : f '' ({x, y} : Set X)) = target at hreach
    obtain ⟨w⟩ := hreach
    cases w with
    | nil =>
      have : f x = f y := by
        have := congrArg Subtype.val htarget
        simpa using this.symm
      exact Or.inr this
    | @cons _ v _ huv w' =>
      have hv : v.1 = f x ∨ v.1 = f y := by
        obtain ⟨a, ha, hva⟩ := v.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        exact ha.imp (fun h ↦ by simp [← hva, h]) (fun h ↦ by simp [← hva, h])
      rcases hv with hvx | hvy
      · exfalso
        have : (⟨f x, ⟨x, by simp, rfl⟩⟩ : f '' ({x, y} : Set X)) = v :=
          Subtype.ext (by simp [hvx])
        exact huv.ne this
      · refine Or.inl ?_
        simpa [hvy] using huv
  · obtain ⟨x₁, hx₁, hy₁⟩ := y₁.2
    obtain ⟨x₂, hx₂, hy₂⟩ := y₂.2
    obtain ⟨n, p, hp0, hpn, hstep⟩ := hconn ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    have hfp : ∀ i : Fin n,
        AdjOrEq (H.induce (f '' X'))
          ⟨f (p i.castSucc).1, ⟨(p i.castSucc).1, (p i.castSucc).2, rfl⟩⟩
          ⟨f (p i.succ).1, ⟨(p i.succ).1, (p i.succ).2, rfl⟩⟩ := by
      intro i
      rcases hadj (p i.castSucc).1 (p i.succ).1 (hstep i) with h | h
      · exact Or.inl h
      · exact Or.inr (Subtype.ext h)
    have hreach : (H.induce (f '' X')).Reachable
        ⟨f x₁, ⟨x₁, hx₁, rfl⟩⟩ ⟨f x₂, ⟨x₂, hx₂, rfl⟩⟩ := by
      have hp0' : (p 0).1 = x₁ := congrArg Subtype.val hp0
      have hpn' : (p (Fin.last n)).1 = x₂ := congrArg Subtype.val hpn
      have hind : ∀ k : ℕ, (hk : k ≤ n) →
          (H.induce (f '' X')).Reachable
            ⟨f (p 0).1, ⟨(p 0).1, (p 0).2, rfl⟩⟩
            ⟨f (p ⟨k, Nat.lt_succ_of_le hk⟩).1,
              ⟨(p ⟨k, Nat.lt_succ_of_le hk⟩).1, (p ⟨k, Nat.lt_succ_of_le hk⟩).2, rfl⟩⟩ := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk
          have hk' : k ≤ n := Nat.le_of_succ_le hk
          have hprev := ih hk'
          have hst := hfp ⟨k, Nat.lt_of_succ_le hk⟩
          rcases hst with h | h
          · exact hprev.trans h.reachable
          · exact h.symm ▸ hprev
      have h0n := hind n le_rfl
      have hplast : (p ⟨n, Nat.lt_succ_of_le le_rfl⟩).1 = x₂ := hpn'
      simp only [hp0', hplast] at h0n
      exact h0n
    have hy₁' : y₁ = ⟨f x₁, ⟨x₁, hx₁, rfl⟩⟩ := Subtype.ext hy₁.symm
    have hy₂' : y₂ = ⟨f x₂, ⟨x₂, hx₂, rfl⟩⟩ := Subtype.ext hy₂.symm
    rw [hy₁', hy₂']
    exact (exists_isDigitalPath_iff_reachable _ _ _).mpr hreach

/-- Identity map is digitally continuous. -/
lemma isDigitallyContinuous_id : IsDigitallyContinuous G G id :=
  (isDigitallyContinuous_iff G G id).mpr fun _ _ h ↦ Or.inl h

/-- Constant maps are digitally continuous. -/
lemma isDigitallyContinuous_const (c : Y) : IsDigitallyContinuous G H (fun _ ↦ c) :=
  (isDigitallyContinuous_iff G H _).mpr fun _ _ _ ↦ Or.inr rfl

/-- Composition of digitally continuous functions is digitally continuous. -/
lemma IsDigitallyContinuous.comp {Z : Type*} {K : SimpleGraph Z} {g : Y → Z} {f : X → Y}
    (hg : IsDigitallyContinuous H K g) (hf : IsDigitallyContinuous G H f) :
    IsDigitallyContinuous G K (g ∘ f) := by
  rw [isDigitallyContinuous_iff] at hg hf ⊢
  intro x y hadj
  rcases hf x y hadj with h | h
  · exact hg _ _ h
  · exact Or.inr (congrArg g h)

/-- Remark 2.6 (forward direction): Every $\kappa$-path $x_0, \ldots, x_n \in X$ defines a
$(c_1, \kappa)$-continuous function $f : [0, n]_{\mathbb{Z}} \to X$ via $f(i) = x_i$. -/
theorem IsDigitalPath.interval_continuous {x y : X} {n : ℕ} {p : Fin (n + 1) → X}
    (hp : IsDigitalPath G x y n p) :
    IsDigitallyContinuous ((cuGraph 1 1).induce (Set.Icc (0 : Fin 1 → ℤ) (fun _ ↦ (n : ℤ)))) G
      (fun i ↦ p ⟨i.1 0 |>.toNat, by
        have h0 : (0 : ℤ) ≤ i.1 0 := i.2.1 0
        have hn : i.1 0 ≤ (n : ℤ) := i.2.2 0
        omega⟩) := by
  rw [isDigitallyContinuous_iff]
  intro a b hab
  have ha0 : (0 : ℤ) ≤ a.1 0 := a.2.1 0
  have han : a.1 0 ≤ (n : ℤ) := a.2.2 0
  have hb0 : (0 : ℤ) ≤ b.1 0 := b.2.1 0
  have hbn : b.1 0 ≤ (n : ℤ) := b.2.2 0
  have hab1 : |a.1 0 - b.1 0| = 1 := (cuGraph_one_one_adj_iff a.1 b.1).mp hab
  rcases eq_or_eq_neg_of_abs_eq hab1 with h | h
  · have hk : (b.1 0).toNat < n := by omega
    have hidx1 : (a.1 0).toNat = (b.1 0).toNat + 1 := by omega
    have hadj := (hp.2.2 ⟨(b.1 0).toNat, hk⟩).symm
    have hfin1 : (⟨(a.1 0).toNat, by omega⟩ : Fin (n + 1)) =
        (⟨(b.1 0).toNat, hk⟩ : Fin n).succ := by ext; simp [hidx1]
    have hfin2 : (⟨(b.1 0).toNat, by omega⟩ : Fin (n + 1)) =
        (⟨(b.1 0).toNat, hk⟩ : Fin n).castSucc := by ext; simp
    rw [hfin1, hfin2]
    exact Or.inl hadj
  · have hk : (a.1 0).toNat < n := by omega
    have hidx1 : (b.1 0).toNat = (a.1 0).toNat + 1 := by omega
    have hadj := hp.2.2 ⟨(a.1 0).toNat, hk⟩
    have hfin1 : (⟨(a.1 0).toNat, by omega⟩ : Fin (n + 1)) =
        (⟨(a.1 0).toNat, hk⟩ : Fin n).castSucc := by ext; simp
    have hfin2 : (⟨(b.1 0).toNat, by omega⟩ : Fin (n + 1)) =
        (⟨(a.1 0).toNat, hk⟩ : Fin n).succ := by ext; simp [hidx1]
    rw [hfin1, hfin2]
    exact Or.inl hadj

/-- Remark 2.6 (converse): Any $(c_1, \kappa)$-continuous function
$f : [0, n]_{\mathbb{Z}} \to X$ induces a $\kappa$-path from $f(0)$ to $f(n)$. -/
theorem exists_isDigitalPath_of_interval_continuous (n : ℕ)
    (f : Set.Icc (0 : Fin 1 → ℤ) (fun _ ↦ (n : ℤ)) → X)
    (hf : IsDigitallyContinuous
      ((cuGraph 1 1).induce (Set.Icc (0 : Fin 1 → ℤ) (fun _ ↦ (n : ℤ)))) G f) :
    ∃ (m : ℕ) (q : Fin (m + 1) → X),
      IsDigitalPath G
        (f ⟨0, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩)
        (f ⟨fun _ ↦ (n : ℤ), ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩⟩) m q := by
  rw [isDigitallyContinuous_iff] at hf
  rw [exists_isDigitalPath_iff_reachable]
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      G.Reachable
        (f ⟨0, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩⟩)
        (f ⟨fun _ ↦ (k : ℤ),
          ⟨fun _ ↦ Int.natCast_nonneg k, fun _ ↦ Int.ofNat_le.mpr hk⟩⟩) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      let a : Set.Icc (0 : Fin 1 → ℤ) (fun _ ↦ (n : ℤ)) :=
        ⟨fun _ ↦ (k : ℤ), ⟨fun _ ↦ Int.natCast_nonneg k, fun _ ↦ Int.ofNat_le.mpr hk'⟩⟩
      let b : Set.Icc (0 : Fin 1 → ℤ) (fun _ ↦ (n : ℤ)) :=
        ⟨fun _ ↦ ((k + 1 : ℕ) : ℤ),
          ⟨fun _ ↦ Int.natCast_nonneg (k + 1), fun _ ↦ Int.ofNat_le.mpr hk⟩⟩
      have hab : ((cuGraph 1 1).induce _).Adj a b := by
        rw [SimpleGraph.comap_adj, cuGraph_one_one_adj_iff]
        have hdiff : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 := by push_cast; omega
        change |(k : ℤ) - ((k + 1 : ℕ) : ℤ)| = 1
        rw [hdiff]
        decide
      rcases hf a b hab with h | h
      · exact (ih hk').trans h.reachable
      · exact h ▸ ih hk'
  exact hind n le_rfl

/-- The set $C(X, \kappa)$ of $\kappa$-continuous self-maps $f : X \to X$. -/
def digitalContSet (G : SimpleGraph X) : Set (X → X) :=
  {f : X → X | IsDigitallyContinuous G G f}

/-- The set $\mathrm{Fix}(f) = \{x \in X \mid f(x) = x\}$ of fixed points of $f : X \to X$. -/
def digitalFixedPoints (f : X → X) : Set X :=
  Function.fixedPoints f

/-- Projection to the $j$-th coordinate $p_j : \prod_{i} X_i \to X_j$. -/
def coordProj {ι : Type*} {Z : ι → Type*} (j : ι) (x : ∀ i, Z i) : Z j :=
  x j

/-- Unfolding of `digitalContSet`. -/
lemma mem_digitalContSet_iff (G : SimpleGraph X) (f : X → X) :
    f ∈ digitalContSet G ↔ IsDigitallyContinuous G G f := Iff.rfl

/-- Unfolding of `digitalFixedPoints`. -/
@[simp]
lemma mem_digitalFixedPoints_iff (f : X → X) (x : X) :
    x ∈ digitalFixedPoints f ↔ f x = x := Iff.rfl

/-- Unfolding of `coordProj`. -/
@[simp]
lemma coordProj_apply {ι : Type*} {Z : ι → Type*} (j : ι) (x : ∀ i, Z i) :
    coordProj j x = x j := rfl

end Continuity

end Papers.arxiv_2307_04969
