module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Robin Simoens, Sjanne
   Zeijlemaker, "On the diameter and zero forcing number of some graph classes in the Johnson,
   Grassmann and Hamming association scheme", arXiv:2302.07757,
   https://arxiv.org/abs/2302.07757. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.GrassmannGraph
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Definitions for Graph Classes in the Johnson and Grassmann Schemes and Zero Forcing Variants

Canonical definitions and basic APIs for the graph families and zero forcing variants studied in
`arXiv:2302.07757` (*On the diameter and zero forcing number of some graph classes in the Johnson,
Grassmann and Hamming association scheme*):

1. **Generalized Johnson graphs**: `genJohnsonGraph n k S` on `{s : Finset (Fin n) // s.card = k}`
   with adjacency `(u.1 ∩ v.1).card ∈ S` for distinct `u ≠ v`, and specializations to Kneser
   (`S = {0}`) and Johnson (`S = {k - 1}`) graphs.
2. **Generalized Grassmann graphs**: `genGrassmannGraph F n k S` on
   `{W : Submodule F (Fin n → F) // Module.finrank F W = k}` with adjacency
   `Module.finrank F ↥(U.1 ⊓ W.1) ∈ S` for distinct `U ≠ W`, vertex count via `qBinom`, and
   specialization to the Grassmann graph (`S = {k - 1}`).
3. **Total and connected zero forcing numbers**: `IsTotalZeroForcingSet`,
   `totalZeroForcingNumber` ($Z_t(G)$), `IsConnectedZeroForcingSet`, and
   `connectedZeroForcingNumber` ($Z_c(G)$), together with the chain $Z(G) \le Z_t(G) \le Z_c(G)$.

For Hamming graphs $H(n, q)$ and maximum nullity $M^{\mathbb{F}}(G)$, we use the canonical upstream
definitions `SimpleGraph.uniformHammingGraph` (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`)
and `SimpleGraph.maxNullity` (`PaperLib.Combinatorics.LeakyForcing.NullityBound`).

## Main declarations

- `Papers.arxiv_2302_07757.genJohnsonGraph`, `genJohnsonGraph_adj`,
  `genJohnsonGraph_singleton_zero_eq_kneserGraph`,
  `genJohnsonGraph_singleton_pred_eq_johnsonGraph`, `card_genJohnsonGraph_vert`.
- `Papers.arxiv_2302_07757.genGrassmannGraph`, `genGrassmannGraph_adj`,
  `genGrassmannGraph_singleton_pred_eq_grassmannGraph`, `natCard_genGrassmannGraph_vert`,
  `card_genGrassmannGraph_vert`.
- `Papers.arxiv_2302_07757.IsTotalZeroForcingSet`, `totalZeroForcingNumber`,
  `IsConnectedZeroForcingSet`, `connectedZeroForcingNumber`,
  `zeroForcingNumber_le_totalZeroForcingNumber`,
  `totalZeroForcingNumber_le_connectedZeroForcingNumber`.

## Source correspondence

- `main.tex`, Section 2 (, lines 283–332).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_07757

open SimpleGraph

/-! ### 1. Generalized Johnson Graphs -/

section GeneralizedJohnson

/-- The **generalized Johnson graph** $J_S(n, k)$ on $k$-element subsets of `Fin n`, where two
distinct $k$-subsets are adjacent if and only if the cardinality of their intersection belongs to
`S`. -/
@[expose] def genJohnsonGraph (n k : ℕ) (S : Finset ℕ) :
    SimpleGraph {s : Finset (Fin n) // s.card = k} where
  Adj u v := u ≠ v ∧ (u.1 ∩ v.1).card ∈ S
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `genJohnsonGraph` adjacency. -/
lemma genJohnsonGraph_def (n k : ℕ) (S : Finset ℕ) :
    (genJohnsonGraph n k S).Adj = fun u v ↦ u ≠ v ∧ (u.1 ∩ v.1).card ∈ S := rfl

/-- Adjacency characterization in `genJohnsonGraph n k S`. -/
@[simp, grind =]
lemma genJohnsonGraph_adj {n k : ℕ} {S : Finset ℕ}
    (u v : {s : Finset (Fin n) // s.card = k}) :
    (genJohnsonGraph n k S).Adj u v ↔ u ≠ v ∧ (u.1 ∩ v.1).card ∈ S := Iff.rfl

/-- Decidability of adjacency in `genJohnsonGraph n k S`. -/
instance instDecidableRelGenJohnsonGraphAdj (n k : ℕ) (S : Finset ℕ) :
    DecidableRel (genJohnsonGraph n k S).Adj := fun u v ↦
  inferInstanceAs <| Decidable (u ≠ v ∧ (u.1 ∩ v.1).card ∈ S)

/-- The number of vertices of $J_S(n, k)$ is $\binom{n}{k}$. -/
theorem card_genJohnsonGraph_vert (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  simp

/-- For $S = \{0\}$, $J_{\{0\}}(n, k)$ equals the Kneser graph $K(n, k)$. -/
theorem genJohnsonGraph_singleton_zero_eq_kneserGraph (n k : ℕ) :
    genJohnsonGraph n k {0} = SimpleGraph.kneserGraph (Fin n) k := by
  ext u v
  simp [SimpleGraph.kneserGraph_adj, Finset.disjoint_iff_inter_eq_empty, Finset.card_eq_zero]

/-- For $k \ge 1$ and $S = \{k - 1\}$, $J_{\{k-1\}}(n, k)$ equals the Johnson graph $J(n, k)$. -/
theorem genJohnsonGraph_singleton_pred_eq_johnsonGraph (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    genJohnsonGraph n k {k - 1} = SimpleGraph.johnsonGraph (Fin n) k := by
  ext u v
  simp only [genJohnsonGraph_adj, Finset.mem_singleton, SimpleGraph.johnsonGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨fun heq ↦ ?_, by omega⟩⟩
  subst heq
  rw [Finset.inter_self, u.2] at h
  omega

end GeneralizedJohnson

/-! ### 2. Generalized Grassmann Graphs -/

section GeneralizedGrassmann

/-- The **generalized Grassmann graph** $J_{q,S}(n, k)$ over a field `F`, whose vertices are the
$k$-dimensional subspaces of `Fin n → F` and where two distinct $k$-subspaces are adjacent if and
only if the dimension of their intersection belongs to `S`. -/
@[expose] def genGrassmannGraph (F : Type*) [Field F] (n k : ℕ) (S : Finset ℕ) :
    SimpleGraph {W : Submodule F (Fin n → F) // Module.finrank F W = k} where
  Adj U W := U ≠ W ∧ Module.finrank F ↥(U.1 ⊓ W.1) ∈ S
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [inf_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `genGrassmannGraph` adjacency. -/
lemma genGrassmannGraph_def (F : Type*) [Field F] (n k : ℕ) (S : Finset ℕ) :
    (genGrassmannGraph F n k S).Adj =
      fun (U W : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) ↦
        U ≠ W ∧ Module.finrank F ↥(U.1 ⊓ W.1) ∈ S := rfl

/-- Adjacency characterization in `genGrassmannGraph F n k S`. -/
@[simp, grind =]
lemma genGrassmannGraph_adj {F : Type*} [Field F] {n k : ℕ} {S : Finset ℕ}
    (U W : {W : Submodule F (Fin n → F) // Module.finrank F W = k}) :
    (genGrassmannGraph F n k S).Adj U W ↔ U ≠ W ∧ Module.finrank F ↥(U.1 ⊓ W.1) ∈ S := Iff.rfl

/-- Over a finite field `F` of order `q = Nat.card F`, the number of vertices of $J_{q,S}(n, k)$
is the Gaussian binomial coefficient $\binom{n}{k}_q$. -/
theorem natCard_genGrassmannGraph_vert (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
      qBinom (Nat.card F) n k := by
  simpa [Module.finrank_fin_fun] using Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) k

/-- `Fintype.card` version of `natCard_genGrassmannGraph_vert`. -/
theorem card_genGrassmannGraph_vert (F : Type*) [Field F] [Fintype F] (n k : ℕ)
    [Fintype {W : Submodule F (Fin n → F) // Module.finrank F W = k}] :
    Fintype.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
      qBinom (Fintype.card F) n k := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact natCard_genGrassmannGraph_vert F n k

/-- For $k \ge 1$ and $S = \{k - 1\}$, `genGrassmannGraph F n k {k - 1}` equals
`SimpleGraph.grassmannGraph F (Fin n → F) k`. -/
theorem genGrassmannGraph_singleton_pred_eq_grassmannGraph (F : Type*) [Field F] (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    genGrassmannGraph F n k {k - 1} = SimpleGraph.grassmannGraph F (Fin n → F) k := by
  ext U W
  simp only [genGrassmannGraph_adj, Finset.mem_singleton, SimpleGraph.grassmannGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨fun heq ↦ ?_, by omega⟩⟩
  subst heq
  rw [inf_idem, U.2] at h
  omega

end GeneralizedGrassmann

/-! ### 3. Total and Connected Zero Forcing Numbers -/

section ZeroForcingVariants

variable {V : Type*}

/-- A subset `B : Set V` is a **total zero forcing set** of `G` if `B` is a zero forcing set and
the induced subgraph `G[B]` has no isolated vertices. -/
def IsTotalZeroForcingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsZeroForcingSet B ∧ ∀ v ∈ B, ∃ w ∈ B, G.Adj v w

/-- Definitional unfolding of `IsTotalZeroForcingSet`. -/
lemma isTotalZeroForcingSet_def (G : SimpleGraph V) (B : Set V) :
    IsTotalZeroForcingSet G B = (G.IsZeroForcingSet B ∧ ∀ v ∈ B, ∃ w ∈ B, G.Adj v w) := by rfl

/-- Membership characterization for `IsTotalZeroForcingSet`. -/
@[simp, grind =]
lemma isTotalZeroForcingSet_iff (G : SimpleGraph V) (B : Set V) :
    IsTotalZeroForcingSet G B ↔ G.IsZeroForcingSet B ∧ ∀ v ∈ B, ∃ w ∈ B, G.Adj v w := by rfl

/-- The **total zero forcing number** $Z_t(G)$: the minimum cardinality of a total zero forcing
set of `G`. -/
noncomputable def totalZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, IsTotalZeroForcingSet G B ∧ B.ncard = k}

/-- Definitional unfolding of `totalZeroForcingNumber`. -/
lemma totalZeroForcingNumber_def (G : SimpleGraph V) :
    totalZeroForcingNumber G =
      sInf {k : ℕ | ∃ B : Set V, IsTotalZeroForcingSet G B ∧ B.ncard = k} := by rfl

/-- A subset `B : Set V` is a **connected zero forcing set** of `G` if `B` is a zero forcing set
and the induced subgraph `G.induce B` is connected. -/
def IsConnectedZeroForcingSet (G : SimpleGraph V) (B : Set V) : Prop :=
  G.IsZeroForcingSet B ∧ (G.induce B).Connected

/-- Definitional unfolding of `IsConnectedZeroForcingSet`. -/
lemma isConnectedZeroForcingSet_def (G : SimpleGraph V) (B : Set V) :
    IsConnectedZeroForcingSet G B = (G.IsZeroForcingSet B ∧ (G.induce B).Connected) := by rfl

/-- Membership characterization for `IsConnectedZeroForcingSet`. -/
@[simp, grind =]
lemma isConnectedZeroForcingSet_iff (G : SimpleGraph V) (B : Set V) :
    IsConnectedZeroForcingSet G B ↔ G.IsZeroForcingSet B ∧ (G.induce B).Connected := by rfl

/-- The **connected zero forcing number** $Z_c(G)$: the minimum cardinality of a connected zero
forcing set of `G`. -/
noncomputable def connectedZeroForcingNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ B : Set V, IsConnectedZeroForcingSet G B ∧ B.ncard = k}

/-- Definitional unfolding of `connectedZeroForcingNumber`. -/
lemma connectedZeroForcingNumber_def (G : SimpleGraph V) :
    connectedZeroForcingNumber G =
      sInf {k : ℕ | ∃ B : Set V, IsConnectedZeroForcingSet G B ∧ B.ncard = k} := by rfl

/-- Upper bound `totalZeroForcingNumber G ≤ B.ncard` from any total zero forcing set `B`. -/
lemma totalZeroForcingNumber_le_of_isTotalZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : IsTotalZeroForcingSet G B) : totalZeroForcingNumber G ≤ B.ncard := by
  exact Nat.sInf_le ⟨B, hB, rfl⟩

/-- Upper bound `connectedZeroForcingNumber G ≤ B.ncard` from any connected zero forcing set `B`. -/
lemma connectedZeroForcingNumber_le_of_isConnectedZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : IsConnectedZeroForcingSet G B) : connectedZeroForcingNumber G ≤ B.ncard := by
  exact Nat.sInf_le ⟨B, hB, rfl⟩

/-- Every connected zero forcing set `B` with `2 ≤ B.ncard` is a total zero forcing set. -/
lemma IsConnectedZeroForcingSet.isTotalZeroForcingSet {G : SimpleGraph V} {B : Set V}
    (hB : IsConnectedZeroForcingSet G B) (hcard : 2 ≤ B.ncard) :
    IsTotalZeroForcingSet G B := by
  classical
  have hfin : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
  refine ⟨hB.1, fun v hv ↦ ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < B.ncard)
  let target : B := if v = x then ⟨y, hy⟩ else ⟨x, hx⟩
  have hne : (⟨v, hv⟩ : B) ≠ target := by
    dsimp only [target]
    split_ifs with hvx
    · intro h; exact hxy (hvx.symm.trans (congrArg Subtype.val h))
    · intro h; exact hvx (congrArg Subtype.val h)
  obtain ⟨p⟩ := hB.2 (⟨v, hv⟩ : B) target
  generalize htgt : target = w at p hne
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, Subtype.prop _, hadj⟩

/-- Whenever `G` has no isolated vertices, `Z(G) ≤ Z_t(G)`. -/
theorem zeroForcingNumber_le_totalZeroForcingNumber {G : SimpleGraph V}
    (hnoiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    G.zeroForcingNumber ≤ totalZeroForcingNumber G := by
  have huniv : IsTotalZeroForcingSet G Set.univ :=
    ⟨G.isZeroForcingSet_univ, fun v _ ↦ let ⟨w, hw⟩ := hnoiso v; ⟨w, Set.mem_univ w, hw⟩⟩
  obtain ⟨B, hB, hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ B : Set V, IsTotalZeroForcingSet G B ∧ B.ncard = k})
    ⟨Nat.card V, Set.univ, huniv, Set.ncard_univ V⟩
  rw [totalZeroForcingNumber_def, ← hcard]
  exact G.zeroForcingNumber_le_of_isZeroForcingSet hB.1

/-- Whenever `G` is connected and every connected zero forcing set has cardinality at least `2`,
`Z_t(G) ≤ Z_c(G)`. -/
theorem totalZeroForcingNumber_le_connectedZeroForcingNumber {G : SimpleGraph V}
    (hconn : G.Connected)
    (hge2 : ∀ B : Set V, IsConnectedZeroForcingSet G B → 2 ≤ B.ncard) :
    totalZeroForcingNumber G ≤ connectedZeroForcingNumber G := by
  have huniv : IsConnectedZeroForcingSet G Set.univ := by
    refine ⟨G.isZeroForcingSet_univ, ?_⟩
    let emb : G →g G.induce Set.univ :=
      { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩, map_rel' := fun h ↦ h }
    exact {
      preconnected := fun ⟨u, _⟩ ⟨v, _⟩ ↦
        let ⟨p⟩ := hconn u v
        ⟨p.map emb⟩
      nonempty := let ⟨v⟩ := hconn.nonempty; ⟨⟨v, Set.mem_univ v⟩⟩
    }
  obtain ⟨B, hB, hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ B : Set V, IsConnectedZeroForcingSet G B ∧ B.ncard = k})
    ⟨Nat.card V, Set.univ, huniv, Set.ncard_univ V⟩
  rw [connectedZeroForcingNumber_def, ← hcard]
  exact totalZeroForcingNumber_le_of_isTotalZeroForcingSet
    (hB.isTotalZeroForcingSet (hge2 B hB))

end ZeroForcingVariants

end Papers.arxiv_2302_07757
