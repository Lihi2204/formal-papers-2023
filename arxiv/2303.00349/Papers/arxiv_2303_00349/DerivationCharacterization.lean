module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, Zeren Zheng, "Derivations and
   Hochschild cohomology of zigzag algebras", arXiv:2303.00349v1,
   https://arxiv.org/abs/2303.00349. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_00349.BasisAndStructure
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Characterization and Dimension of Derivations of Zigzag Algebras

Section 3 and the connected derivation dimension formula of Yanbo Li and Zeren Zheng,
*"Derivations and Hochschild cohomology of zigzag algebras"* (`arXiv:2303.00349v1`), on
`TauCeti.derivationLieAlgebra K (zigzagAlgebra K G)`.

## Main declarations

- `derivation_vertexIdem_eq_add`, `vertexIdem_mul_derivation_vertexIdem_mul_self`,
  `vertexCoord_derivation_vertexIdem`, `cycleCoord_derivation_vertexIdem`,
  `derivation_vertexIdem_eq_sum_neighborFinset`, `arrowCoord_derivation_vertexIdem_add_eq_zero`,
  `derivation_arrowGen_eq`, `derivation_cycleGen_eq`: Peirce equations on generators.
- `mem_derivationLieAlgebra_zigzagAlgebra_iff`, `exists_derivation_coeffs_iff`: iff
  characterization of derivations of $Z(\Gamma)$ on connected graphs with $|V| \ge 2$.
- `exists_derivation_fin1_not_zero_on_cycle`, `exists_linearMap_fin1_not_derivation`,
  `exists_derivation_fin1_zmod2_eq_vertexIdem`: single-vertex (`Fin 1`) boundary behavior.
- `cycleWeight`, `derivationEquivParamSpace`, `derivationBasis`,
  `finrank_derivationLieAlgebra_zigzagAlgebra`: global cycle weight, parameter isomorphism, free
  $K$-basis, and dimension formula $\dim_K \mathrm{Der}(Z(\Gamma)) = 3 |E(\Gamma)| + 1$.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2303.00349v1`), proved under
standard Lean axioms: Peirce equations (3.1)–(3.8) (`main.tex:214-233`) in
`derivation_vertexIdem_eq_add`–`derivation_cycleGen_eq`, and Lemma 3.1 (`\label{3.1}`,
`main.tex:198-212, 236-237`) in `mem_derivationLieAlgebra_zigzagAlgebra_iff`,
`exists_derivation_coeffs_iff`, `cycleWeight`, `derivationEquivParamSpace`, `derivationBasis`,
and `finrank_derivationLieAlgebra_zigzagAlgebra`.

## Formalization Notes

1. Lemma 3.1 (`main.tex:198-212`) requires $|\Gamma_0| \ge 2$ (`[Nontrivial V]`): on `(⊥ :
   SimpleGraph (Fin 1))`, $e^0 \mapsto 0, c^0 \mapsto c^0$ is a $\mathbb{Q}$-derivation
   (`exists_derivation_fin1_not_zero_on_cycle`), while $e^0 \mapsto 0, c^0 \mapsto e^0$ is not a
   $\mathbb{Q}$-derivation (`exists_linearMap_fin1_not_derivation`) yet is a `ZMod 2`
   derivation with $D(c^0) = e^0 \notin K c^0$ (`exists_derivation_fin1_zmod2_eq_vertexIdem`).
2. In `main.tex:228, 230`, display (3.7) writes $t^i_{ji} c^i$ for $t^i_{ji} c^j$
   (`derivation_arrowGen_eq_left_decomp`), and (3.8) writes $t^i_{ji} c^i$ for $t^j_{ji} c^i$
   (`derivation_arrowGen_eq_right_decomp`); statement (2) is unaffected.
-/

public section

namespace Papers.arxiv_2303_00349

open TauCeti

section PeirceEquationsFinite

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)

private theorem mul_mid_assoc (a b c d : zigzagAlgebra K G) :
    a * (b * c) * d = (a * b) * (c * d) := by simp only [mul_assoc]

/-- Leibniz identity on $e^i = e^i e^i$: $\Theta(e^i) = \Theta(e^i) e^i + e^i \Theta(e^i)$. -/
theorem derivation_vertexIdem_eq_add {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (i : V) : Θ (vertexIdem K G i) =
      Θ (vertexIdem K G i) * vertexIdem K G i + vertexIdem K G i * Θ (vertexIdem K G i) := by
  have h := mem_derivationLieAlgebra.mp hΘ (vertexIdem K G i) (vertexIdem K G i)
  rwa [vertexIdem_mul_self] at h

/-- Diagonal Peirce corner vanishing $e^i \Theta(e^i) e^i = 0$ over any commutative ring $K$. -/
theorem vertexIdem_mul_derivation_vertexIdem_mul_self {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (i : V) :
    vertexIdem K G i * Θ (vertexIdem K G i) * vertexIdem K G i = 0 := by
  have h := congrArg (fun x ↦ vertexIdem K G i * x * vertexIdem K G i)
    (derivation_vertexIdem_eq_add K G hΘ i)
  rw [mul_add, add_mul, mul_mid_assoc, vertexIdem_mul_self,
    ← mul_assoc (vertexIdem K G i) (vertexIdem K G i), vertexIdem_mul_self] at h
  exact left_eq_add.mp h
private theorem vertexIdem_mul_derivation_vertexIdem_mul {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (r i : V) :
    vertexIdem K G r * Θ (vertexIdem K G i) * vertexIdem K G r = 0 := by
  rcases eq_or_ne r i with rfl | hri
  · exact vertexIdem_mul_derivation_vertexIdem_mul_self K G hΘ r
  · rw [derivation_vertexIdem_eq_add K G hΘ i, mul_add, add_mul, mul_mid_assoc,
      vertexIdem_mul_of_ne K G hri.symm, mul_zero, zero_add,
      ← mul_assoc (vertexIdem K G r) (vertexIdem K G i), vertexIdem_mul_of_ne K G hri,
      zero_mul, zero_mul]

/-- Every vertex-idempotent coordinate of $\Theta(e^i)$ vanishes. -/
theorem vertexCoord_derivation_vertexIdem {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (r i : V) :
    vertexCoord K G r (Θ (vertexIdem K G i)) = 0 := by
  have h := vertexIdem_mul_derivation_vertexIdem_mul K G hΘ r i
  rw [vertexIdem_mul_mul_self] at h; simpa using congrArg (vertexCoord K G r) h

/-- Every cycle coordinate of $\Theta(e^i)$ vanishes. -/
theorem cycleCoord_derivation_vertexIdem {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (r i : V) :
    cycleCoord K G r (Θ (vertexIdem K G i)) = 0 := by
  have h := vertexIdem_mul_derivation_vertexIdem_mul K G hΘ r i
  rw [vertexIdem_mul_mul_self] at h; simpa using congrArg (cycleCoord K G r) h

/-- Every arrow coordinate of $\Theta(e^i)$ on an edge not incident to $i$ vanishes. -/
theorem arrowCoord_derivation_vertexIdem_of_ne {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {m n i : V} (h : G.Adj m n)
    (hm : m ≠ i) (hn : n ≠ i) : arrowCoord K G h (Θ (vertexIdem K G i)) = 0 := by
  have hmul : vertexIdem K G m * Θ (vertexIdem K G i) * vertexIdem K G n = 0 := by
    rw [derivation_vertexIdem_eq_add K G hΘ i, mul_add, add_mul, mul_mid_assoc,
      vertexIdem_mul_of_ne K G hn.symm, mul_zero, zero_add,
      ← mul_assoc (vertexIdem K G m) (vertexIdem K G i), vertexIdem_mul_of_ne K G hm,
      zero_mul, zero_mul]
  rw [vertexIdem_mul_mul_of_adj K G h] at hmul; simpa using congrArg (arrowCoord K G h) hmul

/-- Orthogonality $e^i e^j = 0$ ($i \ne j$) yields $\Theta(e^i) e^j + e^i \Theta(e^j) = 0$. -/
theorem derivation_vertexIdem_mul_add_mul_eq_zero {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (hne : i ≠ j) :
    Θ (vertexIdem K G i) * vertexIdem K G j + vertexIdem K G i * Θ (vertexIdem K G j) = 0 := by
  have h := mem_derivationLieAlgebra.mp hΘ (vertexIdem K G i) (vertexIdem K G j)
  rw [vertexIdem_mul_of_ne K G hne, map_zero] at h; exact h.symm

/-- Skew-symmetry $t^i_{ij} + t^j_{ij} = 0$ of vertex-derivation arrow coordinates. -/
theorem arrowCoord_derivation_vertexIdem_add_eq_zero {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    arrowCoord K G h (Θ (vertexIdem K G i)) + arrowCoord K G h (Θ (vertexIdem K G j)) = 0 := by
  have horth := congrArg (fun x ↦ vertexIdem K G i * x * vertexIdem K G j)
    (derivation_vertexIdem_mul_add_mul_eq_zero K G hΘ h.ne)
  simp only [mul_zero, zero_mul, mul_add, add_mul] at horth
  rw [mul_mid_assoc, vertexIdem_mul_self, vertexIdem_mul_mul_of_adj K G h,
    ← mul_assoc (vertexIdem K G i) (vertexIdem K G i), vertexIdem_mul_self,
    vertexIdem_mul_mul_of_adj K G h, ← add_smul] at horth
  simpa using congrArg (arrowCoord K G h) horth

/-- Skew-symmetry $t^j_{ij} = - t^i_{ij}$ for any derivation $\Theta$ of $Z(\Gamma)$. -/
theorem arrowCoord_derivation_vertexIdem_eq_neg {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    arrowCoord K G h (Θ (vertexIdem K G j)) = - arrowCoord K G h (Θ (vertexIdem K G i)) :=
  eq_neg_of_add_eq_zero_right (arrowCoord_derivation_vertexIdem_add_eq_zero K G hΘ h)

/-- Left Peirce relation on $\alpha^{ij} = e^i \alpha^{ij}$. -/
theorem derivation_arrowGen_eq_mul_add_mul {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) = Θ (vertexIdem K G i) * arrowGen K G h +
      vertexIdem K G i * Θ (arrowGen K G h) := by
  have hleib := mem_derivationLieAlgebra.mp hΘ (vertexIdem K G i) (arrowGen K G h)
  rwa [vertexIdem_mul_arrowGen_self] at hleib

/-- Right Peirce relation on $\alpha^{ij} = \alpha^{ij} e^j$. -/
theorem derivation_arrowGen_eq_mul_add_mul_right {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) = Θ (arrowGen K G h) * vertexIdem K G j +
      arrowGen K G h * Θ (vertexIdem K G j) := by
  have hleib := mem_derivationLieAlgebra.mp hΘ (arrowGen K G h) (vertexIdem K G j)
  rwa [arrowGen_mul_vertexIdem_self] at hleib

end PeirceEquationsFinite

section PeirceEquationsFintype

variable (K : Type*) [CommRing K] {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev adjOfMem {i : V} (n : G.neighborFinset i) : G.Adj i n.1 :=
  (G.mem_neighborFinset i n.1).mp n.2
private theorem arrowCoord_sum_in_self (f : ∀ {m n : V}, G.Adj m n → K) {u i : V}
    (huv : G.Adj u i) : arrowCoord K G huv (∑ m ∈ (G.neighborFinset i).attach,
      f (adjOfMem G m).symm • arrowGen K G (adjOfMem G m).symm) = f huv := by
  classical
  rw [map_sum, Finset.sum_eq_single ⟨u, (G.mem_neighborFinset i u).mpr huv.symm⟩]
  · simp
  · exact fun m _ hmu ↦ by rw [map_smul, arrowCoord_arrowGen_of_ne K G huv _
      (Or.inl fun heq ↦ hmu (Subtype.ext heq.symm)), smul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_attach _ _) hmem
private theorem arrowCoord_sum_in_of_ne (f : ∀ {m n : V}, G.Adj m n → K) {u v i : V}
    (huv : G.Adj u v) (hvi : v ≠ i) : arrowCoord K G huv (∑ m ∈ (G.neighborFinset i).attach,
      f (adjOfMem G m).symm • arrowGen K G (adjOfMem G m).symm) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [map_smul, arrowCoord_arrowGen_of_ne K G huv _ (Or.inr hvi), smul_zero]
private theorem arrowCoord_sum_out_self (f : ∀ {m n : V}, G.Adj m n → K) {i v : V}
    (huv : G.Adj i v) : arrowCoord K G huv (∑ n ∈ (G.neighborFinset i).attach,
      f (adjOfMem G n) • arrowGen K G (adjOfMem G n)) = f huv := by
  classical
  rw [map_sum, Finset.sum_eq_single ⟨v, (G.mem_neighborFinset i v).mpr huv⟩]
  · simp
  · exact fun n _ hnv ↦ by rw [map_smul, arrowCoord_arrowGen_of_ne K G huv _
      (Or.inr fun heq ↦ hnv (Subtype.ext heq.symm)), smul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_attach _ _) hmem
private theorem arrowCoord_sum_out_of_ne (f : ∀ {m n : V}, G.Adj m n → K) {u v i : V}
    (huv : G.Adj u v) (hui : u ≠ i) : arrowCoord K G huv (∑ n ∈ (G.neighborFinset i).attach,
      f (adjOfMem G n) • arrowGen K G (adjOfMem G n)) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [map_smul, arrowCoord_arrowGen_of_ne K G huv _ (Or.inl hui), smul_zero]
private theorem vertexIdem_mul_eq_sum_neighborFinset (i : V) (x : zigzagAlgebra K G) :
    vertexIdem K G i * x = vertexCoord K G i x • vertexIdem K G i +
      (∑ n ∈ (G.neighborFinset i).attach, arrowCoord K G (adjOfMem G n) x •
        arrowGen K G (adjOfMem G n)) + cycleCoord K G i x • cycleGen K G i := by
  classical
  conv_lhs => rw [eq_sum_coords_neighborFinset K G x]
  simp only [mul_add, Finset.mul_sum, mul_smul_comm]; congr 1
  · congr 1
    · rw [Finset.sum_eq_single i] <;>
        [simp; (intro r _ hri; simp [vertexIdem_mul_of_ne K G hri.symm]); simp]
    · rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [vertexIdem_mul_arrowGen_self]
      · exact fun r _ hri ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [vertexIdem_mul_arrowGen_of_ne K G _ hri.symm]
      · simp
  · rw [Finset.sum_eq_single i] <;>
      [simp; (intro r _ hri; simp [vertexIdem_mul_cycleGen_of_ne K G hri.symm]); simp]
private theorem mul_vertexIdem_eq_sum_neighborFinset (j : V) (x : zigzagAlgebra K G) :
    x * vertexIdem K G j = vertexCoord K G j x • vertexIdem K G j +
      (∑ m ∈ (G.neighborFinset j).attach, arrowCoord K G (adjOfMem G m).symm x •
        arrowGen K G (adjOfMem G m).symm) + cycleCoord K G j x • cycleGen K G j := by
  classical
  conv_lhs => rw [eq_sum_coords_neighborFinset K G x]
  simp only [add_mul, Finset.sum_mul, smul_mul_assoc]; congr 1
  · congr 1
    · rw [Finset.sum_eq_single j] <;>
        [simp; (intro r _ hrj; simp [vertexIdem_mul_of_ne K G hrj]); simp]
    · rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset j)),
        ← Finset.sum_attach (G.neighborFinset j)]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single ⟨j, (G.mem_neighborFinset m.1 j).mpr (adjOfMem G m).symm⟩]
        · rw [arrowGen_mul_vertexIdem_self]
        · exact fun n _ hnj ↦ by
            rw [arrowGen_mul_vertexIdem_of_ne K G _ (fun h ↦ hnj (Subtype.ext h.symm)), smul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_attach _ _) hmem
      · exact fun r _ hrj ↦ Finset.sum_eq_zero fun n _ ↦ by
          have hne : j ≠ n.1 := fun h ↦
            hrj ((G.mem_neighborFinset j r).mpr (h ▸ (adjOfMem G n).symm))
          rw [arrowGen_mul_vertexIdem_of_ne K G _ hne, smul_zero]
  · rw [Finset.sum_eq_single j] <;>
      [simp; (intro r _ hrj; simp [cycleGen_mul_vertexIdem_of_ne K G hrj]); simp]

/-- Decomposition of $\Theta(e^i)$ into incoming and outgoing incident arrows:
$\Theta(e^i) = \sum_{m \in N(i)} t^i_{mi}\alpha^{mi} + \sum_{n \in N(i)} t^i_{in}\alpha^{in}$. -/
theorem derivation_vertexIdem_eq_sum_neighborFinset {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) (i : V) :
    Θ (vertexIdem K G i) =
      (∑ m ∈ (G.neighborFinset i).attach,
        arrowCoord K G ((G.mem_neighborFinset i m.1).mp m.2).symm (Θ (vertexIdem K G i)) •
          arrowGen K G ((G.mem_neighborFinset i m.1).mp m.2).symm) +
      (∑ n ∈ (G.neighborFinset i).attach,
        arrowCoord K G ((G.mem_neighborFinset i n.1).mp n.2) (Θ (vertexIdem K G i)) •
          arrowGen K G ((G.mem_neighborFinset i n.1).mp n.2)) := by
  conv_lhs => rw [derivation_vertexIdem_eq_add K G hΘ i]
  rw [mul_vertexIdem_eq_sum_neighborFinset, vertexIdem_mul_eq_sum_neighborFinset,
    vertexCoord_derivation_vertexIdem K G hΘ, cycleCoord_derivation_vertexIdem K G hΘ]; simp

/-- Left Peirce expansion of $\Theta(\alpha^{ij})$ from $\alpha^{ij} = e^i \alpha^{ij}$. -/
theorem derivation_arrowGen_eq_left_decomp {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) =
      arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G j +
        vertexCoord K G i (Θ (arrowGen K G h)) • vertexIdem K G i +
        (∑ n ∈ (G.neighborFinset i).attach,
          arrowCoord K G ((G.mem_neighborFinset i n.1).mp n.2) (Θ (arrowGen K G h)) •
            arrowGen K G ((G.mem_neighborFinset i n.1).mp n.2)) +
        cycleCoord K G i (Θ (arrowGen K G h)) • cycleGen K G i := by
  conv_lhs => rw [derivation_arrowGen_eq_mul_add_mul K G hΘ h]
  rw [mul_arrowGen, vertexCoord_derivation_vertexIdem K G hΘ, zero_smul, zero_add,
    vertexIdem_mul_eq_sum_neighborFinset]; abel

/-- Right Peirce expansion of $\Theta(\alpha^{ij})$ from $\alpha^{ij} = \alpha^{ij} e^j$. -/
theorem derivation_arrowGen_eq_right_decomp {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) =
      arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G i +
        vertexCoord K G j (Θ (arrowGen K G h)) • vertexIdem K G j +
        (∑ m ∈ (G.neighborFinset j).attach,
          arrowCoord K G ((G.mem_neighborFinset j m.1).mp m.2).symm (Θ (arrowGen K G h)) •
            arrowGen K G ((G.mem_neighborFinset j m.1).mp m.2).symm) +
        cycleCoord K G j (Θ (arrowGen K G h)) • cycleGen K G j := by
  conv_lhs => rw [derivation_arrowGen_eq_mul_add_mul_right K G hΘ h]
  rw [arrowGen_mul, vertexCoord_derivation_vertexIdem K G hΘ, zero_smul, zero_add,
    mul_vertexIdem_eq_sum_neighborFinset]; abel

end PeirceEquationsFintype

private theorem exists_adj_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) : ∃ j : V, G.Adj i j := by
  obtain ⟨v, hv⟩ := exists_ne i; obtain ⟨p⟩ := hconn.preconnected i v
  exact ⟨p.snd, p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hv.symm)⟩

section ArrowAndCycleAction

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] (G : SimpleGraph V)

/-- Action of any derivation $\Theta$ on $\alpha^{ij}$:
$\Theta(\alpha^{ij}) = t^{ij}_{ij} \alpha^{ij} + t^j_{ji} c^i + t^i_{ji} c^j$. -/
theorem derivation_arrowGen_eq {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (arrowGen K G h) = arrowCoord K G h (Θ (arrowGen K G h)) • arrowGen K G h +
      arrowCoord K G h.symm (Θ (vertexIdem K G j)) • cycleGen K G i +
      arrowCoord K G h.symm (Θ (vertexIdem K G i)) • cycleGen K G j := by
  classical
  cases nonempty_fintype V
  have hL := derivation_arrowGen_eq_left_decomp K G hΘ h
  have hR := derivation_arrowGen_eq_right_decomp K G hΘ h
  refine ext_coords K G (fun r ↦ ?_) (fun {u v} huv ↦ ?_) (fun r ↦ ?_)
  · simp only [map_add, map_smul, vertexCoord_arrowGen, vertexCoord_cycleGen, smul_zero, add_zero]
    rcases eq_or_ne r i with rfl | hri
    · simpa [vertexCoord_vertexIdem_of_ne K G h.ne] using congrArg (vertexCoord K G r) hR
    · simpa [vertexCoord_vertexIdem_of_ne K G hri] using congrArg (vertexCoord K G r) hL
  · simp only [map_add, map_smul, arrowCoord_cycleGen, smul_zero, add_zero]
    rcases eq_or_ne u i with rfl | hu
    · rcases eq_or_ne v j with rfl | hv
      · simp
      · simpa [arrowCoord_sum_in_of_ne K G (fun h' ↦ arrowCoord K G h' (Θ (arrowGen K G h)))
          huv hv, arrowCoord_arrowGen_of_ne K G huv h (Or.inr hv)] using
          congrArg (arrowCoord K G huv) hR
    · simpa [arrowCoord_sum_out_of_ne K G (fun h' ↦ arrowCoord K G h' (Θ (arrowGen K G h)))
        huv hu, arrowCoord_arrowGen_of_ne K G huv h (Or.inl hu)] using
        congrArg (arrowCoord K G huv) hL
  · simp only [map_add, map_smul, cycleCoord_arrowGen, smul_zero, zero_add]
    rcases eq_or_ne r i with rfl | hri
    · simpa [cycleCoord_cycleGen_of_ne K G h.ne] using congrArg (cycleCoord K G r) hR
    · rcases eq_or_ne r j with rfl | hrj
      · simpa [cycleCoord_cycleGen_of_ne K G h.ne.symm] using congrArg (cycleCoord K G r) hL
      · simpa [cycleCoord_cycleGen_of_ne K G hri, cycleCoord_cycleGen_of_ne K G hrj] using
          congrArg (cycleCoord K G r) hL

/-- Action of any derivation $\Theta$ on $c^i = \alpha^{ij} \alpha^{ji}$ along $i \sim j$:
$\Theta(c^i) = (t^{ij}_{ij} + t^{ji}_{ji}) c^i$. -/
theorem derivation_cycleGen_eq {Θ : Module.End K (zigzagAlgebra K G)}
    (hΘ : Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    Θ (cycleGen K G i) = (arrowCoord K G h (Θ (arrowGen K G h)) +
      arrowCoord K G h.symm (Θ (arrowGen K G h.symm))) • cycleGen K G i := by
  rw [← arrowGen_mul_arrowGen_symm K G h, mem_derivationLieAlgebra.mp hΘ,
    derivation_arrowGen_eq K G hΘ h, derivation_arrowGen_eq K G hΘ h.symm]
  simp [add_mul, mul_add, add_smul]

private noncomputable def lmulLin (x : zigzagAlgebra K G) : Module.End K (zigzagAlgebra K G) :=
  { toFun := (x * ·), map_add' := mul_add x, map_smul' := fun r y ↦ mul_smul_comm r x y }
private noncomputable def rmulLin (y : zigzagAlgebra K G) : Module.End K (zigzagAlgebra K G) :=
  { toFun := (· * y), map_add' := fun x₁ x₂ ↦ add_mul x₁ x₂ y,
    map_smul' := fun r x ↦ smul_mul_assoc r x y }
private abbrev IsLeibnizPair (Θ : Module.End K (zigzagAlgebra K G))
    (x y : zigzagAlgebra K G) : Prop := Θ (x * y) = Θ x * y + x * Θ y
private theorem mem_derivationLieAlgebra_of_generators {Θ : Module.End K (zigzagAlgebra K G)}
    (hVV : ∀ i j : V, IsLeibnizPair K G Θ (vertexIdem K G i) (vertexIdem K G j))
    (hVA : ∀ {i j : V} (k : V) (h : G.Adj i j),
      IsLeibnizPair K G Θ (vertexIdem K G k) (arrowGen K G h))
    (hAV : ∀ {i j : V} (h : G.Adj i j) (k : V),
      IsLeibnizPair K G Θ (arrowGen K G h) (vertexIdem K G k))
    (hVC : ∀ k i : V, IsLeibnizPair K G Θ (vertexIdem K G k) (cycleGen K G i))
    (hCV : ∀ i k : V, IsLeibnizPair K G Θ (cycleGen K G i) (vertexIdem K G k))
    (hAA : ∀ {i j k l : V} (h₁ : G.Adj i j) (h₂ : G.Adj k l),
      IsLeibnizPair K G Θ (arrowGen K G h₁) (arrowGen K G h₂))
    (hAC : ∀ {i j : V} (h : G.Adj i j) (k : V),
      IsLeibnizPair K G Θ (arrowGen K G h) (cycleGen K G k))
    (hCA : ∀ {i j : V} (k : V) (h : G.Adj i j),
      IsLeibnizPair K G Θ (cycleGen K G k) (arrowGen K G h))
    (hCC : ∀ i j : V, IsLeibnizPair K G Θ (cycleGen K G i) (cycleGen K G j)) :
    Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) := by
  rw [mem_derivationLieAlgebra]
  have hRight (x : zigzagAlgebra K G) (hVx : ∀ i : V, IsLeibnizPair K G Θ x (vertexIdem K G i))
      (hAx : ∀ {i j : V} (h : G.Adj i j), IsLeibnizPair K G Θ x (arrowGen K G h))
      (hCx : ∀ i : V, IsLeibnizPair K G Θ x (cycleGen K G i)) (y : zigzagAlgebra K G) :
      IsLeibnizPair K G Θ x y := DFunLike.congr_fun (linearMap_ext_generators K G
    (f := Θ.comp (lmulLin K G x)) (g := lmulLin K G (Θ x) + (lmulLin K G x).comp Θ) hVx hAx hCx) y
  exact fun x y ↦ DFunLike.congr_fun (linearMap_ext_generators K G
    (f := Θ.comp (rmulLin K G y)) (g := (rmulLin K G y).comp Θ + rmulLin K G (Θ y))
    (fun i ↦ hRight (vertexIdem K G i) (hVV i) (fun h ↦ hVA i h) (hVC i) y)
    (fun h ↦ hRight (arrowGen K G h) (hAV h) (hAA h) (hAC h) y)
    (fun i ↦ hRight (cycleGen K G i) (hCV i) (fun h ↦ hCA i h) (hCC i) y)) x

end ArrowAndCycleAction

section Characterization

variable (K : Type*) [CommRing K] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Necessary and sufficient characterization of derivations of $Z(\Gamma)$ on a connected graph
$\Gamma$ with $|\Gamma_0| \ge 2$ via skew-symmetric vertex-arrow and diagonal arrow scalars. -/
theorem mem_derivationLieAlgebra_zigzagAlgebra_iff [Nontrivial V] (hconn : G.Connected)
    (Θ : Module.End K (zigzagAlgebra K G)) :
    Θ ∈ derivationLieAlgebra K (zigzagAlgebra K G) ↔
      ∃ (tVert : V → ∀ {m n : V}, G.Adj m n → K) (tDiag : ∀ i j : V, G.Adj i j → K),
        (∀ {i j : V} (h : G.Adj i j), tVert j h.symm = - tVert i h.symm) ∧
        (∀ i : V, Θ (vertexIdem K G i) =
          (∑ m ∈ (G.neighborFinset i).attach,
            tVert i ((G.mem_neighborFinset i m.1).mp m.2).symm •
              arrowGen K G ((G.mem_neighborFinset i m.1).mp m.2).symm) +
          (∑ n ∈ (G.neighborFinset i).attach,
            tVert i ((G.mem_neighborFinset i n.1).mp n.2) •
              arrowGen K G ((G.mem_neighborFinset i n.1).mp n.2))) ∧
        (∀ {i j : V} (h : G.Adj i j), Θ (arrowGen K G h) =
          tDiag i j h • arrowGen K G h + tVert j h.symm • cycleGen K G i +
            tVert i h.symm • cycleGen K G j) ∧
        (∀ {i j : V} (h : G.Adj i j), Θ (cycleGen K G i) =
          (tDiag i j h + tDiag j i h.symm) • cycleGen K G i) := by
  constructor
  · exact fun hΘ ↦ ⟨fun k {m n} h ↦ arrowCoord K G h (Θ (vertexIdem K G k)),
      fun i j h ↦ arrowCoord K G h (Θ (arrowGen K G h)),
      fun h ↦ eq_neg_of_add_eq_zero_left
        (arrowCoord_derivation_vertexIdem_add_eq_zero K G hΘ h.symm),
      derivation_vertexIdem_eq_sum_neighborFinset K G hΘ,
      fun h ↦ derivation_arrowGen_eq K G hΘ h, fun h ↦ derivation_cycleGen_eq K G hΘ h⟩
  · rintro ⟨tVert, tDiag, hSkew, hV, hA, hC⟩; classical
    have hSkewAdd {i j : V} (h : G.Adj i j) : tVert i h + tVert j h = 0 := by
      rw [hSkew h.symm, neg_add_cancel]
    have hCycleExists (i : V) : ∃ w : K, Θ (cycleGen K G i) = w • cycleGen K G i :=
      let ⟨j, hij⟩ := exists_adj_of_connected hconn i
      ⟨tDiag i j hij + tDiag j i hij.symm, hC hij⟩
    have hVertV (r i : V) : vertexCoord K G r (Θ (vertexIdem K G i)) = 0 := by rw [hV i]; simp
    have hCycleV (r i : V) : cycleCoord K G r (Θ (vertexIdem K G i)) = 0 := by rw [hV i]; simp
    have hArrowVSnd {u i : V} (huv : G.Adj u i) :
        arrowCoord K G huv (Θ (vertexIdem K G i)) = tVert i huv := by
      rw [hV i, map_add, arrowCoord_sum_in_self K G (tVert i) huv,
        arrowCoord_sum_out_of_ne K G (tVert i) huv huv.ne, add_zero]
    have hArrowVFst {i v : V} (huv : G.Adj i v) :
        arrowCoord K G huv (Θ (vertexIdem K G i)) = tVert i huv := by
      rw [hV i, map_add, arrowCoord_sum_in_of_ne K G (tVert i) huv huv.ne.symm,
        arrowCoord_sum_out_self K G (tVert i) huv, zero_add]
    have hArrowVNe {i u v : V} (huv : G.Adj u v) (hui : u ≠ i) (hvi : v ≠ i) :
        arrowCoord K G huv (Θ (vertexIdem K G i)) = 0 := by
      rw [hV i, map_add, arrowCoord_sum_in_of_ne K G (tVert i) huv hvi,
        arrowCoord_sum_out_of_ne K G (tVert i) huv hui, add_zero]
    have hIdemSelf (i : V) : Θ (vertexIdem K G i) * vertexIdem K G i +
        vertexIdem K G i * Θ (vertexIdem K G i) = Θ (vertexIdem K G i) := by
      rw [mul_vertexIdem_eq_sum_neighborFinset, vertexIdem_mul_eq_sum_neighborFinset,
        hVertV, hCycleV]; simp only [zero_smul, zero_add, add_zero]; conv_rhs => rw [hV i]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> [rw [hArrowVSnd]; rw [hArrowVFst]]
    refine mem_derivationLieAlgebra_of_generators K G ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; rcases eq_or_ne i j with rfl | hij
      · rw [IsLeibnizPair, vertexIdem_mul_self, hIdemSelf i]
      · have h1 : Θ (vertexIdem K G i) * vertexIdem K G j =
            vertexIdem K G i * Θ (vertexIdem K G i) * vertexIdem K G j := by
          conv_lhs => rw [← hIdemSelf i]
          rw [add_mul, mul_assoc (Θ (vertexIdem K G i)), vertexIdem_mul_of_ne K G hij,
            mul_zero, zero_add]
        have h2 : vertexIdem K G i * Θ (vertexIdem K G j) =
            vertexIdem K G i * Θ (vertexIdem K G j) * vertexIdem K G j := by
          conv_lhs => rw [← hIdemSelf j]
          rw [mul_add, ← mul_assoc (vertexIdem K G i) (vertexIdem K G j),
            vertexIdem_mul_of_ne K G hij, zero_mul, add_zero,
            ← mul_assoc (vertexIdem K G i) (Θ (vertexIdem K G j))]
        rw [IsLeibnizPair, vertexIdem_mul_of_ne K G hij, map_zero, h1, h2]
        by_cases hadj : G.Adj i j
        · rw [vertexIdem_mul_mul_of_adj K G hadj, vertexIdem_mul_mul_of_adj K G hadj,
            hArrowVFst hadj, hArrowVSnd hadj, ← add_smul, hSkewAdd hadj, zero_smul]
        · simp [vertexIdem_mul_mul_eq_zero_of_ne_of_not_adj K G hij hadj]
    · intro i j k h
      rw [IsLeibnizPair, mul_arrowGen K G h (Θ (vertexIdem K G k)), hVertV i k, zero_smul,
        zero_add, hA h]
      rcases eq_or_ne k i with rfl | hki
      · rw [vertexIdem_mul_arrowGen_self, hA h, hArrowVSnd h.symm]
        simp only [mul_add, mul_smul_comm, vertexIdem_mul_arrowGen_self,
          vertexIdem_mul_cycleGen_self, vertexIdem_mul_cycleGen_of_ne K G h.ne, smul_zero,
          add_zero]; abel
      · rw [vertexIdem_mul_arrowGen_of_ne K G h hki, map_zero]
        simp only [mul_add, mul_smul_comm, vertexIdem_mul_arrowGen_of_ne K G h hki,
          vertexIdem_mul_cycleGen_of_ne K G hki, smul_zero, zero_add]
        rcases eq_or_ne k j with rfl | hkj
        · rw [hArrowVFst h.symm, vertexIdem_mul_cycleGen_self, ← add_smul, hSkewAdd h.symm,
            zero_smul]
        · simp [hArrowVNe h.symm hkj.symm hki.symm, vertexIdem_mul_cycleGen_of_ne K G hkj]
    · intro i j h k
      rw [IsLeibnizPair, arrowGen_mul K G h (Θ (vertexIdem K G k)), hVertV j k, zero_smul,
        zero_add, hA h]
      rcases eq_or_ne k j with rfl | hkj
      · rw [arrowGen_mul_vertexIdem_self, hA h, hArrowVFst h.symm]
        simp only [add_mul, smul_mul_assoc, arrowGen_mul_vertexIdem_self,
          cycleGen_mul_vertexIdem_self, cycleGen_mul_vertexIdem_of_ne K G h.ne, smul_zero,
          add_zero]; abel
      · rw [arrowGen_mul_vertexIdem_of_ne K G h hkj, map_zero]
        simp only [add_mul, smul_mul_assoc, arrowGen_mul_vertexIdem_of_ne K G h hkj,
          cycleGen_mul_vertexIdem_of_ne K G hkj.symm, smul_zero, add_zero, zero_add]
        rcases eq_or_ne k i with rfl | hki
        · rw [hArrowVSnd h.symm, cycleGen_mul_vertexIdem_self, ← add_smul, hSkew h,
            neg_add_cancel, zero_smul]
        · simp [hArrowVNe h.symm hkj.symm hki.symm, cycleGen_mul_vertexIdem_of_ne K G hki.symm]
    · intro k i; obtain ⟨w, hw⟩ := hCycleExists i
      rw [IsLeibnizPair, mul_cycleGen K G i (Θ (vertexIdem K G k)), hVertV i k, zero_smul,
        zero_add, hw]
      rcases eq_or_ne k i with rfl | hki
      · rw [vertexIdem_mul_cycleGen_self, hw, mul_smul_comm, vertexIdem_mul_cycleGen_self]
      · simp [vertexIdem_mul_cycleGen_of_ne K G hki]
    · intro i k; obtain ⟨w, hw⟩ := hCycleExists i
      rw [IsLeibnizPair, cycleGen_mul K G i (Θ (vertexIdem K G k)), hVertV i k, zero_smul,
        add_zero, hw]
      rcases eq_or_ne i k with rfl | hik
      · rw [cycleGen_mul_vertexIdem_self, hw, smul_mul_assoc, cycleGen_mul_vertexIdem_self]
      · simp [cycleGen_mul_vertexIdem_of_ne K G hik]
    · intro i j k l h₁ h₂; rw [IsLeibnizPair, hA h₁, hA h₂]
      by_cases hcond : k = j ∧ l = i
      · rcases hcond with ⟨rfl, rfl⟩; obtain rfl : h₂ = h₁.symm := Subsingleton.elim _ _
        rw [arrowGen_mul_arrowGen_symm, hC h₁]; simp [add_mul, mul_add, add_smul]
      · rw [not_and_or] at hcond; rw [arrowGen_mul_arrowGen_of_ne K G h₁ h₂ hcond, map_zero]
        simp [add_mul, mul_add, arrowGen_mul_arrowGen_of_ne K G h₁ h₂ hcond]
    · intro i j h k; obtain ⟨w, hw⟩ := hCycleExists k
      rw [IsLeibnizPair, arrowGen_mul_cycleGen, map_zero, hA h, hw]; simp [add_mul]
    · intro i j k h; obtain ⟨w, hw⟩ := hCycleExists k
      rw [IsLeibnizPair, cycleGen_mul_arrowGen, map_zero, hA h, hw]; simp [mul_add]
    · intro i j; obtain ⟨w₁, hw₁⟩ := hCycleExists i; obtain ⟨w₂, hw₂⟩ := hCycleExists j
      rw [IsLeibnizPair, cycleGen_mul_cycleGen, map_zero, hw₁, hw₂]; simp

/-- Equivalence between the Leibniz derivation identity $\Theta(ab) = \Theta(a)b + a\Theta(b)$
for $\Theta : Z(\Gamma) \to_K Z(\Gamma)$ and the generator coefficient equations
($|\Gamma_0| \ge 2$). -/
theorem exists_derivation_coeffs_iff [Nontrivial V] (hconn : G.Connected)
    (Θ : zigzagAlgebra K G →ₗ[K] zigzagAlgebra K G) :
    (∀ a b : zigzagAlgebra K G, Θ (a * b) = Θ a * b + a * Θ b) ↔
      ∃ (tVert : V → ∀ {m n : V}, G.Adj m n → K) (tDiag : ∀ i j : V, G.Adj i j → K),
        (∀ {i j : V} (h : G.Adj i j), tVert j h.symm = - tVert i h.symm) ∧
        (∀ i : V, Θ (vertexIdem K G i) =
          (∑ m ∈ (G.neighborFinset i).attach,
            tVert i ((G.mem_neighborFinset i m.1).mp m.2).symm •
              arrowGen K G ((G.mem_neighborFinset i m.1).mp m.2).symm) +
          (∑ n ∈ (G.neighborFinset i).attach,
            tVert i ((G.mem_neighborFinset i n.1).mp n.2) •
              arrowGen K G ((G.mem_neighborFinset i n.1).mp n.2))) ∧
        (∀ {i j : V} (h : G.Adj i j), Θ (arrowGen K G h) =
          tDiag i j h • arrowGen K G h + tVert j h.symm • cycleGen K G i +
            tVert i h.symm • cycleGen K G j) ∧
        (∀ {i j : V} (h : G.Adj i j), Θ (cycleGen K G i) =
          (tDiag i j h + tDiag j i h.symm) • cycleGen K G i) := by
  rw [← mem_derivationLieAlgebra, mem_derivationLieAlgebra_zigzagAlgebra_iff K hconn Θ]

end Characterization

section Fin1Counterexamples

private abbrev botFin1 : SimpleGraph (Fin 1) := ⊥
private noncomputable def fin1End (K : Type*) [CommRing K] (y : zigzagAlgebra K botFin1) :
    Module.End K (zigzagAlgebra K botFin1) :=
  mkLinearMap K botFin1 (fun _ ↦ 0) (fun _ _ h ↦ False.elim h) (fun _ ↦ y)
private theorem fin1End_mem_of_mul (K : Type*) [CommRing K] {y : zigzagAlgebra K botFin1}
    (hL : vertexIdem K botFin1 0 * y = y) (hR : y * vertexIdem K botFin1 0 = y)
    (hC : y * cycleGen K botFin1 0 + cycleGen K botFin1 0 * y = 0) :
    fin1End K y ∈ derivationLieAlgebra K (zigzagAlgebra K botFin1) := by
  refine mem_derivationLieAlgebra_of_generators K botFin1
    (fun i j ↦ ?_) (fun _ h ↦ False.elim h) (fun h _ ↦ False.elim h)
    (fun k i ↦ ?_) (fun i k ↦ ?_) (fun h _ ↦ False.elim h)
    (fun h _ ↦ False.elim h) (fun _ h ↦ False.elim h) (fun i j ↦ ?_)
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp [IsLeibnizPair, fin1End]
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ i = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp [IsLeibnizPair, fin1End, hL]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ k = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp [IsLeibnizPair, fin1End, hR]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    simp [IsLeibnizPair, fin1End, hC]

/-- On `(⊥ : SimpleGraph (Fin 1))` over $\mathbb{Q}$, $e^0 \mapsto 0$, $c^0 \mapsto c^0 \ne 0$ is
a derivation although `neighborFinset 0 = ∅`. -/
theorem exists_derivation_fin1_not_zero_on_cycle :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧ ¬ Nontrivial (Fin 1) ∧
      ((⊥ : SimpleGraph (Fin 1)).neighborFinset 0 = ∅) ∧
      ∃ D ∈ derivationLieAlgebra ℚ (zigzagAlgebra ℚ (⊥ : SimpleGraph (Fin 1))),
        D (vertexIdem ℚ (⊥ : SimpleGraph (Fin 1)) 0) = 0 ∧
        D (cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) 0) = cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) 0 ∧
        cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) 0 ≠ 0 := by
  refine ⟨⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩,
    not_nontrivial_iff_subsingleton.mpr inferInstance, by ext; simp,
    fin1End ℚ (cycleGen ℚ botFin1 0), fin1End_mem_of_mul ℚ (by simp) (by simp) (by simp),
    by simp [fin1End], by simp [fin1End],
    fun h0 ↦ by simpa using congrArg (cycleCoord ℚ botFin1 0) h0⟩

/-- Over $\mathbb{Q}$ on `(⊥ : SimpleGraph (Fin 1))`, $e^0 \mapsto 0$, $c^0 \mapsto e^0$ vacuously
satisfies the neighbor equations yet is not a derivation. -/
theorem exists_linearMap_fin1_not_derivation :
    ∃ Θ : Module.End ℚ (zigzagAlgebra ℚ (⊥ : SimpleGraph (Fin 1))),
      (∃ (tVert : Fin 1 → ∀ {m n : Fin 1}, (⊥ : SimpleGraph (Fin 1)).Adj m n → ℚ)
          (tDiag : ∀ i j : Fin 1, (⊥ : SimpleGraph (Fin 1)).Adj i j → ℚ),
        (∀ {i j : Fin 1} (h : (⊥ : SimpleGraph (Fin 1)).Adj i j),
          tVert j h.symm = - tVert i h.symm) ∧
        (∀ i : Fin 1, Θ (vertexIdem ℚ (⊥ : SimpleGraph (Fin 1)) i) =
          (∑ m ∈ ((⊥ : SimpleGraph (Fin 1)).neighborFinset i).attach,
            tVert i (((⊥ : SimpleGraph (Fin 1)).mem_neighborFinset i m.1).mp m.2).symm •
              arrowGen ℚ (⊥ : SimpleGraph (Fin 1))
                (((⊥ : SimpleGraph (Fin 1)).mem_neighborFinset i m.1).mp m.2).symm) +
          (∑ n ∈ ((⊥ : SimpleGraph (Fin 1)).neighborFinset i).attach,
            tVert i (((⊥ : SimpleGraph (Fin 1)).mem_neighborFinset i n.1).mp n.2) •
              arrowGen ℚ (⊥ : SimpleGraph (Fin 1))
                (((⊥ : SimpleGraph (Fin 1)).mem_neighborFinset i n.1).mp n.2))) ∧
        (∀ {i j : Fin 1} (h : (⊥ : SimpleGraph (Fin 1)).Adj i j),
          Θ (arrowGen ℚ (⊥ : SimpleGraph (Fin 1)) h) =
            tDiag i j h • arrowGen ℚ (⊥ : SimpleGraph (Fin 1)) h +
              tVert j h.symm • cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) i +
              tVert i h.symm • cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) j) ∧
        (∀ {i j : Fin 1} (h : (⊥ : SimpleGraph (Fin 1)).Adj i j),
          Θ (cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) i) =
            (tDiag i j h + tDiag j i h.symm) • cycleGen ℚ (⊥ : SimpleGraph (Fin 1)) i)) ∧
      Θ ∉ derivationLieAlgebra ℚ (zigzagAlgebra ℚ (⊥ : SimpleGraph (Fin 1))) := by
  refine ⟨fin1End ℚ (vertexIdem ℚ botFin1 0), ⟨fun _ _ _ h ↦ False.elim h,
    fun _ _ h ↦ False.elim h, fun h ↦ False.elim h, fun i ↦ ?_,
    fun h ↦ False.elim h, fun h ↦ False.elim h⟩, fun hΘ ↦ ?_⟩
  · simp only [fin1End, mkLinearMap_vertexIdem]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;>
      exact fun x _ ↦ False.elim (((⊥ : SimpleGraph (Fin 1)).mem_neighborFinset i x.1).mp x.2)
  · have hleib := mem_derivationLieAlgebra.mp hΘ (cycleGen ℚ botFin1 0) (cycleGen ℚ botFin1 0)
    simp only [cycleGen_mul_cycleGen, map_zero, fin1End, mkLinearMap_cycleGen,
      vertexIdem_mul_cycleGen_self, cycleGen_mul_vertexIdem_self] at hleib
    have hc := congrArg (cycleCoord ℚ botFin1 0) hleib
    simp only [map_zero, map_add, cycleCoord_cycleGen_self] at hc; norm_num at hc

/-- Over $\mathbb{Z}/2\mathbb{Z}$ on `(⊥ : SimpleGraph (Fin 1))`, $e^0 \mapsto 0$,
$c^0 \mapsto e^0$ is a derivation with $D(c^0) \notin K c^0$. -/
theorem exists_derivation_fin1_zmod2_eq_vertexIdem :
    ∃ D ∈ derivationLieAlgebra (ZMod 2) (zigzagAlgebra (ZMod 2) (⊥ : SimpleGraph (Fin 1))),
      D (vertexIdem (ZMod 2) (⊥ : SimpleGraph (Fin 1)) 0) = 0 ∧
      D (cycleGen (ZMod 2) (⊥ : SimpleGraph (Fin 1)) 0) =
        vertexIdem (ZMod 2) (⊥ : SimpleGraph (Fin 1)) 0 ∧
      ∀ r : ZMod 2, D (cycleGen (ZMod 2) (⊥ : SimpleGraph (Fin 1)) 0) ≠
        r • cycleGen (ZMod 2) (⊥ : SimpleGraph (Fin 1)) 0 := by
  refine ⟨fin1End (ZMod 2) (vertexIdem (ZMod 2) botFin1 0), ?_,
    by simp [fin1End], by simp [fin1End], fun r hr ↦ ?_⟩
  · refine fin1End_mem_of_mul (ZMod 2) (by simp) (by simp) ?_
    rw [vertexIdem_mul_cycleGen_self, cycleGen_mul_vertexIdem_self,
      ← one_smul (ZMod 2) (cycleGen (ZMod 2) botFin1 0), ← add_smul]
    have htwo : (1 + 1 : ZMod 2) = 0 := by decide
    rw [htwo, zero_smul]
  · have hv := congrArg (vertexCoord (ZMod 2) botFin1 0) hr
    simp only [fin1End, mkLinearMap_cycleGen, vertexCoord_vertexIdem_self, map_smul,
      vertexCoord_cycleGen, smul_zero, one_ne_zero] at hv

end Fin1Counterexamples

section GlobalCycleWeight

variable (K : Type*) [CommRing K] {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Global scalar weight $w(D) \in K$ by which $D \in \mathrm{Der}_K(Z(\Gamma))$ scales cycles. -/
noncomputable def cycleWeight (hconn : G.Connected) :
    derivationLieAlgebra K (zigzagAlgebra K G) →ₗ[K] K where
  toFun D := cycleCoord K G hconn.nonempty.some
    ((D : Module.End K (zigzagAlgebra K G)) (cycleGen K G hconn.nonempty.some))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
theorem cycleWeight_def (hconn : G.Connected) (D : derivationLieAlgebra K (zigzagAlgebra K G)) :
    cycleWeight K hconn D = cycleCoord K G hconn.nonempty.some
      ((D : Module.End K (zigzagAlgebra K G)) (cycleGen K G hconn.nonempty.some)) := by rfl
private theorem cycleCoord_derivation_cycleGen_eq_of_walk
    (D : derivationLieAlgebra K (zigzagAlgebra K G)) {u v : V} (p : G.Walk u v) :
    cycleCoord K G u ((D : Module.End K (zigzagAlgebra K G)) (cycleGen K G u)) =
      cycleCoord K G v ((D : Module.End K (zigzagAlgebra K G)) (cycleGen K G v)) := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    refine (?_ : _ = _).trans ih
    rw [derivation_cycleGen_eq K G D.2 h, derivation_cycleGen_eq K G D.2 h.symm]
    simp only [map_smul, cycleCoord_cycleGen_self, smul_eq_mul, mul_one]; exact add_comm _ _

/-- On a connected graph $\Gamma$, the $c^i$-coordinate of $D(c^i)$ equals $w(D)$. -/
@[simp] theorem cycleCoord_derivation_cycleGen_eq_cycleWeight (hconn : G.Connected)
    (D : derivationLieAlgebra K (zigzagAlgebra K G)) (i : V) :
    cycleCoord K G i ((D : Module.End K (zigzagAlgebra K G)) (cycleGen K G i)) =
      cycleWeight K hconn D :=
  let ⟨p⟩ := hconn.preconnected i hconn.nonempty.some
  cycleCoord_derivation_cycleGen_eq_of_walk K D p

/-- Along every edge $i \sim j$ of a connected graph, $t^{ij}_{ij} + t^{ji}_{ji} = w(D)$. -/
theorem arrowCoord_derivation_arrowGen_add_symm_eq_cycleWeight (hconn : G.Connected)
    (D : derivationLieAlgebra K (zigzagAlgebra K G)) {i j : V} (h : G.Adj i j) :
    arrowCoord K G h ((D : Module.End K (zigzagAlgebra K G)) (arrowGen K G h)) +
      arrowCoord K G h.symm ((D : Module.End K (zigzagAlgebra K G)) (arrowGen K G h.symm)) =
      cycleWeight K hconn D := by
  have hc := congrArg (cycleCoord K G i) (derivation_cycleGen_eq K G D.2 h)
  rw [cycleCoord_derivation_cycleGen_eq_cycleWeight K hconn D i, map_smul,
    cycleCoord_cycleGen_self, smul_eq_mul, mul_one] at hc; exact hc.symm

/-- On a connected graph with $|\Gamma_0| \ge 2$, every derivation scales all $c^i$ by $w(D)$. -/
theorem derivation_cycleGen_eq_cycleWeight [Nontrivial V] (hconn : G.Connected)
    (D : derivationLieAlgebra K (zigzagAlgebra K G)) (i : V) :
    (D : Module.End K (zigzagAlgebra K G)) (cycleGen K G i) =
      cycleWeight K hconn D • cycleGen K G i := by
  obtain ⟨j, h⟩ := exists_adj_of_connected hconn i
  rw [derivation_cycleGen_eq K G D.2 h,
    arrowCoord_derivation_arrowGen_add_symm_eq_cycleWeight K hconn D h]

end GlobalCycleWeight

section ParamCoeffs

variable {K V : Type*} [CommRing K] {G : SimpleGraph V}

private theorem exists_dart_edge_eq (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v => exact ⟨⟨(u, v), G.mem_edgeSet.mp hs⟩, rfl⟩
private noncomputable def edgeDart (e : G.edgeSet) : G.Dart := (exists_dart_edge_eq e).choose
private theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.1 :=
  (exists_dart_edge_eq e).choose_spec
private noncomputable def paramVertCoeff (p₁ : G.Dart → K) (k : V) {m n : V}
    (h : G.Adj m n) : K := by
  classical exact if k = m then p₁ ⟨(m, n), h⟩ else if k = n then - p₁ ⟨(m, n), h⟩ else 0
private theorem paramVertCoeff_fst (p₁ : G.Dart → K) {m n : V} (h : G.Adj m n) :
    paramVertCoeff p₁ m h = p₁ ⟨(m, n), h⟩ := by simp [paramVertCoeff]
private theorem paramVertCoeff_snd (p₁ : G.Dart → K) {m n : V} (h : G.Adj m n) :
    paramVertCoeff p₁ n h = - p₁ ⟨(m, n), h⟩ := by simp [paramVertCoeff, h.ne.symm]
private theorem paramVertCoeff_skew (p₁ : G.Dart → K) {i j : V} (h : G.Adj i j) :
    paramVertCoeff p₁ j h.symm = - paramVertCoeff p₁ i h.symm := by
  rw [paramVertCoeff_fst, paramVertCoeff_snd, neg_neg]
private noncomputable def paramDiagCoeff (p₂ : G.edgeSet → K) (w : K) (i j : V)
    (h : G.Adj i j) : K := by
  classical
  let e : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr h⟩
  exact if (edgeDart e).fst = i then p₂ e else w - p₂ e
private theorem paramDiagCoeff_add_symm (p₂ : G.edgeSet → K) (w : K) {i j : V} (h : G.Adj i j) :
    paramDiagCoeff p₂ w i j h + paramDiagCoeff p₂ w j i h.symm = w := by
  classical
  let e : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr h⟩
  have he : (⟨s(j, i), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) = e := Subtype.ext Sym2.eq_swap
  simp only [paramDiagCoeff, he]
  rcases Sym2.eq_iff.mp (edgeDart_edge e) with ⟨hfi, _⟩ | ⟨hfj, _⟩ <;>
    [simp [e, hfi, h.ne]; simp [e, hfj, h.ne.symm]]
private theorem paramDiagCoeff_edgeDart (p₂ : G.edgeSet → K) (w : K) (e : G.edgeSet) :
    paramDiagCoeff p₂ w (edgeDart e).fst (edgeDart e).snd (edgeDart e).adj = p₂ e := by
  classical
  have he : (⟨(edgeDart e).edge, (edgeDart e).edge_mem⟩ : G.edgeSet) = e :=
    Subtype.ext (edgeDart_edge e)
  simp [paramDiagCoeff, he]

end ParamCoeffs

section ParamSpaceAndDimension

variable (K : Type*) [CommRing K] {V : Type*} [Fintype V] {G : SimpleGraph V}

private noncomputable def paramToEnd [DecidableRel G.Adj]
    (p : (G.Dart → K) × (G.edgeSet → K) × K) : Module.End K (zigzagAlgebra K G) :=
  mkLinearMap K G
    (fun i ↦ (∑ m ∈ (G.neighborFinset i).attach,
        paramVertCoeff p.1 i (adjOfMem G m).symm • arrowGen K G (adjOfMem G m).symm) +
      (∑ n ∈ (G.neighborFinset i).attach,
        paramVertCoeff p.1 i (adjOfMem G n) • arrowGen K G (adjOfMem G n)))
    (fun i j h ↦ paramDiagCoeff p.2.1 p.2.2 i j h • arrowGen K G h +
      paramVertCoeff p.1 j h.symm • cycleGen K G i + paramVertCoeff p.1 i h.symm • cycleGen K G j)
    (fun i ↦ p.2.2 • cycleGen K G i)
private theorem paramToEnd_mem [DecidableRel G.Adj] [Nontrivial V] (hconn : G.Connected)
    (p : (G.Dart → K) × (G.edgeSet → K) × K) :
    paramToEnd K p ∈ derivationLieAlgebra K (zigzagAlgebra K G) := by
  rw [mem_derivationLieAlgebra_zigzagAlgebra_iff K hconn]
  refine ⟨paramVertCoeff p.1, paramDiagCoeff p.2.1 p.2.2, fun h ↦ paramVertCoeff_skew p.1 h,
    fun i ↦ mkLinearMap_vertexIdem K G _ _ _ i, fun h ↦ mkLinearMap_arrowGen K G _ _ _ h,
    fun {i j} h ↦ ?_⟩
  rw [paramDiagCoeff_add_symm p.2.1 p.2.2 h]; exact mkLinearMap_cycleGen K G _ _ _ i

/-- Explicit $K$-linear isomorphism between $\mathrm{Der}_K(Z(\Gamma))$ and
$(G.\mathrm{Dart} \to K) \times (G.\mathrm{edgeSet} \to K) \times K$ ($|\Gamma_0| \ge 2$). -/
noncomputable def derivationEquivParamSpace [DecidableRel G.Adj] [Nontrivial V]
    (hconn : G.Connected) :
    derivationLieAlgebra K (zigzagAlgebra K G) ≃ₗ[K] (G.Dart → K) × (G.edgeSet → K) × K where
  toFun D :=
    (fun d ↦ arrowCoord K G d.adj ((D : Module.End K (zigzagAlgebra K G)) (vertexIdem K G d.fst)),
     fun e ↦ arrowCoord K G (edgeDart e).adj
       ((D : Module.End K (zigzagAlgebra K G)) (arrowGen K G (edgeDart e).adj)),
     cycleWeight K hconn D)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun p := ⟨paramToEnd K p, paramToEnd_mem K hconn p⟩
  left_inv D := by
    apply derivationLieAlgebra.ext; intro x
    refine DFunLike.congr_fun (linearMap_ext_generators K G (fun i ↦ ?_) (fun {i j} h ↦ ?_)
      (fun i ↦ ?_)) x
    · simp only [paramToEnd, mkLinearMap_vertexIdem]
      conv_rhs => rw [derivation_vertexIdem_eq_sum_neighborFinset K G D.2 i]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;>
        [simp [paramVertCoeff_snd, arrowCoord_derivation_vertexIdem_eq_neg K G D.2];
         rw [paramVertCoeff_fst]]
    · simp only [paramToEnd, mkLinearMap_arrowGen, paramVertCoeff_fst, paramVertCoeff_snd]
      conv_rhs => rw [derivation_arrowGen_eq K G D.2 h,
        arrowCoord_derivation_vertexIdem_eq_neg K G D.2 h.symm]
      congr 3; classical
      let e : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr h⟩
      rcases Sym2.eq_iff.mp (edgeDart_edge e) with ⟨hfi, hfj⟩ | ⟨hfj, hfi⟩
      · have hd : edgeDart e = ⟨(i, j), h⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext hfi hfj)
        simp [paramDiagCoeff, e, hd]
      · have hd : edgeDart e = ⟨(j, i), h.symm⟩ := SimpleGraph.Dart.ext _ _ (Prod.ext hfj hfi)
        simp only [paramDiagCoeff, e, hd, h.ne.symm, ↓reduceIte]
        exact (eq_sub_of_add_eq
          (arrowCoord_derivation_arrowGen_add_symm_eq_cycleWeight K hconn D h)).symm
    · simp only [paramToEnd, mkLinearMap_cycleGen]
      exact (derivation_cycleGen_eq_cycleWeight K hconn D i).symm
  right_inv p := by
    rcases p with ⟨p₁, p₂, w⟩; refine Prod.ext (funext fun d ↦ ?_)
      (Prod.ext (funext fun e ↦ ?_) (by simp [cycleWeight_def, paramToEnd]))
    · simp only [paramToEnd, mkLinearMap_vertexIdem, map_add]
      rw [arrowCoord_sum_in_of_ne K G (paramVertCoeff p₁ d.fst) d.adj d.adj.ne.symm,
        arrowCoord_sum_out_self K G (paramVertCoeff p₁ d.fst) d.adj, zero_add, paramVertCoeff_fst]
    · simp only [paramToEnd, mkLinearMap_arrowGen, map_add, map_smul, arrowCoord_arrowGen_self,
        arrowCoord_cycleGen, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact paramDiagCoeff_edgeDart p₂ w e

@[simp] theorem derivationEquivParamSpace_fst_apply [DecidableRel G.Adj] [Nontrivial V]
    (hconn : G.Connected) (D : derivationLieAlgebra K (zigzagAlgebra K G)) (d : G.Dart) :
    (derivationEquivParamSpace K hconn D).1 d = arrowCoord K G d.adj
      ((D : Module.End K (zigzagAlgebra K G)) (vertexIdem K G d.fst)) := by rfl

@[simp] theorem derivationEquivParamSpace_snd_snd_apply [DecidableRel G.Adj] [Nontrivial V]
    (hconn : G.Connected) (D : derivationLieAlgebra K (zigzagAlgebra K G)) :
    (derivationEquivParamSpace K hconn D).2.2 = cycleWeight K hconn D := by rfl

/-- Free $K$-basis of $\mathrm{Der}_K(Z(\Gamma))$ ($|\Gamma_0| \ge 2$). -/
noncomputable def derivationBasis [DecidableRel G.Adj] [Nontrivial V] (hconn : G.Connected) :
    Module.Basis (G.Dart ⊕ G.edgeSet ⊕ Unit) K (derivationLieAlgebra K (zigzagAlgebra K G)) :=
  ((Pi.basisFun K G.Dart).prod ((Pi.basisFun K G.edgeSet).prod
    (Module.Basis.singleton Unit K))).map (derivationEquivParamSpace K hconn).symm

/-- Dimension formula $\dim_K \mathrm{Der}_K(Z(\Gamma)) = 3 |E(\Gamma)| + 1$ for any connected
finite graph $\Gamma$ on at least two vertices. -/
theorem finrank_derivationLieAlgebra_zigzagAlgebra [Nontrivial K] [DecidableRel G.Adj]
    [Nontrivial V] (hconn : G.Connected) :
    Module.finrank K (derivationLieAlgebra K (zigzagAlgebra K G)) =
      3 * G.edgeFinset.card + 1 := by
  rw [Module.finrank_eq_card_basis (derivationBasis K hconn), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, ← Fintype.card_congr (DoubledQuiver.totalArrowEquivDart G),
    DoubledQuiver.card_totalArrow_eq_twice_card_edges, ← G.edgeFinset_card]; omega

end ParamSpaceAndDimension

end Papers.arxiv_2303_00349
