module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v2),
   https://arxiv.org/abs/2304.09830v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Permutahedron Graphs, Coloring, Hoppers, Rana Subgroups, Cosets, and Faces

This module defines the combinatorial, group-theoretic, and graph-theoretic carriers studied in
`arXiv:2304.09830v2`:

1. **Permutahedron and Cuboctahedron Graphs, $\mathcal{G}_{(3)}$, and Restricted Coloring**:
   the 1-skeleton `permutahedronGraph` of the order-$d$ permutahedron on `Equiv.Perm (Fin d)`,
   the rectified `cuboctahedronGraph` on `alternatingGroup (Fin 4)`, the edge-distance sum
   invariant `g3Sum`, `HasConstantG3`, `IsRestrictedColoring`, and `restrictedChromaticNumber`.
2. **BK-Weight, Digit Complementarity, Hoppers, and Jumpers**:
   the digit-complement involution `complementPerm`, the base-$d$ `bkWeight` map, `leftHopper`,
   `rightHopper`, `leftJumper`, and `rightJumper`.
3. **Rana Subgroups, Kevin's Pizza Cosets, Ab-normal Cosets, and Magic-Number Correlators**:
   the binary hypercube XOR translations `xorPerm`, the recursive diadem subgroup `ranaSubgroup`,
   `leftCosetSet`, `rightCosetSet`, `IsNormalSubgroupPred`, `IsAbnormalCoset`, `permInvDist`,
   `intraCorrelator`, and `interCorrelator`.
4. **Permutahedron Ordered-Partition Faces and Hexagon/Square Facets**:
   ordered partitions `IsOrderedFinPartition`, vertex sets `permutahedronFaceVertices` of
   permutahedron faces, and the order-4 facet families `leftHexagon4`, `rightHexagon4`, and
   `squareFace4`.

## Main declarations

- `Papers.arxiv_2304_09830.permutahedronGraph`
- `Papers.arxiv_2304_09830.cuboctahedronGraph`
- `Papers.arxiv_2304_09830.g3Sum`
- `Papers.arxiv_2304_09830.restrictedChromaticNumber`
- `Papers.arxiv_2304_09830.complementPerm`
- `Papers.arxiv_2304_09830.bkWeight`
- `Papers.arxiv_2304_09830.leftHopper`, `Papers.arxiv_2304_09830.rightHopper`
- `Papers.arxiv_2304_09830.ranaSubgroup`
- `Papers.arxiv_2304_09830.IsAbnormalCoset`
- `Papers.arxiv_2304_09830.intraCorrelator`, `Papers.arxiv_2304_09830.interCorrelator`
- `Papers.arxiv_2304_09830.IsOrderedFinPartition`
- `Papers.arxiv_2304_09830.permutahedronFaceVertices`

## Source correspondence

- `main.tex:1052-1135`: `permutahedronGraph`, `cuboctahedronGraph`, `g3Sum`,
  `HasConstantG3`, `IsRestrictedColoring`, `RestrictedColorable`, `restrictedChromaticNumber`.
- `main.tex:1616-1628`: `complementPerm`.
- `main.tex:1671-1764`: `bkWeight`, `leftHopper`, `rightHopper`, `leftJumper`,
  `rightJumper`.
- `main.tex:1834-1925`:
  `xorPerm`, `ranaSubgroup`, `leftCosetSet`, `rightCosetSet`, `IsNormalSubgroupPred`,
  `permInvDist`, `intraCorrelator`, `interCorrelator`.
- `main.tex:1980-1993`: `IsAbnormalCoset`.
- `main.tex:2088-2186`:
  `IsOrderedFinPartition`, `permutahedronFaceVertices`, `leftHexagon4`, `rightHexagon4`,
  `squareFace4`.

## Formalization Notes

None in definitions; statement repairs for downstream equations and tables are proved in the
corresponding section modules and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_09830

/-! ### 1. Permutahedron and Cuboctahedron Graphs, $\mathcal{G}_{(3)}$, and Coloring -/

/-- The $i$-th simple adjacent transposition $(i, i+1)$ in `Equiv.Perm (Fin d)`. -/
def adjacentSwap {d : ℕ} (i : Fin (d - 1)) : Equiv.Perm (Fin d) :=
  Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

lemma adjacentSwap_def {d : ℕ} (i : Fin (d - 1)) :
    adjacentSwap i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := (rfl)

lemma adjacentSwap_eq_permCoxeterSystem_simple {d : ℕ} (i : Fin (d - 1)) :
    adjacentSwap i = (TauCeti.permCoxeterSystem d).simple i := by
  rw [adjacentSwap, TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  congr 1 <;> apply Fin.ext <;> simp

@[simp]
lemma adjacentSwap_mul_self {d : ℕ} (i : Fin (d - 1)) :
    adjacentSwap i * adjacentSwap i = 1 :=
  Equiv.swap_mul_self _ _

@[simp]
lemma adjacentSwap_inv {d : ℕ} (i : Fin (d - 1)) :
    (adjacentSwap i)⁻¹ = adjacentSwap i :=
  Equiv.swap_inv _ _

lemma adjacentSwap_ne_one {d : ℕ} (i : Fin (d - 1)) :
    adjacentSwap i ≠ 1 := by
  rw [adjacentSwap_eq_permCoxeterSystem_simple]
  exact (TauCeti.permCoxeterSystem d).simple_ne_one i

/-- The 1-skeleton of the order-$d$ permutahedron on `Equiv.Perm (Fin d)` under weak right Bruhat
adjacency, connecting $\sigma$ and $\sigma s_i$ for each adjacent transposition $s_i$. -/
def permutahedronGraph (d : ℕ) : SimpleGraph (Equiv.Perm (Fin d)) where
  Adj σ τ := ∃ i : Fin (d - 1), τ = σ * adjacentSwap i
  symm := ⟨by
    rintro σ τ ⟨i, rfl⟩
    exact ⟨i, by rw [mul_assoc, adjacentSwap_mul_self, mul_one]⟩⟩
  loopless := ⟨by
    rintro σ ⟨i, h⟩
    have hi : adjacentSwap i = 1 := mul_left_cancel (h.symm.trans (mul_one σ).symm)
    exact adjacentSwap_ne_one i hi⟩

@[simp]
lemma permutahedronGraph_adj {d : ℕ} (σ τ : Equiv.Perm (Fin d)) :
    (permutahedronGraph d).Adj σ τ ↔ ∃ i : Fin (d - 1), τ = σ * adjacentSwap i := (Iff.rfl)

/-- Decidable adjacency on `permutahedronGraph d`. -/
instance instDecidableRelPermutahedronAdj (d : ℕ) :
    DecidableRel (permutahedronGraph d).Adj :=
  fun σ τ ↦ decidable_of_iff (∃ i : Fin (d - 1), τ = σ * adjacentSwap i)
    (permutahedronGraph_adj σ τ).symm

/-- The four Coxeter length-2 three-cycles on `Fin 4` generating the edges of the rectified
cuboctahedron on the twelve even permutations `alternatingGroup (Fin 4)`. -/
def cuboctahedronSteps : Finset (Equiv.Perm (Fin 4)) :=
  { adjacentSwap (d := 4) 0 * adjacentSwap (d := 4) 1,
    adjacentSwap (d := 4) 1 * adjacentSwap (d := 4) 0,
    adjacentSwap (d := 4) 1 * adjacentSwap (d := 4) 2,
    adjacentSwap (d := 4) 2 * adjacentSwap (d := 4) 1 }

lemma cuboctahedronSteps_def :
    cuboctahedronSteps =
      { adjacentSwap (d := 4) 0 * adjacentSwap (d := 4) 1,
        adjacentSwap (d := 4) 1 * adjacentSwap (d := 4) 0,
        adjacentSwap (d := 4) 1 * adjacentSwap (d := 4) 2,
        adjacentSwap (d := 4) 2 * adjacentSwap (d := 4) 1 } := (rfl)

private lemma inv_mem_cuboctahedronSteps {g : Equiv.Perm (Fin 4)}
    (hg : g ∈ cuboctahedronSteps) : g⁻¹ ∈ cuboctahedronSteps := by
  simp only [cuboctahedronSteps, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl <;> simp [mul_inv_rev]

private lemma one_notMem_cuboctahedronSteps : (1 : Equiv.Perm (Fin 4)) ∉ cuboctahedronSteps := by
  simp only [cuboctahedronSteps, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · exact absurd (congrArg (· 0) h) (by decide)
  · exact absurd (congrArg (· 0) h) (by decide)
  · exact absurd (congrArg (· 1) h) (by decide)
  · exact absurd (congrArg (· 1) h) (by decide)

/-- The 1-skeleton of the cuboctahedron obtained by rectifying the truncated octahedron onto its
twelve even vertices `alternatingGroup (Fin 4)`. -/
def cuboctahedronGraph : SimpleGraph (alternatingGroup (Fin 4)) where
  Adj u v := (u.1⁻¹ * v.1) ∈ cuboctahedronSteps
  symm := ⟨by
    intro u v h
    have hinv : (u.1⁻¹ * v.1)⁻¹ = v.1⁻¹ * u.1 := by group
    rw [← hinv]
    exact inv_mem_cuboctahedronSteps h⟩
  loopless := ⟨fun u h ↦ one_notMem_cuboctahedronSteps (by simpa using h)⟩

@[simp]
lemma cuboctahedronGraph_adj (u v : alternatingGroup (Fin 4)) :
    cuboctahedronGraph.Adj u v ↔ (u.1⁻¹ * v.1) ∈ cuboctahedronSteps := (Iff.rfl)

/-- Decidable adjacency on `cuboctahedronGraph`. -/
instance instDecidableRelCuboctahedronAdj : DecidableRel cuboctahedronGraph.Adj :=
  fun u v ↦ decidable_of_iff ((u.1⁻¹ * v.1) ∈ cuboctahedronSteps)
    (cuboctahedronGraph_adj u v).symm

/-- The $\mathcal{G}_{(3)}$ edge-distance sum from a fiducial vertex `v` to all vertices in a
subset `S` of a graph `G`. -/
noncomputable def g3Sum {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  ∑ w ∈ S, G.dist v w

lemma g3Sum_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    g3Sum G S v = ∑ w ∈ S, G.dist v w := (rfl)

@[simp]
lemma g3Sum_erase_self {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    ∑ w ∈ S.erase v, G.dist v w = g3Sum G S v := by
  by_cases hv : v ∈ S
  · have h := Finset.add_sum_erase S (fun w ↦ G.dist v w) hv
    rw [SimpleGraph.dist_self, zero_add] at h
    exact h
  · rw [Finset.erase_eq_of_notMem hv, g3Sum_def]

/-- A vertex labeling `col : V → C` has constant $\mathcal{G}_{(3)}$ value `val` if every vertex
`v` has distance sum `val` to the vertices sharing its color. -/
def HasConstantG3 {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) (col : V → C) (val : ℕ) : Prop :=
  ∀ v : V, g3Sum G (Finset.univ.filter fun w ↦ col w = col v) v = val

@[simp]
lemma hasConstantG3_iff {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) (col : V → C) (val : ℕ) :
    HasConstantG3 G col val ↔
      ∀ v : V, g3Sum G (Finset.univ.filter fun w ↦ col w = col v) v = val := (Iff.rfl)

/-- A proper graph coloring `col : G.Coloring C` satisfies the restricted coloring condition with
value `val` if `col` is surjective onto `C` and has constant $\mathcal{G}_{(3)}$ value `val`. -/
def IsRestrictedColoring {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) (col : G.Coloring C) (val : ℕ) : Prop :=
  Function.Surjective col ∧ HasConstantG3 G col val

@[simp]
lemma isRestrictedColoring_iff {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) (col : G.Coloring C) (val : ℕ) :
    IsRestrictedColoring G col val ↔ Function.Surjective col ∧ HasConstantG3 G col val := (Iff.rfl)

/-- A graph `G` is restrictedly `n`-colorable if it admits a restricted proper `Fin n`-coloring
for some constant $\mathcal{G}_{(3)}$ value. -/
def RestrictedColorable {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (col : G.Coloring (Fin n)) (val : ℕ), IsRestrictedColoring G col val

@[simp]
lemma restrictedColorable_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    RestrictedColorable G n ↔
      ∃ (col : G.Coloring (Fin n)) (val : ℕ), IsRestrictedColoring G col val := (Iff.rfl)

/-- The restricted chromatic number of a finite graph `G`: the minimum number of colors `n` in
`ℕ∞` for which `G` admits a proper `Fin n`-coloring with a color-independent constant
$\mathcal{G}_{(3)}$ invariant (evaluating to `⊤` if none exists). -/
noncomputable def restrictedChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ {m : ℕ | RestrictedColorable G m}, (n : ℕ∞)

lemma restrictedChromaticNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    restrictedChromaticNumber G = ⨅ n ∈ {m : ℕ | RestrictedColorable G m}, (n : ℕ∞) := (rfl)

/-! ### 2. Digit Complementarity, BK-Weight, Hoppers, and Jumpers -/

/-- The digit-complementarity involution $\bar{\sigma}(i) = d - 1 - \sigma(i)$ (1-based
$d + 1 - \sigma(i)$) on `Equiv.Perm (Fin d)`, realized as left multiplication by `Fin.revPerm`. -/
def complementPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  Fin.revPerm * σ

lemma complementPerm_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    complementPerm σ = Fin.revPerm * σ := (rfl)

@[simp]
lemma complementPerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    complementPerm σ i = (σ i).rev := (rfl)

/-- The base-$d$ BK-weight $\sum_{i=0}^{d-1} (\sigma(i) + 1) d^{d - 1 - i}$ of a permutation
`σ : Equiv.Perm (Fin d)` reading 1-based bracket digits from left to right. -/
def bkWeight {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ :=
  ∑ i : Fin d, ((σ i).val + 1) * d ^ (d - 1 - i.val)

lemma bkWeight_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    bkWeight σ = ∑ i : Fin d, ((σ i).val + 1) * d ^ (d - 1 - i.val) := (rfl)

/-- Left hopping operator $\mathcal{H}^{(L)}_A = \mathcal{P}_A \mathcal{P}_1^{-1}$ relative to a
reference (lightest-weight) permutation `p1`. -/
def leftHopper {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  pA * p1⁻¹

/-- Right hopping operator $\mathcal{H}^{(R)}_A = \mathcal{P}_1^{-1} \mathcal{P}_A$ relative to a
reference (lightest-weight) permutation `p1`. -/
def rightHopper {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  p1⁻¹ * pA

/-- Left jumping operator $\mathcal{J}^{(L)}_{AB} = \mathcal{P}_A \mathcal{P}_B^{-1}$. -/
def leftJumper {d : ℕ} (pA pB : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  pA * pB⁻¹

/-- Right jumping operator $\mathcal{J}^{(R)}_{BA} = \mathcal{P}_B^{-1} \mathcal{P}_A$
satisfying $\mathcal{P}_A = \mathcal{P}_B \mathcal{J}^{(R)}_{BA}$. -/
def rightJumper {d : ℕ} (pB pA : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  pB⁻¹ * pA

@[simp]
lemma leftHopper_apply_eq {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) :
    leftHopper p1 pA = pA * p1⁻¹ := (rfl)

@[simp]
lemma rightHopper_apply_eq {d : ℕ} (p1 pA : Equiv.Perm (Fin d)) :
    rightHopper p1 pA = p1⁻¹ * pA := (rfl)

@[simp]
lemma leftJumper_apply_eq {d : ℕ} (pA pB : Equiv.Perm (Fin d)) :
    leftJumper pA pB = pA * pB⁻¹ := (rfl)

@[simp]
lemma rightJumper_apply_eq {d : ℕ} (pB pA : Equiv.Perm (Fin d)) :
    rightJumper pB pA = pB⁻¹ * pA := (rfl)

/-! ### 3. Rana Subgroups, Cosets, Ab-normal Cosets, and Magic-Number Correlators -/

/-- Bitwise XOR translation permutation $i \mapsto i \oplus v$ on `Fin (2 ^ n)`. -/
def xorPerm {n : ℕ} (v : Fin (2 ^ n)) : Equiv.Perm (Fin (2 ^ n)) where
  toFun i := ⟨i.val ^^^ v.val, Nat.xor_lt_two_pow i.isLt v.isLt⟩
  invFun i := ⟨i.val ^^^ v.val, Nat.xor_lt_two_pow i.isLt v.isLt⟩
  left_inv i := by ext; simp [Nat.xor_assoc]
  right_inv i := by ext; simp [Nat.xor_assoc]

@[simp]
lemma xorPerm_apply_val {n : ℕ} (v i : Fin (2 ^ n)) :
    (xorPerm v i).val = i.val ^^^ v.val := (rfl)

@[simp]
lemma xorPerm_zero (n : ℕ) : xorPerm (0 : Fin (2 ^ n)) = 1 := by
  ext i
  change i.val ^^^ (0 : Fin (2 ^ n)).val = i.val
  have h0 : (0 : Fin (2 ^ n)).val = 0 := Fin.val_zero (2 ^ n)
  rw [h0, Nat.xor_zero]

@[simp]
lemma xorPerm_mul {n : ℕ} (u v : Fin (2 ^ n)) :
    xorPerm u * xorPerm v =
      xorPerm ⟨v.val ^^^ u.val, Nat.xor_lt_two_pow v.isLt u.isLt⟩ := by
  ext i
  simp [Equiv.Perm.mul_apply, Nat.xor_assoc]

lemma xorPerm_self_mul {n : ℕ} (v : Fin (2 ^ n)) :
    xorPerm v * xorPerm v = 1 := by
  rw [xorPerm_mul]
  convert xorPerm_zero n
  rw [Nat.xor_self, Fin.val_zero]

/-- The recursive Rana (diadem) subgroup $\mathcal{R}_{2^n} \le S_{2^n}$ generated by binary
hypercube XOR translations, giving Klein's Vierergruppe $V = \mathcal{R}_4$ for $n = 2$, the Rana
octet $\mathcal{R}_8$ for $n = 3$, and $\mathcal{R}_{16}$ for $n = 4$. -/
def ranaSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ n))) where
  carrier := Set.range (xorPerm (n := n))
  one_mem' := ⟨0, xorPerm_zero n⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨⟨v.val ^^^ u.val, Nat.xor_lt_two_pow v.isLt u.isLt⟩, (xorPerm_mul u v).symm⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, (mul_eq_one_iff_inv_eq.mp (xorPerm_self_mul v)).symm⟩

@[simp]
lemma mem_ranaSubgroup_iff {n : ℕ} (σ : Equiv.Perm (Fin (2 ^ n))) :
    σ ∈ ranaSubgroup n ↔ ∃ v : Fin (2 ^ n), xorPerm v = σ := (Iff.rfl)

/-- Decidable membership in `ranaSubgroup n`. -/
instance instDecidablePredMemRanaSubgroup (n : ℕ) :
    DecidablePred (· ∈ ranaSubgroup n) :=
  fun σ ↦ decidable_of_iff (∃ v : Fin (2 ^ n), xorPerm v = σ) (mem_ranaSubgroup_iff σ).symm

/-- Left coset $g \mathcal{H} = \{g h \mid h \in \mathcal{H}\}$ of a subgroup `H` as a `Finset`. -/
def leftCosetSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) : Finset G :=
  (Finset.univ.filter (· ∈ H)).image (fun h ↦ g * h)

/-- Right coset $\mathcal{H} g = \{h g \mid h \in \mathcal{H}\}$ of a subgroup `H` (also denoted
as a Kevin's Pizza slice $\mathrm{KP}^{(n)}$ when `H` is the diadem subgroup). -/
def rightCosetSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) : Finset G :=
  (Finset.univ.filter (· ∈ H)).image (fun h ↦ h * g)

@[simp]
lemma mem_leftCosetSet_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g x : G) :
    x ∈ leftCosetSet H g ↔ ∃ h ∈ H, g * h = x := by
  simp only [leftCosetSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
lemma mem_rightCosetSet_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g x : G) :
    x ∈ rightCosetSet H g ↔ ∃ h ∈ H, h * g = x := by
  simp only [rightCosetSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Source-definition predicate for a normal subgroup: $\forall x \in X, \forall g \in G,
g^{-1} x g \in X$ (equivalent to `X.Normal`). -/
def IsNormalSubgroupPred {G : Type*} [Group G] (X : Subgroup G) : Prop :=
  ∀ x ∈ X, ∀ g : G, g⁻¹ * x * g ∈ X

@[simp]
lemma isNormalSubgroupPred_iff {G : Type*} [Group G] (X : Subgroup G) :
    IsNormalSubgroupPred X ↔ ∀ x ∈ X, ∀ g : G, g⁻¹ * x * g ∈ X := (Iff.rfl)

/-- A Kevin's Pizza slice `KP` (right coset of a diadem subgroup `O`) is an **ab-normal coset** if
$O g = g O$ for every $g \in \mathrm{KP}$. -/
def IsAbnormalCoset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (O : Subgroup G) [DecidablePred (· ∈ O)] (KP : Finset G) : Prop :=
  (∃ g₀ : G, KP = rightCosetSet O g₀) ∧
    ∀ g ∈ KP, rightCosetSet O g = leftCosetSet O g

@[simp]
lemma isAbnormalCoset_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (O : Subgroup G) [DecidablePred (· ∈ O)] (KP : Finset G) :
    IsAbnormalCoset O KP ↔
      (∃ g₀ : G, KP = rightCosetSet O g₀) ∧
        ∀ g ∈ KP, rightCosetSet O g = leftCosetSet O g := (Iff.rfl)

/-- Weak Bruhat / inversion distance $d(\pi, \sigma) = |\mathrm{Inv}(\pi^{-1} \sigma)|$ on
`Equiv.Perm (Fin d)`. -/
def permInvDist {d : ℕ} (π σ : Equiv.Perm (Fin d)) : ℕ :=
  (Finset.univ.inversions (π⁻¹ * σ)).card

lemma permInvDist_def {d : ℕ} (π σ : Equiv.Perm (Fin d)) :
    permInvDist π σ = (Finset.univ.inversions (π⁻¹ * σ)).card := (rfl)

/-- The intra-tet correlator $\mathrm{Intra}_\pi(\mathcal{A}) = \sum_{\alpha \in \mathcal{A}}
d(\pi, \alpha)$ using permutahedron Bruhat/inversion distance. -/
def intraCorrelator {d : ℕ} (A : Finset (Equiv.Perm (Fin d))) (π : Equiv.Perm (Fin d)) : ℕ :=
  ∑ α ∈ A, permInvDist π α

/-- The inter-tet correlator $\mathrm{Inter}_\pi(\mathcal{A}, \mathcal{B}) =
\sum_{\beta \in \mathcal{B}} d(\pi, \beta)$ using permutahedron Bruhat/inversion distance. -/
def interCorrelator {d : ℕ} (B : Finset (Equiv.Perm (Fin d))) (π : Equiv.Perm (Fin d)) : ℕ :=
  ∑ β ∈ B, permInvDist π β

lemma intraCorrelator_def {d : ℕ} (A : Finset (Equiv.Perm (Fin d))) (π : Equiv.Perm (Fin d)) :
    intraCorrelator A π = ∑ α ∈ A, permInvDist π α := (rfl)

lemma interCorrelator_def {d : ℕ} (B : Finset (Equiv.Perm (Fin d))) (π : Equiv.Perm (Fin d)) :
    interCorrelator B π = ∑ β ∈ B, permInvDist π β := (rfl)

/-! ### 4. Permutahedron Ordered-Partition Faces and Order-4 Facets -/

/-- A list `L` of finite subsets of `Fin d` is an ordered set partition of `Fin d` if every block
is nonempty, the blocks are pairwise disjoint, and their union is `Finset.univ`. -/
def IsOrderedFinPartition {d : ℕ} (L : List (Finset (Fin d))) : Prop :=
  (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = Finset.univ

@[simp]
lemma isOrderedFinPartition_iff {d : ℕ} (L : List (Finset (Fin d))) :
    IsOrderedFinPartition L ↔
      (∀ B ∈ L, B.Nonempty) ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = Finset.univ := (Iff.rfl)

/-- Vertex set of the face of the order-$d$ permutahedron indexed by an ordered partition `L` of
`Fin d`: permutations `σ` placing every symbol in earlier blocks strictly to the left of every
symbol in later blocks (`σ⁻¹ x < σ⁻¹ y`). -/
def permutahedronFaceVertices {d : ℕ} (L : List (Finset (Fin d))) : Finset (Equiv.Perm (Fin d)) :=
  Finset.univ.filter fun σ ↦
    ∀ p q : Fin L.length, p < q → ∀ x ∈ L.get p, ∀ y ∈ L.get q, σ⁻¹ x < σ⁻¹ y

@[simp]
lemma mem_permutahedronFaceVertices_iff {d : ℕ} (L : List (Finset (Fin d)))
    (σ : Equiv.Perm (Fin d)) :
    σ ∈ permutahedronFaceVertices L ↔
      ∀ p q : Fin L.length, p < q → ∀ x ∈ L.get p, ∀ y ∈ L.get q, σ⁻¹ x < σ⁻¹ y := by
  simp only [permutahedronFaceVertices, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Left hexagonal facet of `permutahedronGraph 4` placing symbol `a` at index `0` (`σ 0 = a`). -/
def leftHexagon4 (a : Fin 4) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ 0 = a

/-- Right hexagonal facet of `permutahedronGraph 4` placing symbol `a` at index `3` (`σ 3 = a`). -/
def rightHexagon4 (a : Fin 4) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ 3 = a

/-- Square facet of `permutahedronGraph 4` placing a 2-element subset `S ⊆ Fin 4` in the first two
positions (`{σ 0, σ 1} = S`). -/
def squareFace4 (S : Finset (Fin 4)) : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ ({σ 0, σ 1} : Finset (Fin 4)) = S

@[simp]
lemma mem_leftHexagon4_iff (a : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    σ ∈ leftHexagon4 a ↔ σ 0 = a := by
  simp only [leftHexagon4, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
lemma mem_rightHexagon4_iff (a : Fin 4) (σ : Equiv.Perm (Fin 4)) :
    σ ∈ rightHexagon4 a ↔ σ 3 = a := by
  simp only [rightHexagon4, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
lemma mem_squareFace4_iff (S : Finset (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    σ ∈ squareFace4 S ↔ ({σ 0, σ 1} : Finset (Fin 4)) = S := by
  simp only [squareFace4, Finset.mem_filter, Finset.mem_univ, true_and]

end Papers.arxiv_2304_09830
