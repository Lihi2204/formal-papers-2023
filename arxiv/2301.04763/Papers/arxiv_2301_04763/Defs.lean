module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Akane Kanno, Ryota
   Ueji, "Behaviors of pairs of dimensions and depths of edge ideals", arXiv:2301.04763,
   https://arxiv.org/abs/2301.04763, DOI: https://doi.org/10.1080/00927872.2023.2186698.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim
public import Mathlib.RingTheory.Depth.Basic

/-!
# Depth–Dimension Pair Sets of Graph Edge Ideals (`arXiv:2301.04763v2`, Sections 1–3)

This module formalizes the core sets of depth–dimension pairs of edge rings of finite connected
simple graphs and finite connected chordal simple graphs from Akihiro Higashitani, Akane Kanno,
and Ryota Ueji, *Behaviors of pairs of dimensions and depths of edge ideals*
(`arXiv:2301.04763v2`), together with the integer lattice sets $C^*(n)$, $C^-(n)$, and $C'(n)$,
their algebraic characterizations, and explicit evaluations for $n \le 13$.

1. **Sets of depth–dimension pairs on connected and chordal simple graphs**:
   For a field `k` and vertex count `n : ℕ`, `graphDepthDim k n`
   ($\mathrm{Graph}_{\mathrm{depth},\dim}(n)$) and `chordalGraphDepthDim k n`
   ($\mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n)$) collect all pairs `(a, b) : ℤ × ℤ`
   arising as the homogeneous maximal-ideal depth
   `Ideal.depth (MvPolynomial.idealOfVars (Fin n) k) (ModuleCat.of _ (G.EdgeRing k))` and Krull
   dimension `ringKrullDim (G.EdgeRing k)` of a connected (respectively, connected chordal) simple
   graph `G : SimpleGraph (Fin n)`.
2. **Combinatorial candidate sets $C^*(n)$, $C^-(n)$, and $C'(n)$**:
   `cStar n`, `cMinus n`, and `cPrime n` formalize the lattice sets $C^*(n)$, $C^-(n)$, and
   $C'(n)$, together with the ceiling-free multiplicative criterion
   `(a, b) ∈ cStar n ↔ 1 ≤ a ∧ a ≤ b ∧ b ≤ n - 1 ∧ b ≤ (n - b) * (b - a + 1)`, the inclusion
   `cMinus n ⊆ cStar n` for `2 ≤ n`, the sufficient condition `a + b ≤ n`, and closed-form
   characterizations on the diagonal `(b, b)` and high-dimension slices `(a, n - 2)` and
   `(a, n - 3)`.
3. **Explicit evaluations for small vertex counts**:
   Complete determinations of `cPrime n` for `n ≤ 13` (showing every element of `cPrime n` for
   `n ≤ 12` has second coordinate `n - 3` or `n - 2`, while `cPrime 13` acquires `(8, 9)`) and
   exact decompositions of `cStar n` relative to `cMinus n` for `2 ≤ n ≤ 12`.

## Main declarations

- `graphDepthDim`, `chordalGraphDepthDim`, `chordalGraphDepthDim_subset_graphDepthDim`,
  `graphDepthDim_zero`, `chordalGraphDepthDim_zero`
- `cStar`, `cMinus`, `cPrime`, `cStar_zero`, `cStar_one`
- `mem_cStar_iff_mul`, `mem_cMinus_iff_div`, `cMinus_subset_cStar`, `mem_cMinus_of_add_le`,
  `mem_cStar_of_add_le`
- `mem_cStar_self_iff`, `mem_cStar_self_iff_of_one_le`, `mem_cStar_sub_two_iff`,
  `mem_cStar_sub_two_iff_floor`, `mem_cStar_sub_three_iff`, `mem_cStar_sub_three_iff_floor`
- `cPrime_eq_empty_of_le_six`, `cPrime_seven`, `cPrime_eight`, `cPrime_nine`, `cPrime_ten`,
  `cPrime_eleven`, `cPrime_twelve`, `cPrime_thirteen`, `mem_cPrime_le_twelve`,
  `mem_cPrime_thirteen_iff_cases`
- `cStar_eq_cMinus_of_small`, `cStar_nine`, `cStar_eleven`, `cStar_twelve`,
  `six_six_notMem_cStar_eleven`, `cStar_eleven_ne_cMinus_union_with_six_six`,
  `eight_nine_notMem_cStar_twelve`, `cStar_twelve_ne_cMinus_union_with_eight_nine`

## Source correspondence

- Source document: `main.tex` (`arXiv:2301.04763v2`).
- Section 1 (Introduction, lines 153–186): `graphDepthDim`, `chordalGraphDepthDim`, `cStar`,
  `chordalGraphDepthDim_subset_graphDepthDim`.
- Section 2.4 (`On the sets C^*(n) and C^-(n)`, lines 298–312): `cMinus`,
  `cMinus_subset_cStar`, `mem_cMinus_of_add_le`, `mem_cStar_of_add_le`.
- Section 3 (`\label{sec:main1}`, lines 326, 340–345, 412, 648–680):
  `mem_cStar_self_iff`, `mem_cStar_sub_two_iff`, `mem_cStar_sub_two_iff_floor`,
  `mem_cStar_sub_three_iff`, `mem_cStar_sub_three_iff_floor`, `cPrime`,
  `cPrime_eq_empty_of_le_six`, `cPrime_seven`–`cPrime_thirteen`, `mem_cPrime_le_twelve`,
  `mem_cPrime_thirteen_iff_cases`, `cStar_eq_cMinus_of_small`, `cStar_nine`, `cStar_eleven`,
  `cStar_twelve`.
- Section 4.2 (`\label{goal}`, lines 786–792): `mem_cStar_iff_mul`.

## Formalization Notes

- **Statement discrepancies in Example 3.5 (`\label{ex:C^*}`, `main.tex` lines 676–677,
  `arXiv:2301.04763v2`)**:
  In Example 3.5, the displayed equations for $n = 11$ and $n = 12$ list
  $C^*(11) = C^-(11) \cup \{(6, 6), (6, 7), (6, 8)\}$ and
  $C^*(12) = C^-(12) \cup \{(7, 8), (7, 9), (8, 9)\}$. Under the paper's definition of $C^*(n)$
  (`main.tex` line 156), neither $(6, 6) \in C^*(11)$ nor $(8, 9) \in C^*(12)$ holds:
  for $(a, b) = (6, 6)$ and $n = 11$, $b + 1 - \lceil 6 / (11 - 6) \rceil = 7 - 2 = 5 < 6$
  (consistent with Proposition 3.1, which requires $2b \le n$); for $(a, b) = (8, 9)$ and $n = 12$,
  $b + 1 - \lceil 9 / (12 - 9) \rceil = 10 - 3 = 7 < 8$ (consistent with `main.tex` line 653, which
  lists $(8, 9) \in C'(12)$). Both exclusions and the resulting inequalities of sets are proved in
  `six_six_notMem_cStar_eleven`, `cStar_eleven_ne_cMinus_union_with_six_six`,
  `eight_nine_notMem_cStar_twelve`, and `cStar_twelve_ne_cMinus_union_with_eight_nine`, alongside
  the exact decompositions `cStar_eleven` (`C^*(11) = C^-(11) ∪ {(6, 7), (6, 8)}`) and
  `cStar_twelve` (`C^*(12) = C^-(12) ∪ {(7, 8), (7, 9)}`).
-/

public section

namespace Papers.arxiv_2301_04763

open SimpleGraph

/-! ### 1. Depth–Dimension Pair Sets of Connected and Chordal Simple Graphs -/

section GraphDepthDim

/-- The set $\mathrm{Graph}_{\mathrm{depth},\dim}(n) \subseteq \mathbb{Z}^2$ of pairs `(a, b)` of
homogeneous maximal-ideal depth and Krull dimension of the edge ring `G.EdgeRing k` over a field
`k` as `G` ranges over connected simple graphs on `Fin n`. -/
def graphDepthDim (k : Type*) [Field k] (n : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ G : SimpleGraph (Fin n), G.Connected ∧
    ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
      Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
        (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
      ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞)}

/-- Definitional expansion of `graphDepthDim`. -/
lemma graphDepthDim_def (k : Type*) [Field k] (n : ℕ) :
    graphDepthDim k n =
      {p | ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
          Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
            (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
          ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞)} := by
  rfl

/-- Membership characterization for `graphDepthDim`. -/
@[simp, grind =]
theorem mem_graphDepthDim_iff {k : Type*} [Field k] {n : ℕ} {p : ℤ × ℤ} :
    p ∈ graphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
          Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
            (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
          ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞) :=
  Iff.rfl

/-- Natural-number pair membership in `graphDepthDim`. -/
theorem natCast_mem_graphDepthDim_iff {k : Type*} [Field k] {n a b : ℕ} :
    ((a : ℤ), (b : ℤ)) ∈ graphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧
        Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
          (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
        ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞) := by
  simp only [mem_graphDepthDim_iff, Prod.mk.injEq, Nat.cast_inj]
  refine ⟨fun ⟨G, hG, a', b', ⟨ha, hb⟩, hdep, hdim⟩ ↦ ⟨G, hG, ha ▸ hdep, hb ▸ hdim⟩,
    fun ⟨G, hG, hdep, hdim⟩ ↦ ⟨G, hG, a, b, ⟨rfl, rfl⟩, hdep, hdim⟩⟩

/-- The set $\mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n) \subseteq \mathbb{Z}^2$ of
pairs `(a, b)` of homogeneous maximal-ideal depth and Krull dimension of `G.EdgeRing k` over a
field `k` as `G` ranges over connected chordal simple graphs on `Fin n`. -/
def chordalGraphDepthDim (k : Type*) [Field k] (n : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsChordal ∧
    ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
      Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
        (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
      ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞)}

/-- Definitional expansion of `chordalGraphDepthDim`. -/
lemma chordalGraphDepthDim_def (k : Type*) [Field k] (n : ℕ) :
    chordalGraphDepthDim k n =
      {p | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsChordal ∧
        ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
          Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
            (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
          ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞)} := by
  rfl

/-- Membership characterization for `chordalGraphDepthDim`. -/
@[simp, grind =]
theorem mem_chordalGraphDepthDim_iff {k : Type*} [Field k] {n : ℕ} {p : ℤ × ℤ} :
    p ∈ chordalGraphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsChordal ∧
        ∃ a b : ℕ, p = ((a : ℤ), (b : ℤ)) ∧
          Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
            (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
          ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞) :=
  Iff.rfl

/-- Natural-number pair membership in `chordalGraphDepthDim`. -/
theorem natCast_mem_chordalGraphDepthDim_iff {k : Type*} [Field k] {n a b : ℕ} :
    ((a : ℤ), (b : ℤ)) ∈ chordalGraphDepthDim k n ↔
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsChordal ∧
        Ideal.depth (MvPolynomial.idealOfVars (Fin n) k)
          (ModuleCat.of (MvPolynomial (Fin n) k) (G.EdgeRing k)) = (a : ℕ∞) ∧
        ringKrullDim (G.EdgeRing k) = (b : WithBot ℕ∞) := by
  simp only [mem_chordalGraphDepthDim_iff, Prod.mk.injEq, Nat.cast_inj]
  refine ⟨fun ⟨G, hG, hch, a', b', ⟨ha, hb⟩, hdep, hdim⟩ ↦ ⟨G, hG, hch, ha ▸ hdep, hb ▸ hdim⟩,
    fun ⟨G, hG, hch, hdep, hdim⟩ ↦ ⟨G, hG, hch, a, b, ⟨rfl, rfl⟩, hdep, hdim⟩⟩

/-- Every depth–dimension pair realized by a connected chordal graph on `Fin n` is realized by a
connected graph on `Fin n`. -/
theorem chordalGraphDepthDim_subset_graphDepthDim (k : Type*) [Field k] (n : ℕ) :
    chordalGraphDepthDim k n ⊆ graphDepthDim k n :=
  fun _ ⟨G, hconn, _, hex⟩ ↦ ⟨G, hconn, hex⟩

/-- No simple graph on `Fin 0` is connected, so `graphDepthDim k 0` is empty. -/
@[simp]
theorem graphDepthDim_zero (k : Type*) [Field k] : graphDepthDim k 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨G, hconn, _⟩ ↦ ?_
  obtain ⟨v⟩ := hconn.nonempty
  exact Fin.elim0 v

/-- No simple graph on `Fin 0` is connected, so `chordalGraphDepthDim k 0` is empty. -/
@[simp]
theorem chordalGraphDepthDim_zero (k : Type*) [Field k] : chordalGraphDepthDim k 0 = ∅ :=
  Set.eq_empty_of_subset (chordalGraphDepthDim_subset_graphDepthDim k 0) (graphDepthDim_zero k)

end GraphDepthDim

/-! ### 2. Combinatorial Lattice Sets $C^*(n)$, $C^-(n)$, and $C'(n)$ -/

section CandidateSets

/-- The integer lattice set
$C^*(n) = \{(a, b) \in \mathbb{Z}^2 : 1 \le a \le b \le n - 1,\;
a \le b + 1 - \lceil b / (n - b) \rceil\}$. -/
def cStar (n : ℕ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1 ∧
    p.1 ≤ p.2 + 1 - ⌈(p.2 : ℚ) / ((n : ℚ) - (p.2 : ℚ))⌉}

/-- Definitional expansion of `cStar`. -/
lemma cStar_def (n : ℕ) :
    cStar n =
      {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1 ∧
        p.1 ≤ p.2 + 1 - ⌈(p.2 : ℚ) / ((n : ℚ) - (p.2 : ℚ))⌉} := by
  rfl

/-- Membership characterization for `cStar`. -/
@[simp, grind =]
theorem mem_cStar_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cStar n ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1 ∧
        p.1 ≤ p.2 + 1 - ⌈(p.2 : ℚ) / ((n : ℚ) - (p.2 : ℚ))⌉ :=
  Iff.rfl

/-- `cStar 0` is empty since `1 ≤ a ≤ b ≤ -1` is unsatisfiable. -/
@[simp]
theorem cStar_zero : cStar 0 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_cStar_iff, Nat.cast_zero, zero_sub, Set.mem_empty_iff_false, iff_false]
  omega

/-- `cStar 1` is empty since `1 ≤ a ≤ b ≤ 0` is unsatisfiable. -/
@[simp]
theorem cStar_one : cStar 1 = ∅ := by
  ext ⟨a, b⟩
  simp only [mem_cStar_iff, Nat.cast_one, sub_self, Set.mem_empty_iff_false, iff_false]
  omega

/-- The integer lattice subset
$C^-(n) = \{(1, n - 1)\} \cup \{(a, b) \in \mathbb{Z}^2 :
1 \le a \le b,\; a \le \lfloor n / 2 \rfloor,\; b \le n - 2\}$. -/
def cMinus (n : ℕ) : Set (ℤ × ℤ) :=
  {(1, (n : ℤ) - 1)} ∪
    {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ ⌊(n : ℚ) / 2⌋ ∧ p.2 ≤ (n : ℤ) - 2}

/-- Definitional expansion of `cMinus`. -/
lemma cMinus_def (n : ℕ) :
    cMinus n =
      {(1, (n : ℤ) - 1)} ∪
        {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ ⌊(n : ℚ) / 2⌋ ∧ p.2 ≤ (n : ℤ) - 2} := by
  rfl

/-- Membership characterization for `cMinus`. -/
@[simp, grind =]
theorem mem_cMinus_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cMinus n ↔
      p = (1, (n : ℤ) - 1) ∨
        (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ ⌊(n : ℚ) / 2⌋ ∧ p.2 ≤ (n : ℤ) - 2) :=
  Iff.rfl

/-- The complementary off-diagonal set
$C'(n) = \{(a, b) \in \mathbb{Z}^2 : 1 \le a < b \le n - 2\} \setminus C^*(n)$. -/
def cPrime (n : ℕ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (n : ℤ) - 2} \ cStar n

/-- Definitional expansion of `cPrime`. -/
lemma cPrime_def (n : ℕ) :
    cPrime n = {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (n : ℤ) - 2} \ cStar n := by
  rfl

/-- Membership characterization for `cPrime`. -/
@[simp, grind =]
theorem mem_cPrime_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cPrime n ↔ (1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (n : ℤ) - 2) ∧ p ∉ cStar n :=
  Iff.rfl

end CandidateSets

/-! ### 3. Algebraic Characterizations, Inclusions, and Coordinate Slices -/

section AlgebraicCharacterizations

private lemma floor_natCast_div_two (n : ℕ) : ⌊(n : ℚ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
  simpa using Rat.floor_natCast_div_natCast n 2

private lemma floor_two_mul_natCast_div_three (n : ℕ) :
    ⌊(2 * (n : ℚ)) / 3⌋ = (((2 * n) / 3 : ℕ) : ℤ) := by
  simpa [Nat.cast_mul] using Rat.floor_natCast_div_natCast (2 * n) 3

/-- Ceiling-free multiplicative characterization of `cStar`:
`(a, b) ∈ cStar n` if and only if `1 ≤ a ≤ b ≤ n - 1` and `b ≤ (n - b) * (b - a + 1)`. -/
theorem mem_cStar_iff_mul {n : ℕ} {a b : ℤ} :
    (a, b) ∈ cStar n ↔
      1 ≤ a ∧ a ≤ b ∧ b ≤ (n : ℤ) - 1 ∧ b ≤ ((n : ℤ) - b) * (b - a + 1) := by
  rw [mem_cStar_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hbn ↦ ?_
  have hposℤ : 0 < (n : ℤ) - b := by omega
  have hposℚ : (0 : ℚ) < (n : ℚ) - (b : ℚ) := by exact_mod_cast hposℤ
  have hceil : a ≤ b + 1 - ⌈(b : ℚ) / ((n : ℚ) - (b : ℚ))⌉ ↔
      ⌈(b : ℚ) / ((n : ℚ) - (b : ℚ))⌉ ≤ b - a + 1 := by omega
  rw [hceil, Int.ceil_le, div_le_iff₀ hposℚ]
  have hcast : (((b - a + 1 : ℤ) : ℚ) * ((n : ℚ) - (b : ℚ))) =
      ((((n : ℤ) - b) * (b - a + 1) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [hcast, Int.cast_le]

/-- Rational-free membership characterization of `cMinus` using natural division. -/
theorem mem_cMinus_iff_div {n : ℕ} {a b : ℤ} :
    (a, b) ∈ cMinus n ↔
      (a = 1 ∧ b = (n : ℤ) - 1) ∨
        (1 ≤ a ∧ a ≤ b ∧ a ≤ ((n / 2 : ℕ) : ℤ) ∧ b ≤ (n : ℤ) - 2) := by
  rw [mem_cMinus_iff, Prod.mk.injEq, floor_natCast_div_two]

/-- For every `n ≥ 2`, `cMinus n` is contained in `cStar n`. -/
theorem cMinus_subset_cStar {n : ℕ} (hn : 2 ≤ n) : cMinus n ⊆ cStar n := by
  rintro ⟨a, b⟩ hmem
  rw [mem_cMinus_iff_div] at hmem
  rw [mem_cStar_iff_mul]
  rcases hmem with ⟨rfl, rfl⟩ | ⟨ha, hab, ha2, hb⟩
  · refine ⟨le_rfl, by omega, le_rfl, ?_⟩
    have hsub : (n : ℤ) - ((n : ℤ) - 1) = 1 := by omega
    rw [hsub, one_mul]
    omega
  · refine ⟨ha, hab, by omega, ?_⟩
    have h2a : 2 * a ≤ (n : ℤ) := by omega
    have hnb : 2 ≤ (n : ℤ) - b := by omega
    nlinarith

/-- Any integer pair `(a, b)` satisfying `1 ≤ a ≤ b ≤ n - 1` and `a + b ≤ n` belongs to
`cMinus n`. -/
theorem mem_cMinus_of_add_le {n : ℕ} {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (n : ℤ) - 1) (hsum : a + b ≤ (n : ℤ)) : (a, b) ∈ cMinus n := by
  rw [mem_cMinus_iff_div]
  by_cases hbn : b = (n : ℤ) - 1
  · exact Or.inl ⟨by omega, hbn⟩
  · exact Or.inr ⟨ha, hab, by omega, by omega⟩

/-- Any integer pair `(a, b)` satisfying `1 ≤ a ≤ b ≤ n - 1` and `a + b ≤ n` belongs to
`cStar n`. -/
theorem mem_cStar_of_add_le {n : ℕ} {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (n : ℤ) - 1) (hsum : a + b ≤ (n : ℤ)) : (a, b) ∈ cStar n :=
  cMinus_subset_cStar (by omega) (mem_cMinus_of_add_le ha hab hb hsum)

/-- Diagonal characterization of `cStar`: `(b, b) ∈ cStar n` if and only if
`1 ≤ b` and `2 * b ≤ n`. -/
theorem mem_cStar_self_iff {n : ℕ} {b : ℤ} :
    (b, b) ∈ cStar n ↔ 1 ≤ b ∧ 2 * b ≤ (n : ℤ) := by
  rw [mem_cStar_iff_mul]
  omega

/-- For `1 ≤ b`, the diagonal pair `(b, b)` belongs to `cStar n` if and only if `2 * b ≤ n`. -/
theorem mem_cStar_self_iff_of_one_le {n : ℕ} {b : ℤ} (hb : 1 ≤ b) :
    (b, b) ∈ cStar n ↔ 2 * b ≤ (n : ℤ) := by
  rw [mem_cStar_self_iff]
  omega

/-- Under `1 ≤ b ∧ b ≤ n - 1`, `(b, b) ∈ cStar n` if and only if `2 * b ≤ n`. -/
theorem mem_cStar_self_iff_of_bounds {n : ℕ} {b : ℤ} (hb : 1 ≤ b ∧ b ≤ (n : ℤ) - 1) :
    (b, b) ∈ cStar n ↔ 2 * b ≤ (n : ℤ) :=
  mem_cStar_self_iff_of_one_le hb.1

/-- For `1 ≤ a` and `a ≤ n - 2`, `(a, n - 2) ∈ cStar n` if and only if `a ≤ n / 2` (in `ℤ`). -/
theorem mem_cStar_sub_two_iff {n : ℕ} {a : ℤ} (ha : 1 ≤ a) (han : a ≤ (n : ℤ) - 2) :
    (a, (n : ℤ) - 2) ∈ cStar n ↔ a ≤ ((n / 2 : ℕ) : ℤ) := by
  rw [mem_cStar_iff_mul]
  omega

/-- Floor form of `mem_cStar_sub_two_iff`: for `1 ≤ a` and `a ≤ n - 2`,
`(a, n - 2) ∈ cStar n` if and only if `a ≤ ⌊(n : ℚ) / 2⌋`. -/
theorem mem_cStar_sub_two_iff_floor {n : ℕ} {a : ℤ} (ha : 1 ≤ a) (han : a ≤ (n : ℤ) - 2) :
    (a, (n : ℤ) - 2) ∈ cStar n ↔ a ≤ ⌊(n : ℚ) / 2⌋ := by
  rw [floor_natCast_div_two, mem_cStar_sub_two_iff ha han]

/-- For `3 ≤ n` and any integer `a`, `(a, n - 2) ∈ cStar n` if and only if `1 ≤ a` and
`a ≤ n / 2`. -/
theorem mem_cStar_sub_two_iff_and {n : ℕ} {a : ℤ} (hn : 3 ≤ n) :
    (a, (n : ℤ) - 2) ∈ cStar n ↔ 1 ≤ a ∧ a ≤ ((n / 2 : ℕ) : ℤ) := by
  rw [mem_cStar_iff_mul]
  omega

/-- For `1 ≤ a` and `a ≤ n - 3`, `(a, n - 3) ∈ cStar n` if and only if
`a ≤ (2 * n) / 3 - 1` (in `ℤ`). -/
theorem mem_cStar_sub_three_iff {n : ℕ} {a : ℤ} (ha : 1 ≤ a) (han : a ≤ (n : ℤ) - 3) :
    (a, (n : ℤ) - 3) ∈ cStar n ↔ a ≤ (((2 * n) / 3 : ℕ) : ℤ) - 1 := by
  rw [mem_cStar_iff_mul]
  omega

/-- Floor form of `mem_cStar_sub_three_iff`: for `1 ≤ a` and `a ≤ n - 3`,
`(a, n - 3) ∈ cStar n` if and only if `a ≤ ⌊(2 * (n : ℚ)) / 3⌋ - 1`. -/
theorem mem_cStar_sub_three_iff_floor {n : ℕ} {a : ℤ} (ha : 1 ≤ a) (han : a ≤ (n : ℤ) - 3) :
    (a, (n : ℤ) - 3) ∈ cStar n ↔ a ≤ ⌊(2 * (n : ℚ)) / 3⌋ - 1 := by
  rw [floor_two_mul_natCast_div_three, mem_cStar_sub_three_iff ha han]

/-- For `4 ≤ n` and any integer `a`, `(a, n - 3) ∈ cStar n` if and only if `1 ≤ a` and
`a ≤ (2 * n) / 3 - 1`. -/
theorem mem_cStar_sub_three_iff_and {n : ℕ} {a : ℤ} (hn : 4 ≤ n) :
    (a, (n : ℤ) - 3) ∈ cStar n ↔ 1 ≤ a ∧ a ≤ (((2 * n) / 3 : ℕ) : ℤ) - 1 := by
  rw [mem_cStar_iff_mul]
  omega

end AlgebraicCharacterizations

/-! ### 4. Explicit Evaluations of $C'(n)$ for $n \le 13$ -/

section CPrimeEvaluations

private def natPairs (n : ℕ) : List (ℤ × ℤ) :=
  (List.range n).flatMap fun (b : ℕ) ↦ (List.range n).map fun (a : ℕ) ↦ ((a : ℤ), (b : ℤ))

private lemma mem_natPairs {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ℤ), (b : ℤ)) ∈ natPairs n :=
  List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb,
    List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩

private def cStarList (n : ℕ) : List (ℤ × ℤ) :=
  (natPairs n).filter fun p ↦
    decide (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1 ∧
      p.2 ≤ ((n : ℤ) - p.2) * (p.2 - p.1 + 1))

private lemma mem_cStar_iff_mem_cStarList {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cStar n ↔ p ∈ cStarList n := by
  rcases p with ⟨a, b⟩
  rw [cStarList, List.mem_filter, decide_eq_true_eq, mem_cStar_iff_mul]
  refine ⟨fun ⟨ha, hab, hb, hmul⟩ ↦ ?_, fun ⟨_, h⟩ ↦ h⟩
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  exact ⟨mem_natPairs (by omega) (by omega), ha, hab, hb, hmul⟩

private def cMinusList (n : ℕ) : List (ℤ × ℤ) :=
  (1, (n : ℤ) - 1) ::
    ((natPairs n).filter fun p ↦
      decide (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ ((n / 2 : ℕ) : ℤ) ∧ p.2 ≤ (n : ℤ) - 2))

private lemma mem_cMinus_iff_mem_cMinusList {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cMinus n ↔ p ∈ cMinusList n := by
  rcases p with ⟨a, b⟩
  rw [cMinusList, List.mem_cons, Prod.mk.injEq, List.mem_filter, decide_eq_true_eq,
    mem_cMinus_iff_div]
  refine or_congr_right ⟨?_, fun ⟨_, h⟩ ↦ h⟩
  rintro ⟨ha, hab, ha2, hb2⟩
  lift a to ℕ using (by omega)
  lift b to ℕ using (by omega)
  exact ⟨mem_natPairs (by omega) (by omega), ha, hab, ha2, hb2⟩

private def cPrimeList (n : ℕ) : List (ℤ × ℤ) :=
  (natPairs n).filter fun p ↦
    decide (1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (n : ℤ) - 2 ∧
      ¬ p.2 ≤ ((n : ℤ) - p.2) * (p.2 - p.1 + 1))

private lemma mem_cPrime_iff_mem_cPrimeList {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cPrime n ↔ p ∈ cPrimeList n := by
  rcases p with ⟨a, b⟩
  rw [cPrimeList, List.mem_filter, decide_eq_true_eq, mem_cPrime_iff, mem_cStar_iff_mul]
  constructor
  · rintro ⟨⟨ha, hab, hb2⟩, hnot⟩
    have hnot' : ¬ b ≤ ((n : ℤ) - b) * (b - a + 1) :=
      fun hmul ↦ hnot ⟨ha, by omega, by omega, hmul⟩
    lift a to ℕ using (by omega)
    lift b to ℕ using (by omega)
    exact ⟨mem_natPairs (by omega) (by omega), ha, hab, hb2, hnot'⟩
  · rintro ⟨_, ha, hab, hb2, hnot⟩
    exact ⟨⟨ha, hab, hb2⟩, fun ⟨_, _, _, hmul⟩ ↦ hnot hmul⟩

private lemma set_eq_of_mem_list {s t : Set (ℤ × ℤ)} {l₁ l₂ : List (ℤ × ℤ)}
    (hs : ∀ p, p ∈ s ↔ p ∈ l₁) (ht : ∀ p, p ∈ t ↔ p ∈ l₂)
    (h12 : (l₁.all fun p ↦ decide (p ∈ l₂)) = true)
    (h21 : (l₂.all fun p ↦ decide (p ∈ l₁)) = true) :
    s = t := by
  ext p
  rw [hs, ht]
  simp only [List.all_eq_true, decide_eq_true_eq] at h12 h21
  exact ⟨fun h ↦ h12 p h, fun h ↦ h21 p h⟩

/-- For every `n ≤ 6`, `cPrime n` is empty. -/
theorem cPrime_eq_empty_of_le_six {n : ℕ} (hn : n ≤ 6) : cPrime n = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hmem ↦ ?_
  rw [mem_cPrime_iff, mem_cStar_iff_mul] at hmem
  rcases hmem with ⟨⟨ha, hab, hb⟩, hnot⟩
  apply hnot
  refine ⟨ha, by omega, by omega, ?_⟩
  have h1 : 2 ≤ (n : ℤ) - b := by omega
  have h2 : 2 ≤ b - a + 1 := by omega
  nlinarith

/-- Explicit evaluation $C'(7) = \{(4, 5)\}$. -/
theorem cPrime_seven : cPrime 7 = {(4, 5)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 7) (l₂ := [(4, 5)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation $C'(8) = \{(5, 6)\}$. -/
theorem cPrime_eight : cPrime 8 = {(5, 6)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 8) (l₂ := [(5, 6)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation $C'(9) = \{(5, 7), (6, 7)\}$. -/
theorem cPrime_nine : cPrime 9 = {(5, 7), (6, 7)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 9) (l₂ := [(5, 7), (6, 7)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation $C'(10) = \{(6, 7), (6, 8), (7, 8)\}$. -/
theorem cPrime_ten : cPrime 10 = {(6, 7), (6, 8), (7, 8)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 10) (l₂ := [(6, 7), (6, 8), (7, 8)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation $C'(11) = \{(6, 9), (7, 8), (7, 9), (8, 9)\}$. -/
theorem cPrime_eleven : cPrime 11 = {(6, 9), (7, 8), (7, 9), (8, 9)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 11) (l₂ := [(6, 9), (7, 8), (7, 9), (8, 9)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation $C'(12) = \{(7, 10), (8, 9), (8, 10), (9, 10)\}$. -/
theorem cPrime_twelve : cPrime 12 = {(7, 10), (8, 9), (8, 10), (9, 10)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 12) (l₂ := [(7, 10), (8, 9), (8, 10), (9, 10)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- Explicit evaluation
$C'(13) = \{(7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)\}$. -/
theorem cPrime_thirteen :
    cPrime 13 = {(7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)} :=
  set_eq_of_mem_list (l₁ := cPrimeList 13)
    (l₂ := [(7, 11), (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)])
    (fun _ ↦ mem_cPrime_iff_mem_cPrimeList) (fun _ ↦ by simp) (by decide) (by decide)

/-- For `n ≤ 12`, every element `(a, b) ∈ cPrime n` has `b = n - 3` (with `8 ≤ n`) or
`b = n - 2` (with `4 ≤ n`). -/
theorem mem_cPrime_le_twelve {n : ℕ} {a b : ℤ} (hn : n ≤ 12) (hmem : (a, b) ∈ cPrime n) :
    (8 ≤ n ∧ b = (n : ℤ) - 3) ∨ (4 ≤ n ∧ b = (n : ℤ) - 2) := by
  rw [mem_cPrime_iff, mem_cStar_iff_mul] at hmem
  rcases hmem with ⟨⟨ha, hab, hb⟩, hnot⟩
  have hlt : ((n : ℤ) - b) * (b - a + 1) < b := by
    by_contra! hle
    exact hnot ⟨ha, by omega, by omega, hle⟩
  have hba : 2 ≤ b - a + 1 := by omega
  have hb_ge : (n : ℤ) - 3 ≤ b := by
    by_contra! hb4
    have hnb : 4 ≤ (n : ℤ) - b := by omega
    nlinarith
  rcases (by omega : b = (n : ℤ) - 3 ∨ b = (n : ℤ) - 2) with rfl | rfl
  · exact Or.inl ⟨by nlinarith, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- Every element `(a, b) ∈ cPrime 13` satisfies `(a, b) = (8, 9)`, `b = 10`, or `b = 11`. -/
theorem mem_cPrime_thirteen_iff_cases {a b : ℤ} (hmem : (a, b) ∈ cPrime 13) :
    (a, b) = (8, 9) ∨ b = 10 ∨ b = 11 := by
  rw [mem_cPrime_iff, mem_cStar_iff_mul] at hmem
  rcases hmem with ⟨⟨ha, hab, hb⟩, hnot⟩
  have hlt : ((13 : ℤ) - b) * (b - a + 1) < b := by
    by_contra! hle
    exact hnot ⟨ha, by omega, by omega, hle⟩
  have hba : 2 ≤ b - a + 1 := by omega
  have hb9 : 9 ≤ b := by
    by_contra! hb8
    have hnb : 5 ≤ (13 : ℤ) - b := by omega
    nlinarith
  rcases (by omega : b = 9 ∨ b = 10 ∨ b = 11) with rfl | rfl | rfl
  · exact Or.inl (Prod.ext (by omega) rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ### 5. Exact Decompositions of $C^*(n)$ Relative to $C^-(n)$ and Counterexamples -/

private lemma cStar_eq_cMinus_of_list {n : ℕ}
    (h12 : ((cStarList n).all fun p ↦ decide (p ∈ cMinusList n)) = true)
    (h21 : ((cMinusList n).all fun p ↦ decide (p ∈ cStarList n)) = true) :
    cStar n = cMinus n :=
  set_eq_of_mem_list (fun _ ↦ mem_cStar_iff_mem_cStarList)
    (fun _ ↦ mem_cMinus_iff_mem_cMinusList) h12 h21

private lemma cStar_eq_cMinus_union_of_list {n : ℕ} {t : Set (ℤ × ℤ)} {l : List (ℤ × ℤ)}
    (ht : ∀ p, p ∈ t ↔ p ∈ l)
    (h12 : ((cStarList n).all fun p ↦ decide (p ∈ cMinusList n ++ l)) = true)
    (h21 : ((cMinusList n ++ l).all fun p ↦ decide (p ∈ cStarList n)) = true) :
    cStar n = cMinus n ∪ t :=
  set_eq_of_mem_list (fun _ ↦ mem_cStar_iff_mem_cStarList)
    (fun p ↦ by rw [Set.mem_union, List.mem_append, mem_cMinus_iff_mem_cMinusList, ht]) h12 h21

/-- For $n \in \{2, 3, 4, 5, 6, 7, 8, 10\}$, $C^*(n) = C^-(n)$. -/
theorem cStar_eq_cMinus_of_small {n : ℕ} (hn : n ∈ ({2, 3, 4, 5, 6, 7, 8, 10} : Set ℕ)) :
    cStar n = cMinus n := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)
  · exact cStar_eq_cMinus_of_list (by decide) (by decide)

/-- Explicit decomposition $C^*(9) = C^-(9) \cup \{(5, 6)\}$. -/
theorem cStar_nine : cStar 9 = cMinus 9 ∪ {(5, 6)} :=
  cStar_eq_cMinus_union_of_list (l := [(5, 6)]) (fun _ ↦ by simp) (by decide) (by decide)

/-- Sharp decomposition $C^*(11) = C^-(11) \cup \{(6, 7), (6, 8)\}$. -/
theorem cStar_eleven : cStar 11 = cMinus 11 ∪ {(6, 7), (6, 8)} :=
  cStar_eq_cMinus_union_of_list (l := [(6, 7), (6, 8)]) (fun _ ↦ by simp) (by decide) (by decide)

/-- Sharp decomposition $C^*(12) = C^-(12) \cup \{(7, 8), (7, 9)\}$. -/
theorem cStar_twelve : cStar 12 = cMinus 12 ∪ {(7, 8), (7, 9)} :=
  cStar_eq_cMinus_union_of_list (l := [(7, 8), (7, 9)]) (fun _ ↦ by simp) (by decide) (by decide)

/-- Counterexample witness for $n = 11$: the diagonal pair `(6, 6)` does not belong to `cStar 11`
(since $2 \cdot 6 = 12 > 11$). -/
theorem six_six_notMem_cStar_eleven : ((6 : ℤ), (6 : ℤ)) ∉ cStar 11 := by
  rw [mem_cStar_iff_mul]
  omega

/-- Disproof of the literal set equation $C^*(11) = C^-(11) \cup \{(6, 6), (6, 7), (6, 8)\}$:
`(6, 6)` lies in the right-hand union but not in `cStar 11`. -/
theorem cStar_eleven_ne_cMinus_union_with_six_six :
    cStar 11 ≠ cMinus 11 ∪ {(6, 6), (6, 7), (6, 8)} := by
  intro heq
  apply six_six_notMem_cStar_eleven
  rw [heq]
  exact Set.mem_union_right _ (by simp)

/-- Counterexample witness for $n = 12$: the pair `(8, 9)` does not belong to `cStar 12`
(since $(12 - 9)(9 - 8 + 1) = 6 < 9$). -/
theorem eight_nine_notMem_cStar_twelve : ((8 : ℤ), (9 : ℤ)) ∉ cStar 12 := by
  rw [mem_cStar_iff_mul]
  omega

/-- Disproof of the literal set equation $C^*(12) = C^-(12) \cup \{(7, 8), (7, 9), (8, 9)\}$:
`(8, 9)` lies in the right-hand union but not in `cStar 12`. -/
theorem cStar_twelve_ne_cMinus_union_with_eight_nine :
    cStar 12 ≠ cMinus 12 ∪ {(7, 8), (7, 9), (8, 9)} := by
  intro heq
  apply eight_nine_notMem_cStar_twelve
  rw [heq]
  exact Set.mem_union_right _ (by simp)

end CPrimeEvaluations

end Papers.arxiv_2301_04763

end
