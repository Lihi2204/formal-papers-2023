module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Kimura, Takahiro Yamashita, "On
   variations of Yama Nim and Triangular Nim", arXiv:2310.06610,
   https://arxiv.org/abs/2310.06610v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2310_06610.Preliminaries

/-!
# Triangular Nim: Normal-Play Grundy Numbers and Misère-Play Winning Positions

This module formalizes the Triangular Nim portion of Section 2 (`Grundy numbers for Yama Nim
and Triangular Nim`) of *On variations of Yama Nim and Triangular Nim* (`arXiv:2310.06610`),
proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06610.triangularNim`: the Triangular Nim game digraph on `ℕ × ℕ`, with
  `triangularNim_swapIso`, `triangularNim_wellFounded_flip`, `triangularNim_isOutLocallyFinite`,
  and `triangularNim_isSink_iff`.
- `Papers.arxiv_2310_06610.triPhase` and `Papers.arxiv_2310_06610.triProg`: the triangular
  index `d ≥ 1` with `d * (d - 1) / 2 ≤ g < d * (d + 1) / 2` and arithmetic progression
  `1 + g + k * d`.
- `Papers.arxiv_2310_06610.triGrundy1`, `Papers.arxiv_2310_06610.triGrundy2`, and
  `Papers.arxiv_2310_06610.triGrundy1_eq_triGrundy2`: closed-form and progression-based
  Grundy formulas and their equivalence.
- `Papers.arxiv_2310_06610.thm_tri2`, `Papers.arxiv_2310_06610.thm_tri1`, and
  `Papers.arxiv_2310_06610.tri_grundy_table_16`: Grundy number theorem proved via
  `prop_grundy` from `S_0` and `S_g = T_g ∪ U_g ∪ V_g`, together with the 16×16 Grundy table.
- `Papers.arxiv_2310_06610.triangularNim_isFinalPhase_iff`,
  `Papers.arxiv_2310_06610.cor_tri_misereAdmissible`,
  `Papers.arxiv_2310_06610.cor_tri_miserePPosition`,
  `Papers.arxiv_2310_06610.cor_tri_universallyMisereAdmissible`, and
  `Papers.arxiv_2310_06610.not_cor_tri_not_universallyAdmissible`: Yamasaki final-phase
  classification, misère admissibility and P-positions, plus the refutation of the source claim
  that Triangular Nim fails universal misère admissibility.

## Source correspondence

- `main.tex` Section 2 (`Triangular Nim`, lines 185–260):
  - Definition `\label{triangular}` (lines 187–189): `triangularNim`.
  - Theorem `\label{tri1}` (lines 192–217): `triGrundy1`, `thm_tri1`, `tri_grundy_table_16`.
  - Definition (line 225): `triPhase`, `triProg`.
  - Theorem `\label{tri2}` (lines 227–253): `triGrundy2`, `triGrundy1_eq_triGrundy2`, `thm_tri2`.
  - Corollary (lines 255–259): `triangularNim_isFinalPhase_iff`, `cor_tri_misereAdmissible`,
    `cor_tri_miserePPosition`, `cor_tri_universallyMisereAdmissible`,
    `not_cor_tri_not_universallyAdmissible`, `triangularNim_one_three_cond_iii`.

## Formalization Notes

- Proof of `\label{tri2}` (`main.tex:241-242`): in the illustrative examples for `S_2` and `S_3`,
  `S_3` omits `(3, 1)`, `(4, 0)` and copies `V_2` instead of `{(7, 4), (10, 7), ...}`; the
  general definition `S_g = T_g ∪ U_g ∪ V_g` in `main.tex:243` is exact.
- Corollary (`main.tex:255, 259`): the paper falsely states that Triangular Nim is not
  universally admissible, writing at `(1, 3)` that its options are `{(2, 1), (2, 0), (3, 0)}`
  and repeating `(2, 1)` for `(2, 0)` (`g = 1`, final phase). Both `(2, 1)` (`g = 0`) and
  `(2, 0)` (`g = 1`) lie in the final phase, so `(1, 3)` satisfies universal admissibility
  condition `(iii)`, and in fact `triangularNim` is universally misère-admissible
  (`cor_tri_universallyMisereAdmissible`, `not_cor_tri_not_universallyAdmissible`).
-/

public section

namespace Papers.arxiv_2310_06610

section TriangularNimDigraph

/-- The game digraph of **Triangular Nim** on `ℕ × ℕ`: from `(x, y)`, a player removes `i ≥ 2`
tokens from one heap and returns `j` tokens (`1 ≤ j < i`) to the other heap, reaching
`(x - i, y + j)` or `(x + j, y - i)`. -/
def triangularNim : Digraph (ℕ × ℕ) where
  Adj p q :=
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i))

/-- Definitional unfolding of `triangularNim`. -/
lemma triangularNim_def :
    triangularNim =
      ⟨fun p q ↦
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
          (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i))⟩ := by
  rfl

/-- Adjacency characterization for `triangularNim`. -/
@[simp]
theorem triangularNim_adj_iff {p q : ℕ × ℕ} :
    triangularNim.Adj p q ↔
      (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.1 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 - i, p.2 + j)) ∨
        (∃ i j : ℕ, 2 ≤ i ∧ i ≤ p.2 ∧ 1 ≤ j ∧ j < i ∧ q = (p.1 + j, p.2 - i)) := by
  rfl

private lemma triangularNim_adj_swap {p q : ℕ × ℕ} (h : triangularNim.Adj p q) :
    triangularNim.Adj p.swap q.swap := by
  rcases triangularNim_adj_iff.mp h with
    ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩
  · exact triangularNim_adj_iff.mpr (.inr ⟨i, j, hi2, hip, hj1, hji, rfl⟩)
  · exact triangularNim_adj_iff.mpr (.inl ⟨i, j, hi2, hip, hj1, hji, rfl⟩)

/-- Coordinate transposition `(x, y) ↦ (y, x)` as an automorphism of `triangularNim`. -/
def triangularNim_swapIso : triangularNim.Iso triangularNim where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := ⟨triangularNim_adj_swap, triangularNim_adj_swap⟩

/-- Evaluation of `triangularNim_swapIso` on a pair `p`. -/
@[simp]
theorem triangularNim_swapIso_apply (p : ℕ × ℕ) : triangularNim_swapIso p = p.swap := by
  rfl

/-- Evaluation of `triangularNim_swapIso.symm` on a pair `p`. -/
@[simp]
theorem triangularNim_swapIso_symm_apply (p : ℕ × ℕ) :
    triangularNim_swapIso.symm p = p.swap := by
  rfl

/-- Every move in `triangularNim` strictly decreases the total token count `p.1 + p.2`. -/
theorem add_lt_add_of_triangularNim_adj {p q : ℕ × ℕ} (h : triangularNim.Adj p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases triangularNim_adj_iff.mp h with
    ⟨i, j, _, hip, _, hji, rfl⟩ | ⟨i, j, _, hip, _, hji, rfl⟩ <;> omega

/-- The reverse move relation of `triangularNim` is well-founded. -/
theorem triangularNim_wellFounded_flip : WellFounded (flip triangularNim.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2)
    add_lt_add_of_triangularNim_adj

/-- `triangularNim` is out-locally finite: every position has finitely many legal options. -/
theorem triangularNim_isOutLocallyFinite : triangularNim.IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]
  intro p
  refine ((Set.finite_le_nat (p.1 + p.2)).prod (Set.finite_le_nat (p.1 + p.2))).subset
    fun q hq ↦ ?_
  have hlt := add_lt_add_of_triangularNim_adj (Digraph.mem_outNeighborSet_iff.mp hq)
  change q.1 ≤ p.1 + p.2 ∧ q.2 ≤ p.1 + p.2
  exact ⟨by omega, by omega⟩

/-- In `triangularNim`, a position `(x, y)` is a terminal sink if and only if `x ≤ 1` and
`y ≤ 1`. -/
@[simp]
theorem triangularNim_isSink_iff {p : ℕ × ℕ} :
    triangularNim.IsSink p ↔ p.1 ≤ 1 ∧ p.2 ≤ 1 := by
  rw [Digraph.isSink_iff]
  refine ⟨fun hs ↦ ⟨by_contra fun hgt ↦ hs (p.1 - 2, p.2 + 1)
    (triangularNim_adj_iff.mpr (.inl ⟨2, 1, le_rfl, by omega, le_rfl, by omega, rfl⟩)),
    by_contra fun hgt ↦ hs (p.1 + 1, p.2 - 2)
    (triangularNim_adj_iff.mpr (.inr ⟨2, 1, le_rfl, by omega, le_rfl, by omega, rfl⟩))⟩, ?_⟩
  rintro ⟨hp1, hp2⟩ q hq
  rcases triangularNim_adj_iff.mp hq with
    ⟨i, _, hi2, hip, _, _, _⟩ | ⟨i, _, hi2, hip, _, _, _⟩ <;> omega

end TriangularNimDigraph

section TriPhaseProg

private lemma even_mul_succ (d : ℕ) : 2 ∣ d * (d + 1) := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_mul_tri_div (d : ℕ) : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
  Nat.mul_div_cancel' (even_mul_succ d)

private lemma two_mul_tri_sub_div (d : ℕ) : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
  rcases d with _ | d
  · simp
  · simpa [Nat.mul_comm] using two_mul_tri_div d

private lemma tri_succ_sub_tri (d : ℕ) : d * (d + 1) / 2 - d * (d - 1) / 2 = d := by
  have h1 := two_mul_tri_div d
  have h2 := two_mul_tri_sub_div d
  have h3 : d * (d + 1) = d * (d - 1) + 2 * d := by
    cases d with
    | zero => simp
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]; ring
  omega

private lemma sq_eq_mul_pred_add (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
  cases d with
  | zero => simp
  | succ n => simp [pow_two, Nat.mul_succ]

private lemma triPhase_finset_nonempty (g : ℕ) :
    ((Finset.range (g + 2)).filter fun d ↦ g < d * (d + 1) / 2).Nonempty := by
  refine ⟨g + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  have hmul : 2 * (g + 1) ≤ (g + 1) * ((g + 1) + 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left (g + 1) (by omega)
  have h2 := two_mul_tri_div (g + 1)
  omega

/-- The unique positive integer `d` such that `d * (d - 1) / 2 ≤ g < d * (d + 1) / 2`. -/
def triPhase (g : ℕ) : ℕ :=
  ((Finset.range (g + 2)).filter fun d ↦ g < d * (d + 1) / 2).min'
    (triPhase_finset_nonempty g)

/-- Definitional unfolding of `triPhase`. -/
lemma triPhase_def (g : ℕ)
    (h : ((Finset.range (g + 2)).filter fun d ↦ g < d * (d + 1) / 2).Nonempty) :
    triPhase g = ((Finset.range (g + 2)).filter fun d ↦ g < d * (d + 1) / 2).min' h := by
  rfl

/-- For every `g : ℕ`, `1 ≤ triPhase g`. -/
theorem one_le_triPhase (g : ℕ) : 1 ≤ triPhase g := by
  have hlt : g < triPhase g * (triPhase g + 1) / 2 :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (triPhase_finset_nonempty g))).2
  by_contra h0
  have hz : triPhase g = 0 := by omega
  rw [hz] at hlt
  simp at hlt

/-- Defining triangular-number bounds for `triPhase g`:
`triPhase g * (triPhase g - 1) / 2 ≤ g` and `g < triPhase g * (triPhase g + 1) / 2`. -/
theorem triPhase_spec (g : ℕ) :
    triPhase g * (triPhase g - 1) / 2 ≤ g ∧ g < triPhase g * (triPhase g + 1) / 2 := by
  have hmem := Finset.min'_mem _ (triPhase_finset_nonempty g)
  rcases Finset.mem_filter.mp hmem with ⟨hrange, hhi⟩
  refine ⟨?_, hhi⟩
  rw [Finset.mem_range] at hrange
  have htri : triPhase g < g + 2 := hrange
  have hd1 := one_le_triPhase g
  by_contra hnot
  have hmem' : triPhase g - 1 ∈
      (Finset.range (g + 2)).filter fun d ↦ g < d * (d + 1) / 2 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hmul : (triPhase g - 1) * ((triPhase g - 1) + 1) =
        triPhase g * (triPhase g - 1) := by
      rw [Nat.sub_add_cancel hd1, Nat.mul_comm]
    rw [hmul]
    exact Nat.lt_of_not_ge hnot
  have hle : triPhase g ≤ triPhase g - 1 := Finset.min'_le _ (triPhase g - 1) hmem'
  omega

/-- Uniqueness of `triPhase g`: any `d ≥ 1` with `d * (d - 1) / 2 ≤ g < d * (d + 1) / 2`
equals `triPhase g`. -/
theorem eq_triPhase_of_bounds {g d : ℕ} (hd : 1 ≤ d)
    (hlo : d * (d - 1) / 2 ≤ g) (hhi : g < d * (d + 1) / 2) :
    d = triPhase g := by
  obtain ⟨hlo', hhi'⟩ := triPhase_spec g
  rcases lt_trichotomy d (triPhase g) with hlt | heq | hgt
  · have hmul : d * (d + 1) ≤ triPhase g * (triPhase g - 1) := by
      rw [Nat.mul_comm (triPhase g)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hdiv := Nat.div_le_div_right hmul (c := 2)
    omega
  · exact heq
  · have hmul : triPhase g * (triPhase g + 1) ≤ d * (d - 1) := by
      rw [Nat.mul_comm d]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hdiv := Nat.div_le_div_right hmul (c := 2)
    omega

/-- Characterization of `triPhase g = d` via its triangular-number bounds. -/
theorem triPhase_eq_iff {g d : ℕ} :
    triPhase g = d ↔ 1 ≤ d ∧ d * (d - 1) / 2 ≤ g ∧ g < d * (d + 1) / 2 :=
  ⟨fun h ↦ h ▸ ⟨one_le_triPhase g, triPhase_spec g⟩,
    fun ⟨hd, hlo, hhi⟩ ↦ (eq_triPhase_of_bounds hd hlo hhi).symm⟩

/-- `triPhase` is monotone in `g`. -/
theorem triPhase_mono : Monotone triPhase := by
  intro g h hgh
  by_contra hlt
  have hmul : triPhase h * (triPhase h + 1) ≤ triPhase g * (triPhase g - 1) := by
    rw [Nat.mul_comm (triPhase g)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hdiv := Nat.div_le_div_right hmul (c := 2)
  have hg := (triPhase_spec g).1
  have hh := (triPhase_spec h).2
  omega

/-- Arithmetic progression `a_{g, k} = 1 + g + k * triPhase g` used to describe the Grundy
value classes of Triangular Nim. -/
def triProg (g k : ℕ) : ℕ :=
  1 + g + k * triPhase g

/-- Definitional unfolding of `triProg`. -/
lemma triProg_def : triProg = fun g k : ℕ ↦ 1 + g + k * triPhase g := by
  rfl

/-- Pointwise evaluation of `triProg`. -/
theorem triProg_apply (g k : ℕ) : triProg g k = 1 + g + k * triPhase g := by
  rfl

/-- Base term `triProg g 0 = 1 + g`. -/
@[simp]
theorem triProg_zero (g : ℕ) : triProg g 0 = 1 + g := by
  simp [triProg_apply]

/-- Recurrence step `triProg g (k + 1) = triProg g k + triPhase g`. -/
@[simp]
theorem triProg_succ (g k : ℕ) : triProg g (k + 1) = triProg g k + triPhase g := by
  simp only [triProg_apply, Nat.add_mul, Nat.one_mul]
  omega

/-- For each `g : ℕ`, `k ↦ triProg g k` is strictly monotone. -/
theorem triProg_strictMono (g : ℕ) : StrictMono (triProg g) := by
  intro j k hjk
  have hd := one_le_triPhase g
  simp only [triProg_apply]
  have hmul : j * triPhase g + triPhase g ≤ k * triPhase g := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (triPhase g) hjk
  omega

/-- A consecutive pair `(triProg g k, triProg g (k + 1))` uniquely determines both `g` and `k`. -/
theorem triProg_pair_inj {g₁ k₁ g₂ k₂ : ℕ}
    (h : (triProg g₁ k₁, triProg g₁ (k₁ + 1)) = (triProg g₂ k₂, triProg g₂ (k₂ + 1))) :
    g₁ = g₂ ∧ k₁ = k₂ := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hd : triPhase g₁ = triPhase g₂ := by
    have h1' : triProg g₁ (k₁ + 1) - triProg g₁ k₁ = triProg g₂ (k₂ + 1) - triProg g₂ k₂ := by
      rw [h1, h2]
    simpa [triProg_succ] using h1'
  obtain ⟨hlo1, hhi1⟩ := triPhase_spec g₁
  obtain ⟨hlo2, hhi2⟩ := triPhase_spec g₂
  rw [← hd] at hlo2 hhi2
  set d := triPhase g₁
  have hsub := tri_succ_sub_tri d
  have hmul : 1 + g₁ + k₁ * d = 1 + g₂ + k₂ * d := by
    simpa [triProg_apply, d, ← hd] using h1
  have hb1 : g₁ - d * (d - 1) / 2 < d := by omega
  have hb2 : g₂ - d * (d - 1) / 2 < d := by omega
  have hrem : k₁ * d + (g₁ - d * (d - 1) / 2) = k₂ * d + (g₂ - d * (d - 1) / 2) := by omega
  have hk := congrArg (· / d) hrem
  have hr := congrArg (· % d) hrem
  have hdpos : 0 < d := one_le_triPhase g₁
  rw [Nat.mul_comm k₁ d, Nat.mul_comm k₂ d, Nat.mul_add_div hdpos, Nat.mul_add_div hdpos,
    Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hk
  rw [Nat.mul_comm k₁ d, Nat.mul_comm k₂ d, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hr
  exact ⟨by omega, by omega⟩

end TriPhaseProg

section TriGrundyFormulas

/-- Closed-form Grundy value formula for Triangular Nim: `0` if `Nat.dist x y ≤ 1`;
`x + y - 1` if `d := Nat.dist x y ≥ 2` and `x + y ≤ d ^ 2 + 1`; and
`d * (d - 1) / 2 + ((x + y - (d ^ 2 + 2)) / 2) % d` when `x + y ≥ d ^ 2 + 2`. -/
def triGrundy1 (p : ℕ × ℕ) : ℕ :=
  let d := Nat.dist p.1 p.2
  if d ≤ 1 then 0
  else if p.1 + p.2 ≤ d ^ 2 + 1 then p.1 + p.2 - 1
  else d * (d - 1) / 2 + ((p.1 + p.2 - (d ^ 2 + 2)) / 2) % d

/-- Definitional unfolding of `triGrundy1`. -/
lemma triGrundy1_def :
    triGrundy1 = fun p : ℕ × ℕ ↦
      let d := Nat.dist p.1 p.2
      if d ≤ 1 then 0
      else if p.1 + p.2 ≤ d ^ 2 + 1 then p.1 + p.2 - 1
      else d * (d - 1) / 2 + ((p.1 + p.2 - (d ^ 2 + 2)) / 2) % d := by
  rfl

/-- Pointwise evaluation of `triGrundy1`. -/
theorem triGrundy1_apply (p : ℕ × ℕ) :
    triGrundy1 p =
      let d := Nat.dist p.1 p.2
      if d ≤ 1 then 0
      else if p.1 + p.2 ≤ d ^ 2 + 1 then p.1 + p.2 - 1
      else d * (d - 1) / 2 + ((p.1 + p.2 - (d ^ 2 + 2)) / 2) % d := by
  rfl

/-- `triGrundy1` is symmetric under swapping the two heaps. -/
@[simp]
theorem triGrundy1_swap (p : ℕ × ℕ) : triGrundy1 p.swap = triGrundy1 p := by
  simp only [triGrundy1_apply, Prod.fst_swap, Prod.snd_swap, Nat.dist_comm, add_comm]

private lemma even_sum_sub_dist_sq_add_two {x y : ℕ} (hsum : Nat.dist x y ^ 2 + 2 ≤ x + y) :
    2 ∣ x + y - (Nat.dist x y ^ 2 + 2) := by
  set d := Nat.dist x y
  have h2 := (two_mul_tri_sub_div d).symm
  have hsq := sq_eq_mul_pred_add d
  rcases le_total x y with hle | hle
  · have hd : d = y - x := Nat.dist_eq_sub_of_le hle
    exact ⟨x - (d * (d - 1) / 2 + 1), by omega⟩
  · have hd : d = x - y := Nat.dist_eq_sub_of_le_right hle
    exact ⟨y - (d * (d - 1) / 2 + 1), by omega⟩

/-- Modular characterization matching the second branch of `triGrundy1`: whenever
`d = Nat.dist x y ≥ 2` and `d ^ 2 + 2 ≤ x + y`, any `k < d` satisfying
`2 * k ≡ x + y - (d ^ 2 + 2) [MOD 2 * d]` gives `triGrundy1 (x, y) = d * (d - 1) / 2 + k`. -/
theorem triGrundy1_eq_mod_spec {x y k : ℕ} (hd : 2 ≤ Nat.dist x y)
    (hsum : Nat.dist x y ^ 2 + 2 ≤ x + y) (hk : k < Nat.dist x y)
    (hmod : 2 * k ≡ x + y - (Nat.dist x y ^ 2 + 2) [MOD 2 * Nat.dist x y]) :
    triGrundy1 (x, y) = Nat.dist x y * (Nat.dist x y - 1) / 2 + k := by
  set d := Nat.dist x y
  have hd1 : ¬ d ≤ 1 := by omega
  have hsum1 : ¬ x + y ≤ d ^ 2 + 1 := by omega
  rw [triGrundy1_apply]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1), ite_eq_right_iff.mpr (fun h ↦ absurd h hsum1)]
  have heven := even_sum_sub_dist_sq_add_two hsum
  set m := (x + y - (d ^ 2 + 2)) / 2
  have hm : x + y - (d ^ 2 + 2) = 2 * m := (Nat.mul_div_cancel' heven).symm
  rw [hm] at hmod
  have hmod' : (2 * k) % (2 * d) = (2 * m) % (2 * d) := hmod
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hk] at hmod'
  have hk_eq : k = m % d := by omega
  rw [hk_eq]

/-- Forward modular property of the index `k = ((x + y - (d^2 + 2)) / 2) % d` in `triGrundy1`. -/
theorem triGrundy1_mod_spec {x y : ℕ} (hd : 2 ≤ Nat.dist x y)
    (hsum : Nat.dist x y ^ 2 + 2 ≤ x + y) :
    let d := Nat.dist x y
    let k := ((x + y - (d ^ 2 + 2)) / 2) % d
    k < d ∧ 2 * k ≡ x + y - (d ^ 2 + 2) [MOD 2 * d] ∧
      triGrundy1 (x, y) = d * (d - 1) / 2 + k := by
  set d := Nat.dist x y
  set m := (x + y - (d ^ 2 + 2)) / 2
  set k := m % d
  have hk : k < d := Nat.mod_lt m (by omega)
  have heven := even_sum_sub_dist_sq_add_two hsum
  have hm : x + y - (d ^ 2 + 2) = 2 * m := (Nat.mul_div_cancel' heven).symm
  have hmod : 2 * k ≡ x + y - (d ^ 2 + 2) [MOD 2 * d] := by
    rw [hm, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hk]
  exact ⟨hk, hmod, triGrundy1_eq_mod_spec hd hsum hk hmod⟩

/-- Progression-based Grundy value formula for Triangular Nim: after ordering `(a, b) = (min x y,
max x y)`, `0` if `a = b`, `g` if `(a, b) = (triProg g k, triProg g (k + 1))`, and `a + b - 1`
otherwise. -/
def triGrundy2 (p : ℕ × ℕ) : ℕ :=
  let a := min p.1 p.2
  let b := max p.1 p.2
  let S := (Finset.range a).filter fun g ↦
    ∃ k ∈ Finset.range a, (a, b) = (triProg g k, triProg g (k + 1))
  if a = b then 0
  else if h : S.Nonempty then S.min' h
  else a + b - 1

/-- Definitional unfolding of `triGrundy2`. -/
lemma triGrundy2_def :
    triGrundy2 = fun p : ℕ × ℕ ↦
      let a := min p.1 p.2
      let b := max p.1 p.2
      let S := (Finset.range a).filter fun g ↦
        ∃ k ∈ Finset.range a, (a, b) = (triProg g k, triProg g (k + 1))
      if a = b then 0
      else if h : S.Nonempty then S.min' h
      else a + b - 1 := by
  rfl

/-- Pointwise evaluation of `triGrundy2`. -/
theorem triGrundy2_apply (p : ℕ × ℕ) :
    triGrundy2 p =
      let a := min p.1 p.2
      let b := max p.1 p.2
      let S := (Finset.range a).filter fun g ↦
        ∃ k ∈ Finset.range a, (a, b) = (triProg g k, triProg g (k + 1))
      if a = b then 0
      else if h : S.Nonempty then S.min' h
      else a + b - 1 := by
  rfl

/-- `triGrundy2` is symmetric under swapping the two heaps. -/
@[simp]
theorem triGrundy2_swap (p : ℕ × ℕ) : triGrundy2 p.swap = triGrundy2 p := by
  simp only [triGrundy2_apply, Prod.fst_swap, Prod.snd_swap, min_comm, max_comm]

/-- On diagonal positions `(x, x)` (more generally `x = y`), `triGrundy2 (x, y) = 0`. -/
theorem triGrundy2_eq_zero_of_eq {x y : ℕ} (h : x = y) : triGrundy2 (x, y) = 0 := by
  subst h
  simp [triGrundy2_apply]

/-- Evaluation of `triGrundy2` on consecutive terms `(triProg g k, triProg g (k + 1))`. -/
theorem triGrundy2_eq_of_triProg (g k : ℕ) :
    triGrundy2 (triProg g k, triProg g (k + 1)) = g := by
  have hlt : triProg g k < triProg g (k + 1) := triProg_strictMono g (show k < k + 1 by omega)
  rw [triGrundy2_apply]
  dsimp only
  rw [min_eq_left hlt.le, max_eq_right hlt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
  have hd := one_le_triPhase g
  have hga : g < triProg g k := by rw [triProg_apply]; omega
  have hka : k < triProg g k := by
    rw [triProg_apply]
    have hmul : k ≤ k * triPhase g := Nat.le_mul_of_pos_right k hd
    omega
  have hmem : g ∈ (Finset.range (triProg g k)).filter fun g' ↦
      ∃ k' ∈ Finset.range (triProg g k),
        (triProg g k, triProg g (k + 1)) = (triProg g' k', triProg g' (k' + 1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hga, k, Finset.mem_range.mpr hka, rfl⟩
  have hne : ((Finset.range (triProg g k)).filter fun g' ↦
      ∃ k' ∈ Finset.range (triProg g k),
        (triProg g k, triProg g (k + 1)) = (triProg g' k', triProg g' (k' + 1))).Nonempty :=
    ⟨g, hmem⟩
  split_ifs
  have hmin_mem := Finset.min'_mem _ hne
  rcases Finset.mem_filter.mp hmin_mem with ⟨_, k', _, hk'⟩
  exact (triProg_pair_inj hk').1.symm

/-- Evaluation of `triGrundy2` in the "otherwise" case when `x < y` is not a consecutive
progression pair. -/
theorem triGrundy2_eq_of_not_triProg {x y : ℕ} (hxy : x < y)
    (hno : ¬ ∃ g k : ℕ, (x, y) = (triProg g k, triProg g (k + 1))) :
    triGrundy2 (x, y) = x + y - 1 := by
  rw [triGrundy2_apply]
  dsimp only
  rw [min_eq_left hxy.le, max_eq_right hxy.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.ne)]
  refine dite_eq_right_iff.mpr fun hne ↦ ?_
  exfalso
  obtain ⟨g, hg⟩ := hne
  rcases Finset.mem_filter.mp hg with ⟨_, k, _, hpair⟩
  exact hno ⟨g, k, hpair⟩

/-- Explicit case formula matching the progression theorem when `x ≤ y`: `0` on the diagonal,
`g` on consecutive progression pairs `(triProg g k, triProg g (k + 1))`, and `x + y - 1`
otherwise. -/
theorem triGrundy2_eq_of_lt {x y : ℕ} (hxy : x < y) :
    (∀ g k : ℕ, (x, y) = (triProg g k, triProg g (k + 1)) → triGrundy2 (x, y) = g) ∧
      ((¬ ∃ g k : ℕ, (x, y) = (triProg g k, triProg g (k + 1))) →
        triGrundy2 (x, y) = x + y - 1) :=
  ⟨fun g k h ↦ h ▸ triGrundy2_eq_of_triProg g k, fun hno ↦ triGrundy2_eq_of_not_triProg hxy hno⟩

private lemma exists_triProg_iff_of_lt {x y : ℕ} (hxy : x < y) :
    (∃ g k : ℕ, (x, y) = (triProg g k, triProg g (k + 1))) ↔
      (y - x) * (y - x - 1) / 2 + 1 ≤ x := by
  set d := y - x
  have hdpos : 1 ≤ d := by omega
  have h2tri := two_mul_tri_sub_div d
  have hsub := tri_succ_sub_tri d
  constructor
  · rintro ⟨g, k, hpair⟩
    obtain ⟨hx, hy⟩ := Prod.mk.inj hpair
    have hd_eq : triPhase g = d := by
      have hsucc := triProg_succ g k
      omega
    have hlo := (triPhase_spec g).1
    rw [hd_eq] at hlo
    rw [hx, triProg_apply]
    omega
  · intro hx
    set m := x - (d * (d - 1) / 2 + 1)
    set g := d * (d - 1) / 2 + m % d
    set k := m / d
    have hrem : m % d < d := Nat.mod_lt m hdpos
    have hphase : triPhase g = d := (eq_triPhase_of_bounds hdpos (by omega) (by omega)).symm
    have hdiv := Nat.div_add_mod m d
    have hmul : k * d + m % d = m := by rw [Nat.mul_comm]; exact hdiv
    refine ⟨g, k, Prod.ext ?_ ?_⟩
    · rw [triProg_apply, hphase]; omega
    · rw [triProg_succ, triProg_apply, hphase]; omega

/-- Equivalence between `triGrundy1` and `triGrundy2` for all positions `p : ℕ × ℕ`. -/
theorem triGrundy1_eq_triGrundy2 (p : ℕ × ℕ) : triGrundy1 p = triGrundy2 p := by
  suffices h : ∀ x y : ℕ, x ≤ y → triGrundy1 (x, y) = triGrundy2 (x, y) by
    rcases le_total p.1 p.2 with hxy | hyx
    · exact h p.1 p.2 hxy
    · rw [← triGrundy1_swap p, ← triGrundy2_swap p]
      exact h p.2 p.1 hyx
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [triGrundy1_apply, triGrundy2_eq_zero_of_eq]
  · set d := y - x
    have hd : Nat.dist x y = d := Nat.dist_eq_sub_of_le hxy
    have h2tri := two_mul_tri_sub_div d
    have hsub := tri_succ_sub_tri d
    have hsq := sq_eq_mul_pred_add d
    by_cases hd1 : d ≤ 1
    · have htri1 : triGrundy1 (x, y) = 0 := by
        rw [triGrundy1_apply, hd]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hd1 h
      rw [htri1]
      rcases x with _ | x'
      · have hy1 : y = 1 := by omega
        subst hy1
        rw [triGrundy2_eq_of_not_triProg hlt]
        rintro ⟨g, k, hpair⟩
        have := (Prod.mk.inj hpair).1
        rw [triProg_apply] at this
        omega
      · have hy_eq : y = x' + 2 := by omega
        subst hy_eq
        have hp0 : triPhase 0 = 1 := (eq_triPhase_of_bounds le_rfl (by decide) (by decide)).symm
        have hprog : (x' + 1, x' + 2) = (triProg 0 x', triProg 0 (x' + 1)) := by
          refine Prod.ext ?_ ?_ <;> (simp only [triProg_apply, hp0]; omega)
        rw [hprog, triGrundy2_eq_of_triProg]
    · have hd2 : 2 ≤ d := by omega
      by_cases hx : x ≤ d * (d - 1) / 2
      · have hsum : x + y ≤ d ^ 2 + 1 := by omega
        have htri1 : triGrundy1 (x, y) = x + y - 1 := by
          rw [triGrundy1_apply, hd]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
            ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)]
        have hno : ¬ ∃ g k : ℕ, (x, y) = (triProg g k, triProg g (k + 1)) := by
          rw [exists_triProg_iff_of_lt hlt]
          change ¬ (d * (d - 1) / 2 + 1 ≤ x)
          omega
        rw [htri1, triGrundy2_eq_of_not_triProg hlt hno]
      · have hsum_lt : ¬ x + y ≤ d ^ 2 + 1 := by omega
        have htri1 : triGrundy1 (x, y) =
            d * (d - 1) / 2 + ((x + y - (d ^ 2 + 2)) / 2) % d := by
          rw [triGrundy1_apply, hd]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsum_lt)]
        set m := x - (d * (d - 1) / 2 + 1)
        have hsub2 : x + y - (d ^ 2 + 2) = 2 * m := by omega
        have hdiv2 : (x + y - (d ^ 2 + 2)) / 2 = m := by
          rw [hsub2, Nat.mul_div_right m (by decide)]
        rw [htri1, hdiv2]
        set g := d * (d - 1) / 2 + m % d
        set k := m / d
        have hrem : m % d < d := Nat.mod_lt m (by omega)
        have hphase : triPhase g = d :=
          (eq_triPhase_of_bounds (by omega) (by omega) (by omega)).symm
        have hdiv := Nat.div_add_mod m d
        have hmul : k * d + m % d = m := by rw [Nat.mul_comm]; exact hdiv
        have hpair : (x, y) = (triProg g k, triProg g (k + 1)) := by
          refine Prod.ext ?_ ?_
          · rw [triProg_apply, hphase]; omega
          · rw [triProg_succ, triProg_apply, hphase]; omega
        rw [hpair, triGrundy2_eq_of_triProg]

end TriGrundyFormulas

section TriGrundyProof

private def triT (g : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 = g + 1 ∧ p.1 + p.2 ≤ Nat.dist p.1 p.2 ^ 2 + 1}

private def triU (g : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ k : ℕ, p = (triProg g k, triProg g (k + 1))}

private def triV (g : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ k : ℕ, p = (triProg g (k + 1), triProg g k)}

private def triS (g : ℕ) : Set (ℕ × ℕ) :=
  if g = 0 then {p | Nat.dist p.1 p.2 ≤ 1}
  else triT g ∪ (triU g ∪ triV g)

private lemma triS_zero : triS 0 = {p | Nat.dist p.1 p.2 ≤ 1} := by
  rfl

private lemma triS_of_pos {g : ℕ} (hg : 0 < g) :
    triS g = triT g ∪ (triU g ∪ triV g) := by
  change (if g = 0 then {p | Nat.dist p.1 p.2 ≤ 1} else triT g ∪ (triU g ∪ triV g)) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hg.ne'

private lemma triS_swap_iff {g : ℕ} {p : ℕ × ℕ} : p.swap ∈ triS g ↔ p ∈ triS g := by
  suffices h : ∀ q : ℕ × ℕ, q ∈ triS g → q.swap ∈ triS g from
    ⟨fun hsw ↦ by simpa using h p.swap hsw, h p⟩
  intro q hq
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [triS_zero] at hq ⊢
    simpa [Nat.dist_comm] using hq
  · rw [triS_of_pos hg] at hq ⊢
    rcases hq with hT | hU | hV
    · exact .inl ⟨by have h1 := hT.1; simp only [Prod.fst_swap, Prod.snd_swap]; omega,
        by simpa [triT, Nat.dist_comm, add_comm] using hT.2⟩
    · rcases hU with ⟨k, rfl⟩; exact .inr (.inr ⟨k, rfl⟩)
    · rcases hV with ⟨k, rfl⟩; exact .inr (.inl ⟨k, rfl⟩)

private lemma mem_triS_iff_triGrundy2 {g : ℕ} {p : ℕ × ℕ} :
    p ∈ triS g ↔ triGrundy2 p = g := by
  rw [← triGrundy1_eq_triGrundy2]
  suffices h : ∀ a b : ℕ, a ≤ b → ((a, b) ∈ triS g ↔ triGrundy1 (a, b) = g) by
    rcases le_total p.1 p.2 with hle | hle
    · exact h p.1 p.2 hle
    · rw [← triS_swap_iff, ← triGrundy1_swap]
      exact h p.2 p.1 hle
  intro a b hab
  have hd : Nat.dist a b = b - a := Nat.dist_eq_sub_of_le hab
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [triS_zero]
    change Nat.dist a b ≤ 1 ↔ triGrundy1 (a, b) = 0
    rw [triGrundy1_apply]
    dsimp only
    split_ifs with h1 h2
    · exact iff_of_true h1 rfl
    · refine ⟨fun h ↦ absurd h h1, fun hz ↦ ?_⟩
      exfalso
      have hba : b - a ≥ 2 := by rw [hd] at h1; omega
      omega
    · refine ⟨fun h ↦ absurd h h1, fun hz ↦ ?_⟩
      exfalso
      have hd2 : Nat.dist a b ≥ 2 := by omega
      have hmul : 2 * 1 ≤ Nat.dist a b * (Nat.dist a b - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hdiv : 1 ≤ Nat.dist a b * (Nat.dist a b - 1) / 2 :=
        (Nat.le_div_iff_mul_le (by decide)).mpr hmul
      omega
  · rw [triS_of_pos hg]
    constructor
    · intro hp
      rcases hp with hT | hU | hV
      · rcases hT with ⟨hT1, hT2⟩
        dsimp only at hT1 hT2
        have hnot0 : ¬ Nat.dist a b ≤ 1 := by
          intro h1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
          · simp [h0] at hT2; omega
          · rw [h0] at hT2 hd; simp at hT2; omega
        rw [triGrundy1_apply]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hT2 h), hT1]
        omega
      · rcases hU with ⟨k, hpair⟩
        have htri2 := triGrundy2_eq_of_triProg g k
        rwa [← hpair, ← triGrundy1_eq_triGrundy2] at htri2
      · rcases hV with ⟨k, hpair⟩
        have hlt := triProg_strictMono g (show k < k + 1 by omega)
        have ha := (Prod.mk.inj hpair).1
        have hb := (Prod.mk.inj hpair).2
        omega
    · intro hval
      have hnot0 : ¬ Nat.dist a b ≤ 1 := by
        intro h1
        rw [triGrundy1_apply] at hval
        dsimp only at hval
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at hval
        omega
      rw [triGrundy1_apply] at hval
      dsimp only at hval
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0)] at hval
      by_cases hsum : a + b ≤ Nat.dist a b ^ 2 + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsum h)] at hval
        exact .inl ⟨by omega, hsum⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)] at hval
        right; left
        have hlt : a < b := by rw [hd] at hnot0; omega
        have htri1 : triGrundy1 (a, b) = g := by
          rw [triGrundy1_apply]
          dsimp only
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hsum)]
          exact hval
        rw [triGrundy1_eq_triGrundy2] at htri1
        have hex : ∃ g0 k0 : ℕ, (a, b) = (triProg g0 k0, triProg g0 (k0 + 1)) := by
          rw [exists_triProg_iff_of_lt hlt]
          have h2 := two_mul_tri_sub_div (b - a)
          have hsq := sq_eq_mul_pred_add (b - a)
          rw [hd] at hsum
          omega
        obtain ⟨g0, k0, hpair⟩ := hex
        have hg0 : g0 = g := by
          have htri2 := triGrundy2_eq_of_triProg g0 k0
          rw [← hpair, htri1] at htri2
          exact htri2.symm
        exact ⟨k0, hg0 ▸ hpair⟩

private lemma triS_stab :
    ∀ g : ℕ, ∀ u ∈ triS g, ∀ v : ℕ × ℕ, triangularNim.Adj u v → v ∉ triS g := by
  intro g u hu v huv hv
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [triS_zero] at hu hv
    change Nat.dist u.1 u.2 ≤ 1 at hu
    change Nat.dist v.1 v.2 ≤ 1 at hv
    rcases triangularNim_adj_iff.mp huv with
      ⟨a, b, ha2, hau, hb1, hba, rfl⟩ | ⟨a, b, ha2, hau, hb1, hba, rfl⟩ <;>
      · simp only [Nat.dist] at hu hv
        omega
  · rw [triS_of_pos hg] at hu hv
    have hlt_sum : v.1 + v.2 < u.1 + u.2 := add_lt_add_of_triangularNim_adj huv
    have hcoord : (v.1 < u.1 ∧ u.2 < v.2) ∨ (u.1 < v.1 ∧ v.2 < u.2) := by
      rcases triangularNim_adj_iff.mp huv with
        ⟨a, b, ha2, hau, hb1, _, rfl⟩ | ⟨a, b, ha2, hau, hb1, _, rfl⟩
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr ⟨by omega, by omega⟩
    have hge_UV : ∀ w ∈ triU g ∪ triV g, g + 1 ≤ w.1 ∧ g + 1 ≤ w.2 := by
      rintro w (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · have h1 := (triProg_strictMono g).monotone (Nat.zero_le k)
        have h2 := triProg_strictMono g (show 0 < k + 1 by omega)
        simp only [triProg_zero] at h1 h2
        exact ⟨by omega, by omega⟩
      · have h1 := (triProg_strictMono g).monotone (Nat.zero_le k)
        have h2 := triProg_strictMono g (show 0 < k + 1 by omega)
        simp only [triProg_zero] at h1 h2
        exact ⟨by omega, by omega⟩
    rcases hu with hTu | hUVu
    · rcases hv with hTv | hUVv
      · have h1 := hTu.1; have h2 := hTv.1; omega
      · obtain ⟨h1, h2⟩ := hge_UV v hUVv
        have hsum_u := hTu.1
        omega
    · rcases hv with hTv | hUVv
      · obtain ⟨h1, h2⟩ := hge_UV u hUVu
        have hsum_v := hTv.1
        omega
      · suffices hmain : ∀ x y : ℕ × ℕ, x ∈ triU g → y ∈ triU g ∪ triV g →
            triangularNim.Adj x y → False by
          rcases hUVu with hUu | ⟨k, rfl⟩
          · exact hmain u v hUu hUVv huv
          · refine hmain (triProg g k, triProg g (k + 1)) v.swap ⟨k, rfl⟩ ?_
              (triangularNim_adj_swap huv)
            rcases hUVv with ⟨l, rfl⟩ | ⟨l, rfl⟩
            · exact .inr ⟨l, rfl⟩
            · exact .inl ⟨l, rfl⟩
        rintro x y ⟨k, rfl⟩ hy hxy
        have hsum_lt : y.1 + y.2 < triProg g k + triProg g (k + 1) :=
          add_lt_add_of_triangularNim_adj hxy
        have hmono := triProg_strictMono g
        have hcoord_xy : (y.1 < triProg g k ∧ triProg g (k + 1) < y.2) ∨
            (triProg g k < y.1 ∧ y.2 < triProg g (k + 1)) := by
          rcases triangularNim_adj_iff.mp hxy with
            ⟨a, b, ha2, hax, hb1, _, rfl⟩ | ⟨a, b, ha2, hax, hb1, _, rfl⟩
          · exact .inl ⟨by omega, by omega⟩
          · exact .inr ⟨by omega, by omega⟩
        rcases hy with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · have hlk : l < k := by
            by_contra hkl
            have h1 := hmono.monotone (show k ≤ l by omega)
            have h2 := hmono.monotone (show k + 1 ≤ l + 1 by omega)
            omega
          have h1 := hmono hlk
          have h2 := hmono (show l + 1 < k + 1 by omega)
          omega
        · have hlk : l < k := by
            by_contra hkl
            have h1 := hmono.monotone (show k ≤ l by omega)
            have h2 := hmono.monotone (show k + 1 ≤ l + 1 by omega)
            omega
          have h1 := hmono.monotone (show l + 1 ≤ k by omega)
          have h2 := hmono (show l < k + 1 by omega)
          omega

private lemma triS_dom :
    ∀ g : ℕ, ∀ u ∈ triS g, ∀ h : ℕ, h < g →
      ∃ v : ℕ × ℕ, triangularNim.Adj u v ∧ v ∈ triS h := by
  intro g u hu h hj
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact (Nat.not_lt_zero h hj).elim
  · suffices hlt_side : ∀ a b : ℕ, a < b → (a, b) ∈ triS g →
        ∃ v : ℕ × ℕ, triangularNim.Adj (a, b) v ∧ v ∈ triS h by
      have hnot0 : ¬ Nat.dist u.1 u.2 ≤ 1 := by
        intro h1
        have h0 : u ∈ triS 0 := by rw [triS_zero]; exact h1
        rw [mem_triS_iff_triGrundy2] at hu h0
        omega
      rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
      · exact hlt_side u.1 u.2 hlt hu
      · exfalso; exact hnot0 (by simp [heq])
      · obtain ⟨v, huv, hv⟩ := hlt_side u.2 u.1 hgt (triS_swap_iff.mpr hu)
        exact ⟨v.swap, by simpa using triangularNim_adj_swap huv, triS_swap_iff.mpr hv⟩
    intro a b hab hSab
    have hnot0 : ¬ Nat.dist a b ≤ 1 := by
      intro h1
      have h0 : (a, b) ∈ triS 0 := by rw [triS_zero]; exact h1
      rw [mem_triS_iff_triGrundy2] at hSab h0
      omega
    have hgap : a + 2 ≤ b := by rw [Nat.dist_eq_sub_of_le hab.le] at hnot0; omega
    rw [triS_of_pos hg] at hSab
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · refine ⟨(a + 1, a), triangularNim_adj_iff.mpr
        (.inr ⟨b - a, 1, by omega, by omega, le_rfl, by omega, Prod.ext rfl (by omega)⟩), ?_⟩
      rw [triS_zero]
      change Nat.dist (a + 1) a ≤ 1
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    · rw [triS_of_pos hh]
      by_cases ha : a ≤ h
      · have hsum_gt : h + 1 < a + b := by
          rcases hSab with hT | ⟨k, hpair⟩ | ⟨k, hpair⟩
          · have := hT.1; omega
          · have h1 := (Prod.mk.inj hpair).1
            have := (triProg_strictMono g).monotone (Nat.zero_le k)
            simp only [triProg_zero] at this
            omega
          · have h1 := (Prod.mk.inj hpair).2
            have := (triProg_strictMono g).monotone (Nat.zero_le k)
            simp only [triProg_zero] at this
            omega
        refine ⟨(h + 1, 0), triangularNim_adj_iff.mpr
          (.inr ⟨b, h + 1 - a, by omega, le_rfl, by omega, by omega,
            Prod.ext (by omega) (Nat.sub_self b).symm⟩), .inl ⟨?_, ?_⟩⟩
        · change (h + 1) + 0 = h + 1
          omega
        · change (h + 1) + 0 ≤ Nat.dist (h + 1) 0 ^ 2 + 1
          rw [Nat.dist_zero_right, pow_two]
          have hsq : h + 1 ≤ (h + 1) * (h + 1) := Nat.le_mul_self (h + 1)
          omega
      · have ha1 : h + 1 ≤ a := by omega
        set e := triPhase h
        have he1 : 1 ≤ e := one_le_triPhase h
        set k := (a - (h + 1)) / e
        have hdiv_le : k * triPhase h ≤ a - (h + 1) := by
          change k * e ≤ a - (h + 1)
          rw [Nat.mul_comm]
          exact Nat.mul_div_le (a - (h + 1)) e
        have hdiv_lt : a - (h + 1) < (k + 1) * triPhase h := by
          change a - (h + 1) < (k + 1) * e
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k e]
          exact Nat.lt_mul_div_succ (a - (h + 1)) he1
        have hbk_le : triProg h k ≤ a := by rw [triProg_apply]; omega
        have ha_lt_bk1 : a < triProg h (k + 1) := by rw [triProg_apply]; omega
        have hsum_gt : triProg h k + triProg h (k + 1) < a + b := by
          by_contra hle
          have hs_bk := triProg_succ h k
          change triProg h (k + 1) = triProg h k + e at hs_bk
          have hba_le : b - a ≤ e := by omega
          rcases hSab with hT | ⟨l, hpair⟩ | ⟨l, hpair⟩
          · have hd_eq : Nat.dist a b = b - a := Nat.dist_eq_sub_of_le hab.le
            set d := b - a
            have hsum_bd : a + b ≤ d ^ 2 + 1 := by simpa [triT, hd_eq] using hT.2
            have h2tri := two_mul_tri_sub_div d
            have hsq := sq_eq_mul_pred_add d
            have ha_le_tri : a ≤ d * (d - 1) / 2 := by omega
            have hlo : e * (e - 1) / 2 ≤ h := (triPhase_spec h).1
            have he_tri_lt : e * (e - 1) / 2 < d * (d - 1) / 2 := by omega
            have hed : e < d := by
              by_contra hde
              have hmul : d * (d - 1) ≤ e * (e - 1) := Nat.mul_le_mul (by omega) (by omega)
              have hdiv := Nat.div_le_div_right hmul (c := 2)
              omega
            omega
          · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hpair
            have hde : e ≤ triPhase g := triPhase_mono hj.le
            have hdg : b - a = triPhase g := by rw [ha_eq, hb_eq, triProg_succ]; omega
            have hmem_h : (a, b) ∈ triS h := by
              rw [triS_of_pos hh]
              exact .inr (.inl ⟨k, Prod.ext (by omega) (by omega)⟩)
            have hmem_g : (a, b) ∈ triS g := by
              rw [triS_of_pos hg]
              exact .inr (.inl ⟨l, hpair⟩)
            rw [mem_triS_iff_triGrundy2] at hmem_h hmem_g
            omega
          · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hpair
            have hlt_prog := triProg_strictMono g (show l < l + 1 by omega)
            omega
        refine ⟨(triProg h (k + 1), triProg h k), triangularNim_adj_iff.mpr
          (.inr ⟨b - triProg h k, triProg h (k + 1) - a, by omega, by omega, by omega, by omega,
            Prod.ext (by omega) (by omega)⟩), .inr (.inr ⟨k, rfl⟩)⟩

/-- Main Grundy number theorem for Triangular Nim: the normal-play Grundy value of `p : ℕ × ℕ`
in `triangularNim` equals `triGrundy2 p`. -/
theorem thm_tri2 (p : ℕ × ℕ) :
    triangularNim.grundy triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite p =
      triGrundy2 p := by
  have hpart : ∀ q : ℕ × ℕ, ∃! g : ℕ, q ∈ triS g := fun q ↦
    ⟨triGrundy2 q, mem_triS_iff_triGrundy2.mpr rfl,
      fun g hg ↦ (mem_triS_iff_triGrundy2.mp hg).symm⟩
  exact (prop_grundy (hwf := triangularNim_wellFounded_flip)
    (hfin := triangularNim_isOutLocallyFinite) triS hpart triS_stab triS_dom
    (triGrundy2 p) p).mp (mem_triS_iff_triGrundy2.mpr rfl)

/-- Closed-form Grundy number theorem for Triangular Nim: the normal-play Grundy value of
`p : ℕ × ℕ` in `triangularNim` equals `triGrundy1 p`. -/
@[simp]
theorem thm_tri1 (p : ℕ × ℕ) :
    triangularNim.grundy triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite p =
      triGrundy1 p :=
  (thm_tri2 p).trans (triGrundy1_eq_triGrundy2 p).symm

/-- Exact verification of the 16×16 Grundy table for Triangular Nim (`x, y ∈ {0, ..., 15}`). -/
theorem tri_grundy_table_16 :
    (List.range 16).map (fun x ↦ (List.range 16).map fun y ↦
      triangularNim.grundy triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite
        (x, y)) =
      [ [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
        [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
        [1, 0, 0, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
        [2, 3, 0, 0, 0, 2, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
        [3, 4, 1, 0, 0, 0, 1, 3, 11, 12, 13, 14, 15, 16, 17, 18],
        [4, 5, 6, 2, 0, 0, 0, 2, 4, 13, 14, 15, 16, 17, 18, 19],
        [5, 6, 7, 8, 1, 0, 0, 0, 1, 5, 15, 16, 17, 18, 19, 20],
        [6, 7, 8, 9, 3, 2, 0, 0, 0, 2, 3, 6, 18, 19, 20, 21],
        [7, 8, 9, 10, 11, 4, 1, 0, 0, 0, 1, 4, 7, 20, 21, 22],
        [8, 9, 10, 11, 12, 13, 5, 2, 0, 0, 0, 2, 5, 8, 22, 23],
        [9, 10, 11, 12, 13, 14, 15, 3, 1, 0, 0, 0, 1, 3, 9, 24],
        [10, 11, 12, 13, 14, 15, 16, 6, 4, 2, 0, 0, 0, 2, 4, 6],
        [11, 12, 13, 14, 15, 16, 17, 18, 7, 5, 1, 0, 0, 0, 1, 5],
        [12, 13, 14, 15, 16, 17, 18, 19, 20, 8, 3, 2, 0, 0, 0, 2],
        [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 9, 4, 1, 0, 0, 0],
        [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 6, 5, 2, 0, 0] ] := by
  simp only [thm_tri1]
  decide

end TriGrundyProof

section TriMisere

private lemma triGrundy1_eq_zero_iff {p : ℕ × ℕ} :
    triGrundy1 p = 0 ↔ Nat.dist p.1 p.2 ≤ 1 := by
  rw [triGrundy1_eq_triGrundy2, ← mem_triS_iff_triGrundy2, triS_zero]
  rfl

private lemma triGrundy1_eq_one_iff {p : ℕ × ℕ} :
    triGrundy1 p = 1 ↔
      (p = (0, 2) ∨ p = (2, 0)) ∨
        (2 ≤ min p.1 p.2 ∧ Nat.dist p.1 p.2 = 2 ∧ ((p.1 + p.2 - 6) / 2) % 2 = 0) := by
  rw [triGrundy1_apply]
  dsimp only
  set d := Nat.dist p.1 p.2
  split_ifs with h1 h2
  · refine ⟨fun h ↦ False.elim h, ?_⟩
    rintro ((rfl | rfl) | ⟨_, hd2, _⟩)
    · simp [d, Nat.dist] at h1
    · simp [d, Nat.dist] at h1
    · omega
  · constructor
    · intro hp
      have hd2 : 2 ≤ d := by omega
      rcases le_total p.1 p.2 with hle | hle
      · have hdist : d = p.2 - p.1 := Nat.dist_eq_sub_of_le hle
        exact .inl (.inl (Prod.ext (by omega) (by omega)))
      · have hdist : d = p.1 - p.2 := Nat.dist_eq_sub_of_le_right hle
        exact .inl (.inr (Prod.ext (by omega) (by omega)))
    · rintro ((rfl | rfl) | ⟨hmin, hd2, _⟩)
      · rfl
      · rfl
      · exfalso
        have hsq : d ^ 2 = 4 := by simp [hd2]
        have : 6 ≤ p.1 + p.2 := by
          rcases le_total p.1 p.2 with hle | hle
          · have : p.2 - p.1 = 2 := by rw [← Nat.dist_eq_sub_of_le hle]; exact hd2
            rw [min_eq_left hle] at hmin; omega
          · have : p.1 - p.2 = 2 := by rw [← Nat.dist_eq_sub_of_le_right hle]; exact hd2
            rw [min_eq_right hle] at hmin; omega
        omega
  · constructor
    · intro hp
      have hd2 : 2 ≤ d := by omega
      have hd_le2 : d ≤ 2 := by
        by_contra hd3
        have hmul : 3 * 2 ≤ d * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
        have hdiv : 3 ≤ d * (d - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hmul
        omega
      have hd_eq : d = 2 := by omega
      have hmin2 : 2 ≤ min p.1 p.2 := by
        have hsum6 : 6 ≤ p.1 + p.2 := by rw [hd_eq] at h2; omega
        rcases le_total p.1 p.2 with hle | hle
        · have : p.2 - p.1 = 2 := by rw [← Nat.dist_eq_sub_of_le hle]; exact hd_eq
          rw [min_eq_left hle]; omega
        · have : p.1 - p.2 = 2 := by rw [← Nat.dist_eq_sub_of_le_right hle]; exact hd_eq
          rw [min_eq_right hle]; omega
      refine .inr ⟨hmin2, hd_eq, ?_⟩
      rw [hd_eq] at hp
      norm_num at hp
      exact hp
    · rintro ((rfl | rfl) | ⟨_, hd2, hmod⟩)
      · simp [d, Nat.dist] at h2
      · simp [d, Nat.dist] at h2
      · rw [hd2]
        norm_num
        exact hmod

private lemma triangularNim_isFinalPhase_of_sum_le_three {p : ℕ × ℕ} (hsum : p.1 + p.2 ≤ 3) :
    triangularNim.IsFinalPhase triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite p ↔
      p ∈ ({(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)} :
        Finset (ℕ × ℕ)) := by
  have hf00 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (0, 0) := Digraph.isFinalPhase_of_isSink (by simp)
  have hf10 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (1, 0) := Digraph.isFinalPhase_of_isSink (by simp)
  have hf01 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (0, 1) := Digraph.isFinalPhase_of_isSink (by simp)
  have hf11 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (1, 1) := Digraph.isFinalPhase_of_isSink (by simp)
  have hf20 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (2, 0) := by
    rw [Digraph.isFinalPhase_iff_of_grundy_eq_one (by simp [triGrundy1_apply, Nat.dist])]
    intro q hq _
    rcases triangularNim_adj_iff.mp hq with
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩
    · have hi : i = 2 := by omega
      have hj : j = 1 := by omega
      subst hi hj
      exact hf01
    · omega
  have hf02 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (0, 2) := by
    rw [Digraph.isFinalPhase_iff_of_grundy_eq_one (by simp [triGrundy1_apply, Nat.dist])]
    intro q hq _
    rcases triangularNim_adj_iff.mp hq with
      ⟨i, j, hi2, hip, hj1, hji, rfl⟩ | ⟨i, j, hi2, hip, hj1, hji, rfl⟩
    · omega
    · have hi : i = 2 := by omega
      have hj : j = 1 := by omega
      subst hi hj
      exact hf10
  have hf21 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (2, 1) := by
    rw [Digraph.isFinalPhase_iff_of_grundy_eq_zero (by simp [triGrundy1_apply, Nat.dist])]
    refine .inr ⟨(0, 2), triangularNim_adj_iff.mpr (.inl ⟨2, 1, le_rfl, le_rfl, le_rfl,
      by omega, rfl⟩), ?_, hf02⟩
    simp [triGrundy1_apply, Nat.dist]
  have hf12 : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (1, 2) := by
    rw [Digraph.isFinalPhase_iff_of_grundy_eq_zero (by simp [triGrundy1_apply, Nat.dist])]
    refine .inr ⟨(2, 0), triangularNim_adj_iff.mpr (.inr ⟨2, 1, le_rfl, le_rfl, le_rfl,
      by omega, rfl⟩), ?_, hf20⟩
    simp [triGrundy1_apply, Nat.dist]
  have hnf30 : ¬ triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (3, 0) :=
    Digraph.not_isFinalPhase_of_one_lt_grundy (by simp [triGrundy1_apply, Nat.dist])
  have hnf03 : ¬ triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite (0, 3) :=
    Digraph.not_isFinalPhase_of_one_lt_grundy (by simp [triGrundy1_apply, Nat.dist])
  rcases p with ⟨x, y⟩
  have hx : x ≤ 3 := by omega
  have hy : y ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | simp [*]

/-- Characterization of the Yamasaki final phase for `triangularNim`:
a position lies in the final phase if and only if it belongs to
`{(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)}`. -/
theorem triangularNim_isFinalPhase_iff {p : ℕ × ℕ} :
    triangularNim.IsFinalPhase triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite p ↔
      p ∈ ({(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)} :
        Finset (ℕ × ℕ)) := by
  suffices hge : ∀ n : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = n → 4 ≤ n →
      ¬ triangularNim.IsFinalPhase triangularNim_wellFounded_flip
          triangularNim_isOutLocallyFinite q by
    by_cases hsum : p.1 + p.2 ≤ 3
    · exact triangularNim_isFinalPhase_of_sum_le_three hsum
    · have hnotin : p ∉ ({(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2)} :
          Finset (ℕ × ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp at hsum
      exact iff_of_false (hge (p.1 + p.2) p rfl (by omega)) hnotin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hqn hn4 hfq
    have hgle := Digraph.grundy_le_one_of_isFinalPhase hfq
    rw [thm_tri1] at hgle
    rcases (show triGrundy1 q = 0 ∨ triGrundy1 q = 1 by omega) with hg0 | hg1
    · have hns : ¬ triangularNim.IsSink q := by rw [triangularNim_isSink_iff]; omega
      have hg0' : triangularNim.grundy triangularNim_wellFounded_flip
          triangularNim_isOutLocallyFinite q = 0 := by simpa [thm_tri1] using hg0
      rw [Digraph.isFinalPhase_iff_of_grundy_eq_zero_of_not_isSink hns hg0'] at hfq
      obtain ⟨r, hqr, hgr, hfr⟩ := hfq
      rw [thm_tri1, triGrundy1_eq_one_iff] at hgr
      have hdist : Nat.dist q.1 q.2 ≤ 1 := triGrundy1_eq_zero_iff.mp hg0
      have hsum_lt : r.1 + r.2 < q.1 + q.2 := add_lt_add_of_triangularNim_adj hqr
      rcases hgr with (rfl | rfl) | ⟨_, _, _⟩
      · rcases triangularNim_adj_iff.mp hqr with
          ⟨i, j, hi2, hiq, hj1, hji, heq⟩ | ⟨i, j, hi2, hiq, hj1, hji, heq⟩
        · obtain ⟨_, hr2⟩ := Prod.mk.inj heq
          have : q.2 ≥ 2 := by simp [Nat.dist] at hdist; omega
          omega
        · obtain ⟨hr1, _⟩ := Prod.mk.inj heq; omega
      · rcases triangularNim_adj_iff.mp hqr with
          ⟨i, j, hi2, hiq, hj1, hji, heq⟩ | ⟨i, j, hi2, hiq, hj1, hji, heq⟩
        · obtain ⟨_, hr2⟩ := Prod.mk.inj heq; omega
        · obtain ⟨hr1, _⟩ := Prod.mk.inj heq
          have : q.1 ≥ 2 := by simp [Nat.dist] at hdist; omega
          omega
      · exact ih (r.1 + r.2) (by omega) r rfl (by omega) hfr
    · have hg1' : triangularNim.grundy triangularNim_wellFounded_flip
          triangularNim_isOutLocallyFinite q = 1 := by simpa [thm_tri1] using hg1
      rw [Digraph.isFinalPhase_iff_of_grundy_eq_one hg1'] at hfq
      rcases triGrundy1_eq_one_iff.mp hg1 with (rfl | rfl) | ⟨hmin, hd2, _⟩
      · simp at hqn; omega
      · simp at hqn; omega
      · rcases le_total q.1 q.2 with hle | hle
        · have hq2 : q.2 = q.1 + 2 := by rw [Nat.dist_eq_sub_of_le hle] at hd2; omega
          have hq1 : 2 ≤ q.1 := by rwa [min_eq_left hle] at hmin
          have hadj : triangularNim.Adj q (q.1 + 1, q.1) :=
            triangularNim_adj_iff.mpr (.inr ⟨2, 1, le_rfl, by omega, le_rfl, by omega,
              Prod.ext rfl (by omega)⟩)
          have hgr0 : triangularNim.grundy triangularNim_wellFounded_flip
              triangularNim_isOutLocallyFinite (q.1 + 1, q.1) = 0 := by
            rw [thm_tri1, triGrundy1_eq_zero_iff, Nat.dist_eq_sub_of_le_right (by omega)]
            omega
          exact ih (q.1 + 1 + q.1) (by omega) (q.1 + 1, q.1) rfl (by omega) (hfq _ hadj hgr0)
        · have hq1 : q.1 = q.2 + 2 := by rw [Nat.dist_eq_sub_of_le_right hle] at hd2; omega
          have hq2 : 2 ≤ q.2 := by rwa [min_eq_right hle] at hmin
          have hadj : triangularNim.Adj q (q.2, q.2 + 1) :=
            triangularNim_adj_iff.mpr (.inl ⟨2, 1, le_rfl, by omega, le_rfl, by omega,
              Prod.ext (by omega) rfl⟩)
          have hgr0 : triangularNim.grundy triangularNim_wellFounded_flip
              triangularNim_isOutLocallyFinite (q.2, q.2 + 1) = 0 := by
            rw [thm_tri1, triGrundy1_eq_zero_iff, Nat.dist_eq_sub_of_le (by omega)]
            omega
          exact ih (q.2 + (q.2 + 1)) (by omega) (q.2, q.2 + 1) rfl (by omega) (hfq _ hadj hgr0)

/-- The exact options of `(1, 3)` in `triangularNim` are `(2, 1)`, `(2, 0)`, and `(3, 0)`. -/
theorem triangularNim_adj_one_three_iff {q : ℕ × ℕ} :
    triangularNim.Adj (1, 3) q ↔ q = (2, 1) ∨ q = (2, 0) ∨ q = (3, 0) := by
  rw [triangularNim_adj_iff]
  constructor
  · rintro (⟨i, j, hi2, hi1, _, _, _⟩ | ⟨i, j, hi2, hi3, hj1, hji, rfl⟩)
    · omega
    · interval_cases i <;> interval_cases j <;> simp
  · rintro (rfl | rfl | rfl)
    · exact .inr ⟨2, 1, le_rfl, by decide, le_rfl, by decide, rfl⟩
    · exact .inr ⟨3, 1, by decide, le_rfl, le_rfl, by decide, rfl⟩
    · exact .inr ⟨3, 2, by decide, le_rfl, by decide, by decide, rfl⟩

/-- Explicit verification of universal misère admissibility condition `(iii)` at `(1, 3)`:
`(1, 3)` has Grundy value `3 > 1` and admits options `(2, 1)` (`g = 0`) and `(2, 0)` (`g = 1`),
both in the final phase. -/
theorem triangularNim_one_three_cond_iii :
    1 < triangularNim.grundy triangularNim_wellFounded_flip
        triangularNim_isOutLocallyFinite (1, 3) ∧
      ∃ t₀ t₁ : ℕ × ℕ,
        triangularNim.Adj (1, 3) t₀ ∧ triangularNim.Adj (1, 3) t₁ ∧
          triangularNim.grundy triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₀ = 0 ∧
          triangularNim.grundy triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₁ = 1 ∧
          triangularNim.IsFinalPhase triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₀ ∧
          triangularNim.IsFinalPhase triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₁ ∧
          (triangularNim.IsFinalPhase triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₀ ↔
           triangularNim.IsFinalPhase triangularNim_wellFounded_flip
            triangularNim_isOutLocallyFinite t₁) := by
  refine ⟨by simp [triGrundy1_apply, Nat.dist], (2, 1), (2, 0),
    triangularNim_adj_one_three_iff.mpr (.inl rfl),
    triangularNim_adj_one_three_iff.mpr (.inr (.inl rfl)),
    by simp [triGrundy1_apply, Nat.dist], by simp [triGrundy1_apply, Nat.dist],
    by rw [triangularNim_isFinalPhase_iff]; decide,
    by rw [triangularNim_isFinalPhase_iff]; decide, ?_⟩
  rw [triangularNim_isFinalPhase_iff, triangularNim_isFinalPhase_iff]
  exact iff_of_true (by decide) (by decide)

private lemma final_coords_le_two {p : ℕ × ℕ}
    (hp : triangularNim.IsFinalPhase triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite p) :
    p.1 ≤ 2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 ≤ 3 := by
  rw [triangularNim_isFinalPhase_iff] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma isFinalPhase_swap_iff {p : ℕ × ℕ} :
    triangularNim.IsFinalPhase triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite
        p.swap ↔
      triangularNim.IsFinalPhase triangularNim_wellFounded_flip
        triangularNim_isOutLocallyFinite p := by
  suffices h : ∀ q : ℕ × ℕ,
      triangularNim.IsFinalPhase triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite q →
      triangularNim.IsFinalPhase triangularNim_wellFounded_flip triangularNim_isOutLocallyFinite
        q.swap from ⟨fun hsw ↦ by simpa using h p.swap hsw, h p⟩
  intro q hq
  rw [triangularNim_isFinalPhase_iff] at hq ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `triangularNim` is **universally misère-admissible** in the sense of Yamasaki (correcting the
erroneous statement in the source paper). -/
theorem cor_tri_universallyMisereAdmissible :
    triangularNim.IsUniversallyMisereAdmissible triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite := by
  rw [Digraph.isUniversallyMisereAdmissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s hgs hnf t hst _ hft
    rw [thm_tri1, triGrundy1_eq_one_iff] at hgs
    rcases hgs with (rfl | rfl) | ⟨hmin, _, _⟩
    · exact hnf (triangularNim_isFinalPhase_iff.mpr (by decide))
    · exact hnf (triangularNim_isFinalPhase_iff.mpr (by decide))
    · obtain ⟨ht1, ht2, _⟩ := final_coords_le_two hft
      rcases triangularNim_adj_iff.mp hst with
        ⟨_, j, _, _, hj1, _, rfl⟩ | ⟨_, j, _, _, hj1, _, rfl⟩
      · have hs2 : 2 ≤ s.2 := le_trans hmin (min_le_right s.1 s.2)
        dsimp only at ht2; omega
      · have hs1 : 2 ≤ s.1 := le_trans hmin (min_le_left s.1 s.2)
        dsimp only at ht1; omega
  · intro s _ hfs t hst _
    obtain ⟨_, _, hsum⟩ := final_coords_le_two hfs
    have hlt := add_lt_add_of_triangularNim_adj hst
    exact (triangularNim_isFinalPhase_of_sum_le_three (by omega)).mpr (by
      rcases t with ⟨x, y⟩
      dsimp only at hlt
      have hx : x ≤ 2 := by omega
      have hy : y ≤ 2 := by omega
      interval_cases x <;> interval_cases y <;> first | omega | decide)
  · suffices hle : ∀ x y : ℕ, x ≤ y → 1 < triGrundy1 (x, y) →
        ∃ t₀ t₁ : ℕ × ℕ,
          triangularNim.Adj (x, y) t₀ ∧ triangularNim.Adj (x, y) t₁ ∧
          triGrundy1 t₀ = 0 ∧ triGrundy1 t₁ = 1 ∧
          (triangularNim.IsFinalPhase triangularNim_wellFounded_flip
              triangularNim_isOutLocallyFinite t₀ ↔
           triangularNim.IsFinalPhase triangularNim_wellFounded_flip
              triangularNim_isOutLocallyFinite t₁) by
      intro s hs
      rw [thm_tri1] at hs
      simp only [thm_tri1]
      rcases le_total s.1 s.2 with hxy | hyx
      · exact hle s.1 s.2 hxy hs
      · obtain ⟨t₀, t₁, ht₀, ht₁, hg₀, hg₁, heqv⟩ :=
          hle s.2 s.1 hyx (by rwa [← triGrundy1_swap s] at hs)
        refine ⟨t₀.swap, t₁.swap, by simpa using triangularNim_adj_swap ht₀,
          by simpa using triangularNim_adj_swap ht₁, by simpa using hg₀, by simpa using hg₁, ?_⟩
        rwa [isFinalPhase_swap_iff, isFinalPhase_swap_iff]
    intro x y hxy hg
    have hnot0 : ¬ Nat.dist x y ≤ 1 := fun h1 ↦ by
      have : triGrundy1 (x, y) = 0 := triGrundy1_eq_zero_iff.mpr h1
      omega
    have hgap : x + 2 ≤ y := by rw [Nat.dist_eq_sub_of_le hxy] at hnot0; omega
    have hne02 : ¬ (x = 0 ∧ y = 2) := by
      rintro ⟨rfl, rfl⟩
      simp [triGrundy1_apply, Nat.dist] at hg
    by_cases hx1 : x ≤ 1
    · have hy3 : 3 ≤ y := by omega
      refine ⟨(x + 1, x), (2, 0),
        triangularNim_adj_iff.mpr (.inr ⟨y - x, 1, by omega, by omega, le_rfl, by omega,
          Prod.ext rfl (by omega)⟩),
        triangularNim_adj_iff.mpr (.inr ⟨y, 2 - x, by omega, le_rfl, by omega, by omega,
          Prod.ext (by omega) (by omega)⟩),
        ?_, by simp [triGrundy1_apply, Nat.dist], ?_⟩
      · rw [triGrundy1_eq_zero_iff, Nat.dist_eq_sub_of_le_right (by omega)]; omega
      · rw [triangularNim_isFinalPhase_iff, triangularNim_isFinalPhase_iff]
        interval_cases x <;> exact iff_of_true (by decide) (by decide)
    · have hx2 : 2 ≤ x := by omega
      have hf0 : ¬ triangularNim.IsFinalPhase triangularNim_wellFounded_flip
          triangularNim_isOutLocallyFinite (x + 1, x) := fun hf ↦ by
        obtain ⟨h1, _, _⟩ := final_coords_le_two hf
        dsimp only at h1; omega
      have hadj0 : triangularNim.Adj (x, y) (x + 1, x) :=
        triangularNim_adj_iff.mpr (.inr ⟨y - x, 1, by omega, by omega, le_rfl, by omega,
          Prod.ext rfl (by omega)⟩)
      have hg0 : triGrundy1 (x + 1, x) = 0 := by
        rw [triGrundy1_eq_zero_iff, Nat.dist_eq_sub_of_le_right (by omega)]; omega
      rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hy_ne : y ≠ m + m + 2 := by
          rintro rfl
          have h1 : triGrundy1 (m + m, m + m + 2) = 1 := by
            rw [triGrundy1_eq_one_iff]
            refine .inr ⟨by rw [min_eq_left (by omega)]; exact hx2,
              by rw [Nat.dist_eq_sub_of_le (by omega)]; omega, ?_⟩
            have hdiv : (m + m + (m + m + 2) - 6) / 2 = 2 * (m - 1) := by omega
            rw [hdiv]; omega
          omega
        refine ⟨(m + m + 1, m + m), (m + m + 2, m + m), hadj0,
          triangularNim_adj_iff.mpr (.inr ⟨y - (m + m), 2, by omega, by omega, by decide,
            by omega, Prod.ext (by omega) (by omega)⟩),
          hg0, ?_, iff_of_false hf0 fun hf ↦ by
            obtain ⟨h1, _, _⟩ := final_coords_le_two hf; dsimp only at h1; omega⟩
        rw [triGrundy1_eq_one_iff]
        refine .inr ⟨by rw [min_eq_right (by omega)]; exact hx2,
          by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega, ?_⟩
        have hdiv : (m + m + 2 + (m + m) - 6) / 2 = 2 * (m - 1) := by omega
        rw [hdiv]; omega
      · refine ⟨(2 * m + 1 + 1, 2 * m + 1), (2 * m + 2, 2 * m), hadj0,
          triangularNim_adj_iff.mpr (.inr ⟨y - 2 * m, 1, by omega, by omega, le_rfl, by omega,
            Prod.ext (by omega) (by omega)⟩),
          hg0, ?_, iff_of_false hf0 fun hf ↦ by
            obtain ⟨h1, _, _⟩ := final_coords_le_two hf; dsimp only at h1; omega⟩
        rw [triGrundy1_eq_one_iff]
        refine .inr ⟨by rw [min_eq_right (by omega)]; omega,
          by rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega, ?_⟩
        have hdiv : (2 * m + 2 + 2 * m - 6) / 2 = 2 * (m - 1) := by omega
        rw [hdiv]; omega

/-- Refutation of the source erratum claiming that Triangular Nim is not universally
misère-admissible. -/
theorem not_cor_tri_not_universallyAdmissible :
    ¬ ¬ triangularNim.IsUniversallyMisereAdmissible triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite :=
  not_not.mpr cor_tri_universallyMisereAdmissible

/-- `triangularNim` is misère-admissible in the sense of Yamasaki. -/
theorem cor_tri_misereAdmissible :
    triangularNim.IsMisereAdmissible triangularNim_wellFounded_flip
      triangularNim_isOutLocallyFinite :=
  remark_misere1 cor_tri_universallyMisereAdmissible

/-- Misère P-positions of `triangularNim`: `(x, y)` is a misère P-position if and only if
either `2 ≤ min x y ∧ Nat.dist x y ≤ 1`, or `(x, y) = (0, 2)`, or `(x, y) = (2, 0)`. -/
@[simp]
theorem cor_tri_miserePPosition {p : ℕ × ℕ} :
    triangularNim.IsMiserePPosition triangularNim_wellFounded_flip p ↔
      (2 ≤ min p.1 p.2 ∧ Nat.dist p.1 p.2 ≤ 1) ∨ p = (0, 2) ∨ p = (2, 0) := by
  rw [prop_misereP.{0, 0, 0}.1 cor_tri_misereAdmissible p]
  simp only [thm_tri1, triangularNim_isFinalPhase_iff]
  constructor
  · rintro (⟨hg0, hnf⟩ | ⟨hg1, hf⟩)
    · rw [triGrundy1_eq_zero_iff] at hg0
      refine .inl ⟨?_, hg0⟩
      by_contra hmin
      apply hnf
      rcases le_total p.1 p.2 with hle | hle
      · have hp1 : p.1 ≤ 1 := by rw [min_eq_left hle] at hmin; omega
        have hp2 : p.2 ≤ 2 := by simp [Nat.dist_eq_sub_of_le hle] at hg0; omega
        rcases p with ⟨x, y⟩; dsimp only at hp1 hp2 hle
        interval_cases x <;> interval_cases y <;> first | omega | decide
      · have hp2 : p.2 ≤ 1 := by rw [min_eq_right hle] at hmin; omega
        have hp1 : p.1 ≤ 2 := by simp [Nat.dist_eq_sub_of_le_right hle] at hg0; omega
        rcases p with ⟨x, y⟩; dsimp only at hp1 hp2 hle
        interval_cases x <;> interval_cases y <;> first | omega | decide
    · rcases triGrundy1_eq_one_iff.mp hg1 with (rfl | rfl) | ⟨hmin, _, _⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exfalso
        have hsum : p.1 + p.2 ≤ 3 :=
          (final_coords_le_two (triangularNim_isFinalPhase_iff.mpr hf)).2.2
        omega
  · rintro (⟨hmin, hd⟩ | rfl | rfl)
    · refine .inl ⟨triGrundy1_eq_zero_iff.mpr hd, ?_⟩
      intro hf
      have hle := final_coords_le_two (triangularNim_isFinalPhase_iff.mpr hf)
      omega
    · exact .inr ⟨by simp [triGrundy1_apply, Nat.dist], by decide⟩
    · exact .inr ⟨by simp [triGrundy1_apply, Nat.dist], by decide⟩

/-- Misère N-positions of `triangularNim`. -/
theorem cor_tri_misereNPosition {p : ℕ × ℕ} :
    triangularNim.IsMisereNPosition triangularNim_wellFounded_flip p ↔
      ¬ ((2 ≤ min p.1 p.2 ∧ Nat.dist p.1 p.2 ≤ 1) ∨ p = (0, 2) ∨ p = (2, 0)) := by
  rw [Digraph.isMisereNPosition_iff_not_isMiserePPosition, cor_tri_miserePPosition]

end TriMisere

end Papers.arxiv_2310_06610
