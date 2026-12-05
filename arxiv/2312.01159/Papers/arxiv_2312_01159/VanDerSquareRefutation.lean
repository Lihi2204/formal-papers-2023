module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burcu Canakci, Hannah Christenson, Robert
   Fleischman, William Gasarch, Nicole McNabb, and Daniel Smolyak, "On SAT Solvers and Ramsey-type
   Numbers", arXiv:2312.01159 (ramseysat.tex, 2023-12-02), https://arxiv.org/abs/2312.01159.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import «Papers».arxiv_2312_01159.«PowDiffRefutation»
public import «Papers».arxiv_2312_01159.«VanDerSquare58CertA»
public import «Papers».arxiv_2312_01159.«VanDerSquare58CertB»
public import «Papers».arxiv_2312_01159.«VanDerSquare58CertC»

/-!
# Exact Evaluation $R_4(VS) = 58$ (Section 5, Table 3 & Abstract)

This module completes Section 5 and the Abstract of *"On SAT Solvers and Ramsey-type Numbers"*
(`arXiv:2312.01159`, `ramseysat.tex`) by combining the lower bound
`fiftySeven_lt_vanDerSquare_four` ($R_4(VS) > 57$), symmetry breaking on positions
`{29, 38, 54}` (`exists_perm_three_colors`), the root propagation and 3-level binary split to
`vs58SubDom0`–`vs58SubDom7`, and the eight verified UNSAT refutation subtrees
(`vs58Sub0_unsat`–`vs58Sub7_unsat`) to prove $R_4(VS) = 58$ (`vanDerSquare_four_eq_58`).

## Main declarations

- `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_58_four`: every `4`-coloring of `[58]` contains
  two monochromatic integers a square apart ($R_4(VS) \le 58$).
- `Papers.«arxiv-2312.01159».vanDerSquare_four_eq_58`: Table 3 (`c = 4`) & Abstract exact
  evaluation $R_4(VS) = 58$.

## Source correspondence

Formalizes the exact evaluation $R_4(VS) = 58$ in Section 5 (`Table 3`, `c = 4`) and the
Abstract of `ramseysat.tex` (`arXiv:2312.01159`, lines 47,
237–241):
- `Papers.«arxiv-2312.01159».isPowDiffRamsey_two_58_four`
- `Papers.«arxiv-2312.01159».vanDerSquare_four_eq_58`
-/

@[expose] public section

namespace Papers.arxiv_2312_01159

private lemma vs58BranchStep {dom idx c₁ c₂ : ℕ} {col : Fin 58 → Fin 4}
    (hsat : DomSat 58 4 dom col) (hidx : idx < 58)
    (hbr : ((((dom >>> (4 * idx)) &&& ((1 <<< 4) - 1)) ^^^
      (((dom >>> (4 * idx)) &&& ((1 <<< 4) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) == 0) =
      true)
    {hs₁ hs₂ : List (ℕ × ℕ)} {dom₁ dom₂ : ℕ}
    (heq₁ : (applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] hs₁ (restrictCell 4 idx c₁ dom) == dom₁) =
      true)
    (heq₂ : (applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] hs₂ (restrictCell 4 idx c₂ dom) == dom₂) =
      true)
    (hno : ¬ HasMonoPowDiff 2 58 col)
    (hf₁ : DomSat 58 4 dom₁ col → False) (hf₂ : DomSat 58 4 dom₂ col → False) : False := by
  rcases domSat_branch_two hsat hidx hbr with h₁ | h₂
  · exact hf₁ (eq_of_beq heq₁ ▸ domSat_applyHints hno (by simp) h₁)
  · exact hf₂ (eq_of_beq heq₂ ▸ domSat_applyHints hno (by simp) h₂)

private lemma vs58BranchLeaf {dom idx c₁ c₂ : ℕ} {col : Fin 58 → Fin 4}
    (hsat : DomSat 58 4 dom col) (hidx : idx < 58)
    (hbr : ((((dom >>> (4 * idx)) &&& ((1 <<< 4) - 1)) ^^^
      (((dom >>> (4 * idx)) &&& ((1 <<< 4) - 1)) &&& ((1 <<< c₁) ||| (1 <<< c₂)))) == 0) =
      true)
    {hs₁ hs₂ : List (ℕ × ℕ)} {dom₁ dom₂ : ℕ}
    (heq₁ : (applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] hs₁ (restrictCell 4 idx c₁ dom) == dom₁) =
      true)
    (heq₂ : (applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] hs₂ (restrictCell 4 idx c₂ dom) == dom₂) =
      true)
    (hno : ¬ HasMonoPowDiff 2 58 col)
    (hf₁ : ∀ {col' : Fin 58 → Fin 4}, ¬ HasMonoPowDiff 2 58 col' → DomSat 58 4 dom₁ col' → False)
    (hf₂ : ∀ {col' : Fin 58 → Fin 4}, ¬ HasMonoPowDiff 2 58 col' → DomSat 58 4 dom₂ col' → False) :
    False :=
  vs58BranchStep hsat hidx hbr heq₁ heq₂ hno (hf₁ hno) (hf₂ hno)

private def vs58RootDom : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(29, 0), (38, 1), (54, 2)] vs58InitDom

private def vs58Dom13_2 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(13, 2)] (restrictCell 4 13 2 vs58RootDom)

private def vs58Dom13_3 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(13, 3)] (restrictCell 4 13 3 vs58RootDom)

private def vs58Dom4_21 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(4, 1)] (restrictCell 4 4 1 vs58Dom13_2)

private def vs58Dom4_23 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(4, 3)] (restrictCell 4 4 3 vs58Dom13_2)

private def vs58Dom4_31 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(4, 1)] (restrictCell 4 4 1 vs58Dom13_3)

private def vs58Dom4_32 : ℕ :=
  applyHints 58 4 [1, 2, 3, 4, 5, 6, 7] [(4, 2)] (restrictCell 4 4 2 vs58Dom13_3)

private theorem vs58Init_unsat {col : Fin 58 → Fin 4} (hno : ¬ HasMonoPowDiff 2 58 col)
    (hsat : DomSat 58 4 vs58InitDom col) : False := by
  have h0 : DomSat 58 4 vs58RootDom col := domSat_applyHints hno (by simp) hsat
  refine vs58BranchStep h0 (idx := 13) (c₁ := 2) (c₂ := 3) (by omega) (by decide)
    (hs₁ := [(13, 2)]) (hs₂ := [(13, 3)]) (dom₁ := vs58Dom13_2) (dom₂ := vs58Dom13_3)
    (by decide) (by decide) hno ?_ ?_
  · intro hL
    refine vs58BranchStep hL (idx := 4) (c₁ := 1) (c₂ := 3) (by omega) (by decide)
      (hs₁ := [(4, 1)]) (hs₂ := [(4, 3)]) (dom₁ := vs58Dom4_21) (dom₂ := vs58Dom4_23)
      (by decide) (by decide) hno ?_ ?_
    · intro hLL
      exact vs58BranchLeaf hLL (idx := 20) (c₁ := 2) (c₂ := 3) (by omega) (by decide)
        (hs₁ := [(20, 2)]) (hs₂ := [(20, 3), (45, 1)])
        (by decide) (by decide) hno vs58Sub0_unsat vs58Sub1_unsat
    · intro hLR
      exact vs58BranchLeaf hLR (idx := 20) (c₁ := 1) (c₂ := 2) (by omega) (by decide)
        (hs₁ := [(20, 1), (45, 3)]) (hs₂ := [(20, 2)])
        (by decide) (by decide) hno vs58Sub2_unsat vs58Sub3_unsat
  · intro hR
    refine vs58BranchStep hR (idx := 4) (c₁ := 1) (c₂ := 2) (by omega) (by decide)
      (hs₁ := [(4, 1)]) (hs₂ := [(4, 2)]) (dom₁ := vs58Dom4_31) (dom₂ := vs58Dom4_32)
      (by decide) (by decide) hno ?_ ?_
    · intro hRL
      exact vs58BranchLeaf hRL (idx := 20) (c₁ := 2) (c₂ := 3) (by omega) (by decide)
        (hs₁ := [(20, 2)]) (hs₂ := [(20, 3), (45, 1)])
        (by decide) (by decide) hno vs58Sub4_unsat vs58Sub5_unsat
    · intro hRR
      exact vs58BranchLeaf hRR (idx := 20) (c₁ := 1) (c₂ := 3) (by omega) (by decide)
        (hs₁ := [(20, 1), (45, 3)]) (hs₂ := [(20, 3), (45, 1)])
        (by decide) (by decide) hno vs58Sub6_unsat vs58Sub7_unsat

/-- Every `4`-coloring of `[58]` contains a monochromatic square difference ($R_4(VS) \le 58$). -/
theorem isPowDiffRamsey_two_58_four : IsPowDiffRamsey 2 58 4 := by
  intro col
  by_contra hno
  have h29_38 : col 29 ≠ col 38 := fun heq ↦
    hno ⟨col 29, 29, 3, by omega, by omega, by omega, rfl, heq.symm⟩
  have h38_54 : col 38 ≠ col 54 := fun heq ↦
    hno ⟨col 38, 38, 4, by omega, by omega, by omega, rfl, heq.symm⟩
  have h29_54 : col 29 ≠ col 54 := fun heq ↦
    hno ⟨col 29, 29, 5, by omega, by omega, by omega, rfl, heq.symm⟩
  obtain ⟨σ, hs29, hs38, hs54⟩ := exists_perm_three_colors (by omega) h29_38 h29_54 h38_54
  have hno' : ¬ HasMonoPowDiff 2 58 (σ ∘ col) :=
    fun h ↦ hno (by simpa [Function.comp_def] using h.map_color σ.symm)
  have hsat : DomSat 58 4 vs58InitDom (σ ∘ col) := by
    refine domSat_restrictCell (domSat_restrictCell (domSat_restrictCell ?_ (by omega) ?_)
      (by omega) ?_) (by omega) ?_
    · intro i
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      have hmul := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt i.2)
      rw [Nat.mul_succ] at hmul
      rw [Nat.mul_comm 58 4]
      have hc := (σ (col i)).2
      omega
    · simpa using congrArg Fin.val hs29
    · simpa using congrArg Fin.val hs38
    · simpa using congrArg Fin.val hs54
  exact vs58Init_unsat hno' hsat

/-- **Table 3 (`c = 4`) & Abstract**: Exact evaluation $R_4(VS) = 58$. -/
@[simp] theorem vanDerSquare_four_eq_58 : vanDerSquare 4 = 58 := by
  apply le_antisymm
  · exact (vanDerPow_le_iff (by omega) (by omega)).mpr isPowDiffRamsey_two_58_four
  · have h57 : 57 < vanDerSquare 4 := fiftySeven_lt_vanDerSquare_four
    omega

end Papers.arxiv_2312_01159

end
