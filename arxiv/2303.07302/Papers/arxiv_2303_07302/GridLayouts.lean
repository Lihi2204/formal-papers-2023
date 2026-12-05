module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_07302.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_07302.BlockFramework
import Papers.arxiv_2303_07302.CombinedLayouts
import Papers.arxiv_2303_07302.KutinLNN
import Papers.arxiv_2303_07302.SmallBlocks4Q
import Papers.arxiv_2303_07302.SmallBlocksBase
import Papers.arxiv_2303_07302.SmallBlocksDiag
import Papers.arxiv_2303_07302.SmallBlocksGrid
import Papers.arxiv_2303_07302.SmallBlocksP2
import Papers.arxiv_2303_07302.SmallBlocksTurn

/-!
# Grid, Ladder, and Altered-Grid Synthesis Bounds (Section 4 & Propositions 1–3)

This module instantiates the generic block synthesis framework (`BlockFramework.lean`) and
combined-layout theorem (`CombinedLayouts.lean`) with the kernel-verified small-block Problem 1–3
solvers to establish the paper's hardware-layout depth complexities:

## Main definitions

- `gridDiagGraph`: rectangular `H × W` grid with diagonals in every `1 × 1` square.
- `width2Equiv`: column-block equivalence `Fin m × Fin 2 ≃ Fin 2 × Fin m`.
- `gridSnakeEquiv`: snake-ordered `2 × 2` block decomposition
  `Fin (L * K) × Fin 4 ≃ Fin (2 * L) × Fin (2 * K)`.

## Main results

- `width2Ladder_depth`, `width2Ladder_depth_real`: depth `≤ 4n + 3` on `gridGraph 2 m`
  (Table 3 `Width-2 ladder`, `main.tex:929`).
- `width2LadderDiag_depth`, `width2LadderDiag_depth_real`: depth `≤ 7n/2 + 3` on
  `gridDiagGraph 2 m` (Table 3 `Width-2 ladder + diagonals`, `main.tex:931`).
- `grid_depth`, `grid_depth_real`: depth `≤ 4n + 20` on `gridGraph (2 * L) (2 * K)`
  (Table 3 `Grid`, `main.tex:944`).
- `gridDiag_depth`, `gridDiag_depth_real`: depth `≤ 15n/4 + 14` on
  `gridDiagGraph (2 * L) (2 * K)` (Table 3 `Grid + diagonals`, `main.tex:946`).
- `proposition1_ladder2_depth`, `proposition1_ladder2_depth_real`: **Proposition 1**
  (`prop:ladder_2`, `main.tex:977-979`), depth `≤ 15n/4 + 23` on `gridGraph 2 (2 * L)`.
- `proposition2_alteredGrid_depth`, `proposition2_alteredGrid_depth_real`: **Proposition 2**
  (`main.tex:1072-1074`), depth `≤ 15n/4 + 23` on `alteredGridGraph L K`.
- `proposition3_alteredGridDiag_depth`, `proposition3_alteredGridDiag_depth_real`:
  **Proposition 3** (`main.tex:1077-1079`), depth `≤ 7n/2 + 17` on `alteredGridDiagGraph L K`.
-/

public section

namespace Papers.arxiv_2303_07302

/-! ## Rectangular Grid with Diagonals -/

/-- Rectangular `H × W` grid connectivity graph augmented with diagonal edges in every
`1 × 1` square (Table 2 & Table 3 `Width-2 ladder + diagonals` and `Grid + diagonals`,
`main.tex:931, 946`). -/
def gridDiagGraph (H W : ℕ) : SimpleGraph (Fin H × Fin W) where
  Adj u v :=
    (gridGraph H W).Adj u v ∨
    ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧
     (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))
  symm := ⟨by
    rintro u v (h | ⟨hr, hc⟩)
    · exact Or.inl ((gridGraph H W).symm.symm _ _ h)
    · exact Or.inr ⟨hr.symm, hc.symm⟩⟩
  loopless := ⟨by
    rintro u (h | ⟨hr | hr, _⟩)
    · exact (gridGraph H W).loopless.irrefl u h
    all_goals omega⟩

theorem gridDiagGraph_adj {H W : ℕ} {u v : Fin H × Fin W} :
    (gridDiagGraph H W).Adj u v ↔
      (gridGraph H W).Adj u v ∨
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧
       (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
  Iff.rfl

/-! ## Width-2 Ladder and Width-2 Ladder + Diagonals -/

/-- Canonical equivalence viewing a `2 × m` grid as `m` vertical `2`-qubit blocks. -/
def width2Equiv (m : ℕ) : Fin m × Fin 2 ≃ Fin 2 × Fin m :=
  Equiv.prodComm (Fin m) (Fin 2)

/-- Helper building an injective consecutive-block graph embedding into `G.comap e` from the
left-block, cross-block, and right-block adjacency obligations (deriving right-to-left by
symmetry). -/
private theorem mkComapPairHom {V : Type*} {m p : ℕ} {H : SimpleGraph (Fin p ⊕ Fin p)}
    {G : SimpleGraph V} (e : Fin m × Fin p → V) (i : Fin m) (hi : i.val + 1 < m)
    (fL fR : Fin p → Fin p) (hfL : Function.Injective fL) (hfR : Function.Injective fR)
    (hLL : ∀ a b, H.Adj (Sum.inl a) (Sum.inl b) → G.Adj (e (i, fL a)) (e (i, fL b)))
    (hLR : ∀ a b, H.Adj (Sum.inl a) (Sum.inr b) →
      G.Adj (e (i, fL a)) (e (⟨i.val + 1, hi⟩, fR b)))
    (hRR : ∀ a b, H.Adj (Sum.inr a) (Sum.inr b) →
      G.Adj (e (⟨i.val + 1, hi⟩, fR a)) (e (⟨i.val + 1, hi⟩, fR b))) :
    ∃ φ : H →g G.comap e,
      Function.Injective φ ∧
      (∀ a : Fin p, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin p, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) := by
  let φ : H →g G.comap e :=
    { toFun := Sum.elim (fun a ↦ (i, fL a)) (fun a ↦ (⟨i.val + 1, hi⟩, fR a))
      map_rel' := by
        intro u v huv
        rw [SimpleGraph.comap_adj]
        cases u with
        | inl a =>
          cases v with
          | inl b => exact hLL a b huv
          | inr b => exact hLR a b huv
        | inr a =>
          cases v with
          | inl b => exact G.symm.symm _ _ (hLR b a (H.symm.symm _ _ huv))
          | inr b => exact hRR a b huv }
  refine ⟨φ, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro u v huv
  cases u <;> cases v <;> dsimp [φ] at huv <;> simp only [Prod.mk.injEq] at huv
  · exact congrArg Sum.inl (hfL huv.2)
  · have := congrArg Fin.val huv.1; dsimp at this; omega
  · have := congrArg Fin.val huv.1; dsimp at this; omega
  · exact congrArg Sum.inr (hfR huv.2)

private theorem width2_hasPair_ladder (m : ℕ) (i : Fin m) (hi : i.val + 1 < m) :
    ∃ φ : width2LadderPair →g (gridGraph 2 m).comap (width2Equiv m),
      Function.Injective φ ∧
      (∀ a : Fin 2, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin 2, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) := by
  refine mkComapPairHom (width2Equiv m) i hi id id Function.injective_id Function.injective_id
    ?_ ?_ ?_
  · intro a b huv
    rw [width2LadderPair_adj] at huv; rw [gridGraph_adj]
    right; refine ⟨rfl, ?_⟩; fin_cases a <;> fin_cases b <;> simp [width2Equiv] at huv ⊢
  · intro a b huv
    rw [width2LadderPair_adj] at huv; subst huv; rw [gridGraph_adj]
    left; exact ⟨rfl, Or.inl rfl⟩
  · intro a b huv
    rw [width2LadderPair_adj] at huv; rw [gridGraph_adj]
    right; refine ⟨rfl, ?_⟩; fin_cases a <;> fin_cases b <;> simp [width2Equiv] at huv ⊢

private theorem width2_hasPairProblem1 (m : ℕ) :
    HasPairProblem1 ((gridGraph 2 m).comap (width2Equiv m)) 4 := by
  rw [hasPairProblem1_iff]
  intro i hi
  obtain ⟨φ, hinj, hl, hr⟩ := width2_hasPair_ladder m i hi
  exact ⟨width2LadderPair, φ, hinj, hl, hr, width2LadderPair_solvesProblem1⟩

private theorem width2_hasPairProblem2 (m : ℕ) :
    HasPairProblem2 ((gridGraph 2 m).comap (width2Equiv m)) 4 := by
  rw [hasPairProblem2_iff]
  intro i hi
  obtain ⟨φ, hinj, hl, hr⟩ := width2_hasPair_ladder m i hi
  exact ⟨width2LadderPair, φ, hinj, hl, hr, width2LadderPair_solvesProblem2⟩

private theorem width2_hasBlockProblem3 (m : ℕ) :
    HasBlockProblem3 ((gridGraph 2 m).comap (width2Equiv m)) 3 := by
  rw [hasBlockProblem3_iff]
  intro i
  let ψ : (⊤ : SimpleGraph (Fin 2)) →g (gridGraph 2 m).comap (width2Equiv m) :=
    { toFun := fun a ↦ (i, a)
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.comap_adj, gridGraph_adj]
        right; refine ⟨rfl, ?_⟩
        fin_cases a <;> fin_cases b <;> simp [width2Equiv] at hab ⊢ }
  exact ⟨⊤, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_complete2⟩

/-- **Table 3 (`Width-2 ladder`, `main.tex:929`)**, integer form: on a `2 × m` grid (`n = 2m`),
every invertible operator is synthesized in CNOT depth at most `8 * m + 3 = 4n + 3`. -/
theorem width2Ladder_depth (m : ℕ)
    (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (gridGraph 2 m) (8 * m + 3) A := by
  let iso : (gridGraph 2 m).comap (width2Equiv m) ≃g gridGraph 2 m :=
    { toEquiv := width2Equiv m, map_rel_iff' := Iff.rfl }
  refine synthesizes_of_iso iso (fun A₁ hA₁ ↦ ?_) A hA
  exact (block_synthesis_depth (width2_hasPairProblem1 m) (width2_hasPairProblem2 m)
    (width2_hasBlockProblem3 m) A₁ hA₁).mono_depth (by omega)

/-- **Table 3 (`Width-2 ladder`, `main.tex:929`)**, real-valued form: depth `≤ 4 * n + 3`. -/
theorem width2Ladder_depth_real (m : ℕ)
    (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) (ZMod 2)) (hA : IsUnit A) :
    ∃ C : CNOTCircuit (gridGraph 2 m),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ 4 * ((2 * m : ℕ) : ℝ) + 3 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (width2Ladder_depth m A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((8 * m + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

private theorem width2Diag_hasPairProblem1 (m : ℕ) :
    HasPairProblem1 ((gridDiagGraph 2 m).comap (width2Equiv m)) 3 := by
  rw [hasPairProblem1_iff]
  intro i hi
  obtain ⟨φ, hinj, hl, hr⟩ := mkComapPairHom (H := width2LadderDiagPair)
    (G := gridDiagGraph 2 m) (width2Equiv m) i hi id id
    Function.injective_id Function.injective_id
    (fun a b huv ↦ by
      rw [width2LadderDiagPair_eq_top] at huv; rw [gridDiagGraph_adj]
      left; rw [gridGraph_adj]; right; refine ⟨rfl, ?_⟩
      have hne : a ≠ b := fun h ↦ huv (congrArg Sum.inl h)
      fin_cases a <;> fin_cases b <;> simp [width2Equiv] at hne ⊢)
    (fun a b _ ↦ by
      rw [gridDiagGraph_adj]
      by_cases hab : a = b
      · subst hab; left; rw [gridGraph_adj]; left; exact ⟨rfl, Or.inl rfl⟩
      · right; refine ⟨?_, Or.inl rfl⟩
        fin_cases a <;> fin_cases b <;> simp [width2Equiv] at hab ⊢)
    (fun a b huv ↦ by
      rw [width2LadderDiagPair_eq_top] at huv; rw [gridDiagGraph_adj]
      left; rw [gridGraph_adj]; right; refine ⟨rfl, ?_⟩
      have hne : a ≠ b := fun h ↦ huv (congrArg Sum.inr h)
      fin_cases a <;> fin_cases b <;> simp [width2Equiv] at hne ⊢)
  exact ⟨width2LadderDiagPair, φ, hinj, hl, hr, width2LadderDiagPair_solvesProblem1⟩

/-- Helper lifting `HasPairProblem1` / `HasPairProblem2` / `HasBlockProblem3` along a graph
inclusion `G₁ ≤ G₂`. -/
private theorem hasPairProblem1_mono {m p d : ℕ} {G₁ G₂ : SimpleGraph (Fin m × Fin p)}
    (h : HasPairProblem1 G₁ d) (hle : G₁ ≤ G₂) : HasPairProblem1 G₂ d := by
  rw [hasPairProblem1_iff] at h ⊢
  intro i hi
  obtain ⟨H, φ, hinj, hl, hr, hP⟩ := h i hi
  exact ⟨H, ⟨φ, fun hadj ↦ hle (φ.map_rel hadj)⟩, hinj, hl, hr, hP⟩

private theorem hasPairProblem2_mono {m p d : ℕ} {G₁ G₂ : SimpleGraph (Fin m × Fin p)}
    (h : HasPairProblem2 G₁ d) (hle : G₁ ≤ G₂) : HasPairProblem2 G₂ d := by
  rw [hasPairProblem2_iff] at h ⊢
  intro i hi
  obtain ⟨H, φ, hinj, hl, hr, hP⟩ := h i hi
  exact ⟨H, ⟨φ, fun hadj ↦ hle (φ.map_rel hadj)⟩, hinj, hl, hr, hP⟩

private theorem hasBlockProblem3_mono {m p d : ℕ} {G₁ G₂ : SimpleGraph (Fin m × Fin p)}
    (h : HasBlockProblem3 G₁ d) (hle : G₁ ≤ G₂) : HasBlockProblem3 G₂ d := by
  rw [hasBlockProblem3_iff] at h ⊢
  intro i
  obtain ⟨H, ψ, hinj, hl, hP⟩ := h i
  exact ⟨H, ⟨ψ, fun hadj ↦ hle (ψ.map_rel hadj)⟩, hinj, hl, hP⟩

/-- **Table 3 (`Width-2 ladder + diagonals`, `main.tex:931`)**, integer form: on `gridDiagGraph 2 m`
(`n = 2m`), every invertible operator is synthesized in CNOT depth at most `7 * m + 3`. -/
theorem width2LadderDiag_depth (m : ℕ)
    (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (gridDiagGraph 2 m) (7 * m + 3) A := by
  let iso : (gridDiagGraph 2 m).comap (width2Equiv m) ≃g gridDiagGraph 2 m :=
    { toEquiv := width2Equiv m, map_rel_iff' := Iff.rfl }
  have hle : (gridGraph 2 m).comap (width2Equiv m) ≤ (gridDiagGraph 2 m).comap (width2Equiv m) :=
    fun _ _ h ↦ Or.inl h
  refine synthesizes_of_iso iso (fun A₁ hA₁ ↦ ?_) A hA
  exact (block_synthesis_depth (width2Diag_hasPairProblem1 m)
    (hasPairProblem2_mono (width2_hasPairProblem2 m) hle)
    (hasBlockProblem3_mono (width2_hasBlockProblem3 m) hle) A₁ hA₁).mono_depth (by omega)

/-- **Table 3 (`Width-2 ladder + diagonals`, `main.tex:931`)**, real-valued form:
depth `≤ (7 / 2) * n + 3`. -/
theorem width2LadderDiag_depth_real (m : ℕ)
    (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) (ZMod 2)) (hA : IsUnit A) :
    ∃ C : CNOTCircuit (gridDiagGraph 2 m),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ (7 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) + 3 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (width2LadderDiag_depth m A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((7 * m + 3 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

/-! ## Snake-Ordered `2 × 2` Block Decomposition on `2L × 2K` Grids -/

private theorem val_finProdFinEquiv' {m p : ℕ} (i : Fin m) (a : Fin p) :
    (finProdFinEquiv (i, a)).val = i.val * p + a.val := by
  change a.val + p * i.val = i.val * p + a.val
  ac_rfl

/-- Snake-ordered bijection partitioning a `2L × 2K` grid into `L * K` consecutive `2 × 2` blocks:
even strips `r` traverse columns left-to-right with `0, 1` on the left column and `2, 3` on the
right column; odd strips `r` traverse columns right-to-left with `0, 1` on the right column and
`2, 3` on the left column. This matches both the coarse `2 × 2` grid layout and the refined
`p = 2` Width-2 ladder layout via `blockRefineEquiv (L * K) 2 2`. -/
def gridSnakeEquiv (L K : ℕ) : Fin (L * K) × Fin 4 ≃ Fin (2 * L) × Fin (2 * K) where
  toFun p :=
    let rc := finProdFinEquiv.symm p.1
    let r : Fin L := rc.1
    let c : Fin K := rc.2
    let a : Fin 4 := p.2
    let cPhys : ℕ := if r.val % 2 = 0 then c.val else K - 1 - c.val
    let col : ℕ := if r.val % 2 = 0 then 2 * cPhys + a.val / 2 else 2 * cPhys + (1 - a.val / 2)
    (⟨2 * r.val + a.val % 2, by have := r.isLt; omega⟩,
     ⟨col, by have := c.isLt; have := a.isLt; dsimp only [col, cPhys]; split_ifs <;> omega⟩)
  invFun q :=
    let row := q.1
    let col := q.2
    let r : Fin L := ⟨row.val / 2, by have := row.isLt; omega⟩
    let dr := row.val % 2
    let cPhys := col.val / 2
    let dc := col.val % 2
    let c : Fin K := ⟨if r.val % 2 = 0 then cPhys else K - 1 - cPhys, by
      have := col.isLt; split_ifs <;> omega⟩
    let a : Fin 4 := ⟨if r.val % 2 = 0 then 2 * dc + dr else 2 * (1 - dc) + dr, by
      split_ifs <;> omega⟩
    (finProdFinEquiv (r, c), a)
  left_inv p := by
    rcases p with ⟨i, a⟩
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    have hr := r.isLt; have hc := c.isLt; have ha := a.isLt
    have hr_eq : (⟨(2 * r.val + a.val % 2) / 2, by omega⟩ : Fin L) = r := by
      apply Fin.ext; dsimp; omega
    have hmod_eq : (2 * r.val + a.val % 2) / 2 % 2 = r.val % 2 := by omega
    apply Prod.ext
    · dsimp only
      congr 1
      apply Prod.ext
      · exact hr_eq
      · apply Fin.ext; dsimp only; split_ifs <;> omega
    · apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv q := by
    rcases q with ⟨row, col⟩
    simp only [Equiv.symm_apply_apply]
    have hrow := row.isLt; have hcol := col.isLt
    apply Prod.ext
    · apply Fin.ext; dsimp only; split_ifs <;> omega
    · apply Fin.ext; dsimp only; split_ifs <;> omega

/-- Coordinates of `gridSnakeEquiv L K (finProdFinEquiv (r, c), a)`. -/
private theorem gridSnakeEquiv_apply {L K : ℕ} (r : Fin L) (c : Fin K) (a : Fin 4) :
    (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).1.val = 2 * r.val + a.val % 2 ∧
    (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).2.val =
      if r.val % 2 = 0 then 2 * c.val + a.val / 2
      else 2 * (K - 1 - c.val) + (1 - a.val / 2) := by
  constructor
  · simp only [gridSnakeEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  · simp only [gridSnakeEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    split_ifs <;> rfl

/-- Local vertex permutation `(0,2,1,3)` on block `i` and `(2,0,3,1)` on block `i + 1` aligning
a vertical strip turn with `grid2x4Pair`, `grid2x4DiagPair`, and `alteredGridDiagTurnPair`. -/
private def turnMapL : Fin 4 → Fin 4
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3

private def turnMapR : Fin 4 → Fin 4
  | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1

private theorem turnMapL_inj : Function.Injective turnMapL := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [turnMapL] at h ⊢

private theorem turnMapR_inj : Function.Injective turnMapR := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp [turnMapR] at h ⊢

/-- Classify a consecutive block step `i → i + 1` in `Fin (L * K)` into either a horizontal step
`(r, c) → (r, c + 1)` within strip `r`, or a vertical strip turn `(r, K - 1) → (r + 1, 0)`. -/
private theorem snake_step_cases {L K : ℕ} (i : Fin (L * K)) (hi : i.val + 1 < L * K) :
    (∃ (r : Fin L) (c : Fin K) (hc : c.val + 1 < K),
      i = finProdFinEquiv (r, c) ∧
      (⟨i.val + 1, hi⟩ : Fin (L * K)) = finProdFinEquiv (r, ⟨c.val + 1, hc⟩)) ∨
    (∃ (r : Fin L) (hr : r.val + 1 < L) (hK : 0 < K),
      i = finProdFinEquiv (r, ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩) ∧
      (⟨i.val + 1, hi⟩ : Fin (L * K)) = finProdFinEquiv (⟨r.val + 1, hr⟩, ⟨0, hK⟩)) := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hK : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 c
  by_cases hc : c.val + 1 < K
  · left
    refine ⟨r, c, hc, rfl, Fin.ext ?_⟩
    dsimp only
    rw [val_finProdFinEquiv', val_finProdFinEquiv']; dsimp; omega
  · right
    have hc_eq : c.val = K - 1 := by have := c.isLt; omega
    have hr : r.val + 1 < L := by
      have hlt : r.val * K + c.val + 1 < L * K := by rwa [val_finProdFinEquiv'] at hi
      have heq : r.val * K + c.val + 1 = (r.val + 1) * K := by
        rw [Nat.add_mul, one_mul]; omega
      rw [heq] at hlt
      exact (Nat.mul_lt_mul_right hK).mp hlt
    refine ⟨r, hr, hK, by congr 1; exact Prod.ext rfl (Fin.ext hc_eq), Fin.ext ?_⟩
    dsimp only
    rw [val_finProdFinEquiv', val_finProdFinEquiv']; dsimp
    rw [Nat.add_mul, one_mul]; omega

/-- Adjacency of two vertices inside the same `2 × 2` block `(r, c)` under `gridGraph`. -/
private theorem gridSnake_intra_grid {L K : ℕ} (r : Fin L) (c : Fin K) {a b : Fin 4}
    (hab : grid2x2Graph.Adj a b) :
    (gridGraph (2 * L) (2 * K)).Adj
      (gridSnakeEquiv L K (finProdFinEquiv (r, c), a))
      (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)) := by
  obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c a
  obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r c b
  rw [gridGraph_adj]
  rw [grid2x2Graph_adj] at hab
  by_cases hev : r.val % 2 = 0
  · simp only [hev, ↓reduceIte] at hc1 hc2
    fin_cases a <;> fin_cases b <;> simp at hab <;> dsimp at * <;>
      first
      | (left; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (right; refine ⟨Fin.ext (by omega), ?_⟩; omega)
  · simp only [hev, ↓reduceIte] at hc1 hc2
    fin_cases a <;> fin_cases b <;> simp at hab <;> dsimp at * <;>
      first
      | (left; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (right; refine ⟨Fin.ext (by omega), ?_⟩; omega)

/-- Adjacency of ANY two distinct vertices inside the same `2 × 2` block `(r, c)` when diagonals
within 2-row strips are present (true in both `gridDiagGraph` and `alteredGridDiagGraph`). -/
private theorem gridSnake_intra_stripDiag {L K : ℕ} (r : Fin L) (c : Fin K) {a b : Fin 4}
    (hab : a ≠ b) :
    (gridGraph (2 * L) (2 * K)).Adj
      (gridSnakeEquiv L K (finProdFinEquiv (r, c), a))
      (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)) ∨
    ((gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).1.val / 2 =
       (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).1.val / 2 ∧
     (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).1 ≠
       (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).1 ∧
     ((gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).2.val + 1 =
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).2.val ∨
      (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).2.val + 1 =
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).2.val)) := by
  obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c a
  obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r c b
  by_cases hev : r.val % 2 = 0
  · simp only [hev, ↓reduceIte] at hc1 hc2
    fin_cases a <;> fin_cases b <;> simp at hab
    all_goals
      dsimp at *
      first
      | (left; rw [gridGraph_adj]; left; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (left; rw [gridGraph_adj]; right; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (right; refine ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega, by omega⟩)
  · simp only [hev, ↓reduceIte] at hc1 hc2
    fin_cases a <;> fin_cases b <;> simp at hab
    all_goals
      dsimp at *
      first
      | (left; rw [gridGraph_adj]; left; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (left; rw [gridGraph_adj]; right; refine ⟨Fin.ext (by omega), ?_⟩; omega)
      | (right; refine ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega, by omega⟩)

/-- Every consecutive pair along `gridSnakeEquiv` in `gridGraph (2 * L) (2 * K)` contains an
embedding of `grid2x4Pair`. -/
private theorem gridSnake_hasPair_grid2x4 (L K : ℕ) (i : Fin (L * K)) (hi : i.val + 1 < L * K) :
    ∃ φ : grid2x4Pair →g (gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K),
      Function.Injective φ ∧
      (∀ a : Fin 4, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin 4, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) := by
  rcases snake_step_cases i hi with ⟨r, c, hc, rfl, hnext⟩ | ⟨r, hr, hK, rfl, hnext⟩
  · -- Horizontal step `(r, c) → (r, c + 1)`: identity local map.
    refine mkComapPairHom (gridSnakeEquiv L K) _ hi (fun x ↦ x) (fun x ↦ x)
      Function.injective_id Function.injective_id ?_ ?_ ?_
    · intro a b huv
      rw [grid2x4Pair_adj] at huv
      exact gridSnake_intra_grid r c (grid2x2Graph_adj.mpr huv)
    · intro a b huv
      rw [hnext]
      obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c a
      obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r ⟨c.val + 1, hc⟩ b
      rw [grid2x4Pair_adj] at huv
      rw [gridGraph_adj]; left
      by_cases hev : r.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc1 hc2 <;>
        (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨Fin.ext (by omega), by omega⟩)
    · intro a b huv
      rw [hnext]; rw [grid2x4Pair_adj] at huv
      exact gridSnake_intra_grid r ⟨c.val + 1, hc⟩ (grid2x2Graph_adj.mpr huv)
  · -- Vertical strip turn `(r, K - 1) → (r + 1, 0)`: local permutations `turnMapL`, `turnMapR`.
    let cL : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
    let cR : Fin K := ⟨0, hK⟩
    let rR : Fin L := ⟨r.val + 1, hr⟩
    refine mkComapPairHom (gridSnakeEquiv L K) _ hi turnMapL turnMapR turnMapL_inj turnMapR_inj
      ?_ ?_ ?_
    · intro a b huv
      refine gridSnake_intra_grid r cL ?_
      rw [grid2x4Pair_adj] at huv; rw [grid2x2Graph_adj]
      fin_cases a <;> fin_cases b <;> simp [turnMapL] at huv ⊢
    · intro a b huv
      rw [hnext]
      obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r cL (turnMapL a)
      obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply rR cR (turnMapR b)
      rw [grid2x4Pair_adj] at huv
      rw [gridGraph_adj]; right
      by_cases hev : r.val % 2 = 0
      · have hodd : rR.val % 2 ≠ 0 := by dsimp [rR]; omega
        simp only [hev, hodd, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
      · have hevR : rR.val % 2 = 0 := by dsimp [rR]; omega
        simp only [hev, hevR, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
    · intro a b huv
      rw [hnext]
      refine gridSnake_intra_grid rR cR ?_
      rw [grid2x4Pair_adj] at huv; rw [grid2x2Graph_adj]
      fin_cases a <;> fin_cases b <;> simp [turnMapR] at huv ⊢

private theorem gridSnake_hasPairProblem1 (L K : ℕ) :
    HasPairProblem1 ((gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 7 := by
  rw [hasPairProblem1_iff]
  intro i hi
  obtain ⟨φ, hinj, hl, hr⟩ := gridSnake_hasPair_grid2x4 L K i hi
  exact ⟨grid2x4Pair, φ, hinj, hl, hr, grid2x4Pair_solvesProblem1⟩

private theorem gridSnake_hasPairProblem2 (L K : ℕ) :
    HasPairProblem2 ((gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 9 := by
  rw [hasPairProblem2_iff]
  intro i hi
  obtain ⟨φ, hinj, hl, hr⟩ := gridSnake_hasPair_grid2x4 L K i hi
  exact ⟨grid2x4Pair, φ, hinj, hl, hr, grid2x4Pair_solvesProblem2⟩

private theorem gridSnake_hasBlockProblem3 (L K : ℕ) :
    HasBlockProblem3 ((gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 20 := by
  rw [hasBlockProblem3_iff]
  intro i
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  let ψ : grid2x2Graph →g (gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K) :=
    { toFun := fun a ↦ (finProdFinEquiv (r, c), a)
      map_rel' := fun hab ↦ gridSnake_intra_grid r c hab }
  exact ⟨grid2x2Graph, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_grid2x2⟩

/-- **Table 3 (`Grid`, `main.tex:944`)**, integer form: on a `2L × 2K` grid (`n = 4LK`), every
invertible operator is synthesized in CNOT depth at most `16 * L * K + 20 = 4n + 20`. -/
theorem grid_depth (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    Synthesizes (gridGraph (2 * L) (2 * K)) (16 * L * K + 20) A := by
  let iso : (gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K) ≃g
      gridGraph (2 * L) (2 * K) :=
    { toEquiv := gridSnakeEquiv L K, map_rel_iff' := Iff.rfl }
  refine synthesizes_of_iso iso (fun A₁ hA₁ ↦ ?_) A hA
  exact (block_synthesis_depth (gridSnake_hasPairProblem1 L K) (gridSnake_hasPairProblem2 L K)
    (gridSnake_hasBlockProblem3 L K) A₁ hA₁).mono_depth (by ring_nf; omega)

/-- **Table 3 (`Grid`, `main.tex:944`)**, real-valued form: depth `≤ 4 * n + 20`. -/
theorem grid_depth_real (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    ∃ C : CNOTCircuit (gridGraph (2 * L) (2 * K)),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ 4 * ((4 * L * K : ℕ) : ℝ) + 20 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (grid_depth L K A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((16 * L * K + 20 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

/-! ## Grid + Diagonals (Table 3, `main.tex:946`) -/

private theorem gridDiag_hasPair_grid2x4Diag (L K : ℕ) (i : Fin (L * K))
    (hi : i.val + 1 < L * K) :
    ∃ φ : grid2x4DiagPair →g (gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K),
      Function.Injective φ ∧
      (∀ a : Fin 4, (φ (Sum.inl a)).1 = i) ∧
      (∀ a : Fin 4, (φ (Sum.inr a)).1 = ⟨i.val + 1, hi⟩) := by
  have hintra : ∀ (r : Fin L) (c : Fin K) {a b : Fin 4}, a ≠ b →
      (gridDiagGraph (2 * L) (2 * K)).Adj
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), a))
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)) := by
    intro r c a b hab
    rw [gridDiagGraph_adj]
    rcases gridSnake_intra_stripDiag r c hab with h | ⟨hs, hne, hc⟩
    · exact Or.inl h
    · right
      refine ⟨?_, hc⟩
      have h1 := (gridSnakeEquiv_apply r c a).1
      have h2 := (gridSnakeEquiv_apply r c b).1
      have hne_val : (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).1.val ≠
          (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).1.val :=
        fun h ↦ hne (Fin.ext h)
      omega
  rcases snake_step_cases i hi with ⟨r, c, hc, rfl, hnext⟩ | ⟨r, hr, hK, rfl, hnext⟩
  · refine mkComapPairHom (gridSnakeEquiv L K) _ hi (fun x ↦ x) (fun x ↦ x)
      Function.injective_id Function.injective_id ?_ ?_ ?_
    · intro a b huv
      rw [grid2x4DiagPair_adj] at huv; exact hintra r c huv
    · intro a b huv
      rw [hnext, gridDiagGraph_adj]
      obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c a
      obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r ⟨c.val + 1, hc⟩ b
      rw [grid2x4DiagPair_adj] at huv
      by_cases hev : r.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc1 hc2 <;>
        (rcases huv with ⟨rfl | rfl, rfl | rfl⟩
         · left; rw [gridGraph_adj]; left; exact ⟨Fin.ext (by omega), by omega⟩
         · right; exact ⟨by omega, by omega⟩
         · right; exact ⟨by omega, by omega⟩
         · left; rw [gridGraph_adj]; left; exact ⟨Fin.ext (by omega), by omega⟩)
    · intro a b huv
      rw [hnext]; rw [grid2x4DiagPair_adj] at huv; exact hintra r ⟨c.val + 1, hc⟩ huv
  · let cL : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
    let cR : Fin K := ⟨0, hK⟩
    let rR : Fin L := ⟨r.val + 1, hr⟩
    refine mkComapPairHom (gridSnakeEquiv L K) _ hi turnMapL turnMapR turnMapL_inj turnMapR_inj
      ?_ ?_ ?_
    · intro a b huv
      rw [grid2x4DiagPair_adj] at huv; exact hintra r cL (fun h ↦ huv (turnMapL_inj h))
    · intro a b huv
      rw [hnext, gridDiagGraph_adj]
      obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r cL (turnMapL a)
      obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply rR cR (turnMapR b)
      rw [grid2x4DiagPair_adj] at huv
      by_cases hev : r.val % 2 = 0
      · have hodd : rR.val % 2 ≠ 0 := by dsimp [rR]; omega
        simp only [hev, hodd, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl | rfl, rfl | rfl⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢; omega
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢; omega
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
      · have hevR : rR.val % 2 = 0 := by dsimp [rR]; omega
        simp only [hev, hevR, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl | rfl, rfl | rfl⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢; omega
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢; omega
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
    · intro a b huv
      rw [hnext]; rw [grid2x4DiagPair_adj] at huv
      exact hintra rR cR (fun h ↦ huv (turnMapR_inj h))

private theorem gridDiag_hasBlockProblem3 (L K : ℕ) :
    HasBlockProblem3 ((gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 14 := by
  rw [hasBlockProblem3_iff]
  intro i
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  let ψ : (⊤ : SimpleGraph (Fin 4)) →g
      (gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K) :=
    { toFun := fun a ↦ (finProdFinEquiv (r, c), a)
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.comap_adj, gridDiagGraph_adj]
        rcases gridSnake_intra_stripDiag r c hab with h | ⟨_, hne, hc⟩
        · exact Or.inl h
        · right
          have h1 := (gridSnakeEquiv_apply r c a).1
          have h2 := (gridSnakeEquiv_apply r c b).1
          have hne_val : (gridSnakeEquiv L K (finProdFinEquiv (r, c), a)).1.val ≠
              (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)).1.val := fun h ↦ hne (Fin.ext h)
          exact ⟨by omega, hc⟩ }
  exact ⟨⊤, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_top 4⟩

/-- **Table 3 (`Grid + diagonals`, `main.tex:946`)**, integer form: on
`gridDiagGraph (2 * L) (2 * K)` (`n = 4LK`), every invertible operator is synthesized in CNOT
depth at most `15 * L * K + 14`. -/
theorem gridDiag_depth (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    Synthesizes (gridDiagGraph (2 * L) (2 * K)) (15 * L * K + 14) A := by
  let iso : (gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K) ≃g
      gridDiagGraph (2 * L) (2 * K) :=
    { toEquiv := gridSnakeEquiv L K, map_rel_iff' := Iff.rfl }
  have hP1 : HasPairProblem1 ((gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 6 := by
    rw [hasPairProblem1_iff]
    intro i hi
    obtain ⟨φ, hinj, hl, hr⟩ := gridDiag_hasPair_grid2x4Diag L K i hi
    exact ⟨grid2x4DiagPair, φ, hinj, hl, hr, grid2x4DiagPair_solvesProblem1⟩
  have hP2 : HasPairProblem2 ((gridDiagGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K)) 9 := by
    rw [hasPairProblem2_iff]
    intro i hi
    obtain ⟨φ, hinj, hl, hr⟩ := gridDiag_hasPair_grid2x4Diag L K i hi
    exact ⟨grid2x4DiagPair, φ, hinj, hl, hr, grid2x4DiagPair_solvesProblem2⟩
  refine synthesizes_of_iso iso (fun A₁ hA₁ ↦ ?_) A hA
  exact (block_synthesis_depth hP1 hP2 (gridDiag_hasBlockProblem3 L K) A₁ hA₁).mono_depth
    (by ring_nf; omega)

/-- **Table 3 (`Grid + diagonals`, `main.tex:946`)**, real-valued form:
depth `≤ (15 / 4) * n + 14`. -/
theorem gridDiag_depth_real (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    ∃ C : CNOTCircuit (gridDiagGraph (2 * L) (2 * K)),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ (15 / 4 : ℝ) * ((4 * L * K : ℕ) : ℝ) + 14 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (gridDiag_depth L K A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((15 * L * K + 14 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

/-! ## Refined `p = 2` Width-2 Ladder Layout on `alteredGridGraph` -/

/-- Under `eRef = gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm`, every refined
block `(I, a)` maps to the vertical `2`-qubit column at the corresponding snake step, so every
consecutive pair `(I, I + 1)` in `alteredGridGraph L K` contains `width2LadderPair`. -/
private theorem alteredGrid_refined_hasPairProblem2 (L K : ℕ) :
    HasPairProblem2
      ((alteredGridGraph L K).comap (gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm))
      4 := by
  rw [hasPairProblem2_iff]
  intro I hI
  let e₂ := gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm
  have hcol_adj : ∀ (i : Fin (L * K)) (s : Fin 2) {a b : Fin 2}, a ≠ b →
      (alteredGridGraph L K).Adj (e₂ (finProdFinEquiv (i, s), a))
        (e₂ (finProdFinEquiv (i, s), b)) := by
    intro i s a b hab
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [e₂, Function.comp_apply, blockRefineEquiv_symm_apply]
    rw [alteredGridGraph_adj]; left
    refine gridSnake_intra_grid r c ?_
    rw [grid2x2Graph_adj]
    fin_cases s <;> fin_cases a <;> fin_cases b <;> simp at hab <;> decide
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective I
  have hrung : ∀ a : Fin 2,
      (alteredGridGraph L K).Adj
        (e₂ (finProdFinEquiv (i, s), a))
        (e₂ (⟨(finProdFinEquiv (i, s)).val + 1, hI⟩, a)) := by
    intro a
    fin_cases s
    · change (alteredGridGraph L K).Adj
        (e₂ (finProdFinEquiv (i, (0 : Fin 2)), a))
        (e₂ (⟨(finProdFinEquiv (i, (0 : Fin 2))).val + 1, hI⟩, a))
      have hnext : (⟨(finProdFinEquiv (i, (0 : Fin 2))).val + 1, hI⟩ :
          Fin (L * K * 2)) = finProdFinEquiv (i, (1 : Fin 2)) := by
        apply Fin.ext; dsimp only; rw [val_finProdFinEquiv', val_finProdFinEquiv']; simp
      rw [hnext]
      obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp only [e₂, Function.comp_apply, blockRefineEquiv_symm_apply]
      rw [alteredGridGraph_adj]; left
      refine gridSnake_intra_grid r c ?_
      rw [grid2x2Graph_adj]
      fin_cases a <;> decide
    · change (alteredGridGraph L K).Adj
        (e₂ (finProdFinEquiv (i, (1 : Fin 2)), a))
        (e₂ (⟨(finProdFinEquiv (i, (1 : Fin 2))).val + 1, hI⟩, a))
      have hi1 : i.val + 1 < L * K := by
        have hlt := hI
        rw [val_finProdFinEquiv'] at hlt
        change i.val * 2 + 1 + 1 < L * K * 2 at hlt
        omega
      have hnext : (⟨(finProdFinEquiv (i, (1 : Fin 2))).val + 1, hI⟩ :
          Fin (L * K * 2)) = finProdFinEquiv (⟨i.val + 1, hi1⟩, (0 : Fin 2)) := by
        apply Fin.ext; dsimp only; rw [val_finProdFinEquiv', val_finProdFinEquiv']; dsimp; omega
      rw [hnext]
      simp only [e₂, Function.comp_apply, blockRefineEquiv_symm_apply]
      rcases snake_step_cases i hi1 with
        ⟨r, c, hc, rfl, hni⟩ | ⟨r, hr, hK, rfl, hni⟩
      · rw [hni]
        have hf00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
        have hf01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
        have hf10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
        have hf11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
        rw [alteredGridGraph_adj]; left; rw [gridGraph_adj]; left
        fin_cases a
        · rw [show finProdFinEquiv ((1 : Fin 2), (⟨0, by decide⟩ : Fin 2)) = (2 : Fin 4) from hf10,
              show finProdFinEquiv ((0 : Fin 2), (⟨0, by decide⟩ : Fin 2)) = (0 : Fin 4) from hf00]
          obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c 2
          obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r ⟨c.val + 1, hc⟩ 0
          by_cases hev : r.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc1 hc2 <;>
            exact ⟨Fin.ext (by omega), by omega⟩
        · rw [show finProdFinEquiv ((1 : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (3 : Fin 4) from hf11,
              show finProdFinEquiv ((0 : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (1 : Fin 4) from hf01]
          obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c 3
          obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r ⟨c.val + 1, hc⟩ 1
          by_cases hev : r.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc1 hc2 <;>
            exact ⟨Fin.ext (by omega), by omega⟩
      · rw [hni]
        have hf00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
        have hf01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
        have hf10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
        have hf11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
        let cL : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
        let cR : Fin K := ⟨0, hK⟩
        let rR : Fin L := ⟨r.val + 1, hr⟩
        rw [alteredGridGraph_adj]; right
        fin_cases a
        · rw [show finProdFinEquiv ((1 : Fin 2), (⟨0, by decide⟩ : Fin 2)) = (2 : Fin 4) from hf10,
              show finProdFinEquiv ((0 : Fin 2), (⟨0, by decide⟩ : Fin 2)) = (0 : Fin 4) from hf00]
          obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r cL 2
          obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply rR cR 0
          by_cases hev : r.val % 2 = 0
          · have hodd : rR.val % 2 ≠ 0 := by dsimp [rR]; omega
            simp only [hev, hodd, ↓reduceIte] at hc1 hc2
            dsimp only [cL, cR, rR] at hr1 hr2 hc1 hc2 ⊢
            exact ⟨Fin.ext (by omega), Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
          · have hevR : rR.val % 2 = 0 := by dsimp [rR]; omega
            simp only [hev, hevR, ↓reduceIte] at hc1 hc2
            dsimp only [cL, cR, rR] at hr1 hr2 hc1 hc2 ⊢
            exact ⟨Fin.ext (by omega), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
        · rw [show finProdFinEquiv ((1 : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (3 : Fin 4) from hf11,
              show finProdFinEquiv ((0 : Fin 2), (⟨1, by decide⟩ : Fin 2)) = (1 : Fin 4) from hf01]
          obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r cL 3
          obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply rR cR 1
          by_cases hev : r.val % 2 = 0
          · have hodd : rR.val % 2 ≠ 0 := by dsimp [rR]; omega
            simp only [hev, hodd, ↓reduceIte] at hc1 hc2
            dsimp only [cL, cR, rR] at hr1 hr2 hc1 hc2 ⊢
            exact ⟨Fin.ext (by omega), Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
          · have hevR : rR.val % 2 = 0 := by dsimp [rR]; omega
            simp only [hev, hevR, ↓reduceIte] at hc1 hc2
            dsimp only [cL, cR, rR] at hr1 hr2 hc1 hc2 ⊢
            exact ⟨Fin.ext (by omega), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
  obtain ⟨φ, hinj, hl, hr⟩ := mkComapPairHom (H := width2LadderPair)
    (G := alteredGridGraph L K) e₂ (finProdFinEquiv (i, s)) hI id id
    Function.injective_id Function.injective_id
    (fun a b huv ↦ by rw [width2LadderPair_adj] at huv; exact hcol_adj i s huv)
    (fun a b huv ↦ by rw [width2LadderPair_adj] at huv; subst huv; exact hrung a)
    (fun a b huv ↦ by
      rw [width2LadderPair_adj] at huv
      obtain ⟨⟨i', s'⟩, hEq⟩ := finProdFinEquiv.surjective
        (⟨(finProdFinEquiv (i, s)).val + 1, hI⟩ : Fin (L * K * 2))
      rw [← hEq]; exact hcol_adj i' s' huv)
  exact ⟨width2LadderPair, φ, hinj, hl, hr, width2LadderPair_solvesProblem2⟩

private theorem alteredGrid_refined_hasBlockProblem3 (L K : ℕ) :
    HasBlockProblem3
      ((alteredGridGraph L K).comap (gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm))
      3 := by
  rw [hasBlockProblem3_iff]
  intro I
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  let e₂ := gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm
  let ψ : (⊤ : SimpleGraph (Fin 2)) →g (alteredGridGraph L K).comap e₂ :=
    { toFun := fun a ↦ (finProdFinEquiv (finProdFinEquiv (r, c), s), a)
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.comap_adj]
        simp only [e₂, Function.comp_apply, blockRefineEquiv_symm_apply]
        rw [alteredGridGraph_adj]; left
        refine gridSnake_intra_grid r c ?_
        rw [grid2x2Graph_adj]
        fin_cases s <;> fin_cases a <;> fin_cases b <;> simp at hab <;> decide }
  exact ⟨⊤, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_complete2⟩

/-! ## Propositions 1, 2, and 3 (`main.tex:977-1079`) -/

/-- **Proposition 2 (`main.tex:1072-1074`)**, integer form: on the altered `2L × 2K` grid
`alteredGridGraph L K` (`n = 4LK`, with `2L - 2` extra strip-turning edges), every invertible
operator is synthesized in CNOT depth at most `15 * L * K + 23`. -/
theorem proposition2_alteredGrid_depth (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    Synthesizes (alteredGridGraph L K) (15 * L * K + 23) A := by
  have hle : (gridGraph (2 * L) (2 * K)).comap (gridSnakeEquiv L K) ≤
      (alteredGridGraph L K).comap (gridSnakeEquiv L K) :=
    fun _ _ h ↦ by rw [SimpleGraph.comap_adj, alteredGridGraph_adj]; exact Or.inl h
  have h := block_combined_synthesis_depth (M := L * K) (k := 2) (p₂ := 2)
    (d₁ := 7) (d₂ := 4) (dStar₁ := 20) (dStar₂ := 3)
    (gridSnakeEquiv L K)
    (hasPairProblem1_mono (gridSnake_hasPairProblem1 L K) hle)
    (hasBlockProblem3_mono (gridSnake_hasBlockProblem3 L K) hle)
    (alteredGrid_refined_hasPairProblem2 L K)
    (alteredGrid_refined_hasBlockProblem3 L K) A hA
  exact h.mono_depth (by ring_nf; omega)

/-- **Proposition 2 (`main.tex:1072-1074`)**, real-valued asymptotic form:
depth `≤ (15 / 4) * n + 23` where `n = 4 * L * K`. -/
theorem proposition2_alteredGrid_depth_real (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    ∃ C : CNOTCircuit (alteredGridGraph L K),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ (15 / 4 : ℝ) * ((4 * L * K : ℕ) : ℝ) + 23 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (proposition2_alteredGrid_depth L K A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((15 * L * K + 23 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

/-- **Proposition 1 (`prop:ladder_2`, `main.tex:977-979`)**, integer form: on a `2 × 2L` grid
(`n = 4L`, where `alteredGridGraph 1 L = gridGraph 2 (2 * L)` has `0` extra edges), every
invertible operator is synthesized in CNOT depth at most `15 * L + 23`. -/
theorem proposition1_ladder2_depth (L : ℕ)
    (A : Matrix (Fin 2 × Fin (2 * L)) (Fin 2 × Fin (2 * L)) (ZMod 2)) (hA : IsUnit A) :
    Synthesizes (gridGraph 2 (2 * L)) (15 * L + 23) A := by
  have heq : alteredGridGraph 1 L = gridGraph 2 (2 * L) := by
    ext u v
    rw [alteredGridGraph_adj]
    constructor
    · rintro (h | ⟨_, ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩)
      · exact h
      all_goals (have := u.1.isLt; have := v.1.isLt; omega)
    · exact Or.inl
  rw [← heq]
  exact (proposition2_alteredGrid_depth 1 L A hA).mono_depth (by omega)

/-- **Proposition 1 (`prop:ladder_2`, `main.tex:977-979`)**, real-valued asymptotic form:
depth `≤ (15 / 4) * n + 23` where `n = 4 * L`. -/
theorem proposition1_ladder2_depth_real (L : ℕ)
    (A : Matrix (Fin 2 × Fin (2 * L)) (Fin 2 × Fin (2 * L)) (ZMod 2)) (hA : IsUnit A) :
    ∃ C : CNOTCircuit (gridGraph 2 (2 * L)),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ (15 / 4 : ℝ) * ((4 * L : ℕ) : ℝ) + 23 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (proposition1_ladder2_depth L A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((15 * L + 23 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

private theorem alteredGridDiag_hasPairProblem1 (L K : ℕ) :
    HasPairProblem1 ((alteredGridDiagGraph L K).comap (gridSnakeEquiv L K)) 6 := by
  rw [hasPairProblem1_iff]
  have hintra : ∀ (r : Fin L) (c : Fin K) {a b : Fin 4}, a ≠ b →
      (alteredGridDiagGraph L K).Adj
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), a))
        (gridSnakeEquiv L K (finProdFinEquiv (r, c), b)) := by
    intro r c a b hab
    rw [alteredGridDiagGraph_adj]
    rcases gridSnake_intra_stripDiag r c hab with h | h
    · left; rw [alteredGridGraph_adj]; exact Or.inl h
    · exact Or.inr h
  intro i hi
  rcases snake_step_cases i hi with ⟨r, c, hc, rfl, hnext⟩ | ⟨r, hr, hK, rfl, hnext⟩
  · -- Horizontal step `(r, c) → (r, c + 1)`: embeds `grid2x4DiagPair` (depth ≤ 6).
    obtain ⟨φ, hinj, hl, hr⟩ := mkComapPairHom (H := grid2x4DiagPair)
      (G := alteredGridDiagGraph L K) (gridSnakeEquiv L K) _ hi (fun x ↦ x) (fun x ↦ x)
      Function.injective_id Function.injective_id
      (fun a b huv ↦ by rw [grid2x4DiagPair_adj] at huv; exact hintra r c huv)
      (fun a b huv ↦ by
        rw [hnext, alteredGridDiagGraph_adj]
        obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r c a
        obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply r ⟨c.val + 1, hc⟩ b
        rw [grid2x4DiagPair_adj] at huv
        by_cases hev : r.val % 2 = 0 <;> simp only [hev, ↓reduceIte] at hc1 hc2 <;>
          (rcases huv with ⟨rfl | rfl, rfl | rfl⟩
           · left; rw [alteredGridGraph_adj]; left; rw [gridGraph_adj]; left
             exact ⟨Fin.ext (by omega), by omega⟩
           · right; refine ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega, by omega⟩
           · right; refine ⟨by omega, fun h ↦ by have := congrArg Fin.val h; omega, by omega⟩
           · left; rw [alteredGridGraph_adj]; left; rw [gridGraph_adj]; left
             exact ⟨Fin.ext (by omega), by omega⟩))
      (fun a b huv ↦ by
        rw [hnext]; rw [grid2x4DiagPair_adj] at huv; exact hintra r ⟨c.val + 1, hc⟩ huv)
    exact ⟨grid2x4DiagPair, φ, hinj, hl, hr, grid2x4DiagPair_solvesProblem1⟩
  · -- Vertical strip turn `(r, K - 1) → (r + 1, 0)`: embeds `alteredGridDiagTurnPair` (depth ≤ 6)!
    let cL : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.zero_lt_one⟩
    let cR : Fin K := ⟨0, hK⟩
    let rR : Fin L := ⟨r.val + 1, hr⟩
    have hcross : ∀ a b : Fin 4,
        ((a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 3)) →
        (alteredGridDiagGraph L K).Adj
          (gridSnakeEquiv L K (finProdFinEquiv (r, cL), turnMapL a))
          (gridSnakeEquiv L K (finProdFinEquiv (rR, cR), turnMapR b)) := by
      intro a b huv
      obtain ⟨hr1, hc1⟩ := gridSnakeEquiv_apply r cL (turnMapL a)
      obtain ⟨hr2, hc2⟩ := gridSnakeEquiv_apply rR cR (turnMapR b)
      rw [alteredGridDiagGraph_adj]; left; rw [alteredGridGraph_adj]
      by_cases hev : r.val % 2 = 0
      · have hodd : rR.val % 2 ≠ 0 := by dsimp [rR]; omega
        simp only [hev, hodd, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢
          exact ⟨Fin.ext (by omega), Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢
          exact ⟨Fin.ext (by omega), Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
      · have hevR : rR.val % 2 = 0 := by dsimp [rR]; omega
        simp only [hev, hevR, ↓reduceIte] at hc1 hc2
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · left; rw [gridGraph_adj]; right
          exact ⟨Fin.ext (by dsimp [cL, cR, rR, turnMapL, turnMapR] at hc1 hc2 ⊢; omega),
            by dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 ⊢; omega⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢
          exact ⟨Fin.ext (by omega), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
        · right; dsimp [cL, cR, rR, turnMapL, turnMapR] at hr1 hr2 hc1 hc2 ⊢
          exact ⟨Fin.ext (by omega), Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩⟩
    obtain ⟨φ, hinj, hl, hr⟩ := mkComapPairHom (H := alteredGridDiagTurnPair)
      (G := alteredGridDiagGraph L K) (gridSnakeEquiv L K) _ hi turnMapL turnMapR
      turnMapL_inj turnMapR_inj
      (fun a b huv ↦ by
        rw [alteredGridDiagTurnPair_adj] at huv; exact hintra r cL (fun h ↦ huv (turnMapL_inj h)))
      (fun a b huv ↦ by rw [hnext]; rw [alteredGridDiagTurnPair_adj] at huv; exact hcross a b huv)
      (fun a b huv ↦ by
        rw [hnext]; rw [alteredGridDiagTurnPair_adj] at huv
        exact hintra rR cR (fun h ↦ huv (turnMapR_inj h)))
    exact ⟨alteredGridDiagTurnPair, φ, hinj, hl, hr, alteredGridDiagTurnPair_solvesProblem1⟩

private theorem alteredGridDiag_hasBlockProblem3 (L K : ℕ) :
    HasBlockProblem3 ((alteredGridDiagGraph L K).comap (gridSnakeEquiv L K)) 14 := by
  rw [hasBlockProblem3_iff]
  intro i
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  let ψ : (⊤ : SimpleGraph (Fin 4)) →g
      (alteredGridDiagGraph L K).comap (gridSnakeEquiv L K) :=
    { toFun := fun a ↦ (finProdFinEquiv (r, c), a)
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.comap_adj, alteredGridDiagGraph_adj]
        rcases gridSnake_intra_stripDiag r c hab with h | h
        · left; rw [alteredGridGraph_adj]; exact Or.inl h
        · exact Or.inr h }
  exact ⟨⊤, ψ, fun _ _ h ↦ congrArg Prod.snd h, fun _ ↦ rfl, solvesProblem3_top 4⟩

/-- **Proposition 3 (`main.tex:1077-1079`)**, integer form: on the altered `2L × 2K` grid with
strip diagonals and `2L - 2` extra connections `alteredGridDiagGraph L K` (`n = 4LK`), every
invertible operator is synthesized in CNOT depth at most `14 * L * K + 17`. -/
theorem proposition3_alteredGridDiag_depth (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    Synthesizes (alteredGridDiagGraph L K) (14 * L * K + 17) A := by
  have hle_ref :
      (alteredGridGraph L K).comap (gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm) ≤
      (alteredGridDiagGraph L K).comap
        (gridSnakeEquiv L K ∘ (blockRefineEquiv (L * K) 2 2).symm) :=
    fun _ _ h ↦ by rw [SimpleGraph.comap_adj, alteredGridDiagGraph_adj]; exact Or.inl h
  have h := block_combined_synthesis_depth (M := L * K) (k := 2) (p₂ := 2)
    (d₁ := 6) (d₂ := 4) (dStar₁ := 14) (dStar₂ := 3)
    (gridSnakeEquiv L K)
    (alteredGridDiag_hasPairProblem1 L K)
    (alteredGridDiag_hasBlockProblem3 L K)
    (hasPairProblem2_mono (alteredGrid_refined_hasPairProblem2 L K) hle_ref)
    (hasBlockProblem3_mono (alteredGrid_refined_hasBlockProblem3 L K) hle_ref) A hA
  exact h.mono_depth (by ring_nf; omega)

/-- **Proposition 3 (`main.tex:1077-1079`)**, real-valued asymptotic form:
depth `≤ (7 / 2) * n + 17` where `n = 4 * L * K`. -/
theorem proposition3_alteredGridDiag_depth_real (L K : ℕ)
    (A : Matrix (Fin (2 * L) × Fin (2 * K)) (Fin (2 * L) × Fin (2 * K)) (ZMod 2))
    (hA : IsUnit A) :
    ∃ C : CNOTCircuit (alteredGridDiagGraph L K),
      C.toMatrix = A ∧ (C.depth : ℝ) ≤ (7 / 2 : ℝ) * ((4 * L * K : ℕ) : ℝ) + 17 := by
  obtain ⟨C, hd, hmat⟩ := synthesizes_iff.mp (proposition3_alteredGridDiag_depth L K A hA)
  refine ⟨C, hmat, ?_⟩
  have hle : (C.depth : ℝ) ≤ ((14 * L * K + 17 : ℕ) : ℝ) := by exact_mod_cast hd
  push_cast at hle ⊢
  linarith

/-! ## Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- A single transvection `CNOTGate.toMatrix` (`c ≠ t`) over `ZMod 2` is a non-identity invertible
matrix on any finite vertex set `V`. -/
private theorem isUnit_transvection_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    {c t : V} (hne : c ≠ t) :
    let g : CNOTGate (⊤ : SimpleGraph V) := ⟨c, t, hne⟩
    g.toMatrix ≠ 1 ∧ IsUnit g.toMatrix := by
  let g : CNOTGate (⊤ : SimpleGraph V) := ⟨c, t, hne⟩
  refine ⟨fun h ↦ ?_, g.isUnit_toMatrix⟩
  have htc := congrFun (congrFun h t) c
  simp [CNOTGate.toMatrix_apply, hne.symm] at htc

/-- Intended-domain witness for **Proposition 1**: a non-identity invertible operator on the
`2 × 4` grid (`L = 2`, `8` qubits) synthesized in depth `≤ 15 * 2 + 23 = 53`. -/
theorem witness_proposition1_nondegenerate :
    ∃ A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) (ZMod 2),
      A ≠ 1 ∧ IsUnit A ∧ Synthesizes (gridGraph 2 4) 53 A := by
  obtain ⟨hne, hu⟩ := isUnit_transvection_ne_one (V := Fin 2 × Fin 4)
    (c := (0, 0)) (t := (1, 3)) (by decide)
  exact ⟨_, hne, hu, proposition1_ladder2_depth 2 _ hu⟩

/-- Intended-domain witness for **Proposition 2**: a non-identity invertible operator on the
`4 × 4` altered grid (`L = 2, K = 2`, `16` qubits) synthesized in depth `≤ 15 * 2 * 2 + 23 = 83`. -/
theorem witness_proposition2_nondegenerate :
    ∃ A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) (ZMod 2),
      A ≠ 1 ∧ IsUnit A ∧ Synthesizes (alteredGridGraph 2 2) 83 A := by
  obtain ⟨hne, hu⟩ := isUnit_transvection_ne_one (V := Fin 4 × Fin 4)
    (c := (0, 0)) (t := (3, 3)) (by decide)
  exact ⟨_, hne, hu, proposition2_alteredGrid_depth 2 2 _ hu⟩

/-- Intended-domain witness for **Proposition 3**: a non-identity invertible operator on the
`4 × 4` altered grid with strip diagonals (`L = 2, K = 2`, `16` qubits) synthesized in depth
`≤ 14 * 2 * 2 + 17 = 73`. -/
theorem witness_proposition3_nondegenerate :
    ∃ A : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) (ZMod 2),
      A ≠ 1 ∧ IsUnit A ∧ Synthesizes (alteredGridDiagGraph 2 2) 73 A := by
  obtain ⟨hne, hu⟩ := isUnit_transvection_ne_one (V := Fin 4 × Fin 4)
    (c := (0, 0)) (t := (3, 3)) (by decide)
  exact ⟨_, hne, hu, proposition3_alteredGridDiag_depth 2 2 _ hu⟩

end Papers.arxiv_2303_07302

end
