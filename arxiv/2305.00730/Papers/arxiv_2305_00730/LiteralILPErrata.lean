module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanath Kumar Vengaldas, Adarsh Reddy
   Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy, "Integer Linear Programming
   Formulations for Triple and Quadruple Roman Domination Problems", arXiv:2305.00730 (v1),
   https://arxiv.org/abs/2305.00730v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2305_00730.TripleRoman
public import Papers.arxiv_2305_00730.QuadrupleRoman

/-!
# Literal Rational ILP Constraints and Connected-Graph Counterexamples

Formalization of the literal rational ILP constraints printed in Sections 2–3 of
`arXiv:2305.00730v1` together with compiling counterexamples on finite connected simple graphs
($K_3$, $K_4$, the path $P_3$, and the 6-vertex Hajós graph $S_3$), substantiating all entries
in `README.md#formalization-notes`.

## Main declarations

- **Erratum 1 (`ws-dmaa.tex:86–95`, literal $AN(u) \cap \{u\}$)**:
  `Papers.arxiv_2305_00730.connected_top_fin_three`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_k3FourZeroZero`,
  `Papers.arxiv_2305_00730.not_isLiteralKRomanDominatingFunction_k3FourZeroZero`.
- **Erratum 2 (`ws-dmaa.tex:170, 215, 285`, literal M3RDP-1/2/3 constraints)**:
  `Papers.arxiv_2305_00730.IsLiteralM3RDP1Feasible`,
  `Papers.arxiv_2305_00730.IsLiteralM3RDP2Feasible`,
  `Papers.arxiv_2305_00730.literalM3RDP1Opt`,
  `Papers.arxiv_2305_00730.literalM3RDP2Opt`,
  `Papers.arxiv_2305_00730.k3Counterexample220`,
  `Papers.arxiv_2305_00730.isLiteralM3RDP1Feasible_k3Counterexample220`,
  `Papers.arxiv_2305_00730.isLiteralM3RDP2Feasible_k3Counterexample220`,
  `Papers.arxiv_2305_00730.not_isTripleRomanDominatingFunction_k3Counterexample220`,
  `Papers.arxiv_2305_00730.k3Counterexample330`,
  `Papers.arxiv_2305_00730.isTripleRomanDominatingFunction_k3Counterexample330`,
  `Papers.arxiv_2305_00730.not_isLiteralM3RDP1Feasible_k3Counterexample330`,
  `Papers.arxiv_2305_00730.not_isLiteralM3RDP2Feasible_k3Counterexample330`,
  `Papers.arxiv_2305_00730.hajosGraph`,
  `Papers.arxiv_2305_00730.hajosGraph_connected`,
  `Papers.arxiv_2305_00730.tripleRomanDominationNumber_hajosGraph`,
  `Papers.arxiv_2305_00730.literalM3RDP1Opt_hajosGraph_lt`,
  `Papers.arxiv_2305_00730.literalM3RDP2Opt_hajosGraph_lt`.
- **Erratum 3 (`ws-dmaa.tex:289–290`, reversed $\le q_v$ in literal (3c))**:
  `Papers.arxiv_2305_00730.IsLiteralM3RDP3Feasible`,
  `Papers.arxiv_2305_00730.not_exists_isLiteralM3RDP3Feasible_k3`.
- **Erratum 4 (`ws-dmaa.tex:412–417, 450–451, 515–517`, literal M4RDP-1/2/3 constraints)**:
  `Papers.arxiv_2305_00730.IsLiteralM4RDP1Feasible`,
  `Papers.arxiv_2305_00730.IsLiteralM4RDP2Feasible`,
  `Papers.arxiv_2305_00730.IsLiteralM4RDP3Feasible`,
  `Papers.arxiv_2305_00730.literalM4RDP1Opt`,
  `Papers.arxiv_2305_00730.literalM4RDP2Opt`,
  `Papers.arxiv_2305_00730.literalM4RDP3Opt`,
  `Papers.arxiv_2305_00730.k3Counterexample400`,
  `Papers.arxiv_2305_00730.isLiteralM4RDP1Feasible_k3Counterexample400`,
  `Papers.arxiv_2305_00730.isLiteralM4RDP2Feasible_k3Counterexample400`,
  `Papers.arxiv_2305_00730.isLiteralM4RDP3Feasible_k3Counterexample400`,
  `Papers.arxiv_2305_00730.not_isQuadrupleRomanDominatingFunction_k3Counterexample400`,
  `Papers.arxiv_2305_00730.literalM4RDP1Opt_top_fin_three_lt`,
  `Papers.arxiv_2305_00730.literalM4RDP2Opt_top_fin_three_lt`,
  `Papers.arxiv_2305_00730.literalM4RDP3Opt_top_fin_three_lt`,
  `Papers.arxiv_2305_00730.p3Graph`,
  `Papers.arxiv_2305_00730.p3Graph_connected`,
  `Papers.arxiv_2305_00730.p3Counterexample132`,
  `Papers.arxiv_2305_00730.isLiteralM4RDP1Feasible_p3Counterexample132`,
  `Papers.arxiv_2305_00730.not_isQuadrupleRomanDominatingFunction_p3Counterexample132`,
  `Papers.arxiv_2305_00730.connected_top_fin_four`,
  `Papers.arxiv_2305_00730.counterexampleK4Vars`,
  `Papers.arxiv_2305_00730.isLiteralM4RDP2Feasible_counterexampleK4Vars`,
  `Papers.arxiv_2305_00730.not_isQuadrupleRomanDominatingFunction_counterexampleK4Vars`.

## Source correspondence

- `ws-dmaa.tex:86–95`: literal $AN(u) \cap \{u\}$ display for $[k]$-Roman domination.
- `ws-dmaa.tex:169–188, 214–229, 284–295`: literal rational constraints of M3RDP-1, M3RDP-2,
  and M3RDP-3.
- `ws-dmaa.tex:411–432, 449–467, 514–529`: literal rational constraints of M4RDP-1, M4RDP-2,
  and M4RDP-3.

## Formalization Notes

Documents all four compiled-source discrepancies recorded in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00730

open SimpleGraph

/-! ### 1. Connected-Graph Witness for Literal $[k]$-Roman Domination -/

/-- The complete graph $K_3$ is connected. -/
theorem connected_top_fin_three : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.connected_top

/-- The complete graph $K_4$ is connected. -/
theorem connected_top_fin_four : (⊤ : SimpleGraph (Fin 4)).Connected :=
  SimpleGraph.connected_top

/-- On $K_3$, the labeling $(4, 0, 0)$ is a valid $[3]$-Roman dominating function. -/
theorem isKRomanDominatingFunction_k3FourZeroZero :
    IsKRomanDominatingFunction (⊤ : SimpleGraph (Fin 3)) 3 (![4, 0, 0] : Fin 3 → ℕ) := by
  rw [isKRomanDominatingFunction_three_iff, isTripleRomanDominatingFunction_iff_exists_neighbors]
  refine ⟨by decide, fun v hv0 ↦ Or.inr (Or.inr ⟨0, ?_, rfl⟩), by decide, by decide⟩
  fin_cases v <;> simp at hv0 ⊢

/-- Yet $(4, 0, 0)$ fails the literal $[3]$-Roman domination condition over $AN(u) \cap \{u\}$. -/
theorem not_isLiteralKRomanDominatingFunction_k3FourZeroZero :
    ¬ IsLiteralKRomanDominatingFunction (⊤ : SimpleGraph (Fin 3)) 3 (![4, 0, 0] : Fin 3 → ℕ) := by
  intro hf
  have h1 := eq_succ_of_isLiteralKRomanDominatingFunction (by decide : 1 ≤ 3) hf 1
  simp at h1

/-! ### 2. Literal Rational M3RDP Constraints and Counterexamples -/

section LiteralM3RDP

variable {V : Type*} [Fintype V]

/-- Literal rational ILP constraints of M3RDP-1. -/
def IsLiteralM3RDP1Feasible (G : SimpleGraph V) (vars : M3RDP1Vars V) : Prop :=
  (∀ v : V, (1 : ℚ) ≤ vars.p v + vars.q v + vars.r v + vars.s v + vars.sNeighborSum G v +
    (1 / 3 : ℚ) * vars.qNeighborSum G v + (1 / 2 : ℚ) * (vars.tVal G v + vars.xVal G v)) ∧
  (∀ v : V, (vars.p v : ℚ) ≤ (1 / 2 : ℚ) * vars.qNeighborSum G v +
    (vars.sNeighborSum G v + vars.rNeighborSum G v)) ∧
  (∀ v : V, (vars.q v : ℚ) ≤
    vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
  (∀ v : V, vars.p v + vars.q v + vars.r v + vars.s v ≤ 1) ∧
  (∀ v : V, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Literal rational ILP constraints of M3RDP-2. -/
def IsLiteralM3RDP2Feasible (G : SimpleGraph V) (vars : M3RDP2Vars V) : Prop :=
  (∀ v : V, (1 : ℚ) ≤ vars.q v + vars.r v + vars.s v + vars.sNeighborSum G v +
    (1 / 3 : ℚ) * vars.qNeighborSum G v + (1 / 2 : ℚ) * (vars.tVal G v + vars.xVal G v)) ∧
  (∀ v : V, (vars.q v : ℚ) ≤
    vars.qNeighborSum G v + vars.rNeighborSum G v + vars.sNeighborSum G v) ∧
  (∀ v : V, vars.q v + vars.r v + vars.s v ≤ 1) ∧
  (∀ v : V, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Literal rational ILP constraints of M3RDP-3, including the reversed $\le q_v$ inequality. -/
def IsLiteralM3RDP3Feasible (G : SimpleGraph V) (vars : M3RDP2Vars V) : Prop :=
  (∀ v : V, (1 : ℚ) ≤ vars.q v + vars.r v + vars.s v + vars.sNeighborSum G v +
    (1 / 3 : ℚ) * vars.qNeighborSum G v + (1 / 2 : ℚ) * (vars.tVal G v + vars.xVal G v)) ∧
  (∀ v : V, (vars.qNeighborSum G v : ℚ) + vars.rNeighborSum G v + vars.sNeighborSum G v ≤
    vars.q v) ∧
  (∀ v : V, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1)

/-- Optimal objective value of literal M3RDP-1 on $G$. -/
noncomputable def literalM3RDP1Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M3RDP1Vars V, IsLiteralM3RDP1Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value of literal M3RDP-2 on $G$. -/
noncomputable def literalM3RDP2Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M3RDP2Vars V, IsLiteralM3RDP2Feasible G vars ∧ vars.objective = w}

lemma isLiteralM3RDP2Feasible_iff_toM3RDP1Vars (G : SimpleGraph V) (vars : M3RDP2Vars V) :
    IsLiteralM3RDP2Feasible G vars ↔ IsLiteralM3RDP1Feasible G vars.toM3RDP1Vars := by
  simp only [IsLiteralM3RDP2Feasible, IsLiteralM3RDP1Feasible, M3RDP2Vars.toM3RDP1Vars_p,
    M3RDP2Vars.toM3RDP1Vars_q, M3RDP2Vars.toM3RDP1Vars_r, M3RDP2Vars.toM3RDP1Vars_s,
    M3RDP2Vars.qNeighborSum_def, M3RDP2Vars.rNeighborSum_def, M3RDP2Vars.sNeighborSum_def]
  have ht : ∀ v, vars.tVal G v = vars.toM3RDP1Vars.tVal G v := fun _ ↦ rfl
  have hx : ∀ v, vars.xVal G v = vars.toM3RDP1Vars.xVal G v := fun _ ↦ rfl
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨fun v ↦ by simpa only [Nat.cast_zero, zero_add, ht, hx] using h1 v, fun v ↦ by positivity,
      h2, fun v ↦ by simpa using h3 v, fun v ↦ ⟨Nat.zero_le 1, h4 v⟩⟩,
    fun ⟨h1, _, h2, h3, h4⟩ ↦
      ⟨fun v ↦ by simpa only [Nat.cast_zero, zero_add, ht, hx] using h1 v, h2,
        fun v ↦ by simpa using h3 v, fun v ↦ (h4 v).2⟩⟩

/-- Counterexample assignment $q = (1, 1, 0), r = (0, 0, 0), s = (0, 0, 0)$ on $K_3$,
inducing the vertex labeling $(2, 2, 0)$. -/
def k3Counterexample220 : M3RDP2Vars (Fin 3) := ⟨![1, 1, 0], 0, 0⟩

@[simp] lemma toLabeling_k3Counterexample220 : k3Counterexample220.toLabeling = ![2, 2, 0] := by
  ext i; fin_cases i <;> rfl

/-- On $K_3$, `k3Counterexample220` (labeling $(2, 2, 0)$) satisfies the literal rational
constraints of M3RDP-2. -/
theorem isLiteralM3RDP2Feasible_k3Counterexample220 :
    IsLiteralM3RDP2Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample220 := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩ <;> fin_cases v <;>
    simp [k3Counterexample220, M3RDP2Vars.tVal_def, M3RDP2Vars.xVal_def,
      M3RDP2Vars.qNeighborSum_eq_sum_ite, M3RDP2Vars.rNeighborSum_eq_sum_ite,
      M3RDP2Vars.sNeighborSum_eq_sum_ite, Fin.sum_univ_three] <;> norm_num

/-- On $K_3$, `k3Counterexample220.toM3RDP1Vars` also satisfies the literal rational constraints
of M3RDP-1. -/
theorem isLiteralM3RDP1Feasible_k3Counterexample220 :
    IsLiteralM3RDP1Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample220.toM3RDP1Vars :=
  (isLiteralM3RDP2Feasible_iff_toM3RDP1Vars _ _).mp isLiteralM3RDP2Feasible_k3Counterexample220

/-- Yet the induced labeling $(2, 2, 0)$ of `k3Counterexample220` is not a 3RDF of $K_3$. -/
theorem not_isTripleRomanDominatingFunction_k3Counterexample220 :
    ¬ IsTripleRomanDominatingFunction (⊤ : SimpleGraph (Fin 3))
      k3Counterexample220.toLabeling := by
  rw [isTripleRomanDominatingFunction_iff_exists_neighbors]; rintro ⟨_, h0, _, _⟩
  have h2 := h0 2 rfl
  have hle : neighborCountEq (⊤ : SimpleGraph (Fin 3)) k3Counterexample220.toLabeling 2 2 ≤ 2 := by
    classical
    rw [neighborCountEq_def]
    refine le_trans (Finset.card_le_card (t := Finset.univ.erase (2 : Fin 3)) ?_) (by simp)
    intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, top_adj] at hu
    exact Finset.mem_erase.mpr ⟨hu.1.symm, Finset.mem_univ u⟩
  rcases h2 with h3 | ⟨u, w, _, _, _, _, hfw⟩ | ⟨z, _, hfz⟩
  · omega
  · fin_cases w <;> revert hfw <;> decide
  · fin_cases z <;> revert hfz <;> decide

/-- Counterexample assignment $q = (0, 0, 0), r = (1, 1, 0), s = (0, 0, 0)$ on $K_3$,
inducing the vertex labeling $(3, 3, 0)$. -/
def k3Counterexample330 : M3RDP2Vars (Fin 3) := ⟨0, ![1, 1, 0], 0⟩

@[simp] lemma toLabeling_k3Counterexample330 : k3Counterexample330.toLabeling = ![3, 3, 0] := by
  ext i; fin_cases i <;> rfl

/-- The labeling $(3, 3, 0)$ of `k3Counterexample330` is a valid label-$1$-free 3RDF of $K_3$. -/
theorem isTripleRomanDominatingFunction_k3Counterexample330 :
    IsTripleRomanDominatingFunction (⊤ : SimpleGraph (Fin 3))
      k3Counterexample330.toLabeling := by
  rw [isTripleRomanDominatingFunction_iff_exists_neighbors]
  refine ⟨by decide, fun v hv0 ↦ ?_, by decide, by decide⟩
  fin_cases v <;> simp at hv0
  exact Or.inr (Or.inl ⟨0, 1, by decide, by decide, by decide, by decide, rfl⟩)

/-- Yet `k3Counterexample330` (labeling $(3, 3, 0)$) violates literal M3RDP-2 feasibility. -/
theorem not_isLiteralM3RDP2Feasible_k3Counterexample330 :
    ¬ IsLiteralM3RDP2Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample330 := by
  rintro ⟨h2b, _, _, _⟩; have h2 := h2b 2; revert h2
  simp [k3Counterexample330, M3RDP2Vars.tVal_def, M3RDP2Vars.xVal_def,
    M3RDP2Vars.qNeighborSum_eq_sum_ite, M3RDP2Vars.rNeighborSum_eq_sum_ite,
    M3RDP2Vars.sNeighborSum_eq_sum_ite, Fin.sum_univ_three]
  norm_num

/-- Likewise, `k3Counterexample330.toM3RDP1Vars` violates literal M3RDP-1 feasibility. -/
theorem not_isLiteralM3RDP1Feasible_k3Counterexample330 :
    ¬ IsLiteralM3RDP1Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample330.toM3RDP1Vars := by
  rw [← isLiteralM3RDP2Feasible_iff_toM3RDP1Vars]
  exact not_isLiteralM3RDP2Feasible_k3Counterexample330

/-- The 6-vertex Hajós graph $S_3$: inner triangle $\{0, 1, 2\}$ with outer degree-$2$ vertices
$3 \sim \{0, 1\}$, $4 \sim \{1, 2\}$, and $5 \sim \{2, 0\}$. -/
def hajosGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
    (i = 3 ∧ (j = 0 ∨ j = 1)) ∨ (i = 4 ∧ (j = 1 ∨ j = 2)) ∨ (i = 5 ∧ (j = 2 ∨ j = 0))

private instance instDecidableRelHajosGraphAdj : DecidableRel hajosGraph.Adj := by
  dsimp [hajosGraph]; infer_instance

/-- The Hajós graph $S_3$ is connected. -/
theorem hajosGraph_connected : hajosGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ x : Fin 6, hajosGraph.Reachable x 0 := by
    intro x; fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : hajosGraph.Adj 4 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (hreach0 u).trans (hreach0 v).symm

/-- Assignment $q = (1, 1, 1, 0, 0, 0), r = s = 0$ on the Hajós graph $S_3$ (weight $6$). -/
def hajosLiteralVars : M3RDP2Vars (Fin 6) := ⟨![1, 1, 1, 0, 0, 0], 0, 0⟩

/-- On the connected Hajós graph $S_3$, `hajosLiteralVars` satisfies all literal M3RDP-2
constraints with objective value $6$. -/
theorem isLiteralM3RDP2Feasible_hajosLiteralVars :
    IsLiteralM3RDP2Feasible hajosGraph hajosLiteralVars := by
  have hq : ∀ v : Fin 6, hajosLiteralVars.qNeighborSum hajosGraph v = 2 := by
    intro v
    rw [M3RDP2Vars.qNeighborSum_eq_sum_ite]
    fin_cases v <;> simp [hajosLiteralVars, Fin.sum_univ_six, hajosGraph]
  have hr : ∀ v : Fin 6, hajosLiteralVars.rNeighborSum hajosGraph v = 0 := by
    intro v
    rw [M3RDP2Vars.rNeighborSum_eq_sum_ite]
    fin_cases v <;> simp [hajosLiteralVars]
  have hs : ∀ v : Fin 6, hajosLiteralVars.sNeighborSum hajosGraph v = 0 := by
    intro v
    rw [M3RDP2Vars.sNeighborSum_eq_sum_ite]
    fin_cases v <;> simp [hajosLiteralVars]
  have ht : ∀ v : Fin 6, hajosLiteralVars.tVal hajosGraph v = 1 := by
    intro v; rw [M3RDP2Vars.tVal_def, hq v]; rfl
  have hx : ∀ v : Fin 6, hajosLiteralVars.xVal hajosGraph v = 0 := by
    intro v; rw [M3RDP2Vars.xVal_def, hr v]; rfl
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hq v, hs v, ht v, hx v]
    fin_cases v <;> simp [hajosLiteralVars] <;> norm_num
  · rw [hq v, hr v, hs v]
    fin_cases v <;> simp [hajosLiteralVars]
  · fin_cases v <;> decide
  · fin_cases v <;> decide

/-- On the connected Hajós graph $S_3$, `hajosLiteralVars.toM3RDP1Vars` satisfies all literal
M3RDP-1 constraints with objective value $6$. -/
theorem isLiteralM3RDP1Feasible_hajosLiteralVars :
    IsLiteralM3RDP1Feasible hajosGraph hajosLiteralVars.toM3RDP1Vars :=
  (isLiteralM3RDP2Feasible_iff_toM3RDP1Vars _ _).mp isLiteralM3RDP2Feasible_hajosLiteralVars

private lemma hajos_outer_cond {f : Fin 6 → ℕ}
    (hf : IsTripleRomanDominatingFunction hajosGraph f) :
    (3 ≤ f 0 + f 1 + f 2 + f 3 + f 4 + f 5 →
      (f 3 = 0 → f 0 = 4 ∨ f 1 = 4 ∨ (2 ≤ f 0 ∧ 2 ≤ f 1 ∧ (f 0 = 3 ∨ f 1 = 3))) ∧
      (f 4 = 0 → f 1 = 4 ∨ f 2 = 4 ∨ (2 ≤ f 1 ∧ 2 ≤ f 2 ∧ (f 1 = 3 ∨ f 2 = 3))) ∧
      (f 5 = 0 → f 2 = 4 ∨ f 0 = 4 ∨ (2 ≤ f 2 ∧ 2 ≤ f 0 ∧ (f 2 = 3 ∨ f 0 = 3))) ∧
      (f 3 = 1 → (f 0 = 2 ∧ f 1 = 2) ∨ 3 ≤ f 0 ∨ 3 ≤ f 1) ∧
      (f 4 = 1 → (f 1 = 2 ∧ f 2 = 2) ∨ 3 ≤ f 1 ∨ 3 ≤ f 2) ∧
      (f 5 = 1 → (f 2 = 2 ∧ f 0 = 2) ∨ 3 ≤ f 2 ∨ 3 ≤ f 0) ∧
      (f 3 = 2 → 2 ≤ f 0 ∨ 2 ≤ f 1) ∧
      (f 4 = 2 → 2 ≤ f 1 ∨ 2 ≤ f 2) ∧
      (f 5 = 2 → 2 ≤ f 2 ∨ 2 ≤ f 0)) := by
  intro _
  rw [← isKRomanDominatingFunction_three_iff, isKRomanDominatingFunction_iff_sum_sub_one] at hf
  have hsum (u : Fin 6) :
      ∑ z ∈ activeNeighborFinset hajosGraph f u, (f z - 1) =
        ∑ z : Fin 6, if hajosGraph.Adj u z then (f z - 1) else 0 := by
    classical
    rw [activeNeighborFinset_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hadj : hajosGraph.Adj u z <;> by_cases hz : f z = 0 <;> simp [hadj, hz]
  have h3 (h : f 3 ≤ 3) := by
    have := hf.2 3 h; rw [hsum 3, Fin.sum_univ_six] at this; exact this
  have h4 (h : f 4 ≤ 3) := by
    have := hf.2 4 h; rw [hsum 4, Fin.sum_univ_six] at this; exact this
  have h5 (h : f 5 ≤ 3) := by
    have := hf.2 5 h; rw [hsum 5, Fin.sum_univ_six] at this; exact this
  have h04 := hf.1 0; have h14 := hf.1 1; have h24 := hf.1 2
  have hadj3 : (if hajosGraph.Adj 3 0 then f 0 - 1 else 0) +
      (if hajosGraph.Adj 3 1 then f 1 - 1 else 0) +
      (if hajosGraph.Adj 3 2 then f 2 - 1 else 0) +
      (if hajosGraph.Adj 3 3 then f 3 - 1 else 0) +
      (if hajosGraph.Adj 3 4 then f 4 - 1 else 0) +
      (if hajosGraph.Adj 3 5 then f 5 - 1 else 0) = (f 0 - 1) + (f 1 - 1) := by
    simp [hajosGraph]
  have hadj4 : (if hajosGraph.Adj 4 0 then f 0 - 1 else 0) +
      (if hajosGraph.Adj 4 1 then f 1 - 1 else 0) +
      (if hajosGraph.Adj 4 2 then f 2 - 1 else 0) +
      (if hajosGraph.Adj 4 3 then f 3 - 1 else 0) +
      (if hajosGraph.Adj 4 4 then f 4 - 1 else 0) +
      (if hajosGraph.Adj 4 5 then f 5 - 1 else 0) = (f 1 - 1) + (f 2 - 1) := by
    simp [hajosGraph]
  have hadj5 : (if hajosGraph.Adj 5 0 then f 0 - 1 else 0) +
      (if hajosGraph.Adj 5 1 then f 1 - 1 else 0) +
      (if hajosGraph.Adj 5 2 then f 2 - 1 else 0) +
      (if hajosGraph.Adj 5 3 then f 3 - 1 else 0) +
      (if hajosGraph.Adj 5 4 then f 4 - 1 else 0) +
      (if hajosGraph.Adj 5 5 then f 5 - 1 else 0) = (f 0 - 1) + (f 2 - 1) := by
    simp [hajosGraph]
  refine ⟨fun h ↦ by have := h3 (by omega); rw [hadj3] at this; omega,
    fun h ↦ by have := h4 (by omega); rw [hadj4] at this; omega,
    fun h ↦ by have := h5 (by omega); rw [hadj5] at this; omega,
    fun h ↦ by have := h3 (by omega); rw [hadj3] at this; omega,
    fun h ↦ by have := h4 (by omega); rw [hadj4] at this; omega,
    fun h ↦ by have := h5 (by omega); rw [hadj5] at this; omega,
    fun h ↦ by have := h3 (by omega); rw [hadj3] at this; omega,
    fun h ↦ by have := h4 (by omega); rw [hadj4] at this; omega,
    fun h ↦ by have := h5 (by omega); rw [hadj5] at this; omega⟩

/-- The triple Roman domination number of the connected Hajós graph $S_3$ is $7$. -/
theorem tripleRomanDominationNumber_hajosGraph :
    tripleRomanDominationNumber hajosGraph = 7 := by
  apply le_antisymm
  · let f : Fin 6 → ℕ := ![4, 0, 0, 0, 3, 0]
    have hf : IsTripleRomanDominatingFunction hajosGraph f := by
      rw [isTripleRomanDominatingFunction_iff_exists_neighbors]
      refine ⟨by decide, fun v hv0 ↦ ?_, by decide, by decide⟩
      fin_cases v <;> simp [f] at hv0
      · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
      · exact Or.inr (Or.inr ⟨0, by decide, rfl⟩)
    exact (tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction hf).trans (by decide)
  · obtain ⟨f, hf, hfw⟩ :=
      exists_isTripleRomanDominatingFunction_eq_tripleRomanDominationNumber hajosGraph
    rw [← hfw, labelingWeight_def, Fin.sum_univ_six]
    by_contra hlt
    have hsum : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 ≤ 6 := by omega
    have hge3 : 3 ≤ f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
      rw [← isKRomanDominatingFunction_three_iff, isKRomanDominatingFunction_iff_sum_sub_one] at hf
      by_contra hlt3
      have h3c := hf.2 3 (by omega)
      have hsub : activeNeighborFinset hajosGraph f 3 ⊆ Finset.univ.erase (3 : Fin 6) := by
        intro z hz
        rw [mem_activeNeighborFinset] at hz
        exact Finset.mem_erase.mpr ⟨(hajosGraph.ne_of_adj hz.1).symm, Finset.mem_univ _⟩
      have hle : f 3 + ∑ z ∈ activeNeighborFinset hajosGraph f 3, (f z - 1) ≤
          ∑ z : Fin 6, f z := by
        calc f 3 + ∑ z ∈ activeNeighborFinset hajosGraph f 3, (f z - 1)
            ≤ f 3 + ∑ z ∈ activeNeighborFinset hajosGraph f 3, f z :=
              Nat.add_le_add_left (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _) _
          _ ≤ f 3 + ∑ z ∈ Finset.univ.erase (3 : Fin 6), f z :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) _
          _ = ∑ z : Fin 6, f z := Finset.add_sum_erase Finset.univ f (Finset.mem_univ 3)
      rw [Fin.sum_univ_six] at hle
      omega
    have ⟨hc30, hc40, hc50, hc31, hc41, hc51, hc32, hc42, hc52⟩ := hajos_outer_cond hf hge3
    have h0 := hf.1 0; have h1 := hf.1 1; have h2 := hf.1 2
    have h3 := hf.1 3; have h4 := hf.1 4; have h5 := hf.1 5
    by_cases hz : f 3 = 0 ∨ f 4 = 0 ∨ f 5 = 0
    · rcases hz with h3z | h4z | h5z
      · rcases hc30 h3z with h04 | h14 | ⟨_, _, _⟩
        · rcases (by omega : f 4 = 0 ∨ f 4 = 1 ∨ f 4 = 2) with h4' | h4' | h4'
          · have := hc40 h4'; omega
          · have := hc41 h4'; omega
          · have := hc42 h4'; omega
        · rcases (by omega : f 5 = 0 ∨ f 5 = 1 ∨ f 5 = 2) with h5' | h5' | h5'
          · have := hc50 h5'; omega
          · have := hc51 h5'; omega
          · have := hc52 h5'; omega
        · rcases (by omega : f 4 = 0 ∨ f 4 = 1) with h4' | h4'
          · have := hc40 h4'; omega
          · have := hc50 (by omega); omega
      · rcases hc40 h4z with h14 | h24 | ⟨_, _, _⟩
        · rcases (by omega : f 5 = 0 ∨ f 5 = 1 ∨ f 5 = 2) with h5' | h5' | h5'
          · have := hc50 h5'; omega
          · have := hc51 h5'; omega
          · have := hc52 h5'; omega
        · rcases (by omega : f 3 = 0 ∨ f 3 = 1 ∨ f 3 = 2) with h3' | h3' | h3'
          · have := hc30 h3'; omega
          · have := hc31 h3'; omega
          · have := hc32 h3'; omega
        · rcases (by omega : f 5 = 0 ∨ f 5 = 1) with h5' | h5'
          · have := hc50 h5'; omega
          · have := hc30 (by omega); omega
      · rcases hc50 h5z with h24 | h04 | ⟨_, _, _⟩
        · rcases (by omega : f 3 = 0 ∨ f 3 = 1 ∨ f 3 = 2) with h3' | h3' | h3'
          · have := hc30 h3'; omega
          · have := hc31 h3'; omega
          · have := hc32 h3'; omega
        · rcases (by omega : f 4 = 0 ∨ f 4 = 1 ∨ f 4 = 2) with h4' | h4' | h4'
          · have := hc40 h4'; omega
          · have := hc41 h4'; omega
          · have := hc42 h4'; omega
        · rcases (by omega : f 3 = 0 ∨ f 3 = 1) with h3' | h3'
          · have := hc30 h3'; omega
          · have := hc40 (by omega); omega
    · push Not at hz
      by_cases h1out : f 3 = 1 ∨ f 4 = 1 ∨ f 5 = 1
      · rcases h1out with h31 | h41 | h51
        · have := hc31 h31; have := hc41 (by omega); have := hc51 (by omega); omega
        · have := hc41 h41; have := hc51 (by omega); have := hc31 (by omega); omega
        · have := hc51 h51; have := hc31 (by omega); have := hc41 (by omega); omega
      · push Not at h1out
        have := hc32 (by omega); omega

/-- On the connected Hajós graph $S_3$, the optimal objective value of literal M3RDP-1 is
strictly smaller than $\gamma_{3R}(S_3) = 7$. -/
theorem literalM3RDP1Opt_hajosGraph_lt :
    literalM3RDP1Opt hajosGraph < tripleRomanDominationNumber hajosGraph := by
  have hobj : hajosLiteralVars.toM3RDP1Vars.objective = 6 := by
    simp [M3RDP2Vars.objective_def, M3RDP2Vars.vertexWeight_def, hajosLiteralVars, Fin.sum_univ_six]
  have hle : literalM3RDP1Opt hajosGraph ≤ 6 :=
    Nat.sInf_le ⟨hajosLiteralVars.toM3RDP1Vars, isLiteralM3RDP1Feasible_hajosLiteralVars, hobj⟩
  rw [tripleRomanDominationNumber_hajosGraph]
  omega

/-- On the connected Hajós graph $S_3$, the optimal objective value of literal M3RDP-2 is
strictly smaller than $\gamma_{3R}(S_3) = 7$. -/
theorem literalM3RDP2Opt_hajosGraph_lt :
    literalM3RDP2Opt hajosGraph < tripleRomanDominationNumber hajosGraph := by
  have hobj : hajosLiteralVars.objective = 6 := by
    simp [M3RDP2Vars.objective_def, M3RDP2Vars.vertexWeight_def, hajosLiteralVars, Fin.sum_univ_six]
  have hle : literalM3RDP2Opt hajosGraph ≤ 6 :=
    Nat.sInf_le ⟨hajosLiteralVars, isLiteralM3RDP2Feasible_hajosLiteralVars, hobj⟩
  rw [tripleRomanDominationNumber_hajosGraph]
  omega

/-- Under the reversed $\le q_v$ inequality in literal M3RDP-3, the feasible set $S_3$ on
connected $K_3$ is empty, refuting $S_2 \subseteq S_3$. -/
theorem not_exists_isLiteralM3RDP3Feasible_k3 :
    ¬ ∃ vars : M3RDP2Vars (Fin 3),
      IsLiteralM3RDP3Feasible (⊤ : SimpleGraph (Fin 3)) vars := by
  rintro ⟨vars, h3b, h3c, _⟩
  have hq : ∀ v : Fin 3,
      vars.qNeighborSum (⊤ : SimpleGraph (Fin 3)) v +
        vars.rNeighborSum (⊤ : SimpleGraph (Fin 3)) v +
        vars.sNeighborSum (⊤ : SimpleGraph (Fin 3)) v ≤ vars.q v :=
    fun v ↦ by exact_mod_cast h3c v
  have hc0 := hq 0; have hc1 := hq 1; have hc2 := hq 2
  simp only [M3RDP2Vars.qNeighborSum_eq_sum_ite, M3RDP2Vars.rNeighborSum_eq_sum_ite,
    M3RDP2Vars.sNeighborSum_eq_sum_ite, Fin.sum_univ_three, top_adj, ne_eq, Fin.reduceEq,
    not_false_eq_true, not_true_eq_false, ite_true, ite_false] at hc0 hc1 hc2
  have h0 : vars.q 0 = 0 ∧ vars.q 1 = 0 ∧ vars.q 2 = 0 ∧ vars.r 0 = 0 ∧ vars.r 1 = 0 ∧
      vars.r 2 = 0 ∧ vars.s 0 = 0 ∧ vars.s 1 = 0 ∧ vars.s 2 = 0 := by omega
  have hb0 := h3b 0; revert hb0
  simp [M3RDP2Vars.tVal_def, M3RDP2Vars.xVal_def, M3RDP2Vars.qNeighborSum_eq_sum_ite,
    M3RDP2Vars.rNeighborSum_eq_sum_ite, M3RDP2Vars.sNeighborSum_eq_sum_ite,
    Fin.sum_univ_three, h0]

end LiteralM3RDP

/-! ### 3. Literal Rational M4RDP Constraints and Counterexamples -/

section LiteralM4RDP

variable {V : Type*} [Fintype V]

/-- Literal single-sum rational linear constraints of M4RDP-1. -/
def IsLiteralM4RDP1Feasible (G : SimpleGraph V) (vars : M4RDP1Vars V) : Prop :=
  (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
  (∀ v, vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) ∧
  (∀ v, (1 : ℚ) ≤
    (vars.p v : ℚ) + (vars.q v : ℚ) + (vars.r v : ℚ) + (vars.s v : ℚ) + (vars.t v : ℚ) +
    (neighborSum G vars.t v : ℚ) + (1 / 2 : ℚ) * ((vars.xVal G v : ℚ) + (vars.zVal G v : ℚ)) +
    (1 / 2 : ℚ) * ((vars.zVal G v : ℚ) + (vars.yVal G v : ℚ)) +
    (1 / 2 : ℚ) * ((vars.aVal G v : ℚ) + (vars.yVal G v : ℚ)) +
    (1 / 2 : ℚ) * (neighborSum G vars.s v : ℚ) + (1 / 2 : ℚ) * (neighborSum G vars.r v : ℚ) +
    (1 / 4 : ℚ) * (neighborSum G vars.q v : ℚ)) ∧
  (∀ v, (vars.p v : ℚ) ≤ (neighborSum G vars.t v : ℚ) + (neighborSum G vars.s v : ℚ) +
    (1 / 2 : ℚ) * ((vars.yVal G v : ℚ) + (vars.xVal G v : ℚ)) +
    (1 / 2 : ℚ) * (neighborSum G vars.r v : ℚ) + (1 / 3 : ℚ) * (neighborSum G vars.q v : ℚ)) ∧
  (∀ v, (vars.q v : ℚ) ≤ (neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v : ℚ) +
    (1 / 2 : ℚ) * (neighborSum G vars.q v : ℚ)) ∧
  (∀ v, (vars.r v : ℚ) ≤
    (neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v : ℚ))

/-- Literal single-sum rational linear constraints of M4RDP-2. -/
def IsLiteralM4RDP2Feasible (G : SimpleGraph V) (vars : M4RDP2Vars V) : Prop :=
  IsLiteralM4RDP1Feasible G vars.toM4RDP1Vars

/-- Literal single-sum rational linear constraints of M4RDP-3, omitting
$q_v + r_v + s_v + t_v \le 1$. -/
def IsLiteralM4RDP3Feasible (G : SimpleGraph V) (vars : M4RDP2Vars V) : Prop :=
  (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
  (∀ v, (1 : ℚ) ≤
    (vars.q v : ℚ) + (vars.r v : ℚ) + (vars.s v : ℚ) + (vars.t v : ℚ) +
    (neighborSum G vars.t v : ℚ) +
    (1 / 2 : ℚ) * ((vars.toM4RDP1Vars.xVal G v : ℚ) + (vars.toM4RDP1Vars.zVal G v : ℚ)) +
    (1 / 2 : ℚ) * ((vars.toM4RDP1Vars.zVal G v : ℚ) + (vars.toM4RDP1Vars.yVal G v : ℚ)) +
    (1 / 2 : ℚ) * ((vars.toM4RDP1Vars.aVal G v : ℚ) + (vars.toM4RDP1Vars.yVal G v : ℚ)) +
    (1 / 2 : ℚ) * (neighborSum G vars.s v : ℚ) + (1 / 2 : ℚ) * (neighborSum G vars.r v : ℚ) +
    (1 / 4 : ℚ) * (neighborSum G vars.q v : ℚ)) ∧
  (∀ v, (vars.q v : ℚ) ≤ (neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v : ℚ) +
    (1 / 2 : ℚ) * (neighborSum G vars.q v : ℚ)) ∧
  (∀ v, (vars.r v : ℚ) ≤
    (neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v : ℚ))

/-- Optimal objective value of literal M4RDP-1 on $G$. -/
noncomputable def literalM4RDP1Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP1Vars V, IsLiteralM4RDP1Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value of literal M4RDP-2 on $G$. -/
noncomputable def literalM4RDP2Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP2Vars V, IsLiteralM4RDP2Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value of literal M4RDP-3 on $G$. -/
noncomputable def literalM4RDP3Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP2Vars V, IsLiteralM4RDP3Feasible G vars ∧ vars.objective = w}

lemma IsLiteralM4RDP2Feasible.isLiteralM4RDP3Feasible {G : SimpleGraph V} {vars : M4RDP2Vars V}
    (h : IsLiteralM4RDP2Feasible G vars) : IsLiteralM4RDP3Feasible G vars := by
  rcases h with ⟨hbin, _, hc0, _, hc2, hc3⟩
  refine ⟨fun v ↦ (hbin v).2, fun v ↦ ?_, hc2, hc3⟩
  simpa using hc0 v

/-- Binary assignment $s = (1, 0, 0), q = r = t = 0$ on $K_3$ inducing labeling $(4, 0, 0)$ of
weight $4$. -/
def k3Counterexample400 : M4RDP2Vars (Fin 3) := ⟨0, 0, ![1, 0, 0], 0⟩

/-- On $K_3$, `k3Counterexample400` satisfies all literal rational constraints of M4RDP-2, because
a single label-$4$ neighbor contributes $\frac{1}{2} z_v + \frac{1}{2} z_v + \frac{1}{2} s_0 =
\frac{3}{2} \ge 1$. -/
theorem isLiteralM4RDP2Feasible_k3Counterexample400 :
    IsLiteralM4RDP2Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample400 := by
  simp only [IsLiteralM4RDP2Feasible, IsLiteralM4RDP1Feasible, M4RDP2Vars.toM4RDP1Vars_p,
    M4RDP2Vars.toM4RDP1Vars_q, M4RDP2Vars.toM4RDP1Vars_r, M4RDP2Vars.toM4RDP1Vars_s,
    M4RDP2Vars.toM4RDP1Vars_t, M4RDP1Vars.xVal_def, M4RDP1Vars.yVal_def, M4RDP1Vars.zVal_def,
    M4RDP1Vars.aVal_def, neighborSum_eq_sum_ite]
  refine ⟨fun v ↦ by fin_cases v <;> decide, fun v ↦ by fin_cases v <;> decide,
    fun v ↦ by fin_cases v <;> simp [k3Counterexample400, Fin.sum_univ_three] <;> norm_num,
    fun v ↦ by fin_cases v <;> simp [k3Counterexample400, Fin.sum_univ_three],
    fun v ↦ by fin_cases v <;> simp [k3Counterexample400, Fin.sum_univ_three],
    fun v ↦ by fin_cases v <;> simp [k3Counterexample400, Fin.sum_univ_three]⟩

/-- On $K_3$, `k3Counterexample400.toM4RDP1Vars` satisfies literal M4RDP-1. -/
theorem isLiteralM4RDP1Feasible_k3Counterexample400 :
    IsLiteralM4RDP1Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample400.toM4RDP1Vars :=
  isLiteralM4RDP2Feasible_k3Counterexample400

/-- On $K_3$, `k3Counterexample400` satisfies literal M4RDP-3. -/
theorem isLiteralM4RDP3Feasible_k3Counterexample400 :
    IsLiteralM4RDP3Feasible (⊤ : SimpleGraph (Fin 3)) k3Counterexample400 :=
  isLiteralM4RDP2Feasible_k3Counterexample400.isLiteralM4RDP3Feasible

/-- Yet the labeling $(4, 0, 0)$ is not a 4RDF on $K_3$ (whose $\gamma_{4R}(K_3) = 5$). -/
theorem not_isQuadrupleRomanDominatingFunction_k3Counterexample400 :
    ¬ IsQuadrupleRomanDominatingFunction (⊤ : SimpleGraph (Fin 3))
      k3Counterexample400.toLabeling := by
  intro hf
  have h5 := five_le_labelingWeight_of_isQuadrupleRomanDominatingFunction (by decide) hf
  have hw : labelingWeight k3Counterexample400.toLabeling = 4 := by
    simp [labelingWeight_def, M4RDP2Vars.toLabeling_def, M4RDP2Vars.vertexWeight_def,
      k3Counterexample400, Fin.sum_univ_three]
  omega

/-- On connected $K_3$, the optimal objective value of literal M4RDP-1 is strictly less than
$\gamma_{4R}(K_3) = 5$. -/
theorem literalM4RDP1Opt_top_fin_three_lt :
    literalM4RDP1Opt (⊤ : SimpleGraph (Fin 3)) <
      quadrupleRomanDominationNumber (⊤ : SimpleGraph (Fin 3)) := by
  have hobj : k3Counterexample400.toM4RDP1Vars.objective = 4 := by
    rw [M4RDP2Vars.objective_toM4RDP1Vars, M4RDP2Vars.objective_def]
    simp [M4RDP2Vars.vertexWeight_def, k3Counterexample400, Fin.sum_univ_three]
  have hle : literalM4RDP1Opt (⊤ : SimpleGraph (Fin 3)) ≤ 4 :=
    Nat.sInf_le
      ⟨k3Counterexample400.toM4RDP1Vars, isLiteralM4RDP1Feasible_k3Counterexample400, hobj⟩
  rw [quadrupleRomanDominationNumber_complete_fin_three]
  omega

/-- On connected $K_3$, the optimal objective value of literal M4RDP-2 is strictly less than
$\gamma_{4R}(K_3) = 5$. -/
theorem literalM4RDP2Opt_top_fin_three_lt :
    literalM4RDP2Opt (⊤ : SimpleGraph (Fin 3)) <
      quadrupleRomanDominationNumber (⊤ : SimpleGraph (Fin 3)) := by
  have hobj : k3Counterexample400.objective = 4 := by
    rw [M4RDP2Vars.objective_def]
    simp [M4RDP2Vars.vertexWeight_def, k3Counterexample400, Fin.sum_univ_three]
  have hle : literalM4RDP2Opt (⊤ : SimpleGraph (Fin 3)) ≤ 4 :=
    Nat.sInf_le ⟨k3Counterexample400, isLiteralM4RDP2Feasible_k3Counterexample400, hobj⟩
  rw [quadrupleRomanDominationNumber_complete_fin_three]
  omega

/-- On connected $K_3$, the optimal objective value of literal M4RDP-3 is strictly less than
$\gamma_{4R}(K_3) = 5$. -/
theorem literalM4RDP3Opt_top_fin_three_lt :
    literalM4RDP3Opt (⊤ : SimpleGraph (Fin 3)) <
      quadrupleRomanDominationNumber (⊤ : SimpleGraph (Fin 3)) := by
  have hobj : k3Counterexample400.objective = 4 := by
    rw [M4RDP2Vars.objective_def]
    simp [M4RDP2Vars.vertexWeight_def, k3Counterexample400, Fin.sum_univ_three]
  have hle : literalM4RDP3Opt (⊤ : SimpleGraph (Fin 3)) ≤ 4 :=
    Nat.sInf_le ⟨k3Counterexample400, isLiteralM4RDP3Feasible_k3Counterexample400, hobj⟩
  rw [quadrupleRomanDominationNumber_complete_fin_three]
  omega

/-- The 3-vertex path graph $P_3$ with edges $0 \sim 1$ and $1 \sim 2$. -/
def p3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private instance instDecidableRelP3GraphAdj : DecidableRel p3Graph.Adj := by
  dsimp [p3Graph]; infer_instance

/-- The path graph $P_3$ is connected. -/
theorem p3Graph_connected : p3Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach1 : ∀ x : Fin 3, p3Graph.Reachable x 1 := by
    intro x; fin_cases x
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
  exact (hreach1 u).trans (hreach1 v).symm

/-- Assignment $p = (1, 0, 0), q = (0, 0, 1), r = (0, 1, 0), s = t = 0$ on $P_3$ inducing
labeling $(1, 3, 2)$. -/
def p3Counterexample132 : M4RDP1Vars (Fin 3) := ⟨![1, 0, 0], ![0, 0, 1], ![0, 1, 0], 0, 0⟩

/-- On connected $P_3$, `p3Counterexample132` (labeling $(1, 3, 2)$) satisfies all literal
rational constraints of M4RDP-1 because at vertex $0$ the single label-$3$ neighbor contributes
$\frac{1}{2} y_0 + \frac{1}{2} r_1 = 1 \ge p_0$. -/
theorem isLiteralM4RDP1Feasible_p3Counterexample132 :
    IsLiteralM4RDP1Feasible p3Graph p3Counterexample132 := by
  simp only [IsLiteralM4RDP1Feasible, M4RDP1Vars.xVal_def, M4RDP1Vars.yVal_def,
    M4RDP1Vars.zVal_def, M4RDP1Vars.aVal_def, neighborSum_eq_sum_ite]
  refine ⟨fun v ↦ by fin_cases v <;> decide, fun v ↦ by fin_cases v <;> decide,
    fun v ↦ by fin_cases v <;> simp [p3Counterexample132, Fin.sum_univ_three, p3Graph] <;> norm_num,
    fun v ↦ by fin_cases v <;> simp [p3Counterexample132, Fin.sum_univ_three, p3Graph] <;> norm_num,
    fun v ↦ by fin_cases v <;> simp [p3Counterexample132, Fin.sum_univ_three, p3Graph],
    fun v ↦ by fin_cases v <;> simp [p3Counterexample132, Fin.sum_univ_three, p3Graph]⟩

/-- Yet $(1, 3, 2)$ is not a 4RDF on $P_3$, because vertex $0$ has label $1$ and only a single
neighbor (of label $3$). -/
theorem not_isQuadrupleRomanDominatingFunction_p3Counterexample132 :
    ¬ IsQuadrupleRomanDominatingFunction p3Graph p3Counterexample132.toLabeling := by
  intro hf
  have hfeas : IsM4RDP1Feasible p3Graph p3Counterexample132 := by
    rw [isM4RDP1Feasible_iff_isQuadrupleRomanDominatingFunction]
    exact ⟨fun v ↦ by fin_cases v <;> decide, fun v ↦ by fin_cases v <;> decide, hf⟩
  have h0 := hfeas.2.2.2.1 0 rfl
  revert h0
  simp [p3Counterexample132, M4RDP1Vars.yVal_def, neighborSum_eq_sum_ite, Fin.sum_univ_three,
    p3Graph]

/-- Binary variable assignment $q = (1, 1, 1, 0)$, $r = s = t = (0, 0, 0, 0)$ on $K_4$ inducing
the labeling $(2, 2, 2, 0)$. -/
def counterexampleK4Vars : M4RDP2Vars (Fin 4) := ⟨![1, 1, 1, 0], 0, 0, 0⟩

/-- On $K_4$, `counterexampleK4Vars` satisfies all literal rational constraints of M4RDP-2, because
at vertex $3$ (label $0$ with three label-$2$ neighbors), $x_3 = 1$ and $a_3 = 1$ contribute
$\frac{1}{2} + \frac{1}{2} = 1$ in addition to $\frac{1}{4} \sum_{u \in N(3)} q_u = \frac{3}{4}$. -/
theorem isLiteralM4RDP2Feasible_counterexampleK4Vars :
    IsLiteralM4RDP2Feasible (⊤ : SimpleGraph (Fin 4)) counterexampleK4Vars := by
  simp only [IsLiteralM4RDP2Feasible, IsLiteralM4RDP1Feasible, M4RDP2Vars.toM4RDP1Vars_p,
    M4RDP2Vars.toM4RDP1Vars_q, M4RDP2Vars.toM4RDP1Vars_r, M4RDP2Vars.toM4RDP1Vars_s,
    M4RDP2Vars.toM4RDP1Vars_t, M4RDP1Vars.xVal_def, M4RDP1Vars.yVal_def, M4RDP1Vars.zVal_def,
    M4RDP1Vars.aVal_def, neighborSum_eq_sum_ite]
  refine ⟨fun v ↦ by fin_cases v <;> decide, fun v ↦ by fin_cases v <;> decide,
    fun v ↦ by fin_cases v <;> simp [counterexampleK4Vars, Fin.sum_univ_four] <;> norm_num,
    fun v ↦ by fin_cases v <;> simp [counterexampleK4Vars, Fin.sum_univ_four] <;> norm_num,
    fun v ↦ by fin_cases v <;> simp [counterexampleK4Vars, Fin.sum_univ_four],
    fun v ↦ by fin_cases v <;> simp [counterexampleK4Vars, Fin.sum_univ_four]⟩

/-- However, the labeling $(2, 2, 2, 0)$ induced by `counterexampleK4Vars` is not a quadruple
Roman dominating function on $K_4$. -/
theorem not_isQuadrupleRomanDominatingFunction_counterexampleK4Vars :
    ¬ IsQuadrupleRomanDominatingFunction (⊤ : SimpleGraph (Fin 4))
      counterexampleK4Vars.toLabeling := by
  intro hf
  have hfeas : IsM4RDP2Feasible (⊤ : SimpleGraph (Fin 4)) counterexampleK4Vars := by
    rw [isM4RDP2Feasible_iff_isQuadrupleRomanDominatingFunction_no_one]
    refine ⟨fun v ↦ by fin_cases v <;> decide, fun v ↦ by fin_cases v <;> decide, hf,
      fun v ↦ by fin_cases v <;> decide⟩
  have h3 := hfeas.1.2.1 3; revert h3
  simp [counterexampleK4Vars, M4RDP1Vars.zVal_def, M4RDP1Vars.aVal_def, M4RDP1Vars.yVal_def,
    neighborSum_eq_sum_ite, Fin.sum_univ_four]

end LiteralM4RDP

end Papers.arxiv_2305_00730
