module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2308_11146.Defs
public import Papers.arxiv_2308_11146.HybridTriangles
public import Papers.arxiv_2308_11146.RectOmegaAPI
public import Papers.arxiv_2308_11146.CliqueMethods
public import Papers.arxiv_2308_11146.SparseFastCliques

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.NineQuarters
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_11146.RectMatMul

/-!
# Algorithmic Clique-Counting Complexity Bounds (Section 4)

This module formalizes the circuit-backed clique-counting algorithms and asymptotic complexity
bounds in Section 4 (`main.tex:614–776, 845–944`) of Chen, Dumitrescu, and Lingas, *"Finding Small
Complete Subgraphs Efficiently"* (`arXiv:2308.11146`): Itai–Rodeh, Nešetřil–Poljak,
Eisenbrand–Grandoni (dense and sparse Theorem 2 for all `ℓ ≥ 6`), General Cases (i)–(iii), and
the Edge Count Method for `ℓ = 4j` and `ℓ = 3j`.

## Main results

* `Papers.arxiv_2308_11146.itaiRodeh_triangle_complexity`,
  `Papers.arxiv_2308_11146.eisenbrandGrandoni_dense_clique_complexity`,
  `Papers.arxiv_2308_11146.nesetrilPoljak_clique_complexity`,
  `Papers.arxiv_2308_11146.eisenbrandGrandoni_sparse_clique_complexity`:
  circuit-backed exact clique counting in `O(n^τ)`, `O(n^{β(ℓ)+ε})`, `O(n^{γ(ℓ)+ε})`, and
  `O(m^{(β(ℓ)+ε)/2})` for `ℓ ≥ 6` (`EG04` Theorem 2, `main.tex:616–665`).
* `Papers.arxiv_2308_11146.generalCase_i_three_mul`,
  `Papers.arxiv_2308_11146.generalCase_ii_three_mul_add_one`,
  `Papers.arxiv_2308_11146.generalCase_iii_three_mul_add_two`:
  arboricity-sensitive clique counting in `O(α^{(j-2)τ} m^τ)` (and `O(m^{jτ/2}) = O(m^{ℓτ/6})`,
  answering the Kloks–Kratsch–Müller problem), `O(α^{(j-2)τ+1} m^τ)`, and `O(α^{(j-2)τ+2} m^τ)`
  (`main.tex:679–776`).
* `Papers.arxiv_2308_11146.edgeCountMethod_four_mul`,
  `Papers.arxiv_2308_11146.edgeCountMethod_three_mul`:
  edge-count method in `O(α^{(j-1)(τ+1)} m^{(τ+1)/2})` for `ℓ = 4j` and
  `O(α^{4(j-1)τ/(τ+1)} m^{2τ/(τ+1)})` for `ℓ = 3j` (`main.tex:923–944`).
-/

namespace Papers.arxiv_2308_11146

open scoped Finset
open Cslib.Circuits Cslib.Circuits.Arithmetic.MatrixMultiplication

public section

/-! ### 1. Dense and Sparse Tripartite Clique Counting (`IR78`, `NP85`, `EG04`) -/

section DenseAndSparseTripartite

theorem arboricity_pos_of_edges_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset) : 1 ≤ arboricity G := by
  by_contra hlt
  have h0 : arboricity G = 0 := by omega
  have hbot : G = ⊥ := arboricity_eq_zero_iff.mp h0
  subst hbot
  simp at hm

private lemma card_cliqueFinset_le_card_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    #(G.cliqueFinset k) ≤ Fintype.card V ^ k := by
  have hsub : G.cliqueFinset k ⊆ (Finset.univ : Finset V).powersetCard k := fun C hC ↦
    Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (SimpleGraph.mem_cliqueFinset_iff.mp hC).2⟩
  calc #(G.cliqueFinset k)
      ≤ #((Finset.univ : Finset V).powersetCard k) := Finset.card_le_card hsub
    _ = (Fintype.card V).choose k := by rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ Fintype.card V ^ k := Nat.choose_le_pow _ _

/-- **Itai–Rodeh `O(n^τ)` triangle counting (`main.tex:617, 845`)**: for every `τ > omega ℝ`,
there exists `C > 0` such that every graph on `n ≥ 1` vertices admits a verified `ComputesMatMul ℝ`
circuit recovering `6 * #K_3(G)` with total circuit + trace work at most `C * n^τ`. -/
theorem itaiRodeh_triangle_complexity.{u} {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      ∃ (e : Fin (Fintype.card V) ≃ V)
        (circ : Circuit (arithSignature ℝ)
          (Fintype.card V * Fintype.card V + Fintype.card V * Fintype.card V)
          (Fintype.card V * Fintype.card V)),
        ComputesMatMul ℝ circ ∧
        let A := adjMatReal (G.comap e)
        (∑ i, ∑ j, circ.eval (arithInterpretation ℝ) (matrixInputs ℝ A A)
          (finProdFinEquiv (i, j)) * A j i) = 6 * (#(G.cliqueFinset 3) : ℝ) ∧
        ((circ.size + Fintype.card V ^ 2 : ℕ) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ τ := by
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨c₀ + 1, by positivity, ?_⟩
  intro V _ _ G _ hn
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  obtain ⟨circ, hCm, hsz⟩ := hcirc (Fintype.card V)
  refine ⟨e, circ, hCm, squareCircuit_triangle_count_spec G e hCm, ?_⟩
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hsq : (Fintype.card V : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) ^ τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  push_cast
  linarith

/-- **Eisenbrand–Grandoni dense `O(n^{β(ℓ) + ε})` clique counting (`main.tex:642–646`)**:
for every `ℓ ≥ 3` and `ε > 0`, there exists `C > 0` such that every graph `G` on `n ≥ 1` vertices
admits a verified rectangular matrix-multiplication circuit (`ComputesRectMatMul ℝ`) on padded
compatibility matrices (`ℓ₁ = ⌊ℓ/3⌋`, `ℓ₂ = ⌈(ℓ-1)/3⌉`, `ℓ₃ = ⌈ℓ/3⌉`) recovering `#K_ℓ(G)` exactly
with total circuit + trace work at most `C * n ^ (β(ℓ) + ε)`. -/
theorem eisenbrandGrandoni_dense_clique_complexity.{u} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    let ℓ₁ := ℓ / 3
    let ℓ₂ := ((ℓ - 1) + 2) / 3
    let ℓ₃ := (ℓ + 2) / 3
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      let n := Fintype.card V
      let P := n ^ ℓ₁
      let Q := n ^ ℓ₂
      let R := n ^ ℓ₃
      ∃ (e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)))
        (e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)))
        (e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (P * Q + Q * R) (P * R)),
        #(G.cliqueFinset ℓ₁) ≤ P ∧ #(G.cliqueFinset ℓ₂) ≤ Q ∧ #(G.cliqueFinset ℓ₃) ≤ R ∧
        ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          ((ℓ.choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ * #(G.cliqueFinset ℓ) : ℕ) : ℝ) ∧
        ((circ.size + P * R : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (beta ℝ ℓ + ε) := by
  classical
  intro ℓ₁ ℓ₂ ℓ₃
  have hsum : ℓ₁ + ℓ₂ + ℓ₃ = ℓ := by omega
  have hlt : rectOmega ℝ (ℓ₁ : ℝ) (ℓ₂ : ℝ) (ℓ₃ : ℝ) < beta ℝ ℓ + ε := by
    rw [beta_eq_rectOmega]; linarith
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_rectCircuit_of_rectOmega_lt ℝ
    (Nat.cast_nonneg ℓ₁) (Nat.cast_nonneg ℓ₂) (Nat.cast_nonneg ℓ₃) hlt
  refine ⟨c₀ + 1, by positivity, ?_⟩
  intro V _ _ G _ hn
  set n := Fintype.card V
  have hceil : ∀ k : ℕ, Nat.ceil ((n : ℝ) ^ (k : ℝ)) = n ^ k := fun k ↦ by
    rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  obtain ⟨circ0, hCm0, hsz0⟩ := hcirc n hn
  have hPeq : Nat.ceil ((n : ℝ) ^ (ℓ₁ : ℝ)) = n ^ ℓ₁ := hceil ℓ₁
  have hQeq : Nat.ceil ((n : ℝ) ^ (ℓ₂ : ℝ)) = n ^ ℓ₂ := hceil ℓ₂
  have hReq : Nat.ceil ((n : ℝ) ^ (ℓ₃ : ℝ)) = n ^ ℓ₃ := hceil ℓ₃
  have hCm : ∃ circ : Circuit (arithSignature ℝ)
      (n ^ ℓ₁ * n ^ ℓ₂ + n ^ ℓ₂ * n ^ ℓ₃) (n ^ ℓ₁ * n ^ ℓ₃),
      ComputesRectMatMul ℝ circ ∧ (circ.size : ℝ) ≤ c₀ * (n : ℝ) ^ (beta ℝ ℓ + ε) := by
    generalize Nat.ceil ((n : ℝ) ^ (ℓ₁ : ℝ)) = P0 at circ0 hCm0 hsz0 hPeq
    generalize Nat.ceil ((n : ℝ) ^ (ℓ₂ : ℝ)) = Q0 at circ0 hCm0 hsz0 hQeq
    generalize Nat.ceil ((n : ℝ) ^ (ℓ₃ : ℝ)) = R0 at circ0 hCm0 hsz0 hReq
    subst hPeq hQeq hReq
    exact ⟨circ0, hCm0, hsz0⟩
  obtain ⟨circ, hCm', hsz⟩ := hCm
  let e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hP := card_cliqueFinset_le_card_pow G ℓ₁
  have hQ := card_cliqueFinset_le_card_pow G ℓ₂
  have hR := card_cliqueFinset_le_card_pow G ℓ₃
  refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm', ?_, ?_⟩
  · have htr := tripartiteCircuit_count_spec G e₁ e₂ e₃ hP hQ hR hCm'
    rwa [hsum] at htr
  · have hmax := max_le_rectOmega ℝ (Nat.cast_nonneg ℓ₁) (Nat.cast_nonneg ℓ₂) (Nat.cast_nonneg ℓ₃)
    have hPR_exp : (ℓ₁ : ℝ) + (ℓ₃ : ℝ) ≤ beta ℝ ℓ + ε := by
      have h1 : (ℓ₁ : ℝ) + (ℓ₃ : ℝ) ≤ rectOmega ℝ (ℓ₁ : ℝ) (ℓ₂ : ℝ) (ℓ₃ : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
      rw [beta_eq_rectOmega]; linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hPR_le : ((n ^ ℓ₁ * n ^ ℓ₃ : ℕ) : ℝ) ≤ (n : ℝ) ^ (beta ℝ ℓ + ε) := by
      push_cast
      rw [← pow_add, ← Real.rpow_natCast, Nat.cast_add]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hPR_exp
    push_cast at hPR_le ⊢
    linarith

/-- **Nešetřil–Poljak `O(n^{γ(ℓ) + ε})` clique counting (`main.tex:616–641, 650`)**:
follows immediately from `eisenbrandGrandoni_dense_clique_complexity` and `β(ℓ) ≤ γ(ℓ)`. -/
theorem nesetrilPoljak_clique_complexity.{u} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    let ℓ₁ := ℓ / 3
    let ℓ₂ := ((ℓ - 1) + 2) / 3
    let ℓ₃ := (ℓ + 2) / 3
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ Fintype.card V →
      let n := Fintype.card V
      ∃ (e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)))
        (e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)))
        (e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (n ^ ℓ₁ * n ^ ℓ₂ + n ^ ℓ₂ * n ^ ℓ₃)
          (n ^ ℓ₁ * n ^ ℓ₃)),
        #(G.cliqueFinset ℓ₁) ≤ n ^ ℓ₁ ∧ #(G.cliqueFinset ℓ₂) ≤ n ^ ℓ₂ ∧
        #(G.cliqueFinset ℓ₃) ≤ n ^ ℓ₃ ∧ ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          ((ℓ.choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ * #(G.cliqueFinset ℓ) : ℕ) : ℝ) ∧
        ((circ.size + n ^ ℓ₁ * n ^ ℓ₃ : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (gamma ℝ ℓ + ε) := by
  intro ℓ₁ ℓ₂ ℓ₃
  obtain ⟨C, hC, hEG⟩ := eisenbrandGrandoni_dense_clique_complexity.{u} hℓ hε
  refine ⟨C, hC, fun {V} _ _ G _ hn ↦ ?_⟩
  obtain ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz⟩ := hEG G hn
  refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm, htr, hsz.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by linarith [beta_le_gamma ℝ ℓ])

/-- **Eisenbrand–Grandoni sparse `O(m^{(β(ℓ) + ε)/2})` clique counting (`EG04` Theorem 2,
`main.tex:660–665`)**: proved unconditionally from first principles for every `ℓ ≥ 6` by combining
Chiba–Nishizeki clique bounds `#K_{ℓ_i} ≤ 2^{(ℓ_i - 2)/2} m^{ℓ_i / 2}` (`ℓ_i ≥ 2`) with the
tripartite rectangular matrix-multiplication circuit of dimension `N^{ℓ_1} × N^{ℓ_2} × N^{ℓ_3}`
at `N = ⌈2 √m⌉`. -/
theorem eisenbrandGrandoni_sparse_clique_complexity.{u} {ℓ : ℕ} (hℓ : 6 ≤ ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    let ℓ₁ := ℓ / 3
    let ℓ₂ := ((ℓ - 1) + 2) / 3
    let ℓ₃ := (ℓ + 2) / 3
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let N := Nat.ceil (2 * Real.sqrt (#G.edgeFinset : ℝ))
      ∃ (e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)))
        (e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)))
        (e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (N ^ ℓ₁ * N ^ ℓ₂ + N ^ ℓ₂ * N ^ ℓ₃)
          (N ^ ℓ₁ * N ^ ℓ₃)),
        #(G.cliqueFinset ℓ₁) ≤ N ^ ℓ₁ ∧ #(G.cliqueFinset ℓ₂) ≤ N ^ ℓ₂ ∧
        #(G.cliqueFinset ℓ₃) ≤ N ^ ℓ₃ ∧ ComputesRectMatMul ℝ circ ∧
        tripartiteCliqueTrace G e₁ e₂ e₃ circ =
          ((ℓ.choose ℓ₁ * (ℓ₂ + ℓ₃).choose ℓ₂ * #(G.cliqueFinset ℓ) : ℕ) : ℝ) ∧
        (((G.degeneracy ^ (ℓ₁ - 2) + 1) * #G.edgeFinset +
          (G.degeneracy ^ (ℓ₂ - 2) + 1) * #G.edgeFinset +
          (G.degeneracy ^ (ℓ₃ - 2) + 1) * #G.edgeFinset +
          circ.size + N ^ ℓ₁ * N ^ ℓ₃ : ℕ) : ℝ) ≤
          C * (#G.edgeFinset : ℝ) ^ ((beta ℝ ℓ + ε) / 2) := by
  classical
  intro ℓ₁ ℓ₂ ℓ₃
  have hsum : ℓ₁ + ℓ₂ + ℓ₃ = ℓ := by omega
  have hℓ₁ : 2 ≤ ℓ₁ := by omega
  have hℓ₂ : 2 ≤ ℓ₂ := by omega
  have hℓ₃ : 2 ≤ ℓ₃ := by omega
  have hlt : rectOmega ℝ (ℓ₁ : ℝ) (ℓ₂ : ℝ) (ℓ₃ : ℝ) < beta ℝ ℓ + ε := by
    rw [beta_eq_rectOmega]; linarith
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_rectCircuit_of_rectOmega_lt ℝ
    (Nat.cast_nonneg ℓ₁) (Nat.cast_nonneg ℓ₂) (Nat.cast_nonneg ℓ₃) hlt
  have hmax := max_le_rectOmega ℝ (Nat.cast_nonneg ℓ₁) (Nat.cast_nonneg ℓ₂) (Nat.cast_nonneg ℓ₃)
  have hbeta_nonneg : 0 ≤ beta ℝ ℓ + ε := by
    have : (0 : ℝ) ≤ (ℓ₁ : ℝ) + (ℓ₂ : ℝ) := by positivity
    have h1 := this.trans ((le_max_left _ _).trans hmax)
    rw [beta_eq_rectOmega]; linarith
  refine ⟨(c₀ + 7) * (3 : ℝ) ^ (beta ℝ ℓ + ε), by positivity, ?_⟩
  intro V _ _ G _ hm
  set mR : ℝ := (#G.edgeFinset : ℝ) with hmR_def
  have hm1 : (1 : ℝ) ≤ mR := by rw [hmR_def]; exact_mod_cast hm
  have hm0 : (0 : ℝ) < mR := lt_of_lt_of_le zero_lt_one hm1
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt mR := Real.one_le_sqrt.mpr hm1
  set N : ℕ := Nat.ceil (2 * Real.sqrt mR)
  have hN_ge : 2 * Real.sqrt mR ≤ (N : ℝ) := Nat.le_ceil _
  have hN1_R : (2 : ℝ) ≤ (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_le : (N : ℝ) ≤ 3 * Real.sqrt mR := by
    have hltN : (N : ℝ) < 2 * Real.sqrt mR + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hdeg_le_N : (G.degeneracy : ℝ) ≤ (N : ℝ) := by
    calc (G.degeneracy : ℝ)
        ≤ Real.sqrt (2 * mR) := degeneracy_le_sqrt_two_mul_edges G
      _ = Real.sqrt 2 * Real.sqrt mR := Real.sqrt_mul (by norm_num) mR
      _ ≤ 2 * Real.sqrt mR := by
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
      _ ≤ (N : ℝ) := hN_ge
  have hdeg_nat : G.degeneracy ≤ N := by exact_mod_cast hdeg_le_N
  have hm_le_N2 : #G.edgeFinset ≤ N ^ 2 := by
    have h1 : mR ≤ (N : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hN_ge
      rw [show (2 * Real.sqrt mR) * (2 * Real.sqrt mR) = 4 * (Real.sqrt mR * Real.sqrt mR) by ring,
        Real.mul_self_sqrt hm0.le] at this
      nlinarith
    rw [hmR_def] at h1
    exact_mod_cast h1
  have hclq_le : ∀ k : ℕ, 2 ≤ k → #(G.cliqueFinset k) ≤ N ^ k := fun k hk ↦ by
    calc #(G.cliqueFinset k)
        ≤ G.degeneracy ^ (k - 2) * #G.edgeFinset :=
          card_cliqueFinset_le_degeneracy_pow_mul_edges G hk
      _ ≤ N ^ (k - 2) * N ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hdeg_nat _) hm_le_N2
      _ = N ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hlist_le : ∀ k : ℕ, 2 ≤ k → (G.degeneracy ^ (k - 2) + 1) * #G.edgeFinset ≤ 2 * N ^ k :=
    fun k hk ↦ by
      have h1 : G.degeneracy ^ (k - 2) * #G.edgeFinset ≤ N ^ k := by
        calc G.degeneracy ^ (k - 2) * #G.edgeFinset
            ≤ N ^ (k - 2) * N ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hdeg_nat _) hm_le_N2
          _ = N ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
      have h2 : #G.edgeFinset ≤ N ^ k := hm_le_N2.trans (Nat.pow_le_pow_right hN1 hk)
      have hadd : (G.degeneracy ^ (k - 2) + 1) * #G.edgeFinset =
          G.degeneracy ^ (k - 2) * #G.edgeFinset + #G.edgeFinset := by ring
      omega
  have hceil : ∀ k : ℕ, Nat.ceil ((N : ℝ) ^ (k : ℝ)) = N ^ k := fun k ↦ by
    rw [Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]
  obtain ⟨circ0, hCm0, hsz0⟩ := hcirc N hN1
  have hPeq : Nat.ceil ((N : ℝ) ^ (ℓ₁ : ℝ)) = N ^ ℓ₁ := hceil ℓ₁
  have hQeq : Nat.ceil ((N : ℝ) ^ (ℓ₂ : ℝ)) = N ^ ℓ₂ := hceil ℓ₂
  have hReq : Nat.ceil ((N : ℝ) ^ (ℓ₃ : ℝ)) = N ^ ℓ₃ := hceil ℓ₃
  have hCm : ∃ circ : Circuit (arithSignature ℝ)
      (N ^ ℓ₁ * N ^ ℓ₂ + N ^ ℓ₂ * N ^ ℓ₃) (N ^ ℓ₁ * N ^ ℓ₃),
      ComputesRectMatMul ℝ circ ∧ (circ.size : ℝ) ≤ c₀ * (N : ℝ) ^ (beta ℝ ℓ + ε) := by
    generalize Nat.ceil ((N : ℝ) ^ (ℓ₁ : ℝ)) = P0 at circ0 hCm0 hsz0 hPeq
    generalize Nat.ceil ((N : ℝ) ^ (ℓ₂ : ℝ)) = Q0 at circ0 hCm0 hsz0 hQeq
    generalize Nat.ceil ((N : ℝ) ^ (ℓ₃ : ℝ)) = R0 at circ0 hCm0 hsz0 hReq
    subst hPeq hQeq hReq
    exact ⟨circ0, hCm0, hsz0⟩
  obtain ⟨circ, hCm', hsz⟩ := hCm
  let e₁ : Fin #(G.cliqueFinset ℓ₁) ≃ (G.cliqueFinset ℓ₁ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₂ : Fin #(G.cliqueFinset ℓ₂) ≃ (G.cliqueFinset ℓ₂ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₃ : Fin #(G.cliqueFinset ℓ₃) ≃ (G.cliqueFinset ℓ₃ : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hP := hclq_le ℓ₁ hℓ₁
  have hQ := hclq_le ℓ₂ hℓ₂
  have hR := hclq_le ℓ₃ hℓ₃
  refine ⟨e₁, e₂, e₃, circ, hP, hQ, hR, hCm', ?_, ?_⟩
  · have htr := tripartiteCircuit_count_spec G e₁ e₂ e₃ hP hQ hR hCm'
    rwa [hsum] at htr
  · have hN1_le : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hpow_le : ∀ e : ℝ, e ≤ beta ℝ ℓ + ε → (N : ℝ) ^ e ≤ (N : ℝ) ^ (beta ℝ ℓ + ε) :=
      fun e he ↦ Real.rpow_le_rpow_of_exponent_le hN1_le he
    have h12 : (ℓ₁ : ℝ) + (ℓ₂ : ℝ) ≤ beta ℝ ℓ + ε := by
      have := (le_max_left _ _).trans hmax; rw [beta_eq_rectOmega]; linarith
    have h23 : (ℓ₂ : ℝ) + (ℓ₃ : ℝ) ≤ beta ℝ ℓ + ε := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
      rw [beta_eq_rectOmega]; linarith
    have h13 : (ℓ₁ : ℝ) + (ℓ₃ : ℝ) ≤ beta ℝ ℓ + ε := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
      rw [beta_eq_rectOmega]; linarith
    have hNpow : ∀ k : ℕ, (k : ℝ) ≤ beta ℝ ℓ + ε → ((N ^ k : ℕ) : ℝ) ≤ (N : ℝ) ^ (beta ℝ ℓ + ε) :=
      fun k hk ↦ by rw [Nat.cast_pow, ← Real.rpow_natCast]; exact hpow_le k hk
    have hL1 : (((G.degeneracy ^ (ℓ₁ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ (beta ℝ ℓ + ε) := by
      have hnat : (((G.degeneracy ^ (ℓ₁ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
          2 * ((N ^ ℓ₁ : ℕ) : ℝ) := by exact_mod_cast hlist_le ℓ₁ hℓ₁
      have := hNpow ℓ₁ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ₂])
      linarith
    have hL2 : (((G.degeneracy ^ (ℓ₂ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ (beta ℝ ℓ + ε) := by
      have hnat : (((G.degeneracy ^ (ℓ₂ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
          2 * ((N ^ ℓ₂ : ℕ) : ℝ) := by exact_mod_cast hlist_le ℓ₂ hℓ₂
      have := hNpow ℓ₂ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ₁])
      linarith
    have hL3 : (((G.degeneracy ^ (ℓ₃ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ (beta ℝ ℓ + ε) := by
      have hnat : (((G.degeneracy ^ (ℓ₃ - 2) + 1) * #G.edgeFinset : ℕ) : ℝ) ≤
          2 * ((N ^ ℓ₃ : ℕ) : ℝ) := by exact_mod_cast hlist_le ℓ₃ hℓ₃
      have := hNpow ℓ₃ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ₂])
      linarith
    have hPR : ((N ^ ℓ₁ * N ^ ℓ₃ : ℕ) : ℝ) ≤ (N : ℝ) ^ (beta ℝ ℓ + ε) := by
      rw [← pow_add]
      exact hNpow (ℓ₁ + ℓ₃) (by push_cast; linarith)
    have hN_to_m : (N : ℝ) ^ (beta ℝ ℓ + ε) ≤
        (3 : ℝ) ^ (beta ℝ ℓ + ε) * mR ^ ((beta ℝ ℓ + ε) / 2) := by
      calc (N : ℝ) ^ (beta ℝ ℓ + ε)
          ≤ (3 * Real.sqrt mR) ^ (beta ℝ ℓ + ε) :=
            Real.rpow_le_rpow (by positivity) hN_le hbeta_nonneg
        _ = (3 : ℝ) ^ (beta ℝ ℓ + ε) * (Real.sqrt mR) ^ (beta ℝ ℓ + ε) :=
            Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)
        _ = (3 : ℝ) ^ (beta ℝ ℓ + ε) * mR ^ ((beta ℝ ℓ + ε) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le]
            congr 2; ring
    have htotal : (((G.degeneracy ^ (ℓ₁ - 2) + 1) * #G.edgeFinset +
        (G.degeneracy ^ (ℓ₂ - 2) + 1) * #G.edgeFinset +
        (G.degeneracy ^ (ℓ₃ - 2) + 1) * #G.edgeFinset +
        circ.size + N ^ ℓ₁ * N ^ ℓ₃ : ℕ) : ℝ) ≤
        (c₀ + 7) * (N : ℝ) ^ (beta ℝ ℓ + ε) := by
      push_cast at hL1 hL2 hL3 hPR ⊢
      linarith
    calc _ ≤ (c₀ + 7) * (N : ℝ) ^ (beta ℝ ℓ + ε) := htotal
      _ ≤ (c₀ + 7) * ((3 : ℝ) ^ (beta ℝ ℓ + ε) * mR ^ ((beta ℝ ℓ + ε) / 2)) :=
          mul_le_mul_of_nonneg_left hN_to_m (by positivity)
      _ = (c₀ + 7) * (3 : ℝ) ^ (beta ℝ ℓ + ε) * mR ^ ((beta ℝ ℓ + ε) / 2) := by ring

end DenseAndSparseTripartite

/-! ### 2. General Case Derivations (i), (ii), (iii) (`main.tex:670–776`) -/

section GeneralCases

private lemma generalCase_base_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ} (hj : 2 ≤ j) (hm : 1 ≤ #G.edgeFinset)
    {τ : ℝ} (hτ2 : 2 < τ) :
    let α := arboricity G
    let N := #(G.cliqueFinset j)
    ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ≤ ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ ∧
    (N : ℝ) ^ 2 ≤ (N : ℝ) ^ τ ∧
    (N : ℝ) ^ τ ≤ ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by
  intro α N
  have hα1 : 1 ≤ α := arboricity_pos_of_edges_pos G hm
  have hN_le : N ≤ (2 * α) ^ (j - 2) * #G.edgeFinset :=
    card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges G hj
  have hB1 : (1 : ℝ) ≤ ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) := by
    have h1 : 1 ≤ (2 * α) ^ (j - 2) * #G.edgeFinset :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact_mod_cast h1
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Real.rpow_one ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  · by_cases hN0 : N = 0
    · simp [hN0, Real.zero_rpow (show τ ≠ 0 by linarith)]
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN_le) (by linarith)

/-- **General Case (i) (`main.tex:679–691, 869`)**: for every `j ≥ 2` (`ℓ = 3j = 6, 9, 12, ...`)
and every `τ > omega ℝ`, counting triangles in `cliqueAuxGraph G j` via a verified
`ComputesMatMul ℝ` circuit recovers `#K_{3j}(G)` exactly with total Chiba–Nishizeki listing +
circuit + trace work at most `C * α^{(j - 2) τ} * m^τ` AND simultaneously at most
`C' * m^{j τ / 2} = C' * m^{ℓ τ / 6}` (providing Chen–Dumitrescu–Lingas's short solution to the
Kloks–Kratsch–Müller problem). -/
theorem generalCase_i_three_mul.{u} {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let H := cliqueAuxGraph G j
      let N := #(G.cliqueFinset j)
      ∃ (eH : Fin N ≃ (G.cliqueFinset j : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (N * N + N * N) (N * N)),
        ComputesMatMul ℝ circ ∧
        let AH := adjMatReal (H.comap eH)
        (∑ i, ∑ l, circ.eval (arithInterpretation ℝ) (matrixInputs ℝ AH AH)
          (finProdFinEquiv (i, l)) * AH l i) =
          (((3 * j).choose j * (2 * j).choose j * #(G.cliqueFinset (3 * j)) : ℕ) : ℝ) ∧
        (((2 * arboricity G) ^ (j - 2) + 1) * #G.edgeFinset + circ.size + N ^ 2 : ℝ) ≤
          C * (arboricity G : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (#G.edgeFinset : ℝ) ^ τ ∧
        (((2 * arboricity G) ^ (j - 2) + 1) * #G.edgeFinset + circ.size + N ^ 2 : ℝ) ≤
          C * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
            (#G.edgeFinset : ℝ) ^ (((3 * j : ℕ) : ℝ) * τ / 6) := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨(c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ), by positivity, ?_⟩
  intro V _ _ G _ hm
  set H := cliqueAuxGraph G j
  set N := #(G.cliqueFinset j)
  set α : ℕ := arboricity G
  have hα1 : 1 ≤ α := arboricity_pos_of_edges_pos G hm
  let eH : Fin N ≃ (G.cliqueFinset j : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  obtain ⟨circ, hCm, hsz⟩ := hcirc N
  refine ⟨eH, circ, hCm, ?_, ?_, ?_⟩
  · -- Exact recovery of `(3j).choose j * (2j).choose j * #K_{3j}(G)`.
    rw [squareCircuit_triangle_count_spec H eH hCm]
    have h6 := six_mul_card_cliqueFinset_three_cliqueAuxGraph G (by omega : 1 ≤ j)
    have h6R : 6 * (#(H.cliqueFinset 3) : ℝ) =
        (((3 * j).choose j * (2 * j).choose j * #(G.cliqueFinset (3 * j)) : ℕ) : ℝ) := by
      exact_mod_cast h6
    exact h6R
  · -- `O(α^{(j - 2) τ} * m^τ)` bound.
    obtain ⟨hB_le_pow, hsq_le, hN_pow⟩ := generalCase_base_bounds G hj hm hτ2
    have hlist : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset : ℝ) ≤
        2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 2)) := by
        have : 1 ≤ (2 * α) ^ (j - 2) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      nlinarith
    have hpow_expand : ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ =
        (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
          (#G.edgeFinset : ℝ) ^ τ := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_pow,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (α : ℝ),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hsum_le : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset + circ.size + N ^ 2 : ℝ) ≤
        (c₀ + 3) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by
      have hc : c₀ * (N : ℝ) ^ τ ≤ c₀ * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ :=
        mul_le_mul_of_nonneg_left hN_pow hc₀.le
      linarith
    calc _ ≤ (c₀ + 3) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := hsum_le
      _ = (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
            (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (#G.edgeFinset : ℝ) ^ τ := by
          rw [hpow_expand]; ring
  · -- `O(m^{j τ / 2}) = O(m^{ℓ τ / 6})` bound via `α ≤ √(2m)`.
    obtain ⟨hB_le_pow, hsq_le, hN_pow⟩ := generalCase_base_bounds G hj hm hτ2
    have hlist : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset : ℝ) ≤
        2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 2)) := by
        have : 1 ≤ (2 * α) ^ (j - 2) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      nlinarith
    have hα_le : (α : ℝ) ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) :=
      (Nat.cast_le.mpr (arboricity_le_degeneracy G)).trans (degeneracy_le_sqrt_two_mul_edges G)
    have hm0 : (0 : ℝ) < (#G.edgeFinset : ℝ) := by exact_mod_cast hm
    have hα_pow : (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) ≤
        (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
          (#G.edgeFinset : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) := by
      have hexp0 : 0 ≤ ((j - 2 : ℕ) : ℝ) * τ := by positivity
      calc (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ)
          ≤ (Real.sqrt (2 * (#G.edgeFinset : ℝ))) ^ (((j - 2 : ℕ) : ℝ) * τ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hα_le hexp0
        _ = (2 * (#G.edgeFinset : ℝ)) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            congr 1; ring
        _ = (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
              (#G.edgeFinset : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) :=
            Real.mul_rpow (by norm_num) hm0.le
    have hpow_expand : ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ =
        (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
          (#G.edgeFinset : ℝ) ^ τ := by
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_pow,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (α : ℝ),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hm_exp : (#G.edgeFinset : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) * (#G.edgeFinset : ℝ) ^ τ =
        (#G.edgeFinset : ℝ) ^ (((3 * j : ℕ) : ℝ) * τ / 6) := by
      rw [← Real.rpow_add hm0]
      congr 1
      rw [Nat.cast_sub hj, Nat.cast_mul]
      push_cast; ring
    have hsum_le : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset + circ.size + N ^ 2 : ℝ) ≤
        (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
          ((α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (#G.edgeFinset : ℝ) ^ τ) := by
      have hc : c₀ * (N : ℝ) ^ τ ≤ c₀ * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ :=
        mul_le_mul_of_nonneg_left hN_pow hc₀.le
      have h1 : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset + circ.size + N ^ 2 : ℝ) ≤
          (c₀ + 3) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by linarith
      rw [hpow_expand] at h1
      linarith
    calc _ ≤ (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
            ((α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) * (#G.edgeFinset : ℝ) ^ τ) := hsum_le
      _ ≤ (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
            (((2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
              (#G.edgeFinset : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2)) *
              (#G.edgeFinset : ℝ) ^ τ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hα_pow (by positivity)) (by positivity)
      _ = (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
            (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
            ((#G.edgeFinset : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) * (#G.edgeFinset : ℝ) ^ τ) := by
          ring
      _ = (c₀ + 3) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
            (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ / 2) *
            (#G.edgeFinset : ℝ) ^ (((3 * j : ℕ) : ℝ) * τ / 6) := by rw [hm_exp]

/-- **General Case (ii) (`main.tex:729–737`)**: for every `j ≥ 2` (`ℓ = 3j + 1 = 7, 10, 13, ...`)
and every `τ > omega ℝ`, partitioning `[#K_j × #K_{j+1}] · [#K_{j+1} × #K_j]` into `k = 2α` square
`#K_j × #K_j` block products evaluated by a verified `ComputesMatMul ℝ` circuit recovers
`#K_{3j + 1}(G)` exactly in total time `O(α^{(j - 2) τ + 1} * m^τ)`. -/
theorem generalCase_ii_three_mul_add_one.{u} {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let N := #(G.cliqueFinset j)
      let M := #(G.cliqueFinset (j + 1))
      let k := 2 * arboricity G
      ∃ (e₁ : Fin N ≃ (G.cliqueFinset j : Set (Finset V)))
        (e₂ : Fin M ≃ (G.cliqueFinset (j + 1) : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (N * N + N * N) (N * N)),
        ComputesMatMul ℝ circ ∧
        let Apad : Matrix (Fin N) (Fin (k * N)) ℝ :=
          padRectMat N (k * N) e₁ e₂ (cliqueCompatMat G j (j + 1))
        let Bpad : Matrix (Fin (k * N)) (Fin N) ℝ :=
          padRectMat (k * N) N e₂ e₁ (cliqueCompatMat G (j + 1) j)
        let D : Matrix (Fin N) (Fin N) ℝ :=
          Matrix.of fun l i ↦ cliqueCompatMat G j j (e₁ l) (e₁ i)
        let Ablk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
          Matrix.of fun i p ↦ Apad i (finProdFinEquiv (b, p))
        let Bblk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
          Matrix.of fun p l ↦ Bpad (finProdFinEquiv (b, p)) l
        (∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N,
          circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk b) (Bblk b))
            (finProdFinEquiv (i, l)) * D l i) =
          (((3 * j + 1).choose j * (2 * j + 1).choose (j + 1) *
            #(G.cliqueFinset (3 * j + 1)) : ℕ) : ℝ) ∧
        (((2 * arboricity G) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * arboricity G) ^ (j - 1) + 1) * #G.edgeFinset +
          (k * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
          C * (arboricity G : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ + 1) * (#G.edgeFinset : ℝ) ^ τ := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨(2 * c₀ + 8) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ), by positivity, ?_⟩
  intro V _ _ G _ hm
  set N := #(G.cliqueFinset j)
  set M := #(G.cliqueFinset (j + 1))
  set α := arboricity G
  set k := 2 * α
  have hα1 : 1 ≤ α := arboricity_pos_of_edges_pos G hm
  have hM_le : M ≤ k * N := by
    calc M ≤ G.degeneracy * N := card_cliqueFinset_succ_le_degeneracy_mul G (by omega)
      _ ≤ (2 * α) * N := Nat.mul_le_mul_right _ (degeneracy_le_two_mul_arboricity G)
  let e₁ : Fin N ≃ (G.cliqueFinset j : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₂ : Fin M ≃ (G.cliqueFinset (j + 1) : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let Apad : Matrix (Fin N) (Fin (k * N)) ℝ :=
    padRectMat N (k * N) e₁ e₂ (cliqueCompatMat G j (j + 1))
  let Bpad : Matrix (Fin (k * N)) (Fin N) ℝ :=
    padRectMat (k * N) N e₂ e₁ (cliqueCompatMat G (j + 1) j)
  let D : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun l i ↦ cliqueCompatMat G j j (e₁ l) (e₁ i)
  let Ablk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
    Matrix.of fun i p ↦ Apad i (finProdFinEquiv (b, p))
  let Bblk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
    Matrix.of fun p l ↦ Bpad (finProdFinEquiv (b, p)) l
  obtain ⟨circ, hCm, hsz⟩ := hcirc N
  refine ⟨e₁, e₂, circ, hCm, ?_, ?_⟩
  · -- Exact block-sum recovery of `(3j + 1).choose j * (2j + 1).choose (j + 1) * #K_{3j+1}`.
    have heval : ∀ b i l,
        circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk b) (Bblk b))
          (finProdFinEquiv (i, l)) = (Ablk b * Bblk b) i l := fun b i l ↦ by
      rw [congrFun (hCm (Ablk b) (Bblk b)) (finProdFinEquiv (i, l))]
      simp [entry]
    change (∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N,
        circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk b) (Bblk b))
          (finProdFinEquiv (i, l)) * D l i) = _
    simp_rw [heval]
    have hblk_sum : ∀ i l : Fin N,
        ∑ b : Fin k, (Ablk b * Bblk b) i l =
          (cliqueCompatMat G j (j + 1) * cliqueCompatMat G (j + 1) j) (e₁ i) (e₁ l) := by
      intro i l
      have h1 : ∑ b : Fin k, (Ablk b * Bblk b) i l = (Apad * Bpad) i l := by
        simp only [Matrix.mul_apply, Ablk, Bblk, Matrix.of_apply]
        exact (Fintype.sum_prod_type
          (fun x : Fin k × Fin N ↦
            Apad i (finProdFinEquiv x) * Bpad (finProdFinEquiv x) l)).symm.trans
          (finProdFinEquiv.sum_comp fun q ↦ Apad i q * Bpad q l)
      rw [h1]
      have h2 := padRectMat_mul_castLE e₁ e₂ e₁ le_rfl hM_le le_rfl
        (cliqueCompatMat G j (j + 1)) (cliqueCompatMat G (j + 1) j) i l
      simpa [Apad, Bpad] using h2
    calc ∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N, (Ablk b * Bblk b) i l * D l i
        = ∑ i : Fin N, ∑ l : Fin N, (∑ b : Fin k, (Ablk b * Bblk b) i l) * D l i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin N, ∑ l : Fin N,
            (cliqueCompatMat G j (j + 1) * cliqueCompatMat G (j + 1) j) (e₁ i) (e₁ l) *
              cliqueCompatMat G j j (e₁ l) (e₁ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hblk_sum i l]; rfl
      _ = ∑ C₁ : (G.cliqueFinset j : Set (Finset V)),
            ∑ C₃ : (G.cliqueFinset j : Set (Finset V)),
              (cliqueCompatMat G j (j + 1) * cliqueCompatMat G (j + 1) j) C₁ C₃ *
                cliqueCompatMat G j j C₃ C₁ := by
          refine (e₁.sum_comp fun C₁ ↦ ∑ l : Fin N,
            (cliqueCompatMat G j (j + 1) * cliqueCompatMat G (j + 1) j) C₁ (e₁ l) *
              cliqueCompatMat G j j (e₁ l) C₁).trans ?_
          refine Finset.sum_congr rfl fun C₁ _ ↦
            e₁.sum_comp fun C₃ ↦
              (cliqueCompatMat G j (j + 1) * cliqueCompatMat G (j + 1) j) C₁ C₃ *
                cliqueCompatMat G j j C₃ C₁
      _ = (((3 * j + 1).choose j * (2 * j + 1).choose (j + 1) *
            #(G.cliqueFinset (3 * j + 1)) : ℕ) : ℝ) := by
          have htr := trace_cliqueCompatMat_mul_eq G j (j + 1) j
          have ha : j + (j + 1) + j = 3 * j + 1 := by omega
          have hb : (j + 1) + j = 2 * j + 1 := by omega
          simpa [ha, hb] using htr
  · -- Work bound `O(α^{(j - 2) τ + 1} * m^τ)`.
    obtain ⟨hB_le_pow, hsq_le, hN_pow⟩ := generalCase_base_bounds G hj hm hτ2
    have hpow_expand : (k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ =
        2 * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
          (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ + 1) * (#G.edgeFinset : ℝ) ^ τ := by
      have hαp : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_pow,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (α : ℝ),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
        Real.rpow_add_one hαp.ne']
      simp only [k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hlist1 : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset : ℝ) ≤
        (k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 2)) := by
        have : 1 ≤ (2 * α) ^ (j - 2) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      have hstep : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset : ℝ) ≤
          2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) := by nlinarith
      nlinarith
    have hlist2 : (((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
        2 * (k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by
      have hpow_succ : ((2 * α : ℝ) ^ (j - 1)) = (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) := by
        have hsub : j - 1 = (j - 2) + 1 := by omega
        rw [hsub, pow_succ']
        simp [k]
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 1)) := by
        have : 1 ≤ (2 * α) ^ (j - 1) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      have hstep : (((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
          2 * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)) := by
        rw [hpow_succ]; nlinarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hblk_work : ((k * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 1) * (k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by
      push_cast
      have h1 : (circ.size : ℝ) + (N : ℝ) ^ 2 ≤ (c₀ + 1) * (N : ℝ) ^ τ := by linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      calc (k : ℝ) * ((circ.size : ℝ) + (N : ℝ) ^ 2)
          ≤ (k : ℝ) * ((c₀ + 1) * (N : ℝ) ^ τ) := mul_le_mul_of_nonneg_left h1 hk0
        _ ≤ (k : ℝ) * ((c₀ + 1) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_pow (by positivity)) hk0
        _ = (c₀ + 1) * (k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ := by ring
    have hsum_le : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
        ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset + (k * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 4) * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      linarith
    rw [hpow_expand] at hsum_le
    have hcoeff : (c₀ + 4) * 2 ≤ 2 * c₀ + 6 + 2 := by linarith
    -- Note `(c₀ + 4) * 2 = 2 * c₀ + 8`; tighten `hlist1` using `k ≥ 2` or widen `C`:
    have hlist12 : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
        ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
        3 * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      have hpow_succ : ((2 * α : ℝ) ^ (j - 1)) = (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) := by
        have hsub : j - 1 = (j - 2) + 1 := by omega
        rw [hsub, pow_succ']; simp [k]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 2)) := by
        have : 1 ≤ (2 * α) ^ (j - 2) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      have hA : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) =
          ((k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) + ((2 * α : ℝ) ^ (j - 2)) + 2) *
            (#G.edgeFinset : ℝ) := by rw [hpow_succ]; ring
      have hB : (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) + ((2 * α : ℝ) ^ (j - 2)) + 2 ≤
          3 * (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) := by nlinarith
      have hC : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
          3 * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)) := by
        rw [hA]
        calc _ ≤ (3 * (k : ℝ) * ((2 * α : ℝ) ^ (j - 2))) * (#G.edgeFinset : ℝ) :=
              mul_le_mul_of_nonneg_right hB hm0
          _ = 3 * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)) := by ring
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_tight : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
        ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset + (k * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 4) * ((k : ℝ) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      linarith
    rw [hpow_expand] at hsum_tight
    linarith

/-- **General Case (iii) (`main.tex:768–776`)**: for every `j ≥ 2` (`ℓ = 3j + 2 = 8, 11, 14, ...`)
and every `τ > omega ℝ`, partitioning `[#K_{j+1} × #K_j] · [#K_j × #K_{j+1}]` into `k^2 = 4α^2`
square `#K_j × #K_j` block products evaluated by a verified `ComputesMatMul ℝ` circuit recovers
`#K_{3j + 2}(G)` exactly in total time `O(α^{(j - 2) τ + 2} * m^τ)`. -/
theorem generalCase_iii_three_mul_add_two.{u} {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let N := #(G.cliqueFinset j)
      let M := #(G.cliqueFinset (j + 1))
      let k := 2 * arboricity G
      ∃ (e₁ : Fin M ≃ (G.cliqueFinset (j + 1) : Set (Finset V)))
        (e₂ : Fin N ≃ (G.cliqueFinset j : Set (Finset V)))
        (circ : Circuit (arithSignature ℝ) (N * N + N * N) (N * N)),
        ComputesMatMul ℝ circ ∧
        let Apad : Matrix (Fin (k * N)) (Fin N) ℝ :=
          padRectMat (k * N) N e₁ e₂ (cliqueCompatMat G (j + 1) j)
        let Bpad : Matrix (Fin N) (Fin (k * N)) ℝ :=
          padRectMat N (k * N) e₂ e₁ (cliqueCompatMat G j (j + 1))
        let Dpad : Matrix (Fin (k * N)) (Fin (k * N)) ℝ :=
          padRectMat (k * N) (k * N) e₁ e₁ (cliqueCompatMat G (j + 1) (j + 1))
        let Ablk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun a ↦
          Matrix.of fun i p ↦ Apad (finProdFinEquiv (a, i)) p
        let Bblk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
          Matrix.of fun p l ↦ Bpad p (finProdFinEquiv (b, l))
        let Dblk : Fin k → Fin k → Matrix (Fin N) (Fin N) ℝ := fun b a ↦
          Matrix.of fun l i ↦ Dpad (finProdFinEquiv (b, l)) (finProdFinEquiv (a, i))
        (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N,
          circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk a) (Bblk b))
            (finProdFinEquiv (i, l)) * Dblk b a l i) =
          (((3 * j + 2).choose (j + 1) * (2 * j + 1).choose j *
            #(G.cliqueFinset (3 * j + 2)) : ℕ) : ℝ) ∧
        (((2 * arboricity G) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * arboricity G) ^ (j - 1) + 1) * #G.edgeFinset +
          (k ^ 2 * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
          C * (arboricity G : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ + 2) * (#G.edgeFinset : ℝ) ^ τ := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨c₀, hc₀, hcirc⟩ := exists_squareCircuit_of_omega_lt hτ
  refine ⟨(4 * c₀ + 12) * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ), by positivity, ?_⟩
  intro V _ _ G _ hm
  set N := #(G.cliqueFinset j)
  set M := #(G.cliqueFinset (j + 1))
  set α := arboricity G
  set k := 2 * α
  have hα1 : 1 ≤ α := arboricity_pos_of_edges_pos G hm
  have hM_le : M ≤ k * N := by
    calc M ≤ G.degeneracy * N := card_cliqueFinset_succ_le_degeneracy_mul G (by omega)
      _ ≤ (2 * α) * N := Nat.mul_le_mul_right _ (degeneracy_le_two_mul_arboricity G)
  let e₁ : Fin M ≃ (G.cliqueFinset (j + 1) : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let e₂ : Fin N ≃ (G.cliqueFinset j : Set (Finset V)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let Apad : Matrix (Fin (k * N)) (Fin N) ℝ :=
    padRectMat (k * N) N e₁ e₂ (cliqueCompatMat G (j + 1) j)
  let Bpad : Matrix (Fin N) (Fin (k * N)) ℝ :=
    padRectMat N (k * N) e₂ e₁ (cliqueCompatMat G j (j + 1))
  let Dpad : Matrix (Fin (k * N)) (Fin (k * N)) ℝ :=
    padRectMat (k * N) (k * N) e₁ e₁ (cliqueCompatMat G (j + 1) (j + 1))
  let Ablk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun a ↦
    Matrix.of fun i p ↦ Apad (finProdFinEquiv (a, i)) p
  let Bblk : Fin k → Matrix (Fin N) (Fin N) ℝ := fun b ↦
    Matrix.of fun p l ↦ Bpad p (finProdFinEquiv (b, l))
  let Dblk : Fin k → Fin k → Matrix (Fin N) (Fin N) ℝ := fun b a ↦
    Matrix.of fun l i ↦ Dpad (finProdFinEquiv (b, l)) (finProdFinEquiv (a, i))
  obtain ⟨circ, hCm, hsz⟩ := hcirc N
  refine ⟨e₁, e₂, circ, hCm, ?_, ?_⟩
  · -- Exact block-sum recovery of `(3j + 2).choose (j + 1) * (2j + 1).choose j * #K_{3j+2}`.
    have heval : ∀ a b i l,
        circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk a) (Bblk b))
          (finProdFinEquiv (i, l)) = (Apad * Bpad) (finProdFinEquiv (a, i))
            (finProdFinEquiv (b, l)) := fun a b i l ↦ by
      rw [congrFun (hCm (Ablk a) (Bblk b)) (finProdFinEquiv (i, l))]
      simp [entry, Matrix.mul_apply, Ablk, Bblk]
    change (∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N,
        circ.eval (arithInterpretation ℝ) (matrixInputs ℝ (Ablk a) (Bblk b))
          (finProdFinEquiv (i, l)) * Dblk b a l i) = _
    simp_rw [heval]
    have hreidx : ∑ a : Fin k, ∑ b : Fin k, ∑ i : Fin N, ∑ l : Fin N,
        (Apad * Bpad) (finProdFinEquiv (a, i)) (finProdFinEquiv (b, l)) *
          Dblk b a l i =
        ∑ r : Fin (k * N), ∑ c : Fin (k * N), (Apad * Bpad) r c * Dpad c r := by
      trans ∑ a : Fin k, ∑ i : Fin N, ∑ b : Fin k, ∑ l : Fin N,
          (Apad * Bpad) (finProdFinEquiv (a, i)) (finProdFinEquiv (b, l)) *
            Dpad (finProdFinEquiv (b, l)) (finProdFinEquiv (a, i))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        rfl
      · refine (Fintype.sum_prod_type fun x : Fin k × Fin N ↦
            ∑ b : Fin k, ∑ l : Fin N,
              (Apad * Bpad) (finProdFinEquiv x) (finProdFinEquiv (b, l)) *
                Dpad (finProdFinEquiv (b, l)) (finProdFinEquiv x)).symm.trans ?_
        refine (finProdFinEquiv.sum_comp fun r ↦
          ∑ b : Fin k, ∑ l : Fin N,
            (Apad * Bpad) r (finProdFinEquiv (b, l)) *
              Dpad (finProdFinEquiv (b, l)) r).trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact (Fintype.sum_prod_type fun y : Fin k × Fin N ↦
          (Apad * Bpad) r (finProdFinEquiv y) * Dpad (finProdFinEquiv y) r).symm.trans
          (finProdFinEquiv.sum_comp fun c ↦ (Apad * Bpad) r c * Dpad c r)
    rw [hreidx]
    -- Restrict from `Fin (k * N)` to `Fin M` via zero-padding.
    have hsub : (Finset.univ : Finset (Fin M)).map (Fin.castLEEmb hM_le) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      trans ∑ r : Fin M, ∑ c : Fin M,
          (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) (e₁ r) (e₁ c) *
            cliqueCompatMat G (j + 1) (j + 1) (e₁ c) (e₁ r)
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          change (Apad * Bpad) (Fin.castLE hM_le r) (Fin.castLE hM_le c) *
            Dpad (Fin.castLE hM_le c) (Fin.castLE hM_le r) = _
          have hD : Dpad (Fin.castLE hM_le c) (Fin.castLE hM_le r) =
              cliqueCompatMat G (j + 1) (j + 1) (e₁ c) (e₁ r) :=
            padRectMat_castLE e₁ e₁ hM_le hM_le _ c r
          rw [padRectMat_mul_castLE e₁ e₂ e₁ hM_le le_rfl hM_le, hD]
        · intro c _ hc
          have hge : ¬ c.1 < M := fun hlt ↦
            hc (Finset.mem_map.mpr ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          have h0 : Dpad c (Fin.castLEEmb hM_le r) = 0 :=
            padRectMat_eq_zero_of_row_ge e₁ e₁ _ hge _
          rw [h0, mul_zero]
      · have hstep0 :
            ∑ r : Fin M, ∑ c : Fin M,
              (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) (e₁ r) (e₁ c) *
                cliqueCompatMat G (j + 1) (j + 1) (e₁ c) (e₁ r) =
            ∑ C₁ : (G.cliqueFinset (j + 1) : Set (Finset V)),
              ∑ c : Fin M,
                (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) C₁ (e₁ c) *
                  cliqueCompatMat G (j + 1) (j + 1) (e₁ c) C₁ :=
          e₁.sum_comp fun C₁ ↦ ∑ c : Fin M,
            (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) C₁ (e₁ c) *
              cliqueCompatMat G (j + 1) (j + 1) (e₁ c) C₁
        have htr := trace_cliqueCompatMat_mul_eq G (j + 1) j (j + 1)
        have ha : (j + 1) + j + (j + 1) = 3 * j + 2 := by omega
        have hb : j + (j + 1) = 2 * j + 1 := by omega
        have hstep :
            ∑ C₁ : (G.cliqueFinset (j + 1) : Set (Finset V)),
              ∑ c : Fin M,
                (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) C₁ (e₁ c) *
                  cliqueCompatMat G (j + 1) (j + 1) (e₁ c) C₁ =
            ∑ C₁ : (G.cliqueFinset (j + 1) : Set (Finset V)),
              ∑ C₃ : (G.cliqueFinset (j + 1) : Set (Finset V)),
                (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) C₁ C₃ *
                  cliqueCompatMat G (j + 1) (j + 1) C₃ C₁ :=
          Finset.sum_congr rfl fun C₁ _ ↦
            e₁.sum_comp fun C₃ ↦
              (cliqueCompatMat G (j + 1) j * cliqueCompatMat G j (j + 1)) C₁ C₃ *
                cliqueCompatMat G (j + 1) (j + 1) C₃ C₁
        rw [hstep0, hstep, htr]
        simp [ha, hb]
    · intro r _ hr
      have hge : ¬ r.1 < M := fun hlt ↦
        hr (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have h0 : Dpad c r = 0 := padRectMat_eq_zero_of_col_ge e₁ e₁ _ c hge
      rw [h0, mul_zero]
  · -- Work bound `O(α^{(j - 2) τ + 2} * m^τ)`.
    obtain ⟨hB_le_pow, hsq_le, hN_pow⟩ := generalCase_base_bounds G hj hm hτ2
    have hpow_expand : ((k : ℝ) ^ 2) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ =
        4 * (2 : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ) *
          (α : ℝ) ^ (((j - 2 : ℕ) : ℝ) * τ + 2) * (#G.edgeFinset : ℝ) ^ τ := by
      have hαp : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), mul_pow,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (α : ℝ),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
        Real.rpow_add hαp, show (α : ℝ) ^ (2 : ℝ) = (α : ℝ) ^ 2 by norm_cast]
      simp only [k, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    have hlist12 : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
        ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
        2 * (((k : ℝ) ^ 2) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      have hpow_succ : ((2 * α : ℝ) ^ (j - 1)) = (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) := by
        have hsub : j - 1 = (j - 2) + 1 := by omega
        rw [hsub, pow_succ']; simp [k]
      have h1 : (1 : ℝ) ≤ ((2 * α : ℝ) ^ (j - 2)) := by
        have : 1 ≤ (2 * α) ^ (j - 2) := Nat.pow_pos (by omega)
        exact_mod_cast this
      have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
      have hA : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) =
          ((k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) + ((2 * α : ℝ) ^ (j - 2)) + 2) *
            (#G.edgeFinset : ℝ) := by rw [hpow_succ]; ring
      have hB : (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) + ((2 * α : ℝ) ^ (j - 2)) + 2 ≤
          2 * (k : ℝ) ^ 2 * ((2 * α : ℝ) ^ (j - 2)) := by
        have hk2_ge : (2 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hkb : (2 : ℝ) ≤ (k : ℝ) * ((2 * α : ℝ) ^ (j - 2)) := by nlinarith
        nlinarith
      have hC : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
          ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset : ℝ) ≤
          2 * ((k : ℝ) ^ 2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)) := by
        rw [hA]
        calc _ ≤ (2 * (k : ℝ) ^ 2 * ((2 * α : ℝ) ^ (j - 2))) * (#G.edgeFinset : ℝ) :=
              mul_le_mul_of_nonneg_right hB hm0
          _ = 2 * ((k : ℝ) ^ 2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ)) := by ring
      have hk2_0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      nlinarith
    have hblk_work : ((k ^ 2 * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 1) * ((k : ℝ) ^ 2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      push_cast
      have h1 : (circ.size : ℝ) + (N : ℝ) ^ 2 ≤ (c₀ + 1) * (N : ℝ) ^ τ := by linarith
      have hk2_0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      calc (k : ℝ) ^ 2 * ((circ.size : ℝ) + (N : ℝ) ^ 2)
          ≤ (k : ℝ) ^ 2 * ((c₀ + 1) * (N : ℝ) ^ τ) := mul_le_mul_of_nonneg_left h1 hk2_0
        _ ≤ (k : ℝ) ^ 2 * ((c₀ + 1) * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_pow (by positivity)) hk2_0
        _ = (c₀ + 1) * ((k : ℝ) ^ 2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by ring
    have hsum_tight : (((2 * α) ^ (j - 2) + 1) * #G.edgeFinset +
        ((2 * α) ^ (j - 1) + 1) * #G.edgeFinset + (k ^ 2 * (circ.size + N ^ 2) : ℕ) : ℝ) ≤
        (c₀ + 3) * ((k : ℝ) ^ 2 * ((2 * α) ^ (j - 2) * #G.edgeFinset : ℝ) ^ τ) := by
      linarith
    rw [hpow_expand] at hsum_tight
    linarith

end GeneralCases

/-! ### 3. The Edge Count Method (`main.tex:923–944`) -/

section EdgeCountMethod

private lemma cliqueFinset_eq_zero_of_edgeFinset_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {k : ℕ} (hk : 2 ≤ k) (hH0 : #H.edgeFinset = 0) :
    #(H.cliqueFinset k) = 0 := by
  by_contra hne
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  have hC' := SimpleGraph.mem_cliqueFinset_iff.mp hC
  have h1 : 1 < C.card := by have := hC'.2; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hC'.1 hu hv huv)
  rw [Finset.card_eq_zero.mp hH0] at hmem
  exact Finset.notMem_empty _ hmem

private lemma cliqueAuxGraph_card_edgeFinset_le_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ} (hj : 2 ≤ j) :
    (#(cliqueAuxGraph G j).edgeFinset : ℝ) ≤
      ((2 * j).choose j : ℝ) * (2 : ℝ) ^ (2 * j - 2) *
        ((arboricity G : ℝ) ^ (2 * (j - 1)) * (#G.edgeFinset : ℝ)) := by
  have hE_nat : #(cliqueAuxGraph G j).edgeFinset ≤
      (2 * j).choose j * (2 * arboricity G) ^ (2 * j - 2) * #G.edgeFinset := by
    have h2E := two_mul_card_edgeFinset_cliqueAuxGraph G (by omega : 1 ≤ j)
    have hK2j := card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges G (ℓ := 2 * j) (by omega)
    calc #(cliqueAuxGraph G j).edgeFinset ≤ 2 * #(cliqueAuxGraph G j).edgeFinset := by omega
      _ = (2 * j).choose j * #(G.cliqueFinset (2 * j)) := h2E
      _ ≤ (2 * j).choose j * ((2 * arboricity G) ^ (2 * j - 2) * #G.edgeFinset) :=
          Nat.mul_le_mul_left _ hK2j
      _ = (2 * j).choose j * (2 * arboricity G) ^ (2 * j - 2) * #G.edgeFinset := by ring
  have hsub : 2 * j - 2 = 2 * (j - 1) := by omega
  have hcast : (#(cliqueAuxGraph G j).edgeFinset : ℝ) ≤
      ((2 * j).choose j : ℝ) * ((2 * arboricity G : ℝ) ^ (2 * j - 2)) *
        (#G.edgeFinset : ℝ) := by exact_mod_cast hE_nat
  calc (#(cliqueAuxGraph G j).edgeFinset : ℝ)
      ≤ ((2 * j).choose j : ℝ) * ((2 * arboricity G : ℝ) ^ (2 * j - 2)) *
          (#G.edgeFinset : ℝ) := hcast
    _ = ((2 * j).choose j : ℝ) * ((2 : ℝ) ^ (2 * j - 2) *
          (arboricity G : ℝ) ^ (2 * j - 2)) * (#G.edgeFinset : ℝ) := by rw [mul_pow]
    _ = ((2 * j).choose j : ℝ) * (2 : ℝ) ^ (2 * j - 2) *
          ((arboricity G : ℝ) ^ (2 * (j - 1)) * (#G.edgeFinset : ℝ)) := by
        rw [hsub]; ring

private lemma edgeCount_aux_work {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ} (hj : 2 ≤ j) (hm : 1 ≤ #G.edgeFinset) :
    ∃ ord : Fin (Fintype.card V) ≃ Fin (Fintype.card V),
      (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord j).ret =
        (G.comap (Fintype.equivFin V).symm).cliqueFinset j ∧
      (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord (2 * j)).ret =
        (G.comap (Fintype.equivFin V).symm).cliqueFinset (2 * j) ∧
      ((j ^ 2 * (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord j).time +
          (2 * j) ^ 2 *
            (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord (2 * j)).time +
          Fintype.card (G.cliqueFinset j : Set (Finset V)) +
          #(cliqueAuxGraph G j).edgeFinset : ℕ) : ℝ) ≤
        ((j : ℝ) ^ 2 * 2 ^ (j - 1) + (2 * j : ℝ) ^ 2 * 2 ^ (2 * j - 1) +
          (2 : ℝ) ^ (j - 2) + ((2 * j).choose j : ℝ) * (2 : ℝ) ^ (2 * j - 2)) *
          ((arboricity G : ℝ) ^ (2 * (j - 1)) * (#G.edgeFinset : ℝ)) := by
  classical
  set eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  set G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  let iso : G' ≃g G := { toEquiv := eV.symm, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hE_eq : #G'.edgeFinset = #G.edgeFinset := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map eV.symm e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective eV.symm.injective h) ?_
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      simpa [G'] using he
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      refine ⟨s(eV u, eV v), ?_, by simp⟩
      simpa [G'] using he
  have hα_le : arboricity G' ≤ arboricity G :=
    arboricity_le_of_hom_injective iso.toHom eV.symm.injective
  obtain ⟨ord0, hord0⟩ := SimpleGraph.isDegenerate_iff.mp
    (SimpleGraph.isDegenerate_degeneracy_of_finite G')
  have hcard : Nat.card (Fin (Fintype.card V)) = Fintype.card V := Nat.card_fin _
  let ord : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := (finCongr hcard.symm).trans ord0
  have hord : G'.IsDegeneracyOrdering G'.degeneracy ord := by
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le] at hord0 ⊢
    intro i
    have hbij : #(G'.earlierNeighborFinset ord i) =
        #(G'.earlierNeighborFinset ord0 (finCongr hcard.symm i)) := by
      refine Finset.card_bij (fun k _ ↦ finCongr hcard.symm k)
        (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ (finCongr hcard.symm).injective h) (fun k hk ↦ ?_)
      · rw [SimpleGraph.mem_earlierNeighborFinset] at hk ⊢
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hk.1), hk.2⟩
      · rw [SimpleGraph.mem_earlierNeighborFinset] at hk
        exact ⟨finCongr hcard k, SimpleGraph.mem_earlierNeighborFinset.mpr
          ⟨Fin.lt_def.mpr (Fin.lt_def.mp hk.1), by simpa [ord] using hk.2⟩, by simp⟩
    rw [hbij]; exact hord0 _
  set α := arboricity G
  set m := #G.edgeFinset
  have hα1 : 1 ≤ α := arboricity_pos_of_edges_pos G hm
  have htime_le : ∀ ℓ : ℕ, 2 ≤ ℓ →
      (degeneracyListCliquesM G' ord ℓ).time ≤ 2 * (2 * α) ^ (ℓ - 2) * m := fun ℓ hℓ ↦ by
    have h1 := degeneracyListCliquesM_time_le (ℓ := ℓ) G' hord
    have h2 : G'.degeneracy.choose (ℓ - 2) ≤ (2 * α) ^ (ℓ - 2) :=
      (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left ((degeneracy_le_two_mul_arboricity G').trans (by omega)) _)
    have h3 : 1 ≤ (2 * α) ^ (ℓ - 2) := Nat.pow_pos (by omega)
    calc (degeneracyListCliquesM G' ord ℓ).time
        ≤ (G'.degeneracy.choose (ℓ - 2) + 1) * #G'.edgeFinset := h1
      _ ≤ ((2 * α) ^ (ℓ - 2) + (2 * α) ^ (ℓ - 2)) * m := by
          rw [hE_eq]; exact Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (2 * α) ^ (ℓ - 2) * m := by ring
  have hα_pow_le : α ^ (j - 2) ≤ α ^ (2 * (j - 1)) :=
    Nat.pow_le_pow_right hα1 (by omega)
  have ht1 : (degeneracyListCliquesM G' ord j).time ≤
      2 ^ (j - 1) * (α ^ (2 * (j - 1)) * m) := by
    have hsub : (j - 2) + 1 = j - 1 := by omega
    calc (degeneracyListCliquesM G' ord j).time
        ≤ 2 * (2 * α) ^ (j - 2) * m := htime_le j hj
      _ = 2 ^ ((j - 2) + 1) * α ^ (j - 2) * m := by rw [mul_pow, pow_succ']; ring
      _ = 2 ^ (j - 1) * α ^ (j - 2) * m := by rw [hsub]
      _ ≤ 2 ^ (j - 1) * (α ^ (2 * (j - 1)) * m) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hα_pow_le)
  have ht2 : (degeneracyListCliquesM G' ord (2 * j)).time ≤
      2 ^ (2 * j - 1) * (α ^ (2 * (j - 1)) * m) := by
    have hsub1 : (2 * j - 2) + 1 = 2 * j - 1 := by omega
    have hsub2 : 2 * j - 2 = 2 * (j - 1) := by omega
    calc (degeneracyListCliquesM G' ord (2 * j)).time
        ≤ 2 * (2 * α) ^ (2 * j - 2) * m := htime_le (2 * j) (by omega)
      _ = 2 ^ ((2 * j - 2) + 1) * α ^ (2 * j - 2) * m := by rw [mul_pow, pow_succ']; ring
      _ = 2 ^ (2 * j - 1) * (α ^ (2 * (j - 1)) * m) := by rw [hsub1, hsub2]; ring
  have hW : Fintype.card (G.cliqueFinset j : Set (Finset V)) ≤
      2 ^ (j - 2) * (α ^ (2 * (j - 1)) * m) := by
    have hcard_W : Fintype.card (G.cliqueFinset j : Set (Finset V)) = #(G.cliqueFinset j) := by
      convert Fintype.card_coe (G.cliqueFinset j)
    rw [hcard_W]
    calc #(G.cliqueFinset j)
        ≤ (2 * α) ^ (j - 2) * m := card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges G hj
      _ = 2 ^ (j - 2) * (α ^ (j - 2) * m) := by rw [mul_pow]; ring
      _ ≤ 2 ^ (j - 2) * (α ^ (2 * (j - 1)) * m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hα_pow_le)
  have hH_edges : #(cliqueAuxGraph G j).edgeFinset ≤
      (2 * j).choose j * 2 ^ (2 * j - 2) * (α ^ (2 * (j - 1)) * m) := by
    have h2E := two_mul_card_edgeFinset_cliqueAuxGraph G (by omega : 1 ≤ j)
    have hK2j := card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges G (ℓ := 2 * j) (by omega)
    have hsub : 2 * j - 2 = 2 * (j - 1) := by omega
    calc #(cliqueAuxGraph G j).edgeFinset
        ≤ 2 * #(cliqueAuxGraph G j).edgeFinset := by omega
      _ = (2 * j).choose j * #(G.cliqueFinset (2 * j)) := h2E
      _ ≤ (2 * j).choose j * ((2 * α) ^ (2 * j - 2) * m) := Nat.mul_le_mul_left _ hK2j
      _ = (2 * j).choose j * 2 ^ (2 * j - 2) * (α ^ (2 * (j - 1)) * m) := by
          rw [mul_pow, hsub]; ring
  refine ⟨ord, degeneracyListCliquesM_ret G' ord hj,
    degeneracyListCliquesM_ret G' ord (by omega), ?_⟩
  have hnat : j ^ 2 * (degeneracyListCliquesM G' ord j).time +
      (2 * j) ^ 2 * (degeneracyListCliquesM G' ord (2 * j)).time +
      Fintype.card (G.cliqueFinset j : Set (Finset V)) +
      #(cliqueAuxGraph G j).edgeFinset ≤
      (j ^ 2 * 2 ^ (j - 1) + (2 * j) ^ 2 * 2 ^ (2 * j - 1) +
        2 ^ (j - 2) + (2 * j).choose j * 2 ^ (2 * j - 2)) * (α ^ (2 * (j - 1)) * m) := by
    have h1 := Nat.mul_le_mul_left (j ^ 2) ht1
    have h2 := Nat.mul_le_mul_left ((2 * j) ^ 2) ht2
    calc _ ≤ j ^ 2 * (2 ^ (j - 1) * (α ^ (2 * (j - 1)) * m)) +
          (2 * j) ^ 2 * (2 ^ (2 * j - 1) * (α ^ (2 * (j - 1)) * m)) +
          2 ^ (j - 2) * (α ^ (2 * (j - 1)) * m) +
          (2 * j).choose j * 2 ^ (2 * j - 2) * (α ^ (2 * (j - 1)) * m) := by omega
      _ = _ := by ring
  exact_mod_cast hnat

/-- **Edge Count Method for `ℓ = 4j` (`main.tex:925–930`)**:
for every `j ≥ 2` (`ℓ = 8, 12, 16, ...`) and every `τ > omega ℝ`, building `H = cliqueAuxGraph G j`
via Chiba–Nishizeki `degeneracyListCliquesM` for `j` and `2j` (which has `|E(H)| =
(2j).choose j / 2 * #K_{2j}(G) = O(α^{2j - 2} m)` edges) and applying `KKM00` (`K_4` counting) to
`H` either certifies `#K_{4j}(G) = 0` when `|E(H)| = 0`, or produces verified `ComputesMatMul ℝ`
circuits recovering `#K_{4j}(G)` exactly with total work (including `H` construction and `KKM00`)
at most `C * α^{(j - 1)(τ + 1)} * m^{(τ + 1)/2}`. -/
theorem edgeCountMethod_four_mul.{u} {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let H := cliqueAuxGraph G j
      let W := (G.cliqueFinset j : Set (Finset V))
      let G' := G.comap (Fintype.equivFin V).symm
      ∃ ord : Fin (Fintype.card V) ≃ Fin (Fintype.card V),
        (degeneracyListCliquesM G' ord j).ret = G'.cliqueFinset j ∧
        (degeneracyListCliquesM G' ord (2 * j)).ret = G'.cliqueFinset (2 * j) ∧
        let auxWork : ℕ :=
          j ^ 2 * (degeneracyListCliquesM G' ord j).time +
          (2 * j) ^ 2 * (degeneracyListCliquesM G' ord (2 * j)).time +
          Fintype.card W + #H.edgeFinset
        ((#H.edgeFinset = 0 ∧ #(G.cliqueFinset (4 * j)) = 0 ∧
            (auxWork : ℝ) ≤ C * (arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
              (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) ∨
          ∃ (B : Finset W)
            (e : W ≃ Fin (Fintype.card W))
            (eH : ∀ v : B, Fin #(B ∩ H.neighborFinset v.1) ≃
              ((B ∩ H.neighborFinset v.1 : Finset W) : Set W))
            (circH : ∀ v : B, Circuit (arithSignature ℝ)
              (#(B ∩ H.neighborFinset v.1) * #(B ∩ H.neighborFinset v.1) +
               #(B ∩ H.neighborFinset v.1) * #(B ∩ H.neighborFinset v.1))
              (#(B ∩ H.neighborFinset v.1) * #(B ∩ H.neighborFinset v.1)))
            (eL : ∀ u : (Bᶜ : Finset W), Fin #(kkmAfterNeighbors H B e u.1) ≃
              ((kkmAfterNeighbors H B e u.1 : Finset W) : Set W))
            (circL : ∀ u : (Bᶜ : Finset W), Circuit (arithSignature ℝ)
              (#(kkmAfterNeighbors H B e u.1) * #(kkmAfterNeighbors H B e u.1) +
               #(kkmAfterNeighbors H B e u.1) * #(kkmAfterNeighbors H B e u.1))
              (#(kkmAfterNeighbors H B e u.1) * #(kkmAfterNeighbors H B e u.1))),
            (∀ v, ComputesMatMul ℝ (circH v)) ∧
            (∀ u, ComputesMatMul ℝ (circL u)) ∧
            let inH : B → ℝ := fun v ↦
              let Av := adjMatReal ((H.induce ((B ∩ H.neighborFinset v.1 : Finset W) : Set W)).comap
                (eH v))
              ∑ i, ∑ l, (circH v).eval (arithInterpretation ℝ) (matrixInputs ℝ Av Av)
                (finProdFinEquiv (i, l)) * Av l i
            let inL : (Bᶜ : Finset W) → ℝ := fun u ↦
              let Au := adjMatReal
                ((H.induce ((kkmAfterNeighbors H B e u.1 : Finset W) : Set W)).comap (eL u))
              ∑ i, ∑ l, (circL u).eval (arithInterpretation ℝ) (matrixInputs ℝ Au Au)
                (finProdFinEquiv (i, l)) * Au l i
            24 * ((∑ v : B, inH v / 6) / 4 + ∑ u : (Bᶜ : Finset W), inL u / 6) =
              (((4 * j).choose j * (3 * j).choose j * (2 * j).choose j *
                #(G.cliqueFinset (4 * j)) : ℕ) : ℝ) ∧
            ((auxWork + (∑ v : B, ((circH v).size + #(B ∩ H.neighborFinset v.1) ^ 2) +
              ∑ u : (Bᶜ : Finset W),
                ((circL u).size + #(kkmAfterNeighbors H B e u.1) ^ 2)) : ℕ) : ℝ) ≤
              C * (arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
                (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨C_kkm, hCkkm_pos, hkkm⟩ := kkm_k4_count_complexity.{u} hτ
  set K_j : ℝ := ((2 * j).choose j : ℝ) * (2 : ℝ) ^ (2 * j - 2)
  have hKj_pos : 0 < K_j := by
    have hch : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
    positivity
  set K_aux : ℝ := (j : ℝ) ^ 2 * 2 ^ (j - 1) + (2 * j : ℝ) ^ 2 * 2 ^ (2 * j - 1) +
    (2 : ℝ) ^ (j - 2) + K_j
  have hKaux_pos : 0 < K_aux := by positivity
  refine ⟨K_aux + C_kkm * K_j ^ ((τ + 1) / 2), by positivity, ?_⟩
  intro V _ _ G _ hm
  set H := cliqueAuxGraph G j
  obtain ⟨ord, hret1, hret2, haux_le⟩ := edgeCount_aux_work G hj hm
  have hα1 : (1 : ℝ) ≤ (arboricity G : ℝ) := by exact_mod_cast arboricity_pos_of_edges_pos G hm
  have hm1 : (1 : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm
  have hα_mono : (arboricity G : ℝ) ^ (2 * (j - 1)) ≤
      (arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hα1 ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) (j - 1)]
  have hm_mono : (#G.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2) := by
    conv_lhs => rw [← Real.rpow_one (#G.edgeFinset : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have haux_final :
      ((j ^ 2 * (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord j).time +
          (2 * j) ^ 2 *
            (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord (2 * j)).time +
          Fintype.card (G.cliqueFinset j : Set (Finset V)) + #H.edgeFinset : ℕ) : ℝ) ≤
        K_aux * ((arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
          (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) :=
    haux_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hα_mono hm_mono (by positivity) (by positivity)) hKaux_pos.le)
  refine ⟨ord, hret1, hret2, ?_⟩
  by_cases hH0 : #H.edgeFinset = 0
  · refine Or.inl ⟨hH0, ?_, ?_⟩
    · have hK4_0 := cliqueFinset_eq_zero_of_edgeFinset_eq_zero H (by decide : 2 ≤ 4) hH0
      have h24 := twentyfour_mul_card_cliqueFinset_four_cliqueAuxGraph G (by omega : 1 ≤ j)
      rw [hK4_0, mul_zero] at h24
      have hch_pos : 0 < (4 * j).choose j * (3 * j).choose j * (2 * j).choose j :=
        Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
          (Nat.choose_pos (by omega))
      rcases Nat.mul_eq_zero.mp h24.symm with h0 | h0
      · omega
      · exact h0
    · refine haux_final.trans ?_
      have hnn : 0 ≤ (arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
          (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2) := by positivity
      calc K_aux * _ ≤ (K_aux + C_kkm * K_j ^ ((τ + 1) / 2)) * _ :=
            mul_le_mul_of_nonneg_right
              (by linarith [show 0 ≤ C_kkm * K_j ^ ((τ + 1) / 2) by positivity]) hnn
        _ = _ := by ring
  · refine Or.inr ?_
    obtain ⟨B, e, eH, circH, eL, circL, hCmH, hCmL, hcnt, hwork⟩ :=
      hkkm H (Nat.pos_of_ne_zero hH0)
    refine ⟨B, e, eH, circH, eL, circL, hCmH, hCmL, ?_, ?_⟩
    · rw [← hcnt]
      exact_mod_cast twentyfour_mul_card_cliqueFinset_four_cliqueAuxGraph G (by omega : 1 ≤ j)
    · have hE_R := cliqueAuxGraph_card_edgeFinset_le_real G hj
      have hpow : (#H.edgeFinset : ℝ) ^ ((τ + 1) / 2) ≤
          K_j ^ ((τ + 1) / 2) *
            ((arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
              (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) := by
        have he0 : 0 ≤ (τ + 1) / 2 := by linarith
        calc (#H.edgeFinset : ℝ) ^ ((τ + 1) / 2)
            ≤ (K_j * ((arboricity G : ℝ) ^ (2 * (j - 1)) * (#G.edgeFinset : ℝ))) ^
                ((τ + 1) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hE_R he0
          _ = K_j ^ ((τ + 1) / 2) *
                (((arboricity G : ℝ) ^ (2 * (j - 1))) ^ ((τ + 1) / 2) *
                  (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) := by
              rw [Real.mul_rpow hKj_pos.le (by positivity),
                Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
          _ = K_j ^ ((τ + 1) / 2) *
                ((arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
                  (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) := by
              rw [← Real.rpow_natCast (arboricity G : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
                Nat.cast_mul, Nat.cast_ofNat]
              congr 3; ring
      have hkkm_le :
          ((∑ v : B, ((circH v).size + #(B ∩ H.neighborFinset v.1) ^ 2) +
            ∑ u : (Bᶜ : Finset _),
              ((circL u).size + #(kkmAfterNeighbors H B e u.1) ^ 2) : ℕ) : ℝ) ≤
            C_kkm * K_j ^ ((τ + 1) / 2) *
              ((arboricity G : ℝ) ^ (((j - 1 : ℕ) : ℝ) * (τ + 1)) *
                (#G.edgeFinset : ℝ) ^ ((τ + 1) / 2)) :=
        hwork.trans ((mul_le_mul_of_nonneg_left hpow hCkkm_pos.le).trans_eq (by ring))
      rw [Nat.cast_add]
      exact (add_le_add haux_final hkkm_le).trans_eq (by ring)

/-- **Edge Count Method for `ℓ = 3j` (`main.tex:942–943`)**:
for every `j ≥ 2` and every `τ > omega ℝ`, building `H = cliqueAuxGraph G j` via
Chiba–Nishizeki `degeneracyListCliquesM` and applying `AYZ97` triangle counting (`ayzLowDegCountM`)
to `H` recovers `#K_{3j}(G)` in total work (including `H` construction and `AYZ97`) at most
`O(α^{4(j - 1) τ / (τ + 1)} * m^{2τ / (τ + 1)})`. -/
theorem edgeCountMethod_three_mul.{u} {j : ℕ} (hj : 2 ≤ j) {τ : ℝ} (hτ : omega ℝ < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], 1 ≤ #G.edgeFinset →
      let H := cliqueAuxGraph G j
      let W := (G.cliqueFinset j : Set (Finset V))
      let G' := G.comap (Fintype.equivFin V).symm
      ∃ ord : Fin (Fintype.card V) ≃ Fin (Fintype.card V),
        (degeneracyListCliquesM G' ord j).ret = G'.cliqueFinset j ∧
        (degeneracyListCliquesM G' ord (2 * j)).ret = G'.cliqueFinset (2 * j) ∧
        let auxWork : ℕ :=
          j ^ 2 * (degeneracyListCliquesM G' ord j).time +
          (2 * j) ^ 2 * (degeneracyListCliquesM G' ord (2 * j)).time +
          Fintype.card W + #H.edgeFinset
        ((#H.edgeFinset = 0 ∧ #(G.cliqueFinset (3 * j)) = 0 ∧
            (auxWork : ℝ) ≤ C * (arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
              (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) ∨
          ∃ (B : Finset W)
            (e : W ≃ Fin (Fintype.card W))
            (eB : Fin #B ≃ (B : Set W))
            (circ : Circuit (arithSignature ℝ) (#B * #B + #B * #B) (#B * #B)),
            ComputesMatMul ℝ circ ∧
            let AB := adjMatReal ((H.induce (B : Set W)).comap eB)
            let inB : ℝ := ∑ i, ∑ l,
              circ.eval (arithInterpretation ℝ) (matrixInputs ℝ AB AB)
                (finProdFinEquiv (i, l)) * AB l i
            6 * (inB / 6 + ((ayzLowDegCountM H B e).ret : ℝ)) =
              (((3 * j).choose j * (2 * j).choose j * #(G.cliqueFinset (3 * j)) : ℕ) : ℝ) ∧
            ((auxWork + (circ.size + #B ^ 2 + (ayzLowDegCountM H B e).time) : ℕ) : ℝ) ≤
              C * (arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
                (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) := by
  classical
  have hτ2 : 2 < τ := (two_le_omega ℝ).trans_lt hτ
  obtain ⟨C_ayz, hCayz_pos, hayz⟩ := ayz_triangle_count_complexity.{u} hτ
  set K_j : ℝ := ((2 * j).choose j : ℝ) * (2 : ℝ) ^ (2 * j - 2)
  have hKj_pos : 0 < K_j := by
    have hch : 0 < (2 * j).choose j := Nat.choose_pos (by omega)
    positivity
  set K_aux : ℝ := (j : ℝ) ^ 2 * 2 ^ (j - 1) + (2 * j : ℝ) ^ 2 * 2 ^ (2 * j - 1) +
    (2 : ℝ) ^ (j - 2) + K_j
  have hKaux_pos : 0 < K_aux := by positivity
  refine ⟨K_aux + C_ayz * K_j ^ (2 * τ / (τ + 1)), by positivity, ?_⟩
  intro V _ _ G _ hm
  set H := cliqueAuxGraph G j
  obtain ⟨ord, hret1, hret2, haux_le⟩ := edgeCount_aux_work G hj hm
  have hα1 : (1 : ℝ) ≤ (arboricity G : ℝ) := by exact_mod_cast arboricity_pos_of_edges_pos G hm
  have hm1 : (1 : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hm
  have hα_mono : (arboricity G : ℝ) ^ (2 * (j - 1)) ≤
      (arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hα1 ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by linarith : (0 : ℝ) < τ + 1)]
    have hj1 : (0 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hm_mono : (#G.edgeFinset : ℝ) ≤ (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1)) := by
    conv_lhs => rw [← Real.rpow_one (#G.edgeFinset : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < τ + 1)]
    linarith
  have haux_final :
      ((j ^ 2 * (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord j).time +
          (2 * j) ^ 2 *
            (degeneracyListCliquesM (G.comap (Fintype.equivFin V).symm) ord (2 * j)).time +
          Fintype.card (G.cliqueFinset j : Set (Finset V)) + #H.edgeFinset : ℕ) : ℝ) ≤
        K_aux * ((arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
          (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) :=
    haux_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hα_mono hm_mono (by positivity) (by positivity)) hKaux_pos.le)
  refine ⟨ord, hret1, hret2, ?_⟩
  by_cases hH0 : #H.edgeFinset = 0
  · refine Or.inl ⟨hH0, ?_, ?_⟩
    · have hK3_0 := cliqueFinset_eq_zero_of_edgeFinset_eq_zero H (by decide : 2 ≤ 3) hH0
      have h6 := six_mul_card_cliqueFinset_three_cliqueAuxGraph G (by omega : 1 ≤ j)
      rw [hK3_0, mul_zero] at h6
      have hch_pos : 0 < (3 * j).choose j * (2 * j).choose j :=
        Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
      rcases Nat.mul_eq_zero.mp h6.symm with h0 | h0
      · omega
      · exact h0
    · refine haux_final.trans ?_
      have hnn : 0 ≤ (arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
          (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1)) := by positivity
      calc K_aux * _ ≤ (K_aux + C_ayz * K_j ^ (2 * τ / (τ + 1))) * _ :=
            mul_le_mul_of_nonneg_right
              (by linarith [show 0 ≤ C_ayz * K_j ^ (2 * τ / (τ + 1)) by positivity]) hnn
        _ = _ := by ring
  · refine Or.inr ?_
    obtain ⟨B, e, eB, circ, hCm, hcnt, hwork⟩ := hayz H (Nat.pos_of_ne_zero hH0)
    refine ⟨B, e, eB, circ, hCm, ?_, ?_⟩
    · rw [← hcnt]
      exact_mod_cast six_mul_card_cliqueFinset_three_cliqueAuxGraph G (by omega : 1 ≤ j)
    · have hE_R := cliqueAuxGraph_card_edgeFinset_le_real G hj
      have hpow : (#H.edgeFinset : ℝ) ^ (2 * τ / (τ + 1)) ≤
          K_j ^ (2 * τ / (τ + 1)) *
            ((arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
              (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) := by
        have he0 : 0 ≤ 2 * τ / (τ + 1) := div_nonneg (by linarith) (by linarith)
        calc (#H.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))
            ≤ (K_j * ((arboricity G : ℝ) ^ (2 * (j - 1)) * (#G.edgeFinset : ℝ))) ^
                (2 * τ / (τ + 1)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hE_R he0
          _ = K_j ^ (2 * τ / (τ + 1)) *
                (((arboricity G : ℝ) ^ (2 * (j - 1))) ^ (2 * τ / (τ + 1)) *
                  (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) := by
              rw [Real.mul_rpow hKj_pos.le (by positivity),
                Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
          _ = K_j ^ (2 * τ / (τ + 1)) *
                ((arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
                  (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) := by
              rw [← Real.rpow_natCast (arboricity G : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
                Nat.cast_mul, Nat.cast_ofNat]
              congr 3; ring
      have hayz_le : ((circ.size + #B ^ 2 + (ayzLowDegCountM H B e).time : ℕ) : ℝ) ≤
          C_ayz * K_j ^ (2 * τ / (τ + 1)) *
            ((arboricity G : ℝ) ^ (4 * ((j - 1 : ℕ) : ℝ) * τ / (τ + 1)) *
              (#G.edgeFinset : ℝ) ^ (2 * τ / (τ + 1))) :=
        hwork.trans ((mul_le_mul_of_nonneg_left hpow hCayz_pos.le).trans_eq (by ring))
      rw [Nat.cast_add]
      exact (add_le_add haux_final hayz_le).trans_eq (by ring)

end EdgeCountMethod

end

end Papers.arxiv_2308_11146
