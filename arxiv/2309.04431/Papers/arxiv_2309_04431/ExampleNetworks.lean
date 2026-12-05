module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. R. Kschischang, F. Manganiello, A.
   Ravagnani, K. Savary, "External Codes for Multiple Unicast Networks via Interference
   Alignment", arXiv:2309.04431 (v1), https://arxiv.org/abs/2309.04431. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04431.ChannelModel

/-!
# Explicit Network Realizations for Examples 8, 25, and 26

This module formalizes the concrete multiple unicast network realizations of Examples 8, 25, and
26 (`\label{ex:8}`, Figures 3–5) from Sections 2 and 4 of
F. R. Kschischang, F. Manganiello, A. Ravagnani, and K. Savary, *External Codes for Multiple
Unicast Networks via Interference Alignment* (`arXiv:2309.04431v1`):

1. **Example 8 (`\label{ex:8}`, Figure 3, `FFAK.tex:437-494`)**: `example8LMUC`, `example8Network`,
   `example8Code1`, `example8Code2`, `example8_s_eq`, `example8_t_eq`, `example8_code1_induces`,
   `example8_code2_induces`.
2. **Example 25 (`\label{eee1}`, Figure 4, `FFAK.tex:864-874`)**: `example25Network`,
   `example25Code`, `example25Code_induces`.
3. **Example 26 (`\label{eee2}`, Figure 5, `FFAK.tex:920-925`)**: `example26Network`,
   `example26Code`, `example26Code_induces`.
-/

public section

namespace Papers.arxiv_2309_04431

open Matrix BigOperators
open scoped Papers.arxiv_2309_04431

/-! ### 1. Example 8: Network Realization of an `11`-LMUC -/

/-- **Example 8 (`\label{ex:8}`, `FFAK.tex:437-450`)**: The `11`-LMUC
`ℒ = (2, (1, 2), (2, 2), F)` over `𝔽_{11}` with blocks `F_{1,1} = (1, 0)`, `F_{1,2} = (2, 3)`,
`F_{2,1} = ((0, 4), (6, 7))`, `F_{2,2} = ((5, 0), (0, 0))`. -/
@[expose] def example8LMUC : LMUC (ZMod 11) :=
  LMUC.ofBlocks 2 (by decide) ![1, 2] ![2, 2]
    (by intro i; fin_cases i <;> decide)
    (by intro j; fin_cases j <;> decide)
    (fun i j ↦
      match i, j with
      | 0, 0 => Matrix.of ![![1, 0]]
      | 0, 1 => Matrix.of ![![2, 3]]
      | 1, 0 => Matrix.of ![![0, 4], ![6, 7]]
      | 1, 1 => Matrix.of ![![5, 0], ![0, 0]])

/-- The 11 vertices of the network in Figure 3 (Example 8). -/
abbrev Example8Vertex : Type := Fin 11

/-- The 14 directed edges of the network in Figure 3 (Example 8). -/
abbrev Example8Edge : Type := Fin 14

/-- Source map of the 14 edges in Figure 3 (Example 8). -/
@[expose] def example8Src : Example8Edge → Example8Vertex :=
  ![0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 6, 7, 8]

/-- Target map of the 14 edges in Figure 3 (Example 8). -/
@[expose] def example8Dst : Example8Edge → Example8Vertex :=
  ![2, 3, 4, 5, 7, 8, 6, 7, 5, 6, 9, 9, 10, 10]

/-- Topological level map for Example 8. -/
@[expose] def example8TopOrder : Example8Vertex → ℕ :=
  ![0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3]

/-- **Example 8 (`\label{ex:8}`, Figure 3)**: The multiple unicast network realizing
`example8LMUC`. -/
@[expose] def example8Network : MultipleUnicastNetwork Example8Vertex Example8Edge where
  graph := ⟨example8Src, example8Dst⟩
  acyclic := isAcyclic_of_topOrder _ example8TopOrder (by decide)
  edges := List.finRange 14
  edges_nodup := List.nodup_finRange 14
  mem_edges := List.mem_finRange
  n := 2
  one_le_n := by decide
  S := ![0, 1]
  T := ![9, 10]
  sources_injective := by decide
  terminals_injective := by decide
  disjoint_sources_terminals := disjoint_range_of_ne (by decide)
  source_to_terminal_path i := by
    fin_cases i
    · exact ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩
    · exact ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩
  source_no_incoming := by decide
  terminal_no_outgoing := by decide
  path_from_source v := by
    fin_cases v
    · exact ⟨0, ⟨.nil 0⟩⟩
    · exact ⟨1, ⟨.nil 1⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl (.nil 2)⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl (.nil 3)⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl (.nil 4)⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.nil 5))⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 6 (Finset.mem_univ _) rfl rfl (.nil 6))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.nil 7))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 5 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
  path_to_terminal v := by
    fin_cases v
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
    · exact ⟨0, ⟨.cons 3 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9))⟩⟩
    · exact ⟨0, ⟨.cons 6 (Finset.mem_univ _) rfl rfl
        (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9))⟩⟩
    · exact ⟨0, ⟨.cons 8 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9))⟩⟩
    · exact ⟨0, ⟨.cons 10 (Finset.mem_univ _) rfl rfl (.nil 9)⟩⟩
    · exact ⟨0, ⟨.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9)⟩⟩
    · exact ⟨1, ⟨.cons 12 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨1, ⟨.cons 13 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨0, ⟨.nil 9⟩⟩
    · exact ⟨1, ⟨.nil 10⟩⟩

/-- **Example 8 (`FFAK.tex:454-471`)**: First network code
`ℱ = ((1 1 1), (1 1), (1 1), (1; 6), (4; 7), (2; 5), (3))` over `𝔽_{11}` on `example8Network`. -/
@[expose] def example8Code1 : NetworkCode example8Network (ZMod 11) where
  localMatrix v := fun a _ ↦
    if v = 5 then if a.1 = 0 then 1 else 6
    else if v = 6 then if a.1 = 0 then 4 else 7
    else if v = 7 then if a.1 = 0 then 2 else 5
    else if v = 8 then 3
    else 1

/-- **Example 8 (`FFAK.tex:475-493`)**: Second network code
`ℱ = ((1 2 3), (4 5), (6 7), (1; 1), (1; 1), (1; 1), (1))` over `𝔽_{11}` on `example8Network`. -/
@[expose] def example8Code2 : NetworkCode example8Network (ZMod 11) where
  localMatrix v := fun _ b ↦
    if v = 2 then if b.1 = 0 then 1 else if b.1 = 1 then 2 else 3
    else if v = 3 then if b.1 = 0 then 4 else 5
    else if v = 4 then if b.1 = 0 then 6 else 7
    else 1

/-- Source outdegrees of `example8Network` match `example8LMUC.s = (1, 2)`. -/
theorem example8_s_eq (i : Fin 2) :
    example8LMUC.s i = example8Network.outDegree (example8Network.S i) := by
  fin_cases i <;> rfl

/-- Terminal indegrees of `example8Network` match `example8LMUC.t = (2, 2)`. -/
theorem example8_t_eq (j : Fin 2) :
    example8LMUC.t j = example8Network.inDegree (example8Network.T j) := by
  fin_cases j <;> rfl

/-- **Example 8 (`FFAK.tex:451-474`)**: The first network code `example8Code1` on `example8Network`
induces the transfer matrices `F_{1,1}, F_{1,2}, F_{2,1}, F_{2,2}` of `example8LMUC`. -/
theorem example8_code1_induces :
    (∀ a : Fin 1, ∀ c : Fin 2,
      example8Code1.inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 1, ∀ c : Fin 2,
      example8Code1.inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 2,
      example8Code1.inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 2,
      example8Code1.inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  decide

/-- **Example 8 (`FFAK.tex:475-494`)**: The second network code `example8Code2` on
`example8Network` also induces the transfer matrices `F_{1,1}, F_{1,2}, F_{2,1}, F_{2,2}` of
`example8LMUC`. -/
theorem example8_code2_induces :
    (∀ a : Fin 1, ∀ c : Fin 2,
      example8Code2.inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 1, ∀ c : Fin 2,
      example8Code2.inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 2,
      example8Code2.inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 2,
      example8Code2.inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        example8LMUC.block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  decide

/-! ### 2. Network Realization for Example 25 (`\label{eee1}`, Figure 4) -/

/-- Source map of the 14 edges of the network in Figure 4 (Example 25). -/
@[expose] def example25Src : Fin 14 → Fin 12 :=
  ![0, 0, 1, 1, 2, 3, 4, 4, 3, 5, 6, 7, 8, 9]

/-- Target map of the 14 edges of the network in Figure 4 (Example 25). -/
@[expose] def example25Dst : Fin 14 → Fin 12 :=
  ![2, 3, 4, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11]

/-- **Example 25 (`\label{eee1}`, Figure 4)**: The multiple unicast network
inducing `example25LMUC`. -/
@[expose] def example25Network : MultipleUnicastNetwork (Fin 12) (Fin 14) where
  graph := ⟨example25Src, example25Dst⟩
  acyclic := isAcyclic_of_topOrder _ example1TopOrder (by decide)
  edges := List.finRange 14
  edges_nodup := List.nodup_finRange 14
  mem_edges := List.mem_finRange
  n := 2
  one_le_n := by decide
  S := ![0, 1]
  T := ![10, 11]
  sources_injective := by decide
  terminals_injective := by decide
  disjoint_sources_terminals := disjoint_range_of_ne (by decide)
  source_to_terminal_path i := by
    fin_cases i
    · exact ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩
    · exact ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩
  source_no_incoming := by decide
  terminal_no_outgoing := by decide
  path_from_source v := by
    fin_cases v
    · exact ⟨0, ⟨.nil 0⟩⟩
    · exact ⟨1, ⟨.nil 1⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl (.nil 2)⟩⟩
    · exact ⟨0, ⟨.cons 1 (Finset.mem_univ _) rfl rfl (.nil 3)⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl (.nil 4)⟩⟩
    · exact ⟨1, ⟨.cons 3 (Finset.mem_univ _) rfl rfl (.nil 5)⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.nil 6))⟩⟩
    · exact ⟨0, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 5 (Finset.mem_univ _) rfl rfl (.nil 7))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨1, ⟨.cons 3 (Finset.mem_univ _) rfl rfl
        (.cons 9 (Finset.mem_univ _) rfl rfl (.nil 9))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩⟩
  path_to_terminal v := by
    fin_cases v
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 4 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 10)))⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 11)))⟩⟩
    · exact ⟨0, ⟨.cons 4 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 10))⟩⟩
    · exact ⟨0, ⟨.cons 5 (Finset.mem_univ _) rfl rfl
        (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 10))⟩⟩
    · exact ⟨1, ⟨.cons 7 (Finset.mem_univ _) rfl rfl
        (.cons 12 (Finset.mem_univ _) rfl rfl (.nil 11))⟩⟩
    · exact ⟨1, ⟨.cons 9 (Finset.mem_univ _) rfl rfl
        (.cons 13 (Finset.mem_univ _) rfl rfl (.nil 11))⟩⟩
    · exact ⟨0, ⟨.cons 10 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨0, ⟨.cons 11 (Finset.mem_univ _) rfl rfl (.nil 10)⟩⟩
    · exact ⟨1, ⟨.cons 12 (Finset.mem_univ _) rfl rfl (.nil 11)⟩⟩
    · exact ⟨1, ⟨.cons 13 (Finset.mem_univ _) rfl rfl (.nil 11)⟩⟩
    · exact ⟨0, ⟨.nil 10⟩⟩
    · exact ⟨1, ⟨.nil 11⟩⟩

/-- All-ones linear network code on `example25Network`. -/
@[expose] def example25Code (Fq : Type*) [One Fq] : NetworkCode example25Network Fq where
  localMatrix _ := fun _ _ ↦ 1

private theorem example25Code_induces_nat :
    (∀ a c : Fin 2,
      (example25Code ℕ).inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC ℕ).block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code ℕ).inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC ℕ).block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code ℕ).inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC ℕ).block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code ℕ).inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC ℕ).block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  decide

/-- **Example 25 (`\label{eee1}`, `FFAK.tex:874`)**: Over any semiring `Fq`, `example25Code Fq` on
`example25Network` induces the transfer matrix of `example25LMUC Fq`. -/
theorem example25Code_induces {Fq : Type*} [Semiring Fq] :
    (∀ a c : Fin 2,
      (example25Code Fq).inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC Fq).block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code Fq).inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC Fq).block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code Fq).inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC Fq).block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example25Code Fq).inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example25LMUC Fq).block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  have htr (i j : Fin example25Network.n) :
      (example25Code Fq).inducedTransferMatrix i j =
        ((example25Code ℕ).inducedTransferMatrix i j).map (Nat.castRingHom Fq) := by
    have hcode : (example25Code ℕ).map (Nat.castRingHom Fq) = example25Code Fq := by
      refine congrArg NetworkCode.mk ?_
      ext v a b
      exact Nat.cast_one
    rw [← hcode, NetworkCode.inducedTransferMatrix_map (Nat.castRingHom Fq)]
  rcases example25Code_induces_nat with ⟨h00, h01, h10, h11⟩
  refine ⟨fun a c ↦ ?_, fun a c ↦ ?_, fun a c ↦ ?_, fun a c ↦ ?_⟩
  · rw [congrFun (congrFun (htr (0 : Fin 2) (0 : Fin 2)) _) _, Matrix.map_apply, h00 a c]
    fin_cases a <;> fin_cases c <;>
      first | exact map_zero (Nat.castRingHom Fq) | exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (0 : Fin 2) (1 : Fin 2)) _) _, Matrix.map_apply, h01 a c]
    fin_cases a <;> fin_cases c <;>
      first | exact map_zero (Nat.castRingHom Fq) | exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (1 : Fin 2) (0 : Fin 2)) _) _, Matrix.map_apply, h10 a c]
    fin_cases a <;> fin_cases c <;>
      first | exact map_zero (Nat.castRingHom Fq) | exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (1 : Fin 2) (1 : Fin 2)) _) _, Matrix.map_apply, h11 a c]
    fin_cases a <;> fin_cases c <;>
      first | exact map_zero (Nat.castRingHom Fq) | exact map_one (Nat.castRingHom Fq)

/-! ### 3. Network Realization for Example 26 (`\label{eee2}`, Figure 5) -/

/-- Source map of the 13 edges of the network in Figure 5 (Example 26). -/
@[expose] def example26Src : Fin 13 → Fin 10 :=
  ![0, 1, 1, 2, 3, 4, 2, 3, 2, 4, 5, 6, 7]

/-- Target map of the 13 edges of the network in Figure 5 (Example 26). -/
@[expose] def example26Dst : Fin 13 → Fin 10 :=
  ![2, 3, 4, 5, 5, 5, 6, 6, 7, 7, 8, 9, 9]

/-- Topological level map for Figure 5 (Example 26). -/
@[expose] def example26TopOrder : Fin 10 → ℕ :=
  ![0, 0, 1, 1, 1, 2, 2, 2, 3, 3]

/-- **Example 26 (`\label{eee2}`, Figure 5)**: The multiple unicast network
inducing `example26LMUC`. -/
@[expose] def example26Network : MultipleUnicastNetwork (Fin 10) (Fin 13) where
  graph := ⟨example26Src, example26Dst⟩
  acyclic := isAcyclic_of_topOrder _ example26TopOrder (by decide)
  edges := List.finRange 13
  edges_nodup := List.nodup_finRange 13
  mem_edges := List.mem_finRange
  n := 2
  one_le_n := by decide
  S := ![0, 1]
  T := ![8, 9]
  sources_injective := by decide
  terminals_injective := by decide
  disjoint_sources_terminals := disjoint_range_of_ne (by decide)
  source_to_terminal_path i := by
    fin_cases i
    · exact ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8)))⟩
    · exact ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩
  source_no_incoming := by decide
  terminal_no_outgoing := by decide
  path_from_source v := by
    fin_cases v
    · exact ⟨0, ⟨.nil 0⟩⟩
    · exact ⟨1, ⟨.nil 1⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl (.nil 2)⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl (.nil 3)⟩⟩
    · exact ⟨1, ⟨.cons 2 (Finset.mem_univ _) rfl rfl (.nil 4)⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.nil 5))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 6 (Finset.mem_univ _) rfl rfl (.nil 6))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 8 (Finset.mem_univ _) rfl rfl (.nil 7))⟩⟩
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8)))⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩⟩
  path_to_terminal v := by
    fin_cases v
    · exact ⟨0, ⟨.cons 0 (Finset.mem_univ _) rfl rfl
        (.cons 3 (Finset.mem_univ _) rfl rfl (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8)))⟩⟩
    · exact ⟨1, ⟨.cons 1 (Finset.mem_univ _) rfl rfl
        (.cons 7 (Finset.mem_univ _) rfl rfl (.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9)))⟩⟩
    · exact ⟨0, ⟨.cons 3 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨0, ⟨.cons 4 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨0, ⟨.cons 5 (Finset.mem_univ _) rfl rfl
        (.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8))⟩⟩
    · exact ⟨0, ⟨.cons 10 (Finset.mem_univ _) rfl rfl (.nil 8)⟩⟩
    · exact ⟨1, ⟨.cons 11 (Finset.mem_univ _) rfl rfl (.nil 9)⟩⟩
    · exact ⟨1, ⟨.cons 12 (Finset.mem_univ _) rfl rfl (.nil 9)⟩⟩
    · exact ⟨0, ⟨.nil 8⟩⟩
    · exact ⟨1, ⟨.nil 9⟩⟩

/-- All-ones linear network code on `example26Network`. -/
@[expose] def example26Code (Fq : Type*) [One Fq] : NetworkCode example26Network Fq where
  localMatrix _ := fun _ _ ↦ 1

private theorem example26Code_induces_nat :
    (∀ a c : Fin 1,
      (example26Code ℕ).inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC ℕ).block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 1, ∀ c : Fin 2,
      (example26Code ℕ).inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC ℕ).block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 1,
      (example26Code ℕ).inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC ℕ).block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example26Code ℕ).inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC ℕ).block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  decide

/-- **Example 26 (`\label{eee2}`, `FFAK.tex:925`)**: Over any semiring `Fq`, `example26Code Fq` on
`example26Network` induces the transfer matrix of `example26LMUC Fq`. -/
theorem example26Code_induces {Fq : Type*} [Semiring Fq] :
    (∀ a c : Fin 1,
      (example26Code Fq).inducedTransferMatrix (0 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC Fq).block (0 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 1, ∀ c : Fin 2,
      (example26Code Fq).inducedTransferMatrix (0 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC Fq).block (0 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a : Fin 2, ∀ c : Fin 1,
      (example26Code Fq).inducedTransferMatrix (1 : Fin 2) (0 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC Fq).block (1 : Fin 2) (0 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) ∧
    (∀ a c : Fin 2,
      (example26Code Fq).inducedTransferMatrix (1 : Fin 2) (1 : Fin 2)
        (Fin.cast rfl a) (Fin.cast rfl c) =
        (example26LMUC Fq).block (1 : Fin 2) (1 : Fin 2) (Fin.cast rfl a) (Fin.cast rfl c)) := by
  have htr (i j : Fin example26Network.n) :
      (example26Code Fq).inducedTransferMatrix i j =
        ((example26Code ℕ).inducedTransferMatrix i j).map (Nat.castRingHom Fq) := by
    have hcode : (example26Code ℕ).map (Nat.castRingHom Fq) = example26Code Fq := by
      refine congrArg NetworkCode.mk ?_
      ext v a b
      exact Nat.cast_one
    rw [← hcode, NetworkCode.inducedTransferMatrix_map (Nat.castRingHom Fq)]
  rcases example26Code_induces_nat with ⟨h00, h01, h10, h11⟩
  refine ⟨fun a c ↦ ?_, fun a c ↦ ?_, fun a c ↦ ?_, fun a c ↦ ?_⟩
  · rw [congrFun (congrFun (htr (0 : Fin 2) (0 : Fin 2)) _) _, Matrix.map_apply, h00 a c]
    fin_cases a; fin_cases c; exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (0 : Fin 2) (1 : Fin 2)) _) _, Matrix.map_apply, h01 a c]
    fin_cases a; fin_cases c <;> exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (1 : Fin 2) (0 : Fin 2)) _) _, Matrix.map_apply, h10 a c]
    fin_cases c; fin_cases a <;> exact map_one (Nat.castRingHom Fq)
  · rw [congrFun (congrFun (htr (1 : Fin 2) (1 : Fin 2)) _) _, Matrix.map_apply, h11 a c]
    fin_cases a <;> fin_cases c <;>
      first | exact map_zero (Nat.castRingHom Fq) | exact map_one (Nat.castRingHom Fq)

end Papers.arxiv_2309_04431
