module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.HardnessDefs
public import Papers.arxiv_2308_07396.SufficientCond
public import PaperLib.Computability.Complexity.PairSubsetSum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subset Sum Hardness Gadget Topology, Encodings, and Networks

Defines the fallback non-degenerate network `unitK2RatNetwork`, the shared Section 4.2 gadget
topology (`SubsetSumGadget`) for `thm:rep_prop_hard` / `fig:rep_prop_hard`, the literal paper bound
network `mkLiteralPaperHardnessNetwork`, the repaired reduction network `mkSubsetSumRatNetwork` and
`subsetSumToRatNetwork`, and their explicit serialized token lists for polynomial-time reduction
proofs.

## Main declarations

- `Papers.arxiv_2308_07396.unitK2RatNetwork`,
  `Papers.arxiv_2308_07396.ratNetworkTokens_unitK2RatNetwork`,
  `Papers.arxiv_2308_07396.unitK2RatNetwork_not_mem_degenerateAlphaTreeLanguage`.
- `Papers.arxiv_2308_07396.SubsetSumGadget`: shared vertex/edge indices, `gadgetSrc`,
  `gadgetDst`, `gadgetB`, degree bounds, and incidence identities for the `fig:rep_prop_hard`
  gadget graph.
- `Papers.arxiv_2308_07396.mkLiteralPaperHardnessNetwork`: literal `Paper-Flows.tex:1439` gadget
  network.
- `Papers.arxiv_2308_07396.mkSubsetSumRatNetwork`,
  `Papers.arxiv_2308_07396.ratNetworkTokens_mkSubsetSumRatNetwork`,
  `Papers.arxiv_2308_07396.subsetSumToRatNetwork`: repaired reduction network and exact token
  serialization.

## Source correspondence

Section 4.2 (`sec:hardness`, `thm:rep_prop_hard`, `fig:rep_prop_hard`) of
`Paper-Flows.tex`.

## Formalization notes

None directly proved here (see `Papers.arxiv_2308_07396.HardnessGadget` for the formal disproof
on `mkLiteralPaperHardnessNetwork` and correctness proof on `mkSubsetSumRatNetwork`).
-/

public section

namespace Papers.arxiv_2308_07396

open Computability Matrix

/-! ### 1. Fallback Two-Vertex Network -/

/-- Canonical non-degenerate `K₂` rational network (`0 → 1`, unit elasticity, unbounded). -/
def unitK2RatNetwork : RatNetworkInput where
  numV := 2; numE := 1; src := fun _ ↦ 0; dst := fun _ ↦ 1
  noLoop := fun _ ↦ by decide
  antiSymm := fun _ _ _ ↦ Fin.ext (by omega)
  weaklyConnected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.rfl
    · exact (underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 1)) (by decide)).reachable
  b := fun _ ↦ 1; hb := fun _ ↦ by norm_num
  pLower := fun _ ↦ ⊥; pUpper := fun _ ↦ ⊤; hp := fun _ ↦ ratBoundLe_bot _
  fLower := fun _ ↦ ⊥; fUpper := fun _ ↦ ⊤; hf := fun _ ↦ ratBoundLe_bot _

theorem unitK2RatNetwork_def : unitK2RatNetwork.numV = 2 ∧ unitK2RatNetwork.numE = 1 :=
  ⟨rfl, rfl⟩

/-- Explicit serialized token list of `unitK2RatNetwork` for polynomial-time encoding proofs. -/
theorem ratNetworkTokens_unitK2RatNetwork :
    ratNetworkTokens unitK2RatNetwork =
      [2, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1,
       0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] := by
  have hq : ratTokens (1 : ℚ) = [0, 1, 1] := by rw [ratTokens_def]; norm_num
  have hE : (List.finRange unitK2RatNetwork.numE).flatMap (edgeTokens unitK2RatNetwork) =
      edgeTokens unitK2RatNetwork ⟨0, unitK2RatNetwork_def.2 ▸ by decide⟩ := by
    change ([⟨0, by decide⟩] : List (Fin unitK2RatNetwork.numE)).flatMap
      (edgeTokens unitK2RatNetwork) = _
    simp
  have hV : (List.finRange unitK2RatNetwork.numV).flatMap (vertexTokens unitK2RatNetwork) =
      vertexTokens unitK2RatNetwork ⟨0, unitK2RatNetwork_def.1 ▸ by decide⟩ ++
        vertexTokens unitK2RatNetwork ⟨1, unitK2RatNetwork_def.1 ▸ by decide⟩ := by
    change ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin unitK2RatNetwork.numV)).flatMap
      (vertexTokens unitK2RatNetwork) = _
    simp
  rw [ratNetworkTokens_def, hE, hV, edgeTokens_def, vertexTokens_def, vertexTokens_def]
  simp only [unitK2RatNetwork, hq, withBotRatTokens_bot, withTopRatTokens_top]
  rfl

/-- Every vertex in `unitK2RatNetwork` has degree at most `2`, so `unitK2RatNetwork` is never in
`degenerateAlphaTreeLanguage`. -/
theorem unitK2RatNetwork_not_mem_degenerateAlphaTreeLanguage :
    unitK2RatNetwork ∉ degenerateAlphaTreeLanguage := by
  rw [mem_degenerateAlphaTreeLanguage_iff]
  rintro ⟨F, f, hf, hF, hconf, hnot⟩
  have hdeg : ∀ v : Fin unitK2RatNetwork.numV,
      (underlyingSimpleGraph unitK2RatNetwork.toNetwork.src
        unitK2RatNetwork.toNetwork.dst).degree v ≤ 2 := fun v ↦ by
    have hlt := (underlyingSimpleGraph unitK2RatNetwork.toNetwork.src
      unitK2RatNetwork.toNetwork.dst).degree_lt_card_verts v
    have hnv : unitK2RatNetwork.numV = 2 := unitK2RatNetwork_def.1
    rw [Fintype.card_fin] at hlt; omega
  exact hnot (extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two
    unitK2RatNetwork.toNetwork hdeg hf hF hconf)

/-! ### 2. Shared Gadget Topology, Incidence, and Degree Bounds -/

namespace SubsetSumGadget

/-- Gadget central branching vertex `v`. -/
@[expose] def vV (n : ℕ) : Fin (n + 4) := ⟨0, by omega⟩
/-- Gadget auxiliary sink-adjacent vertex `w`. -/
@[expose] def vW (n : ℕ) : Fin (n + 4) := ⟨1, by omega⟩
/-- Gadget source vertex `s`. -/
@[expose] def vS (n : ℕ) : Fin (n + 4) := ⟨2, by omega⟩
/-- Gadget terminal vertex `t`. -/
@[expose] def vT (n : ℕ) : Fin (n + 4) := ⟨3, by omega⟩
/-- Gadget element vertex `v_i` corresponding to Subset Sum item `i`. -/
@[expose] def vI {n : ℕ} (i : Fin n) : Fin (n + 4) := ⟨i.1 + 4, by omega⟩

/-- Gadget edge `(v, w)`. -/
@[expose] def eVW (n : ℕ) : Fin (2 * n + 4) := ⟨0, by omega⟩
/-- Gadget edge `(w, t)`. -/
@[expose] def eWT (n : ℕ) : Fin (2 * n + 4) := ⟨1, by omega⟩
/-- Gadget edge `(s, v)`. -/
@[expose] def eSV (n : ℕ) : Fin (2 * n + 4) := ⟨2, by omega⟩
/-- Gadget edge `(s, w)`. -/
@[expose] def eSW (n : ℕ) : Fin (2 * n + 4) := ⟨3, by omega⟩
/-- Gadget edge `(v, v_i)`. -/
@[expose] def eVVi {n : ℕ} (i : Fin n) : Fin (2 * n + 4) := ⟨2 * i.1 + 4, by omega⟩
/-- Gadget edge `(v_i, t)`. -/
@[expose] def eViT {n : ℕ} (i : Fin n) : Fin (2 * n + 4) := ⟨(2 * i.1 + 1) + 4, by omega⟩

@[simp] theorem vV_val (n : ℕ) : (vV n).1 = 0 := rfl
@[simp] theorem vW_val (n : ℕ) : (vW n).1 = 1 := rfl
@[simp] theorem vS_val (n : ℕ) : (vS n).1 = 2 := rfl
@[simp] theorem vT_val (n : ℕ) : (vT n).1 = 3 := rfl
@[simp] theorem vI_val {n : ℕ} (i : Fin n) : (vI i).1 = i.1 + 4 := rfl
@[simp] theorem eVW_val (n : ℕ) : (eVW n).1 = 0 := rfl
@[simp] theorem eWT_val (n : ℕ) : (eWT n).1 = 1 := rfl
@[simp] theorem eSV_val (n : ℕ) : (eSV n).1 = 2 := rfl
@[simp] theorem eSW_val (n : ℕ) : (eSW n).1 = 3 := rfl
@[simp] theorem eVVi_val {n : ℕ} (i : Fin n) : (eVVi i).1 = 2 * i.1 + 4 := rfl
@[simp] theorem eViT_val {n : ℕ} (i : Fin n) : (eViT i).1 = (2 * i.1 + 1) + 4 := rfl

/-- Directed source endpoint map for the Section 4.2 Subset Sum gadget. -/
def gadgetSrc (n : ℕ) (e : Fin (2 * n + 4)) : Fin (n + 4) :=
  match he : e.1 with
  | 0 => vV n | 1 => vW n | 2 | 3 => vS n
  | k + 4 => if k % 2 = 0 then vV n else ⟨k / 2 + 4, by have := e.isLt; omega⟩

/-- Directed target endpoint map for the Section 4.2 Subset Sum gadget. -/
def gadgetDst (n : ℕ) (e : Fin (2 * n + 4)) : Fin (n + 4) :=
  match he : e.1 with
  | 0 | 3 => vW n | 1 => vT n | 2 => vV n
  | k + 4 => if k % 2 = 0 then ⟨k / 2 + 4, by have := e.isLt; omega⟩ else vT n

theorem edge_cases {n : ℕ} (e : Fin (2 * n + 4)) :
    e = eVW n ∨ e = eWT n ∨ e = eSV n ∨ e = eSW n ∨
      (∃ i : Fin n, e = eVVi i) ∨ (∃ i : Fin n, e = eViT i) := by
  match h : e.1 with
  | 0 => exact Or.inl (Fin.ext h)
  | 1 => exact Or.inr (Or.inl (Fin.ext h))
  | 2 => exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  | k + 4 =>
    have hk : k < 2 * n := by have := e.isLt; omega
    by_cases he : k % 2 = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨⟨k / 2, by omega⟩, Fin.ext (by simp; omega)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨⟨k / 2, by omega⟩, Fin.ext (by simp; omega)⟩))))

@[simp] theorem gadgetSrc_eVW (n : ℕ) : gadgetSrc n (eVW n) = vV n := by simp [gadgetSrc]
@[simp] theorem gadgetDst_eVW (n : ℕ) : gadgetDst n (eVW n) = vW n := by simp [gadgetDst]
@[simp] theorem gadgetSrc_eWT (n : ℕ) : gadgetSrc n (eWT n) = vW n := by simp [gadgetSrc]
@[simp] theorem gadgetDst_eWT (n : ℕ) : gadgetDst n (eWT n) = vT n := by simp [gadgetDst]
@[simp] theorem gadgetSrc_eSV (n : ℕ) : gadgetSrc n (eSV n) = vS n := by simp [gadgetSrc]
@[simp] theorem gadgetDst_eSV (n : ℕ) : gadgetDst n (eSV n) = vV n := by simp [gadgetDst]
@[simp] theorem gadgetSrc_eSW (n : ℕ) : gadgetSrc n (eSW n) = vS n := by simp [gadgetSrc]
@[simp] theorem gadgetDst_eSW (n : ℕ) : gadgetDst n (eSW n) = vW n := by simp [gadgetDst]
@[simp] theorem gadgetSrc_eVVi {n : ℕ} (i : Fin n) : gadgetSrc n (eVVi i) = vV n := by
  simp [gadgetSrc, eVVi]
@[simp] theorem gadgetDst_eVVi {n : ℕ} (i : Fin n) : gadgetDst n (eVVi i) = vI i := by
  simp [gadgetDst, eVVi, vI]
@[simp] theorem gadgetSrc_eViT {n : ℕ} (i : Fin n) : gadgetSrc n (eViT i) = vI i := by
  simp [gadgetSrc, eViT, vI, Fin.ext_iff]; omega
@[simp] theorem gadgetDst_eViT {n : ℕ} (i : Fin n) : gadgetDst n (eViT i) = vT n := by
  simp [gadgetDst, eViT]

theorem eVVi_injective (n : ℕ) : Function.Injective (@eVVi n) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem vI_injective (n : ℕ) : Function.Injective (@vI n) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

theorem gadget_noLoop (n : ℕ) (e : Fin (2 * n + 4)) : gadgetSrc n e ≠ gadgetDst n e := by
  rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [Fin.ext_iff]

private def edgeKey (n : ℕ) (e : Fin (2 * n + 4)) : ℕ × ℕ :=
  (min (gadgetSrc n e).1 (gadgetDst n e).1, max (gadgetSrc n e).1 (gadgetDst n e).1)

private lemma edgeKey_eval {n : ℕ} (e : Fin (2 * n + 4)) :
    edgeKey n e =
      match e.1 with
      | 0 => (0, 1) | 1 => (1, 3) | 2 => (0, 2) | 3 => (1, 2)
      | k + 4 => if k % 2 = 0 then (0, k / 2 + 4) else (3, k / 2 + 4) := by
  rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [edgeKey]
  simp [show (2 * i.1 + 1) / 2 = i.1 by omega]

theorem gadget_antiSymm (n : ℕ) (e₁ e₂ : Fin (2 * n + 4))
    (h : (gadgetSrc n e₁ = gadgetSrc n e₂ ∧ gadgetDst n e₁ = gadgetDst n e₂) ∨
         (gadgetSrc n e₁ = gadgetDst n e₂ ∧ gadgetDst n e₁ = gadgetSrc n e₂)) :
    e₁ = e₂ := by
  have hk : edgeKey n e₁ = edgeKey n e₂ := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [edgeKey, h1, h2]
    · simp only [edgeKey, h1, h2, min_comm, max_comm]
  rw [edgeKey_eval, edgeKey_eval] at hk
  rcases edge_cases e₁ with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases edge_cases e₂ with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp at hk <;> first | rfl | exact Fin.ext (by simp; omega)

theorem gadget_weaklyConnected (n : ℕ) :
    (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨vV n, fun u ↦ ?_⟩
  have h01 : (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).Adj (vV n) (vW n) :=
    ⟨by simp [Fin.ext_iff], eVW n, Or.inl ⟨rfl, rfl⟩⟩
  have h13 : (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).Adj (vW n) (vT n) :=
    ⟨by simp [Fin.ext_iff], eWT n, Or.inl ⟨rfl, rfl⟩⟩
  have h02 : (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).Adj (vV n) (vS n) :=
    ⟨by simp [Fin.ext_iff], eSV n, Or.inr ⟨rfl, rfl⟩⟩
  match hu : u.1 with
  | 0 => rw [show u = vV n from Fin.ext hu]
  | 1 => rw [show u = vW n from Fin.ext hu]; exact h01.reachable
  | 2 => rw [show u = vS n from Fin.ext hu]; exact h02.reachable
  | 3 => rw [show u = vT n from Fin.ext hu]; exact h01.reachable.trans h13.reachable
  | k + 4 =>
    let i : Fin n := ⟨k, by have := u.isLt; omega⟩
    rw [show u = vI i from Fin.ext hu]
    exact SimpleGraph.Adj.reachable ⟨by simp [Fin.ext_iff], eVVi i, Or.inl ⟨by simp, by simp⟩⟩

/-- Rational edge elasticities for the Section 4.2 Subset Sum gadget. -/
def gadgetB (xs : List ℕ) (β : ℕ) (e : Fin (2 * xs.length + 4)) : ℚ :=
  match he : e.1 with
  | 0 | 1 | 3 => 1 | 2 => (β : ℚ)
  | k + 4 => ((2 * xs[k / 2]'(by have := e.isLt; omega) : ℕ) : ℚ)

@[simp] theorem gadgetB_eVW (xs : List ℕ) (β : ℕ) : gadgetB xs β (eVW xs.length) = 1 := by
  simp [gadgetB]
@[simp] theorem gadgetB_eWT (xs : List ℕ) (β : ℕ) : gadgetB xs β (eWT xs.length) = 1 := by
  simp [gadgetB]
@[simp] theorem gadgetB_eSV (xs : List ℕ) (β : ℕ) :
    gadgetB xs β (eSV xs.length) = (β : ℚ) := by simp [gadgetB]
@[simp] theorem gadgetB_eSW (xs : List ℕ) (β : ℕ) : gadgetB xs β (eSW xs.length) = 1 := by
  simp [gadgetB]
@[simp] theorem gadgetB_eVVi (xs : List ℕ) (β : ℕ) (i : Fin xs.length) :
    gadgetB xs β (eVVi i) = ((2 * xs[i] : ℕ) : ℚ) := by simp [gadgetB, eVVi]
@[simp] theorem gadgetB_eViT (xs : List ℕ) (β : ℕ) (i : Fin xs.length) :
    gadgetB xs β (eViT i) = ((2 * xs[i] : ℕ) : ℚ) := by
  simp [gadgetB, eViT, show (2 * i.1 + 1) / 2 = i.1 by omega]

theorem gadgetB_pos (xs : List ℕ) (β : ℕ) (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β)
    (e : Fin (2 * xs.length + 4)) : 0 < gadgetB xs β e := by
  rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  · omega
  · have := hxs _ (List.getElem_mem i.isLt); omega
  · have := hxs _ (List.getElem_mem i.isLt); omega

/-- Constructs a rational network input on the Section 4.2 Subset Sum gadget from vertex and edge
bounds `(pL, pU)` and `(fL, fU)`. -/
@[expose] def mkGadgetNetwork (xs : List ℕ) (β : ℕ) (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β)
    (pL : Fin (xs.length + 4) → WithBot ℚ) (pU : Fin (xs.length + 4) → WithTop ℚ)
    (hp : ∀ v, ratBoundLe (pL v) (pU v))
    (fL : Fin (2 * xs.length + 4) → WithBot ℚ) (fU : Fin (2 * xs.length + 4) → WithTop ℚ)
    (hf : ∀ e, ratBoundLe (fL e) (fU e)) : RatNetworkInput where
  numV := xs.length + 4; numE := 2 * xs.length + 4
  src := gadgetSrc xs.length; dst := gadgetDst xs.length
  noLoop := gadget_noLoop xs.length; antiSymm := gadget_antiSymm xs.length
  weaklyConnected := gadget_weaklyConnected xs.length
  b := gadgetB xs β; hb := gadgetB_pos xs β hxs hβ
  pLower := pL; pUpper := pU; hp := hp; fLower := fL; fUpper := fU; hf := hf

private lemma degree_le_two_of_nb_sub {n : ℕ} {u : Fin (n + 4)} (a b : Fin (n + 4))
    (hsub : ∀ w, (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).Adj u w → w = a ∨ w = b) :
    (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).degree u ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (t := {a, b}) fun w hw ↦ ?_).trans Finset.card_le_two
  simpa using hsub w ((SimpleGraph.mem_neighborFinset ..).mp hw)

theorem degree_vI_le_two {n : ℕ} (i : Fin n) :
    (underlyingSimpleGraph (gadgetSrc n) (gadgetDst n)).degree (vI i) ≤ 2 := by
  refine degree_le_two_of_nb_sub (vV n) (vT n) fun w ⟨_, e, h⟩ ↦ ?_
  rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext_iff] at h1 h2 <;>
    first | exact Or.inl (Fin.ext h1.symm) | exact Or.inr (Fin.ext h2.symm)

theorem degree_vV_zero_le_two :
    (underlyingSimpleGraph (gadgetSrc 0) (gadgetDst 0)).degree (vV 0) ≤ 2 := by
  refine degree_le_two_of_nb_sub (vW 0) (vS 0) fun w ⟨_, e, h⟩ ↦ ?_
  rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, _⟩ | ⟨j, _⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext_iff] at h1 h2
    exact Or.inl (Fin.ext h2.symm)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext_iff] at h1 h2
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext_iff] at h1 h2
    exact Or.inr (Fin.ext h1.symm)
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext_iff] at h1 h2
  · exact Fin.elim0 j
  · exact Fin.elim0 j

theorem neg_incidence_vI {n : ℕ} {G : Network (Fin (n + 4)) (Fin (2 * n + 4))}
    (hsrc : G.src = gadgetSrc n) (hdst : G.dst = gadgetDst n)
    (f : Fin (2 * n + 4) → ℝ) (i : Fin n) :
    -(G.incidenceMatrix *ᵥ f) (vI i) = f (eViT i) - f (eVVi i) := by
  have h1 : G.deltaOut (vI i) = {eViT i} := by
    ext e; rw [G.mem_deltaOut, Finset.mem_singleton, hsrc]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h; exact Fin.ext (by simp; omega)
  have h2 : G.deltaIn (vI i) = {eVVi i} := by
    ext e; rw [G.mem_deltaIn, Finset.mem_singleton, hdst]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h; exact Fin.ext (by simp; omega)
  rw [← Pi.neg_apply, G.neg_incidenceMatrix_mulVec_apply, h1, h2, Finset.sum_singleton,
    Finset.sum_singleton]

theorem neg_incidence_vW {n : ℕ} {G : Network (Fin (n + 4)) (Fin (2 * n + 4))}
    (hsrc : G.src = gadgetSrc n) (hdst : G.dst = gadgetDst n) (f : Fin (2 * n + 4) → ℝ) :
    -(G.incidenceMatrix *ᵥ f) (vW n) = f (eWT n) - (f (eVW n) + f (eSW n)) := by
  have h1 : G.deltaOut (vW n) = {eWT n} := by
    ext e; rw [G.mem_deltaOut, Finset.mem_singleton, hsrc]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h; rfl
  have h2 : G.deltaIn (vW n) = {eVW n, eSW n} := by
    ext e; rw [G.mem_deltaIn, Finset.mem_insert, Finset.mem_singleton, hdst]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> rfl⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [← Pi.neg_apply, G.neg_incidenceMatrix_mulVec_apply, h1, h2, Finset.sum_singleton,
    Finset.sum_pair (by simp [Fin.ext_iff])]

theorem neg_incidence_vV {n : ℕ} {G : Network (Fin (n + 4)) (Fin (2 * n + 4))}
    (hsrc : G.src = gadgetSrc n) (hdst : G.dst = gadgetDst n) (f : Fin (2 * n + 4) → ℝ) :
    -(G.incidenceMatrix *ᵥ f) (vV n) =
      f (eVW n) + (∑ i : Fin n, f (eVVi i)) - f (eSV n) := by
  have h1 : G.deltaOut (vV n) = insert (eVW n) (Finset.univ.image eVVi) := by
    ext e; rw [G.mem_deltaOut, Finset.mem_insert, Finset.mem_image, hsrc]
    refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨j, _, rfl⟩) <;> simp⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h <;>
      first | exact Or.inl rfl | exact Or.inr ⟨_, Finset.mem_univ _, rfl⟩
  have h2 : G.deltaIn (vV n) = {eSV n} := by
    ext e; rw [G.mem_deltaIn, Finset.mem_singleton, hdst]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    rcases edge_cases e with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp [Fin.ext_iff] at h; rfl
  have hnot : eVW n ∉ Finset.univ.image (@eVVi n) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; exact absurd (congrArg Fin.val hi) (by simp)
  rw [← Pi.neg_apply, G.neg_incidenceMatrix_mulVec_apply, h1, h2, Finset.sum_insert hnot,
    Finset.sum_image (fun a _ b _ h ↦ eVVi_injective n h), Finset.sum_singleton]

end SubsetSumGadget

open SubsetSumGadget

/-! ### 3. Literal Paper Network and Repaired Reduction Network -/

/-- Literal Section 4.2 (`Paper-Flows.tex:1439`) hardness gadget network for `(xs, β)` with edge
upper bounds `1` on dashed edges (`f⁻ = -∞`), vertex bounds `(-β, β)` at `v`, `(0, ∞)` at `w`
and `v_i`, and `(-∞, ∞)` elsewhere. -/
@[expose] def mkLiteralPaperHardnessNetwork (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) : RatNetworkInput :=
  mkGadgetNetwork xs β hxs hβ
    (fun v ↦ match v.1 with
      | 0 => ((-(β : ℚ) : ℚ) : WithBot ℚ) | 1 | _ + 4 => ((0 : ℚ) : WithBot ℚ) | _ => ⊥)
    (fun v ↦ match v.1 with | 0 => ((β : ℚ) : WithTop ℚ) | _ => ⊤)
    (fun v ↦ by
      match v.1 with
      | 0 => simp only [ratBoundLe_coe_coe]; have : (0 : ℚ) ≤ β := Nat.cast_nonneg β; linarith
      | 1 | 2 | 3 | _ + 4 => simp)
    (fun _ ↦ ⊥)
    (fun e ↦ match e.1 with
      | 0 => ((1 : ℚ) : WithTop ℚ)
      | k + 4 => if k % 2 = 0 then ((1 : ℚ) : WithTop ℚ) else ⊤
      | _ => ⊤)
    (fun _ ↦ ratBoundLe_bot _)

theorem mkLiteralPaperHardnessNetwork_toNetwork_fLower (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (e : Fin (2 * xs.length + 4)) :
    (mkLiteralPaperHardnessNetwork xs β hxs hβ).toNetwork.fLower e = ⊥ := rfl

theorem mkLiteralPaperHardnessNetwork_toNetwork_fUpper (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (e : Fin (2 * xs.length + 4)) :
    (mkLiteralPaperHardnessNetwork xs β hxs hβ).toNetwork.fUpper e = match e.1 with
      | 0 => ((1 : ℝ) : WithTop ℝ)
      | k + 4 => if k % 2 = 0 then ((1 : ℝ) : WithTop ℝ) else ⊤
      | _ => ⊤ := by
  refine (RatNetworkInput.toNetwork_fUpper (mkLiteralPaperHardnessNetwork xs β hxs hβ) e).trans
    ?_
  dsimp [mkLiteralPaperHardnessNetwork, mkGadgetNetwork]
  rcases e with ⟨_ | _ | _ | _ | k, he⟩ <;> dsimp only
  · rw [← WithTop.coe_one, castWithTopRat_coe, Rat.cast_one, WithTop.coe_one]
  · rw [castWithTopRat_top]
  · rw [castWithTopRat_top]
  · rw [castWithTopRat_top]
  · by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rw [← WithTop.coe_one, castWithTopRat_coe, Rat.cast_one, WithTop.coe_one]
    · simp only [hk, ↓reduceIte, castWithTopRat_top]

theorem mkLiteralPaperHardnessNetwork_toNetwork_pLower (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (v : Fin (xs.length + 4)) :
    (mkLiteralPaperHardnessNetwork xs β hxs hβ).toNetwork.pLower v = match v.1 with
      | 0 => ((-(β : ℝ) : ℝ) : WithBot ℝ) | 1 | _ + 4 => ((0 : ℝ) : WithBot ℝ) | _ => ⊥ := by
  refine (RatNetworkInput.toNetwork_pLower (mkLiteralPaperHardnessNetwork xs β hxs hβ) v).trans
    ?_
  dsimp [mkLiteralPaperHardnessNetwork, mkGadgetNetwork]
  rcases v with ⟨_ | _ | _ | _ | k, hv⟩ <;> dsimp only
  · rw [castWithBotRat_coe, Rat.cast_neg, Rat.cast_natCast]
  · rw [← WithBot.coe_zero, castWithBotRat_coe, Rat.cast_zero, WithBot.coe_zero]
  · rw [castWithBotRat_bot]
  · rw [castWithBotRat_bot]
  · rw [← WithBot.coe_zero, castWithBotRat_coe, Rat.cast_zero, WithBot.coe_zero]

theorem mkLiteralPaperHardnessNetwork_toNetwork_pUpper (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (v : Fin (xs.length + 4)) :
    (mkLiteralPaperHardnessNetwork xs β hxs hβ).toNetwork.pUpper v =
      match v.1 with | 0 => ((β : ℝ) : WithTop ℝ) | _ => ⊤ := by
  refine (RatNetworkInput.toNetwork_pUpper (mkLiteralPaperHardnessNetwork xs β hxs hβ) v).trans
    ?_
  dsimp [mkLiteralPaperHardnessNetwork, mkGadgetNetwork]
  rcases v with ⟨_ | k, hv⟩
  · change castWithTopRat ((β : ℚ) : WithTop ℚ) = ((β : ℝ) : WithTop ℝ)
    rw [castWithTopRat_coe, Rat.cast_natCast]
  · change castWithTopRat ⊤ = ⊤
    rw [castWithTopRat_top]

/-- Repaired polynomial-time Subset Sum reduction gadget (`[0, ∞)` on dashed edges `{eVW, eVVi}`
and dashed vertices `{v, w, v_i}`, `(-∞, ∞)` elsewhere). -/
@[expose] def mkSubsetSumRatNetwork (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) : RatNetworkInput :=
  mkGadgetNetwork xs β hxs hβ
    (fun v ↦ match v.1 with | 0 | 1 | _ + 4 => ((0 : ℚ) : WithBot ℚ) | _ => ⊥)
    (fun _ ↦ ⊤) (fun _ ↦ ratBoundLe_top _)
    (fun e ↦ match e.1 with
      | 0 => ((0 : ℚ) : WithBot ℚ)
      | k + 4 => if k % 2 = 0 then ((0 : ℚ) : WithBot ℚ) else ⊥
      | _ => ⊥)
    (fun _ ↦ ⊤) (fun _ ↦ ratBoundLe_top _)

theorem mkSubsetSumRatNetwork_toNetwork_fLower (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (e : Fin (2 * xs.length + 4)) :
    (mkSubsetSumRatNetwork xs β hxs hβ).toNetwork.fLower e =
      match e.1 with
      | 0 => ((0 : ℝ) : WithBot ℝ)
      | k + 4 => if k % 2 = 0 then ((0 : ℝ) : WithBot ℝ) else ⊥
      | _ => ⊥ := by
  refine (RatNetworkInput.toNetwork_fLower (mkSubsetSumRatNetwork xs β hxs hβ) e).trans ?_
  dsimp [mkSubsetSumRatNetwork, mkGadgetNetwork]
  match e.1 with
  | 0 => rw [← WithBot.coe_zero, castWithBotRat_coe, Rat.cast_zero, WithBot.coe_zero]
  | 1 | 2 | 3 => rfl
  | k + 4 => by_cases hk : k % 2 = 0 <;> simp [hk, ← WithBot.coe_zero, Rat.cast_zero]

theorem mkSubsetSumRatNetwork_toNetwork_pLower (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) (v : Fin (xs.length + 4)) :
    (mkSubsetSumRatNetwork xs β hxs hβ).toNetwork.pLower v =
      match v.1 with | 0 | 1 | _ + 4 => ((0 : ℝ) : WithBot ℝ) | _ => ⊥ := by
  refine (RatNetworkInput.toNetwork_pLower (mkSubsetSumRatNetwork xs β hxs hβ) v).trans ?_
  dsimp [mkSubsetSumRatNetwork, mkGadgetNetwork]
  match v.1 with
  | 0 | 1 | _ + 4 => rw [← WithBot.coe_zero, castWithBotRat_coe, Rat.cast_zero, WithBot.coe_zero]
  | 2 | 3 => rfl

private lemma finRange_four_add_flatMap {α : Type*} (n : ℕ) (f : Fin (n + 4) → List α) :
    (List.finRange (n + 4)).flatMap f =
      f ⟨0, by omega⟩ ++ f ⟨1, by omega⟩ ++ f ⟨2, by omega⟩ ++ f ⟨3, by omega⟩ ++
        (List.finRange n).flatMap fun i ↦ f ⟨i.1 + 4, by omega⟩ := by
  have h1 : ∀ m (g : Fin (m + 1) → List α), (List.finRange (m + 1)).flatMap g =
      g 0 ++ (List.finRange m).flatMap fun i ↦ g i.succ := fun m g ↦ by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  change (List.finRange ((n + 3) + 1)).flatMap f = _
  rw [h1 (n + 3) f, h1 (n + 2) _, h1 (n + 1) _, h1 n _]; simp only [List.append_assoc]; rfl

private lemma finRange_two_mul_flatMap_aux {α : Type*} {m : ℕ} (f : Fin (2 * m) → List α)
    (k : ℕ) (hk : k ≤ m) :
    (List.finRange (2 * k)).flatMap (fun i ↦ f ⟨i.1, by omega⟩) =
      (List.range k).flatMap fun i ↦
        if hi : 2 * i + 1 < 2 * m then f ⟨2 * i, by omega⟩ ++ f ⟨2 * i + 1, hi⟩ else [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlast : ∀ t (g : Fin (t + 1) → List α), (List.finRange (t + 1)).flatMap g =
        (List.finRange t).flatMap (fun i ↦ g i.castSucc) ++ g (Fin.last t) := fun t g ↦ by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    change (List.finRange ((2 * k + 1) + 1)).flatMap (fun i ↦ f ⟨i.1, by omega⟩) = _
    rw [hlast (2 * k + 1) _, hlast (2 * k) _, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, dite_eq_left (by omega : 2 * k + 1 < 2 * m)]
    change (List.finRange (2 * k)).flatMap (fun i ↦ f ⟨i.1, by omega⟩) ++
      f ⟨2 * k, by omega⟩ ++ f ⟨2 * k + 1, by omega⟩ = _
    rw [ih (by omega), List.append_assoc]

private lemma finRange_flatMap_const {α : Type*} (k : ℕ) (x : List α) :
    (List.finRange k).flatMap (fun _ ↦ x) = (List.range k).flatMap (fun _ ↦ x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    exact congrArg (x ++ ·) ih

/-- Explicit serialized token list of `mkSubsetSumRatNetwork xs β hxs hβ`. -/
theorem ratNetworkTokens_mkSubsetSumRatNetwork (xs : List ℕ) (β : ℕ)
    (hxs : ∀ a ∈ xs, 1 ≤ a) (hβ : 1 ≤ β) :
    ratNetworkTokens (mkSubsetSumRatNetwork xs β hxs hβ) =
      [xs.length + 4, 2 * xs.length + 4] ++
      [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
      [1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
      [2, 0, 0, β, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
      [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
      ((List.range xs.length).flatMap fun i ↦
        [0, 4 + i, 0, 2 * xs.getD i 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
        [4 + i, 3, 0, 2 * xs.getD i 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]) ++
      [1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1,
       0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
      ((List.range xs.length).flatMap fun _ ↦ [1, 0, 0, 1, 0, 0, 0, 1]) := by
  let G := mkSubsetSumRatNetwork xs β hxs hβ
  have hq_nat : ∀ k : ℕ, ratTokens (k : ℚ) = [0, k, 1] := fun k ↦ by
    rw [ratTokens_def]; simp [not_lt_of_ge (Nat.cast_nonneg k)]
  have hq1 : ratTokens (1 : ℚ) = [0, 1, 1] := by simpa using hq_nat 1
  have hb0 : withBotRatTokens ((0 : ℚ) : WithBot ℚ) = [1, 0, 0, 1] := by
    have := hq_nat 0; simp only [Nat.cast_zero] at this
    rw [withBotRatTokens_coe, this]
  let eTok : Fin (2 * xs.length + 4) → List ℕ := edgeTokens G
  let vTok : Fin (xs.length + 4) → List ℕ := vertexTokens G
  have hE0 : eTok (eVW xs.length) = [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1] := by
    simp [eTok, edgeTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork, hq1,
      show withBotRatTokens (0 : WithBot ℚ) = [1, 0, 0, 1] from hb0]
  have hE1 : eTok (eWT xs.length) = [1, 3, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] := by
    simp [eTok, edgeTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork, hq1]
  have hE2 : eTok (eSV xs.length) = [2, 0, 0, β, 1, 0, 0, 0, 1, 0, 0, 0, 1] := by
    simp [eTok, edgeTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork, hq_nat]
  have hE3 : eTok (eSW xs.length) = [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1] := by
    simp [eTok, edgeTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork, hq1]
  have hE_flat : (List.finRange G.numE).flatMap (edgeTokens G) =
      eTok (eVW xs.length) ++ eTok (eWT xs.length) ++ eTok (eSV xs.length) ++
        eTok (eSW xs.length) ++
        ((List.range xs.length).flatMap fun i ↦
          [0, 4 + i, 0, 2 * xs.getD i 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] ++
          [4 + i, 3, 0, 2 * xs.getD i 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]) := by
    rw [show (List.finRange G.numE).flatMap (edgeTokens G) =
      (List.finRange (2 * xs.length + 4)).flatMap eTok from rfl,
      finRange_four_add_flatMap (2 * xs.length) eTok]
    have hm := finRange_two_mul_flatMap_aux (fun i : Fin (2 * xs.length) ↦
      eTok ⟨i.1 + 4, by omega⟩) xs.length le_rfl
    dsimp only at hm
    congr 1
    rw [show (List.finRange (2 * xs.length)).flatMap (fun i ↦ eTok ⟨i.1 + 4, by omega⟩) =
      (List.finRange (2 * xs.length)).flatMap (fun i ↦
        (fun j : Fin (2 * xs.length) ↦ eTok ⟨j.1 + 4, by omega⟩) ⟨i.1, i.isLt⟩) from rfl, hm]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    rw [dite_eq_left (by omega : 2 * i + 1 < 2 * xs.length)]
    let fi : Fin xs.length := ⟨i, hi'⟩
    have h2x : (gadgetB xs β (eVVi fi) : ℚ) = ((2 * xs.getD i 0 : ℕ) : ℚ) := by
      rw [gadgetB_eVVi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    have h2x' : (gadgetB xs β (eViT fi) : ℚ) = ((2 * xs.getD i 0 : ℕ) : ℚ) := by
      rw [gadgetB_eViT, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
    have hfl1 : G.fLower (eVVi fi) = ((0 : ℚ) : WithBot ℚ) := by
      simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork, eVVi]
    have hfl2 : G.fLower (eViT fi) = ⊥ := by
      simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork, eViT]
    change eTok (eVVi fi) ++ eTok (eViT fi) = _
    have ht1 : eTok (eVVi fi) = [0, 4 + i, 0, 2 * xs.getD i 0, 1, 1, 0, 0, 1, 0, 0, 0, 1] := by
      have hs : (G.src (eVVi fi)).1 = 0 := by simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork]
      have hd : (G.dst (eVVi fi)).1 = 4 + i := by
        simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork, fi]; omega
      have hb_eq : ratTokens (G.b (eVVi fi)) = [0, 2 * xs.getD i 0, 1] := by
        change ratTokens (gadgetB xs β (eVVi fi)) = _; rw [h2x, hq_nat]
      have hl_eq : withBotRatTokens (G.fLower (eVVi fi)) = [1, 0, 0, 1] := by rw [hfl1, hb0]
      have hu_eq : withTopRatTokens (G.fUpper (eVVi fi)) = [0, 0, 0, 1] := rfl
      exact (edgeTokens_def G (eVVi fi)).trans (by rw [hs, hd, hb_eq, hl_eq, hu_eq]; rfl)
    have ht2 : eTok (eViT fi) = [4 + i, 3, 0, 2 * xs.getD i 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] := by
      have hs : (G.src (eViT fi)).1 = 4 + i := by
        simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork, fi]; omega
      have hd : (G.dst (eViT fi)).1 = 3 := by simp [G, mkSubsetSumRatNetwork, mkGadgetNetwork]
      have hb_eq : ratTokens (G.b (eViT fi)) = [0, 2 * xs.getD i 0, 1] := by
        change ratTokens (gadgetB xs β (eViT fi)) = _; rw [h2x', hq_nat]
      have hl_eq : withBotRatTokens (G.fLower (eViT fi)) = [0, 0, 0, 1] := by
        rw [hfl2, withBotRatTokens_bot]
      have hu_eq : withTopRatTokens (G.fUpper (eViT fi)) = [0, 0, 0, 1] := rfl
      exact (edgeTokens_def G (eViT fi)).trans (by rw [hs, hd, hb_eq, hl_eq, hu_eq]; rfl)
    rw [ht1, ht2]
  have hV_flat : (List.finRange G.numV).flatMap (vertexTokens G) =
      [1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1,
       0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] ++
      ((List.range xs.length).flatMap fun _ ↦ [1, 0, 0, 1, 0, 0, 0, 1]) := by
    rw [show (List.finRange G.numV).flatMap (vertexTokens G) =
      (List.finRange (xs.length + 4)).flatMap vTok from rfl,
      finRange_four_add_flatMap xs.length vTok]
    have hvi : (List.finRange xs.length).flatMap (fun i ↦ vTok ⟨i.1 + 4, by omega⟩) =
        (List.range xs.length).flatMap fun _ ↦ [1, 0, 0, 1, 0, 0, 0, 1] := by
      rw [List.flatMap_congr (g := fun _ ↦ [1, 0, 0, 1, 0, 0, 0, 1]) fun i _ ↦ by
        simp [vTok, vertexTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork,
          show withBotRatTokens (0 : WithBot ℚ) = [1, 0, 0, 1] from hb0]]
      exact finRange_flatMap_const xs.length _
    simp only [vTok, vertexTokens_def, G, mkSubsetSumRatNetwork, mkGadgetNetwork,
      withBotRatTokens_bot, withTopRatTokens_top] at hvi ⊢
    rw [hvi, hb0]
    simp only [List.cons_append, List.nil_append]
  rw [ratNetworkTokens_def, hE_flat, hV_flat, hE0, hE1, hE2, hE3]
  rw [show (mkSubsetSumRatNetwork xs β hxs hβ).numV = xs.length + 4 from rfl,
    show (mkSubsetSumRatNetwork xs β hxs hβ).numE = 2 * xs.length + 4 from rfl]
  simp only [List.append_assoc]

/-- Polynomial-time many-one reduction mapping `I : SubsetSumPairInstance` to
`mkSubsetSumRatNetwork` when `I` satisfies the positivity shape condition, and to
`unitK2RatNetwork` otherwise. -/
def subsetSumToRatNetwork (I : SubsetSumPairInstance) : RatNetworkInput :=
  if h : 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 then
    mkSubsetSumRatNetwork I.1 I.2 h.2.1 h.2.2
  else
    unitK2RatNetwork

theorem subsetSumToRatNetwork_def (I : SubsetSumPairInstance) :
    subsetSumToRatNetwork I =
      if h : 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2 then
        mkSubsetSumRatNetwork I.1 I.2 h.2.1 h.2.2
      else
        unitK2RatNetwork := by rfl

theorem subsetSumToRatNetwork_of_pos {I : SubsetSumPairInstance}
    (h : 1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2) :
    subsetSumToRatNetwork I = mkSubsetSumRatNetwork I.1 I.2 h.2.1 h.2.2 := dite_eq_left h

theorem subsetSumToRatNetwork_of_not_pos {I : SubsetSumPairInstance}
    (h : ¬ (1 ≤ I.1.length ∧ (∀ a ∈ I.1, 1 ≤ a) ∧ 1 ≤ I.2)) :
    subsetSumToRatNetwork I = unitK2RatNetwork := dite_eq_right h

end Papers.arxiv_2308_07396

end
