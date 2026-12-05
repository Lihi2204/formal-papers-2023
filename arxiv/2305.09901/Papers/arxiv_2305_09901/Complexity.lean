module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import Papers.arxiv_2305_09901.ComplexityVerifier

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of Bilinear Polynomial Zonotope Optimization and Halfspace Checking

Formalizes the Karp reductions and $\mathrm{NP}$-hardness / $\mathrm{NP}$-completeness results of
Section 3 of `arXiv:2305.09901v1` under standard Lean axioms:
- **Karp reduction & $\mathrm{NP}$-completeness (Theorem 1)**: `rowMajorEdgeList`,
  `rowMajorBipartiteOptPZ`, `edgeBipartizationToBilinearPZOpt`,
  `edgeBipartizationToBilinearPZOpt_mem_iff`,
  `computableInPolyTime_edgeBipartizationToBilinearPZOpt`,
  `polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt`,
  `bilinearPZOptLanguage_isNPHard`, and `bilinearPZOptLanguage_isNPComplete`.
- **Halfspace intersection checking (Corollary 1)**: `RatHalfspace`, `RatHalfspace.toReal`,
  `PZHalfspaceInstance`, `encodePZHalfspaceInstance`, `encodePZHalfspaceInstance_injective`,
  `bilinearPZHalfspaceLanguage`, `pzHalfspaceLanguage`,
  `bilinearPZHalfspaceLanguage_isNPComplete`, and `pzHalfspaceLanguage_isNPHard`.

## Main declarations

- `rowMajorEdgeList`, `rowMajorBipartiteOptPZ`, `edgeBipartizationToBilinearPZOpt`,
  `edgeBipartizationToBilinearPZOpt_mem_iff`,
  `computableInPolyTime_edgeBipartizationToBilinearPZOpt`,
  `polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt`, `bilinearPZOptLanguage_isNPHard`,
  `bilinearPZOptLanguage_isNPComplete`.
- `RatHalfspace`, `RatHalfspace.toReal`, `PZHalfspaceInstance`, `encodePZHalfspaceInstance`,
  `encodePZHalfspaceInstance_injective`, `bilinearPZHalfspaceLanguage`, `pzHalfspaceLanguage`,
  `bilinearPZHalfspaceLanguage_isNPComplete`, `pzHalfspaceLanguage_isNPHard`.

## Source correspondence

- `problem_formulation.tex` (Section 3, `arXiv:2305.09901v1`):
  - Theorem 1 (lines 104–167): `edgeBipartizationToBilinearPZOpt`,
    `edgeBipartizationToBilinearPZOpt_mem_iff`,
    `computableInPolyTime_edgeBipartizationToBilinearPZOpt`, `bilinearPZOptLanguage_isNPHard`,
    `bilinearPZOptLanguage_isNPComplete`.
  - Corollary 1 (`\label{corollary:nphard}`, lines 169–179):
    `bilinearPZHalfspaceLanguage_isNPComplete`, `pzHalfspaceLanguage_isNPHard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_09901

open Computability

/-! ### Section 1: Theorem 1 — Karp Reduction from Edge Bipartization -/

/-- Deterministic row-major list of ordered edges `(u, v)` (`u < v` and `G.Adj u v`) of `G`. -/
def rowMajorEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u, v)).filter
    fun p ↦ decide (p.1 < p.2 ∧ G.Adj p.1 p.2)

lemma rowMajorEdgeList_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rowMajorEdgeList G =
      ((List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u, v)).filter
        fun p ↦ decide (p.1 < p.2 ∧ G.Adj p.1 p.2) := rfl

private lemma rowMajorEdgeList_perm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List.Perm (rowMajorEdgeList G) (orderedEdgeList G) := by
  have hnd : (rowMajorEdgeList G).Nodup := by
    refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩)
    · exact (List.nodup_finRange n).map fun v₁ v₂ h ↦ (Prod.mk.inj h).2
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij p hp₁ hp₂
      have hi' : i < n := by simpa using hi
      have hj' : j < n := by simpa using hj
      simp only [List.getElem_finRange, List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨v₁, rfl⟩; rcases hp₂ with ⟨v₂, h12⟩
      have hval : i = j := congrArg Fin.val (Prod.mk.inj h12).1.symm
      omega
  refine (List.perm_ext_iff_of_nodup hnd (orderedEdges G).nodup_toList).mpr fun p ↦ ?_
  simp [rowMajorEdgeList, mem_orderedEdges_iff]

/-- Rational polynomial zonotope $\mathcal{PZ}(G)$ with dependent columns in canonical row-major
edge order, representing the exact same set as `bipartiteOptPZ G`. -/
def rowMajorBipartiteOptPZ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    RatPolynomialZonotope 1 n (rowMajorEdgeList G).length 0 where
  center := ![0]
  depGen := Matrix.of fun _ _ ↦ (1 / 2 : ℚ)
  indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
  exp := Matrix.of fun k i ↦
    if k = (rowMajorEdgeList G)[i].1 ∨ k = (rowMajorEdgeList G)[i].2 then 1 else 0

lemma rowMajorBipartiteOptPZ_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rowMajorBipartiteOptPZ G =
      { center := ![0]
        depGen := Matrix.of fun _ _ ↦ (1 / 2 : ℚ)
        indepGen := Matrix.of fun _ j ↦ Fin.elim0 j
        exp := Matrix.of fun k i ↦
          if k = (rowMajorEdgeList G)[i].1 ∨ k = (rowMajorEdgeList G)[i].2 then 1 else 0 } := rfl

private lemma isBilinear_rowMajorBipartiteOptPZ {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (rowMajorBipartiteOptPZ G).toReal.IsBilinear := by
  classical
  rw [PolynomialZonotope.isBilinear_iff]
  refine ⟨fun k i ↦ ?_, fun i ↦ ?_⟩
  · simp only [RatPolynomialZonotope.toReal_exp, rowMajorBipartiteOptPZ, Matrix.of_apply]
    split_ifs <;> omega
  · have hmem : (rowMajorEdgeList G)[i] ∈ rowMajorEdgeList G := List.getElem_mem i.2
    have hlt : (rowMajorEdgeList G)[i].1 < (rowMajorEdgeList G)[i].2 := by
      have hm := hmem; dsimp only [rowMajorEdgeList] at hm; rw [List.mem_filter] at hm
      exact (of_decide_eq_true hm.2).1
    have hflt : (Finset.univ.filter
        (fun k : Fin n ↦ k = (rowMajorEdgeList G)[i].1 ∨ k = (rowMajorEdgeList G)[i].2)) =
        {(rowMajorEdgeList G)[i].1, (rowMajorEdgeList G)[i].2} := by ext k; simp
    simp only [RatPolynomialZonotope.toReal_exp, rowMajorBipartiteOptPZ, Matrix.of_apply,
      ← Finset.sum_filter, hflt]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_pair (ne_of_lt hlt)]

private lemma list_monomial_eq {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, p.1 < p.2) (α : Fin n → ℝ) (i : Fin L.length) :
    (∏ k : Fin n, α k ^ (if k = L[i].1 ∨ k = L[i].2 then 1 else 0)) = α L[i].1 * α L[i].2 := by
  let p := L[i]
  have hne : p.1 ≠ p.2 := ne_of_lt (hL p (List.getElem_mem i.2))
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun k ↦ k = p.1 ∨ k = p.2) (fun k ↦ α k ^ (if k = p.1 ∨ k = p.2 then 1 else 0))
  change (∏ k : Fin n, α k ^ (if k = p.1 ∨ k = p.2 then 1 else 0)) = _
  rw [← hsplit]
  have hflt : Finset.univ.filter (fun k : Fin n ↦ k = p.1 ∨ k = p.2) = {p.1, p.2} := by ext k; simp
  have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k = p.1 ∨ k = p.2),
      α k ^ (if k = p.1 ∨ k = p.2 then 1 else 0)) = α p.1 * α p.2 := by
    rw [hflt, Finset.prod_pair hne]; simp
  have h0 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k = p.1 ∨ k = p.2)),
      α k ^ (if k = p.1 ∨ k = p.2 then 1 else 0)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  rw [h1, h0, mul_one]

private lemma sum_fin_getElem {α : Type*} (L : List α) (f : α → ℝ) :
    (∑ i : Fin L.length, f L[i]) = (L.map f).sum := by
  simp

private lemma rowMajorBipartiteOptPZ_toSet_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (rowMajorBipartiteOptPZ G).toReal.toSet = (bipartiteOptPZ G).toSet := by
  have heval : ∀ (α : Fin n → ℝ) (β : Fin 0 → ℝ),
      (rowMajorBipartiteOptPZ G).toReal.eval α β = (bipartiteOptPZ G).eval α 0 := by
    intro α β; ext l; rw [Fin.eq_zero l]
    simp only [PolynomialZonotope.eval_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hc1 : (rowMajorBipartiteOptPZ G).toReal.center 0 = 0 := by simp [rowMajorBipartiteOptPZ]
    have hc2 : (bipartiteOptPZ G).center 0 = 0 := by simp
    have hm1 : ∀ i : Fin (rowMajorEdgeList G).length,
        (rowMajorBipartiteOptPZ G).toReal.monomial α i *
          (rowMajorBipartiteOptPZ G).toReal.depGen 0 i =
          α (rowMajorEdgeList G)[i].1 * α (rowMajorEdgeList G)[i].2 * (2 : ℝ)⁻¹ := fun i ↦ by
      rw [PolynomialZonotope.monomial_def]
      have hd : (rowMajorBipartiteOptPZ G).toReal.depGen 0 i = (2 : ℝ)⁻¹ := by
        simp [rowMajorBipartiteOptPZ]
      rw [hd]; congr 1
      exact list_monomial_eq (rowMajorEdgeList G) (fun p hp ↦ by
        dsimp only [rowMajorEdgeList] at hp; rw [List.mem_filter] at hp
        exact (of_decide_eq_true hp.2).1) α i
    have hm2 : ∀ i : Fin (orderedEdgeList G).length,
        (bipartiteOptPZ G).monomial α i * (bipartiteOptPZ G).depGen 0 i =
          α (orderedEdgeList G)[i].1 * α (orderedEdgeList G)[i].2 * (2 : ℝ)⁻¹ := fun i ↦ by
      rw [PolynomialZonotope.monomial_def, bipartiteOptPZ_depGen, one_div]; congr 1
      exact list_monomial_eq (orderedEdgeList G) (fun p hp ↦ by
        rw [orderedEdgeList_def, Finset.mem_toList, mem_orderedEdges_iff] at hp; exact hp.1) α i
    rw [hc1, hc2, zero_add, zero_add]
    simp_rw [hm1, hm2]
    rw [sum_fin_getElem (rowMajorEdgeList G) (fun p ↦ α p.1 * α p.2 * (2 : ℝ)⁻¹),
      sum_fin_getElem (orderedEdgeList G) (fun p ↦ α p.1 * α p.2 * (2 : ℝ)⁻¹)]
    exact ((rowMajorEdgeList_perm G).map fun p ↦ α p.1 * α p.2 * (2 : ℝ)⁻¹).sum_eq
  rw [Set.ext_iff]; intro x; simp only [PolynomialZonotope.mem_toSet_iff]
  exact ⟨fun ⟨α, β, hα, _, hx⟩ ↦ ⟨α, 0, hα, fun j ↦ Fin.elim0 j, hx ▸ (heval α β).symm⟩,
    fun ⟨α, β, hα, hβ, hx⟩ ↦ ⟨α, β, hα, hβ, hx ▸ heval α β⟩⟩

/-- Karp reduction mapping an `EdgeBipartizationInstance` `(⟨n, G⟩, k)` to the bilinear polynomial
zonotope optimization instance `⟨1, n, |E|, 0, rowMajorBipartiteOptPZ G, ![1], k - |E|/2⟩`. -/
noncomputable def edgeBipartizationToBilinearPZOpt :
    EdgeBipartizationInstance → PZOptInstance
  | (⟨n, G⟩, k) =>
    let _ := Classical.decRel G.Adj
    { numVars := 1
      numDepFactors := n
      numDepGens := (rowMajorEdgeList G).length
      numIndepGens := 0
      pz := rowMajorBipartiteOptPZ G
      dir := ![1]
      rhs := (k : ℚ) - (G.edgeFinset.card : ℚ) / 2 }

lemma edgeBipartizationToBilinearPZOpt_def (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) :
    edgeBipartizationToBilinearPZOpt (⟨n, G⟩, k) =
      let _ := Classical.decRel G.Adj
      { numVars := 1
        numDepFactors := n
        numDepGens := (rowMajorEdgeList G).length
        numIndepGens := 0
        pz := rowMajorBipartiteOptPZ G
        dir := ![1]
        rhs := (k : ℚ) - (G.edgeFinset.card : ℚ) / 2 } := rfl

/-- Soundness and completeness of `edgeBipartizationToBilinearPZOpt`:
`edgeBipartizationToBilinearPZOpt I ∈ bilinearPZOptLanguage ↔ I ∈ edgeBipartizationLanguage`. -/
theorem edgeBipartizationToBilinearPZOpt_mem_iff (I : EdgeBipartizationInstance) :
    edgeBipartizationToBilinearPZOpt I ∈ bilinearPZOptLanguage ↔
      I ∈ edgeBipartizationLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  have hmem := mem_edgeBipartizationLanguage_iff_minEdgeDeletionBipartite_le (⟨n, G⟩, k)
  dsimp only at hmem
  rw [edgeBipartizationToBilinearPZOpt_def, mem_bilinearPZOptLanguage_iff, hmem]
  let _ := Classical.decRel G.Adj
  dsimp only
  have hbil : (rowMajorBipartiteOptPZ G).toReal.IsBilinear := isBilinear_rowMajorBipartiteOptPZ G
  have hdir : (fun x ↦ dotProduct x (Rat.cast ∘ (![1] : Fin 1 → ℚ))) =
      fun x ↦ dotProduct x (![1] : Fin 1 → ℝ) :=
    funext fun x ↦ congrArg (dotProduct x) (by ext l; fin_cases l; simp)
  have hrhs : (((k : ℚ) - (G.edgeFinset.card : ℚ) / 2 : ℚ) : ℝ) =
      (k : ℝ) - (G.edgeFinset.card : ℝ) / 2 := by push_cast; ring
  rw [hdir, rowMajorBipartiteOptPZ_toSet_eq G, hrhs]
  have hid := @minEdgeDeletionBipartite_eq_add_sInf n G (Classical.decRel G.Adj)
  set s := sInf ((fun x ↦ dotProduct x (![1] : Fin 1 → ℝ)) '' (bipartiteOptPZ G).toSet)
  change (minEdgeDeletionBipartite G : ℝ) = (G.edgeFinset.card : ℝ) / 2 + s at hid
  constructor
  · rintro ⟨_, hle⟩
    exact Nat.cast_le.mp (by linarith : (minEdgeDeletionBipartite G : ℝ) ≤ (k : ℝ))
  · intro hle
    exact ⟨hbil,
      by have hk : (minEdgeDeletionBipartite G : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle; linarith⟩

/-! ### Section 2: Polynomial-Time Computability and NP-Completeness of Theorem 1 -/

section ReductionPoly
private abbrev idB : List Bool → List Bool := id
private abbrev Poly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :=
  ComputableInPolyTime ea eb f
private abbrev PolyN {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) := Poly ea unaryUnit f
private abbrev PolyB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) := Poly ea encodeBool f
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma rfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma rsnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma rconst [Finite αΓ] (b : β) : Poly ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma radd {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma rmul {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma rsub {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma rdiv {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma rmod {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma rle {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma rlt {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma req {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma rgetD {f : α → List Bool} {g : α → ℕ} (hf : Poly ea idB f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma rcons {b : α → Bool} {f : α → List Bool} (hb : PolyB ea b) (hf : Poly ea idB f) :
    Poly ea idB (fun x ↦ b x :: f x) := (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma rappend {f g : α → List Bool} (hf : Poly ea idB f) (hg : Poly ea idB g) :
    Poly ea idB (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
end ReductionPoly

private lemma computableInPolyTime_of_comp_id {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β}
    (h : ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet
       time := M.time, outputsFun := M.outputsFun }⟩

private lemma rat_div_two_num_den (z : ℤ) (hz : z.natAbs % 2 = 1) :
    ((z : ℚ) / 2).num = z ∧ ((z : ℚ) / 2).den = 2 := by
  let q : ℚ := (z : ℚ) / 2
  have hcop : Nat.Coprime 2 z.natAbs := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hz)
  have hmul : (q.num : ℚ) * 2 = (z : ℚ) * (q.den : ℚ) := by
    calc (q.num : ℚ) * 2 = (q * (q.den : ℚ)) * 2 := by rw [Rat.mul_den_eq_num q]
      _ = (q * 2) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by simp [q]
  have hmulZ : q.num * (2 : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hmul
  have habs : q.num.natAbs * 2 = z.natAbs * q.den := by
    have h := congrArg Int.natAbs hmulZ; simpa [Int.natAbs_mul] using h
  have hd1 : q.den ∣ 2 :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by rw [habs, Nat.mul_comm z.natAbs q.den]⟩
  have hd2 : 2 ∣ q.den :=
    hcop.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← habs, Nat.mul_comm q.num.natAbs 2]⟩
  have hden : q.den = 2 := Nat.dvd_antisymm hd1 hd2
  have hnum : q.num = z := by
    have hmul2 : q.num * 2 = z * 2 := by simpa [hden] using hmulZ
    omega
  exact ⟨hnum, hden⟩

private lemma binTrim_binOfUnary_eq_natBits (n : ℕ) :
    Scheduling.binTrim (Scheduling.binOfUnary n) = natBits n := by
  rw [Scheduling.binTrim_eq_digits, Scheduling.binVal_binOfUnary, natBits_def]

private lemma rhs_tokens_eq (k m : ℕ) :
    let x : ℚ := (k : ℚ) - (m : ℚ) / 2
    let numBits := if m % 2 = 0 then
      (if m / 2 ≤ k then false :: Scheduling.binTrim (Scheduling.binOfUnary (k - m / 2))
       else true :: Scheduling.binTrim (Scheduling.binOfUnary (m / 2 - k)))
      else
      (if m ≤ 2 * k then false :: Scheduling.binTrim (Scheduling.binOfUnary (2 * k - m))
       else true :: Scheduling.binTrim (Scheduling.binOfUnary (m - 2 * k)))
    let denBits := if m % 2 = 0 then [true] else [false, true]
    sgnBits x.num = numBits ∧ natBits x.den = denBits := by
  intro x numBits denBits
  have hnat1 : natBits 1 = [true] := by decide
  have hnat2 : natBits 2 = [false, true] := by decide
  by_cases hm : m % 2 = 0
  · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q :=
      ⟨m / 2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm⟩
    have hx : x = (((k : ℤ) - (q : ℤ) : ℤ) : ℚ) := by simp [x]
    have hnum : x.num = (k : ℤ) - (q : ℤ) := by rw [hx, Rat.num_intCast]
    have hden : x.den = 1 := by rw [hx, Rat.den_intCast]
    simp only [numBits, denBits, hm, ↓reduceIte, show 2 * q / 2 = q by omega, hden, hnat1, and_true]
    split_ifs with hqk
    · rw [hnum, show (k : ℤ) - (q : ℤ) = ((k - q : ℕ) : ℤ) by omega]
      simp [binTrim_binOfUnary_eq_natBits]
    · obtain ⟨d, rfl⟩ : ∃ d, q = k + (d + 1) := ⟨q - k - 1, by omega⟩
      rw [hnum, show (k : ℤ) - ((k + (d + 1) : ℕ) : ℤ) = Int.negSucc d by omega]
      simp [binTrim_binOfUnary_eq_natBits]
  · have hz_odd : ((2 * (k : ℤ) - (m : ℤ)).natAbs) % 2 = 1 := by omega
    have hx : x = ((2 * (k : ℤ) - (m : ℤ) : ℤ) : ℚ) / 2 := by simp [x]; ring
    obtain ⟨hnum, hden⟩ := rat_div_two_num_den (2 * (k : ℤ) - (m : ℤ)) hz_odd
    rw [← hx] at hnum hden
    simp only [numBits, denBits, hm, ↓reduceIte, hden, hnat2, and_true]
    split_ifs with hmk
    · rw [hnum, show 2 * (k : ℤ) - (m : ℤ) = ((2 * k - m : ℕ) : ℤ) by omega]
      simp [binTrim_binOfUnary_eq_natBits]
    · obtain ⟨d, hd⟩ : ∃ d, m = 2 * k + (d + 1) := ⟨m - 2 * k - 1, by omega⟩
      rw [hnum, hd, show 2 * (k : ℤ) - ((2 * k + (d + 1) : ℕ) : ℤ) = Int.negSucc d by omega]
      simp [binTrim_binOfUnary_eq_natBits]

private lemma getElem?_flatMap_const_red {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_red hf as k j hj

private lemma length_flatMap_finRange_red {α : Type*} (m c : ℕ) (f : Fin m → List α)
    (hf : ∀ x, (f x).length = c) : ((List.finRange m).flatMap f).length = m * c := by
  rw [List.length_flatMap, List.map_congr_left (fun x _ ↦ hf x), List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]

private lemma map_idxToPair_range (n : ℕ) :
    (List.range (n * n)).map (fun idx ↦ (idx / n, idx % n)) =
      (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u.1, v.1) := by
  have hlen : ((List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u.1, v.1)).length =
      n * n := length_flatMap_finRange_red _ n _ fun _ ↦ by simp
  refine List.ext_getElem (by simp [hlen]) fun idx hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hi1
  have hu : idx / n < n := Nat.div_lt_of_lt_mul hi1; have hv : idx % n < n := Nat.mod_lt idx hpos
  have hrow : ∀ u : Fin n, ((List.finRange n).map fun v ↦ (u.1, v.1)).length = n := fun _ ↦ by simp
  have hget := getElem?_flatMap_const_red hrow (List.finRange n) (idx / n) (idx % n) hv
  rw [show (idx / n) * n + idx % n = idx by rw [Nat.mul_comm]; exact Nat.div_add_mod idx n] at hget
  simp only [List.getElem?_eq_getElem hi2] at hget
  simp [hu, hv] at hget
  simp [← hget]

private lemma filter_map_flatMap_eq {α β : Type*} (L : List α) (P : α → Bool) (f : α → List β) :
    ((L.filter P).map f).flatten = L.flatMap fun x ↦ if P x then f x else [] := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [List.filter_cons, List.flatMap_cons]; cases h : P x <;> simp [ih]

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_red (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma rowMajorEdgeList_map_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (rowMajorEdgeList G).map (fun p ↦ (p.1.1, p.2.1)) =
      ((List.range (n * n)).filter fun idx ↦
        decide (idx / n < idx % n) && (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx false).map
        fun idx ↦ (idx / n, idx % n) := by
  dsimp only [rowMajorEdgeList]
  have hf1 : ∀ L : List (Fin n × Fin n),
      (L.filter fun p ↦ decide (p.1 < p.2 ∧ G.Adj p.1 p.2)).map (fun p ↦ (p.1.1, p.2.1)) =
      (L.map fun p ↦ (p.1.1, p.2.1)).filter fun q ↦
        if h : q.1 < n ∧ q.2 < n then
          decide (q.1 < q.2 ∧ G.Adj ⟨q.1, h.1⟩ ⟨q.2, h.2⟩) else false := by
    intro L
    rw [List.filter_map]
    congr 1; refine List.filter_congr fun p _ ↦ ?_
    have hpn : p.1.1 < n ∧ p.2.1 < n := ⟨p.1.2, p.2.2⟩
    simp [hpn]
  rw [hf1, List.map_flatMap]
  have hflat : ((List.finRange n).flatMap fun u ↦ ((List.finRange n).map fun v ↦ (u, v)).map
      fun p ↦ (p.1.1, p.2.1)) =
      (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u.1, v.1) :=
    List.flatMap_congr fun u _ ↦ by simp [List.map_map, Function.comp_def]
  rw [hflat, ← map_idxToPair_range n, List.filter_map]; congr 1
  refine List.filter_congr fun idx hidx ↦ ?_
  have hlt := List.mem_range.mp hidx
  have hpos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hlt
  have hu : idx / n < n := Nat.div_lt_of_lt_mul hlt; have hv : idx % n < n := Nat.mod_lt idx hpos
  have hbit := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨idx / n, hu⟩ ⟨idx % n, hv⟩
  change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD ((idx / n) * n + idx % n) false = _ at hbit
  rw [show (idx / n) * n + idx % n = idx by rw [Nat.mul_comm]; exact Nat.div_add_mod idx n] at hbit
  simp only [List.getD_eq_getElem?_getD] at hbit ⊢
  rw [hbit]; simp only [hu, hv, Function.comp_apply, Bool.decide_and]
  exact congrArg (Bool.and (decide (idx / n < idx % n))) (decide_eq_decide.mpr Iff.rfl)

/-- `edgeBipartizationToBilinearPZOpt` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_edgeBipartizationToBilinearPZOpt :
    ComputableInPolyTime encodeEdgeBipartization encodePZOptInstance
      edgeBipartizationToBilinearPZOpt := by
  have hG := computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit
  have hk : PolyN encodeEdgeBipartization (fun I ↦ I.2) :=
    computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit
  have hn : PolyN encodeEdgeBipartization (fun I ↦ I.1.1) :=
    (hG.comp ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  have hbits : Poly encodeEdgeBipartization idB (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    hG.comp ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  let enc1 := encodeProdList encodeEdgeBipartization unaryUnit
  let isEdge : EdgeBipartizationInstance × ℕ → Bool := fun q ↦
    decide (q.2 / q.1.1.1 < q.2 % q.1.1.1) && (SimpleGraph.encodeFinGraph q.1.1).getD q.2 false
  have hisEdge : PolyB enc1 isEdge :=
    ((rlt (rdiv rsnd (rfst.comp hn)) (rmod rsnd (rfst.comp hn))).and
      (rgetD (rfst.comp hbits) rsnd)).of_eq fun _ ↦ rfl
  have hm : PolyN encodeEdgeBipartization
      (fun I ↦ ((List.range (I.1.1 * I.1.1)).filter fun idx ↦ isEdge (I, idx)).length) :=
    (rmul hn hn).count_lt hisEdge
  let rconstE {β βΓ : Type} (eb : β → List βΓ) (b : β) :
      Poly encodeEdgeBipartization eb (fun _ ↦ b) := rconst b
  have hrepN :=
    (hn.prodMk (rconstE encodeBool true)).comp computableInPolyTime_list_replicate
  have hrepM :=
    (hm.prodMk (rconstE encodeBool true)).comp computableInPolyTime_list_replicate
  have hdims := rappend (rappend (rappend (rconstE idB (encTokPair [true]))
    (hrepN.comp computableInPolyTime_encTokPair)) (hrepM.comp computableInPolyTime_encTokPair))
    (rconstE idB (encTokPair []))
  have hcenter := rconstE idB (encTokPair [false] ++ encTokPair [true])
  have hdep := hm.build_flatMap_bool
    (rconst (ea := enc1) (eb := idB) (encTokPair [false, true] ++ encTokPair [false, true]))
  let enc2 := encodeProdList enc1 unaryUnit
  have hI2 : Poly enc2 encodeEdgeBipartization (fun q ↦ q.1.1) := rfst.comp rfst
  have hr2 : PolyN enc2 (fun q ↦ q.1.2) := rfst.comp rsnd
  have hn2 : PolyN enc2 (fun q ↦ q.1.1.1.1) := hI2.comp hn
  have hisEdge2 : PolyB enc2 (fun q ↦ isEdge (q.1.1, q.2)) := (hI2.prodMk rsnd).comp hisEdge
  have hmatch : PolyB enc2 (fun q ↦ decide (q.1.2 = q.2 / q.1.1.1.1) ||
      decide (q.1.2 = q.2 % q.1.1.1.1)) :=
    (req hr2 (rdiv rsnd hn2)).or (req hr2 (rmod rsnd hn2))
  have hexpCell := ComputableInPolyTime.ite hisEdge2
    ((ComputableInPolyTime.ite hmatch (rconst [true]) (rconst [])).comp
      computableInPolyTime_encTokPair) (rconst [])
  have hexp := hn.build_flatMap_bool
    ((rmul (rfst.comp hn) (rfst.comp hn)).build_flatMap_bool hexpCell)
  have hdir := rconstE idB (encTokPair [false, true] ++ encTokPair [true])
  let binOf {f : EdgeBipartizationInstance → ℕ} (hf : PolyN encodeEdgeBipartization f) :
      Poly encodeEdgeBipartization idB _ :=
    (hf.comp Scheduling.computableInPolyTime_binOfUnary).comp
      Scheduling.computableInPolyTime_binTrim
  have heven := req (rmod hm (rconstE unaryUnit 2)) (rconstE unaryUnit 0)
  have hm2 := rdiv hm (rconstE unaryUnit 2)
  have hnum := ComputableInPolyTime.ite heven
    (ComputableInPolyTime.ite (rle hm2 hk) (rcons (rconst false) (binOf (rsub hk hm2)))
      (rcons (rconst true) (binOf (rsub hm2 hk))))
    (ComputableInPolyTime.ite (rle hm (rmul (rconst 2) hk))
      (rcons (rconst false) (binOf (rsub (rmul (rconst 2) hk) hm)))
      (rcons (rconst true) (binOf (rsub hm (rmul (rconst 2) hk)))))
  have hrhs := rappend (hnum.comp computableInPolyTime_encTokPair)
    ((ComputableInPolyTime.ite heven (rconst [true]) (rconst [false, true])).comp
      computableInPolyTime_encTokPair)
  have hstream :=
    rappend (rappend (rappend (rappend (rappend hdims hcenter) hdep) hexp) hdir) hrhs
  refine computableInPolyTime_of_comp_id (((hstream.comp computableInPolyTime_list_reverse).comp
    computableInPolyTime_revPairDecode).of_eq fun I ↦ ?_)
  rcases I with ⟨⟨n, G⟩, k⟩; let _ := Classical.decRel G.Adj
  dsimp only [Function.comp_apply]
  rw [← revPairDecode_flatMap_reverse
    (encodePZOptInstance (edgeBipartizationToBilinearPZOpt (⟨n, G⟩, k)))]
  refine congrArg (fun x : List Bool ↦ revPairDecode x.reverse) ?_
  rw [encodePZOptInstance_def, ← flatMap_encTokPair_eq, pzOptTokens_def]
  dsimp only [edgeBipartizationToBilinearPZOpt, rowMajorBipartiteOptPZ]
  have hE_map := rowMajorEdgeList_map_pair G
  set E_idx := (List.range (n * n)).filter fun idx ↦ isEdge ((⟨n, G⟩, k), idx)
  have hm_eq : E_idx.length = (rowMajorEdgeList G).length := by
    have h := congrArg List.length hE_map; simp at h; exact h.symm
  have hcard_row : G.edgeFinset.card = (rowMajorEdgeList G).length :=
    (length_orderedEdgeList G).symm.trans (rowMajorEdgeList_perm G).length_eq.symm
  have h0 : sgnBits (0 : ℚ).num = [false] ∧ natBits (0 : ℚ).den = [true] := by decide
  have h1 : sgnBits (1 : ℚ).num = [false, true] ∧ natBits (1 : ℚ).den = [true] := by decide
  have hhalf_nd := rat_div_two_num_den 1 (by decide)
  have hhalf : sgnBits (1 / 2 : ℚ).num = [false, true] ∧
      natBits (1 / 2 : ℚ).den = [false, true] := by
    rw [show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / 2 from rfl, hhalf_nd.1, hhalf_nd.2]; decide
  have hfr1 : List.finRange 1 = [0] := rfl
  have hfr0 : List.finRange 0 = [] := rfl
  have hff : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
      (l.flatMap f).flatMap g = l.flatMap fun x ↦ (f x).flatMap g :=
    fun l f g ↦ by induction l <;> simp [*]
  have hfm : ∀ {α β γ : Type} (l : List α) (f : α → β) (g : β → List γ),
      (l.map f).flatMap g = (l.map fun x ↦ g (f x)).flatten :=
    fun l f g ↦ by induction l <;> simp [*]
  have hrhs_eq := rhs_tokens_eq k (rowMajorEdgeList G).length
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.replicate_one, List.replicate_zero, hfr1, hfr0,
    Matrix.cons_val_zero, Matrix.of_apply, h0, h1, hhalf, hm_eq]
  rw [hff, hff]
  have hdep_eq : (List.range (rowMajorEdgeList G).length).flatMap
      (fun _ ↦ encTokPair [false, true] ++ encTokPair [false, true]) =
      (List.finRange (rowMajorEdgeList G).length).flatMap
        fun _ ↦ encTokPair [false, true] ++ encTokPair [false, true] := by
    have hmap : List.range (rowMajorEdgeList G).length =
        (List.finRange (rowMajorEdgeList G).length).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.flatMap_map]
  have hexp_eq : ((List.range n).flatMap fun r_idx ↦ (List.range (n * n)).flatMap fun idx ↦
      if isEdge ((⟨n, G⟩, k), idx) then
        encTokPair (if decide (r_idx = idx / n) || decide (r_idx = idx % n) then [true] else [])
      else []) =
      (List.finRange n).flatMap fun k_var ↦
        ((List.finRange (rowMajorEdgeList G).length).map fun i ↦
          natBits (if k_var = (rowMajorEdgeList G)[i].1 ∨ k_var = (rowMajorEdgeList G)[i].2
            then 1 else 0)).flatMap encTokPair := by
    have hmapN : List.range n = (List.finRange n).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmapN, List.flatMap_map]
    refine List.flatMap_congr fun k_var _ ↦ ?_
    have hmapM : (List.finRange (rowMajorEdgeList G).length).map
        (fun i ↦ natBits (if k_var = (rowMajorEdgeList G)[i].1 ∨
          k_var = (rowMajorEdgeList G)[i].2 then 1 else 0)) =
        (rowMajorEdgeList G).map fun p ↦
          if decide (k_var.1 = p.1.1) || decide (k_var.1 = p.2.1) then [true] else [] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_finRange] at hi
      simp only [List.getElem_map, List.getElem_finRange]
      by_cases h : k_var = (rowMajorEdgeList G)[i].1 ∨ k_var = (rowMajorEdgeList G)[i].2
      · have hb : (decide (k_var.1 = (rowMajorEdgeList G)[i].1.1) ||
            decide (k_var.1 = (rowMajorEdgeList G)[i].2.1)) = true := by
          rcases h with h1 | h1 <;> simp [h1]
        simp [h, hb]
      · have hb : (decide (k_var.1 = (rowMajorEdgeList G)[i].1.1) ||
            decide (k_var.1 = (rowMajorEdgeList G)[i].2.1)) = false := by
          rw [not_or, Fin.ext_iff, Fin.ext_iff] at h
          simp [h.1, h.2]
        simp [h, hb]
    rw [hmapM, hfm, ← filter_map_flatMap_eq]
    congr 1
    have h1' : ((E_idx.map fun idx ↦ encTokPair
        (if decide (k_var.1 = idx / n) || decide (k_var.1 = idx % n) then [true] else []))) =
        (E_idx.map fun idx ↦ (idx / n, idx % n)).map fun q ↦ encTokPair
          (if decide (k_var.1 = q.1) || decide (k_var.1 = q.2) then [true] else []) := by
      rw [List.map_map]; rfl
    have h2' : ((rowMajorEdgeList G).map fun p ↦ encTokPair
        (if decide (k_var.1 = p.1.1) || decide (k_var.1 = p.2.1) then [true] else [])) =
        ((rowMajorEdgeList G).map fun p ↦ (p.1.1, p.2.1)).map fun q ↦ encTokPair
          (if decide (k_var.1 = q.1) || decide (k_var.1 = q.2) then [true] else []) := by
      rw [List.map_map]; rfl
    rw [h1', h2', ← hE_map]
  dsimp only at hrhs_eq
  rw [hdep_eq, hexp_eq, hcard_row, hrhs_eq.1, hrhs_eq.2]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
    decide_eq_true_eq]

/-- Polynomial-time many-one reduction from `edgeBipartizationLanguage` to
`bilinearPZOptLanguage`. -/
theorem polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt :
    PolyTimeManyOneReducible encodeEdgeBipartization encodePZOptInstance
      edgeBipartizationLanguage bilinearPZOptLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨edgeBipartizationToBilinearPZOpt,
    computableInPolyTime_edgeBipartizationToBilinearPZOpt,
    fun I ↦ (edgeBipartizationToBilinearPZOpt_mem_iff I).symm⟩

/-- Bilinear polynomial zonotope linear optimization (`bilinearPZOptLanguage`) is unconditionally
$\mathrm{NP}$-hard under `encodePZOptInstance`. -/
theorem bilinearPZOptLanguage_isNPHard :
    IsNPHard encodePZOptInstance bilinearPZOptLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_edgeBipartization.trans
      polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt)

/-- Bilinear polynomial zonotope linear optimization (`bilinearPZOptLanguage`) is unconditionally
$\mathrm{NP}$-complete under `encodePZOptInstance`. -/
theorem bilinearPZOptLanguage_isNPComplete :
    IsNPComplete encodePZOptInstance bilinearPZOptLanguage :=
  IsNPComplete.of_threeSAT_reducible bilinearPZOptLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_edgeBipartization.trans
      polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt)

/-! ### Section 3: Corollary 1 — Halfspace Intersection Checking -/

/-- Closed rational halfspace $\{x \in \mathbb{R}^n \mid x^T d \le c\}$. -/
@[ext]
structure RatHalfspace (n : ℕ) where
  /-- Rational normal vector $d \in \mathbb{Q}^n$. -/
  normal : Fin n → ℚ
  /-- Rational right-hand threshold $c \in \mathbb{Q}$. -/
  rhs : ℚ

namespace RatHalfspace

/-- Embeds a rational halfspace into `Halfspace n` over $\mathbb{R}$. -/
def toReal {n : ℕ} (H : RatHalfspace n) : Halfspace n where
  normal := fun i ↦ (H.normal i : ℝ)
  rhs := (H.rhs : ℝ)

lemma toReal_def {n : ℕ} (H : RatHalfspace n) :
    H.toReal = { normal := fun i ↦ (H.normal i : ℝ), rhs := (H.rhs : ℝ) } := rfl
@[simp, grind =] lemma toReal_normal {n : ℕ} (H : RatHalfspace n) :
    H.toReal.normal = fun i ↦ (H.normal i : ℝ) := rfl
@[simp, grind =] lemma toReal_rhs {n : ℕ} (H : RatHalfspace n) :
    H.toReal.rhs = (H.rhs : ℝ) := rfl

end RatHalfspace

/-- Decision instance for polynomial zonotope halfspace intersection checking: asks whether
$\mathcal{PZ} \cap \mathcal{H} \ne \emptyset$. -/
@[ext]
structure PZHalfspaceInstance where
  /-- Ambient space dimension `n`. -/
  numVars : ℕ
  /-- Number of dependent factors `r`. -/
  numDepFactors : ℕ
  /-- Number of dependent generators `h`. -/
  numDepGens : ℕ
  /-- Number of independent generators `q`. -/
  numIndepGens : ℕ
  /-- Rational polynomial zonotope $\mathcal{PZ}$. -/
  pz : RatPolynomialZonotope numVars numDepFactors numDepGens numIndepGens
  /-- Rational halfspace $\mathcal{H}$. -/
  halfspace : RatHalfspace numVars

namespace PZHalfspaceInstance

/-- Converts a halfspace intersection instance to the corresponding linear optimization instance. -/
def toPZOptInstance (I : PZHalfspaceInstance) : PZOptInstance where
  numVars := I.numVars
  numDepFactors := I.numDepFactors
  numDepGens := I.numDepGens
  numIndepGens := I.numIndepGens
  pz := I.pz
  dir := I.halfspace.normal
  rhs := I.halfspace.rhs

/-- Converts a linear optimization instance to a halfspace intersection instance. -/
def ofPZOptInstance (I : PZOptInstance) : PZHalfspaceInstance where
  numVars := I.numVars
  numDepFactors := I.numDepFactors
  numDepGens := I.numDepGens
  numIndepGens := I.numIndepGens
  pz := I.pz
  halfspace := ⟨I.dir, I.rhs⟩

end PZHalfspaceInstance

/-- Canonical finite-alphabet encoding `PZHalfspaceInstance → List (Bool ⊕ Unit)`. -/
def encodePZHalfspaceInstance : PZHalfspaceInstance → List (Bool ⊕ Unit) :=
  encodePZOptInstance ∘ PZHalfspaceInstance.toPZOptInstance

lemma encodePZHalfspaceInstance_def (I : PZHalfspaceInstance) :
    encodePZHalfspaceInstance I = encodePZOptInstance I.toPZOptInstance := rfl

/-- `encodePZHalfspaceInstance` is injective on `PZHalfspaceInstance`. -/
theorem encodePZHalfspaceInstance_injective : Function.Injective encodePZHalfspaceInstance := by
  intro I₁ I₂ h
  have hopt := encodePZOptInstance_injective h
  have h1 : PZHalfspaceInstance.ofPZOptInstance I₁.toPZOptInstance = I₁ := by cases I₁; rfl
  have h2 : PZHalfspaceInstance.ofPZOptInstance I₂.toPZOptInstance = I₂ := by cases I₂; rfl
  rw [← h1, ← h2, hopt]

/-- Bilinear polynomial zonotope halfspace intersection decision language: instances `I` whose
polynomial zonotope is bilinear and intersects `I.halfspace`. -/
def bilinearPZHalfspaceLanguage : Set PZHalfspaceInstance :=
  {I | I.pz.toReal.IsBilinear ∧ ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet}

lemma bilinearPZHalfspaceLanguage_def :
    bilinearPZHalfspaceLanguage =
      {I : PZHalfspaceInstance |
        I.pz.toReal.IsBilinear ∧ ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet} := rfl

@[simp, grind =] lemma mem_bilinearPZHalfspaceLanguage_iff {I : PZHalfspaceInstance} :
    I ∈ bilinearPZHalfspaceLanguage ↔
      I.pz.toReal.IsBilinear ∧ ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet := Iff.rfl

/-- General polynomial zonotope halfspace intersection decision language: instances `I` whose
polynomial zonotope intersects `I.halfspace`. -/
def pzHalfspaceLanguage : Set PZHalfspaceInstance :=
  {I | ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet}

lemma pzHalfspaceLanguage_def :
    pzHalfspaceLanguage =
      {I : PZHalfspaceInstance | ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet} := rfl

@[simp, grind =] lemma mem_pzHalfspaceLanguage_iff {I : PZHalfspaceInstance} :
    I ∈ pzHalfspaceLanguage ↔ ¬ Disjoint I.pz.toReal.toSet I.halfspace.toReal.toSet := Iff.rfl

private lemma mem_bilinearPZHalfspaceLanguage_iff_toPZOpt (I : PZHalfspaceInstance) :
    I ∈ bilinearPZHalfspaceLanguage ↔ I.toPZOptInstance ∈ bilinearPZOptLanguage := by
  rw [mem_bilinearPZHalfspaceLanguage_iff, mem_bilinearPZOptLanguage_iff,
    I.pz.toReal.not_disjoint_halfspace_iff_sInf_le I.halfspace.toReal]
  rfl

/-- Halfspace intersection checking for bilinear polynomial zonotopes
(`bilinearPZHalfspaceLanguage`) is unconditionally $\mathrm{NP}$-complete under
`encodePZHalfspaceInstance`. -/
theorem bilinearPZHalfspaceLanguage_isNPComplete :
    IsNPComplete encodePZHalfspaceInstance bilinearPZHalfspaceLanguage := by
  have hTo : PolyTimeManyOneReducible encodePZHalfspaceInstance encodePZOptInstance
      bilinearPZHalfspaceLanguage bilinearPZOptLanguage :=
    polyTimeManyOneReducible_iff.mpr ⟨PZHalfspaceInstance.toPZOptInstance,
      (computableInPolyTime_id id).reencode fun _ ↦ rfl,
      mem_bilinearPZHalfspaceLanguage_iff_toPZOpt⟩
  have hOf : PolyTimeManyOneReducible encodePZOptInstance encodePZHalfspaceInstance
      bilinearPZOptLanguage bilinearPZHalfspaceLanguage :=
    polyTimeManyOneReducible_iff.mpr ⟨PZHalfspaceInstance.ofPZOptInstance,
      (computableInPolyTime_id id).reencode fun _ ↦ rfl,
      fun J ↦ (mem_bilinearPZHalfspaceLanguage_iff_toPZOpt
        (PZHalfspaceInstance.ofPZOptInstance J)).symm⟩
  exact IsNPComplete.of_threeSAT_reducible
    (InNP.of_manyOneReducible hTo bilinearPZOptLanguage_inNP)
    ((polyTimeManyOneReducible_threeSAT_edgeBipartization.trans
      polyTimeManyOneReducible_edgeBipartization_bilinearPZOpt).trans hOf)

/-- Halfspace intersection checking for general polynomial zonotopes (`pzHalfspaceLanguage`) is
unconditionally $\mathrm{NP}$-hard under `encodePZHalfspaceInstance`. -/
theorem pzHalfspaceLanguage_isNPHard :
    IsNPHard encodePZHalfspaceInstance pzHalfspaceLanguage := by
  have hRed : PolyTimeManyOneReducible encodeEdgeBipartization encodePZHalfspaceInstance
      edgeBipartizationLanguage pzHalfspaceLanguage := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨PZHalfspaceInstance.ofPZOptInstance ∘ edgeBipartizationToBilinearPZOpt,
      computableInPolyTime_edgeBipartizationToBilinearPZOpt.comp
        ((computableInPolyTime_id id).reencode fun _ ↦ rfl), fun I ↦ ?_⟩
    rw [← edgeBipartizationToBilinearPZOpt_mem_iff I]
    have hbil : (edgeBipartizationToBilinearPZOpt I).pz.toReal.IsBilinear := by
      rcases I with ⟨⟨n, G⟩, k⟩
      let _ := Classical.decRel G.Adj
      exact isBilinear_rowMajorBipartiteOptPZ G
    have hmem := mem_bilinearPZHalfspaceLanguage_iff_toPZOpt
      (PZHalfspaceInstance.ofPZOptInstance (edgeBipartizationToBilinearPZOpt I))
    rw [mem_bilinearPZHalfspaceLanguage_iff] at hmem
    rw [mem_pzHalfspaceLanguage_iff]
    exact ⟨fun h ↦ (hmem.mpr h).2, fun h ↦ hmem.mp ⟨hbil, h⟩⟩
  exact IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_edgeBipartization.trans hRed)

end Papers.arxiv_2305_09901
