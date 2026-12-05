module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.SparsifyRP
public import CslibFrontier.Computability.Complexity.FineGrained.CliqueGrouping
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Tight `rETH` Lower Bounds for `⊕Clique` and Clique-Containing Subgraph Classes

This module proves:
1. **Master `rETH` Lower Bound for `⊕Clique` Deciders**
   (`rETH_not_solvableInSubPolyExpTime_parityClique_of_dec`): assuming `rETH`, no family of
   deciders for `r`-clique parity running in time `O(|enc G|^{d_enc} + f(r) · (|G| + 2)^{ε r})`
   can exist for every `ε > 0` (with fixed encoding exponent `d_enc`).
2. **Tight `rETH` Lower Bound for `⊕Clique`** (`rETH_not_solvableInSubPolyExpTime_parityClique`):
   under `rETH`, `⊕Clique` cannot be decided in time `f(k) · |G|^{o(k)}`.
3. **Monotonicity & Sub-Logarithmic Transfer Helpers** (`solvableInSubPolyExpTime_of_subLogExpTime`,
   `solvableInSubPolyExpTime_of_subset`, `solvableInSubLogExpTime_of_subset`,
   `rETH_not_solvableInSubPolyExpTime_paritySub_of_cliques`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### 1. Graph-Size Bounds for `groupClique` -/

section GraphSizeBounds

/-- `graphSize G ≤ G.vertices.length + G.edges.length`. -/
theorem graphSize_le_vertices_add_edges (G : Graph) :
    graphSize G ≤ G.vertices.length + G.edges.length := by
  simp only [graphSize_def]
  have hv : G.distinctVertices.length ≤ G.vertices.length := by
    rw [Graph.length_distinctVertices]; exact List.toFinset_card_le _
  have he : G.edgeList.length ≤ G.edges.length := by
    have hnod : G.edgeList.Nodup :=
      List.nodup_iff_injective_getElem.mpr fun i j hEq => by
        apply Fin.ext
        exact G.eq_of_getD_edgeList i.2 j.2 (Or.inl (by
          simpa [List.getD_eq_getElem?_getD, i.2, j.2] using hEq))
    have hsub : G.edgeList.toFinset ⊆ G.edges.toFinset := fun e he => by
      rw [List.mem_toFinset] at he ⊢
      exact (G.of_mem_edgeList he).1
    calc G.edgeList.length = G.edgeList.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
      _ ≤ G.edges.toFinset.card := Finset.card_le_card hsub
      _ ≤ G.edges.length := List.toFinset_card_le _
  omega

/-- `graphSize G ≤ (encGraph G).length`. -/
theorem graphSize_le_encGraph_length (G : Graph) :
    graphSize G ≤ (encGraph G).length := by
  have h1 := graphSize_le_vertices_add_edges G
  have hlenV : G.vertices.length ≤ (encList encNat G.vertices).length :=
    length_le_length_encList encNat G.vertices
  have hlenE : G.edges.length ≤ (encList (encPair encNat encNat) G.edges).length :=
    length_le_length_encList (encPair encNat encNat) G.edges
  have hpair : (encGraph G).length =
      2 * (encList encNat G.vertices).length + 1 +
      (encList (encPair encNat encNat) G.edges).length := by
    simp [encGraph, encPair]; rfl
  omega

/-- For any graph `G`, `graphSize G ≤ |V| + |V| ^ 2` where `|V| = G.distinctVertices.length`. -/
theorem graphSize_le_distinctVertices_sq (G : Graph) :
    graphSize G ≤ G.distinctVertices.length + G.distinctVertices.length ^ 2 := by
  simp only [graphSize_def]
  have he : G.edgeList.length ≤ G.distinctVertices.length ^ 2 := by
    let S := G.distinctVertices.toFinset ×ˢ G.distinctVertices.toFinset
    let φ : Fin G.edgeList.length → S := fun i =>
      let e := G.edgeList.getD i.1 (0, 0)
      have hmem := G.of_mem_edgeList (G.getD_edgeList_mem i.2)
      ⟨e, Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hmem.2.2.1),
        List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr hmem.2.2.2)⟩⟩
    have hφ : Function.Injective φ := fun i₁ i₂ hEq =>
      Fin.ext (G.eq_of_getD_edgeList i₁.2 i₂.2 (Or.inl (congrArg Subtype.val hEq)))
    have hcard := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_product,
      List.toFinset_card_of_nodup G.nodup_distinctVertices, ← sq] at hcard
    exact hcard
  omega

/-- For `SAT.groupClique r φ`, `graphSize (SAT.groupClique r φ).graph ≤ N + N ^ 2` where
`N = r * 2 ^ (3 * ⌈|φ| / r⌉)`. -/
theorem graphSize_groupClique_le (r : ℕ) (φ : CNF ℕ) :
    let N := r * 2 ^ (3 * ((φ.length + r - 1) / r))
    graphSize (SAT.groupClique r φ).graph ≤ N + N ^ 2 := by
  intro N
  have hV : (SAT.groupClique r φ).graph.distinctVertices.length ≤ N := by
    rw [Graph.length_distinctVertices]
    exact (List.toFinset_card_le _).trans (SAT.length_groupClique_vertices_le r φ)
  have h1 := graphSize_le_distinctVertices_sq (SAT.groupClique r φ).graph
  have h2 : (SAT.groupClique r φ).graph.distinctVertices.length ^ 2 ≤ N ^ 2 :=
    Nat.pow_le_pow_left hV 2
  omega

end GraphSizeBounds

/-! ### 2. Master `rETH` Lower Bound for `⊕Clique` -/

section ParityCliqueLowerBound

/-- Uniformly padded seed-length computation `(r, m) ↦ r * 2 ^ (3 * ((m + r - 1) / r))`. -/
private theorem exists_computableInO_seedLen :
    ∃ C D : ℕ,
      ComputableInO (fun p : ℕ × ℕ => p.1 * 2 ^ (3 * ((p.2 + p.1 - 1) / p.1)))
        (encPair encUnary encUnary) encUnary
        (fun p => C * 2 ^ (D * (3 * ((p.2 + p.1 - 1) / p.1))) *
          ((encPair encUnary encUnary p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * (3 * ((p.2 + p.1 - 1) / p.1))) *
          ((encPair encUnary encUnary p).length + 1) ^ D) := by
  let encP := encPair encUnary encUnary
  have hf : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 * q.2)
      (encPair encP encUnary) encUnary :=
    ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary)
  have hν : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * ((p.2 + p.1 - 1) / p.1))
      encP encUnary := by
    have hnum : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + p.1 - 1) encP encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.snd encUnary encUnary)
          (ComputableInPolyTime.fst encUnary encUnary))
        (ComputableInPolyTime.const 1)
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 + p.1 - 1) / p.1) encP encUnary :=
      ComputableInPolyTime.unary_div' hnum (ComputableInPolyTime.fst encUnary encUnary)
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hdiv
  exact ComputableInPolyTime.exists_computableInO_pad hf hν

private theorem two_pow_ceil_div_le {r D : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ((2 ^ (D * (3 * ((m + r - 1) / r))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (3 * D) * (2 : ℝ) ^ ((3 * (D : ℝ) / (r : ℝ)) * (m : ℝ)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hbs : (((m + r - 1) / r : ℕ) : ℝ) ≤ (m : ℝ) / (r : ℝ) + 1 := by
    rw [div_add_one hr0.ne', le_div_iff₀ hr0]
    exact_mod_cast (Nat.div_mul_le_self (m + r - 1) r).trans (by omega)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, mul_comm ((2 : ℝ) ^ (3 * D)),
    ← Real.rpow_natCast 2 (3 * D), ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  calc (D : ℝ) * (3 * (((m + r - 1) / r : ℕ) : ℝ))
      ≤ (D : ℝ) * (3 * ((m : ℝ) / (r : ℝ) + 1)) := by gcongr
    _ = (3 * (D : ℝ) / (r : ℝ)) * (m : ℝ) + 3 * (D : ℝ) := by ring

private theorem parityClique_gs_pow_aux {r : ℕ} {δ ε : ℝ}
    (hr : 1 ≤ r) (hε_pos : 0 < ε) (h6ε : 6 * ε ≤ δ) (ψ : CNF ℕ) (w : List Bool) :
    ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) ≤
      (((4 * r ^ 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) * (2 : ℝ) ^ (6 * ε * (r : ℝ))) *
        (2 : ℝ) ^ (δ * (ψ.length : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  let N := r * 2 ^ (3 * ((ψ.length + r - 1) / r))
  have hN1 : 1 ≤ N := Nat.mul_pos hr (Nat.two_pow_pos _)
  have hgs1 : graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) + 2 ≤ 4 * N ^ 2 := by
    have h1 := graphSize_filterGraphByBits_le (SAT.groupClique r ψ).graph w
    have h2 := graphSize_groupClique_le r ψ
    dsimp only at h2; dsimp only [N] at hN1 ⊢; nlinarith
  have h4N : ((4 * N ^ 2 : ℕ) : ℝ) =
      ((4 * r ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ ((6 * ((ψ.length + r - 1) / r) : ℕ) : ℝ) := by
    have hmul6 : 3 * ((ψ.length + r - 1) / r) * 2 = 6 * ((ψ.length + r - 1) / r) := by omega
    dsimp only [N]; push_cast
    rw [mul_pow, ← pow_mul, hmul6, ← Real.rpow_natCast (2 : ℝ)]; push_cast; ring
  have hbase_le : ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) + 2 : ℕ) : ℝ) ≤
      ((4 * r ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ ((6 * ((ψ.length + r - 1) / r) : ℕ) : ℝ) := by
    rw [← h4N]; exact_mod_cast hgs1
  have hpow := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : 0 ≤ ε * (r : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)] at hpow
  have hbs : (((ψ.length + r - 1) / r : ℕ) : ℝ) ≤ (ψ.length : ℝ) / (r : ℝ) + 1 := by
    rw [div_add_one hr_pos.ne', le_div_iff₀ hr_pos]
    exact_mod_cast (Nat.div_mul_le_self (ψ.length + r - 1) r).trans (by omega)
  have hexp : ((6 * ((ψ.length + r - 1) / r) : ℕ) : ℝ) * (ε * (r : ℝ)) ≤
      6 * ε * (r : ℝ) + δ * (ψ.length : ℝ) := by
    push_cast
    have h1 : 6 * (((ψ.length + r - 1) / r : ℕ) : ℝ) * (ε * (r : ℝ)) ≤
        6 * ((ψ.length : ℝ) / (r : ℝ) + 1) * (ε * (r : ℝ)) := by gcongr
    have h2 : 6 * ((ψ.length : ℝ) / (r : ℝ) + 1) * (ε * (r : ℝ)) =
        6 * ε * (r : ℝ) + (6 * ε) * (ψ.length : ℝ) := by field_simp; ring
    have h4 : (6 * ε) * (ψ.length : ℝ) ≤ δ * (ψ.length : ℝ) :=
      mul_le_mul_of_nonneg_right h6ε (Nat.cast_nonneg _)
    linarith
  calc _ ≤ ((4 * r ^ 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) *
        (2 : ℝ) ^ (6 * ε * (r : ℝ) + δ * (ψ.length : ℝ)) :=
        hpow.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity))
    _ = (((4 * r ^ 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) * (2 : ℝ) ^ (6 * ε * (r : ℝ))) *
        (2 : ℝ) ^ (δ * (ψ.length : ℝ)) := by rw [Real.rpow_add (by norm_num)]; ring

private theorem parityClique_verifier_time_aux
    {r C₀ D_gc d_cg d_filt d_enc c_dec : ℕ} {f : ℕ → ℕ} {t_dec : Graph → ℕ}
    {δ ε K_gc K_cli K_filt K_encW K_encP K_gs : ℝ} (hδ0 : 0 ≤ δ)
    (hK_gc0 : 0 ≤ K_gc) (hK_cli0 : 0 ≤ K_cli) (hK_filt0 : 0 ≤ K_filt)
    (hK_encW0 : 0 ≤ K_encW) (hK_encP0 : 0 ≤ K_encP) (hK_gs0 : 0 ≤ K_gs)
    (hrate_Dgc : 3 * (D_gc : ℝ) / (r : ℝ) ≤ δ)
    (hrate_cg : 3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ) ≤ δ)
    (hrate_filt : 3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ) ≤ δ)
    (hrate_enc : 3 * ((D_gc * d_cg * d_filt * d_enc : ℕ) : ℝ) / (r : ℝ) ≤ δ)
    (ψ : CNF ℕ) (w : List Bool)
    (hTgc_le : ((C₀ * 2 ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
      ((encPair encUnary encCNF (r, ψ)).length + 1) ^ D_gc : ℕ) : ℝ) ≤
      K_gc * (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ D_gc)
    (hcli_len : ((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1 ≤
      K_cli * (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ D_gc)
    (hfilt_pow : (((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1) ^
        d_filt ≤ (2 : ℝ) ^ d_filt * ((w.length : ℝ) + 1) ^ d_filt +
      K_filt * (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt))
    (hfilt_enc_pow : (((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length : ℝ) +
        1) ^ d_enc ≤ K_encW * ((w.length : ℝ) + 1) ^ (d_filt * d_enc) +
      K_encP * (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt * d_enc : ℕ) : ℝ) / (r : ℝ)) *
        (ψ.length : ℝ)) * (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt * d_enc))
    (hgs_pow : ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) + 2 : ℕ) : ℝ) ^
        (ε * (r : ℝ)) ≤ K_gs * (2 : ℝ) ^ (δ * (ψ.length : ℝ)))
    (ht_dec : (t_dec (filterGraphByBits (SAT.groupClique r ψ).graph w) : ℝ) ≤
      (c_dec : ℝ) * (((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length +
        1 : ℝ) ^ d_enc + (f r : ℝ) * ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) +
        2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) + (c_dec : ℝ)) :
    let d_w : ℕ := max 1 (max d_filt (d_filt * d_enc))
    let e_v : ℕ := max 1 (max D_gc (max (D_gc * d_cg)
      (max (D_gc * d_cg * d_filt) (D_gc * d_cg * d_filt * d_enc))))
    let B_W : ℝ := 2 + (2 : ℝ) ^ d_filt + (c_dec : ℝ) * K_encW
    let B_P : ℝ := 6 + K_gc + K_cli ^ d_cg + K_filt +
      (c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f r : ℝ) * K_gs
    let C_v : ℕ := ⌈max B_W B_P⌉₊ + c_dec + 1
    (((((encPair encCNF encBits (ψ, w)).length +
      ((encCNF ψ).length + (encCNF ψ).length +
        C₀ * 2 ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
          ((encPair encUnary encCNF (r, ψ)).length + 1) ^ D_gc +
        ((encCliqueInstance (SAT.groupClique r ψ)).length + 1) ^ d_cg) +
      (encPair encCNF encBits (ψ, w)).length +
      ((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length + 1) ^ d_filt) +
      t_dec (filterGraphByBits (SAT.groupClique r ψ).graph w) : ℕ) : ℝ)) ≤
    (C_v : ℝ) * (((w.length : ℝ) + 1) ^ d_w +
      (2 : ℝ) ^ (δ * (ψ.length : ℝ)) * (((encCNF ψ).length : ℝ) + 1) ^ e_v) + (C_v : ℝ) := by
  intro d_w e_v B_W B_P C_v
  let L : ℝ := ((encCNF ψ).length : ℝ) + 1
  let W : ℝ := (w.length : ℝ) + 1
  let X : ℝ := (2 : ℝ) ^ (δ * (ψ.length : ℝ)) * L ^ e_v
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (encCNF ψ).length]
  have hW1 : (1 : ℝ) ≤ W := by dsimp only [W]; linarith [Nat.cast_nonneg (α := ℝ) w.length]
  have hW_pow : ∀ k, k ≤ d_w → W ^ k ≤ W ^ d_w := fun k hk => pow_le_pow_right₀ hW1 hk
  have hX_pow : ∀ a b : ℕ, (3 * (a : ℝ)) / (r : ℝ) ≤ δ → b ≤ e_v →
      (2 : ℝ) ^ ((3 * (a : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) * L ^ b ≤ X := fun a b ha hb =>
    mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)))
      (pow_le_pow_right₀ hL1 hb) (by positivity) (by positivity)
  have hPW : ((encPair encCNF encBits (ψ, w)).length : ℝ) ≤ 2 * L + W := by
    have h := length_encPair (ψ, w) (enc₁ := encCNF) (enc₂ := encBits)
    simp only [encBits, Function.Embedding.refl_apply] at h ⊢
    rw [h]; dsimp only [L, W]; push_cast; linarith
  have hL_X : L ≤ X := by
    have h1 : L ≤ L ^ e_v := by simpa using pow_le_pow_right₀ hL1 (le_max_left 1 _)
    exact h1.trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (by norm_num) (by positivity)))
  have hpair_r_X : ((encCNF ψ).length + (encCNF ψ).length : ℝ) ≤ 2 * X := by linarith
  have hTgc_X : ((C₀ * 2 ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
      ((encPair encUnary encCNF (r, ψ)).length + 1) ^ D_gc : ℕ) : ℝ) ≤ K_gc * X := by
    refine hTgc_le.trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hX_pow D_gc D_gc hrate_Dgc (by omega)) hK_gc0
  have hcg_X : (((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1) ^ d_cg ≤
      K_cli ^ d_cg * X := by
    have hp := pow_le_pow_left₀ (by positivity) hcli_len d_cg
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← pow_mul] at hp
    have hexp : 3 * (D_gc : ℝ) / (r : ℝ) * (ψ.length : ℝ) * (d_cg : ℝ) =
        3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ) * (ψ.length : ℝ) := by push_cast; ring
    rw [hexp, mul_assoc] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left
      (hX_pow (D_gc * d_cg) (D_gc * d_cg) hrate_cg (by omega)) (by positivity))
  have hfilt_X : (((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1) ^
      d_filt ≤ (2 : ℝ) ^ d_filt * W ^ d_w + K_filt * X := by
    have hW' : W ^ d_filt ≤ W ^ d_w := hW_pow d_filt (by omega)
    have hX' := hX_pow (D_gc * d_cg * d_filt) (D_gc * d_cg * d_filt) hrate_filt (by omega)
    rw [mul_assoc K_filt] at hfilt_pow
    have h2 := mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d_filt)
    have h3 := mul_le_mul_of_nonneg_left hX' hK_filt0
    dsimp only [W, L] at h2 h3 ⊢; linarith only [hfilt_pow, h2, h3]
  have htdec_X : (t_dec (filterGraphByBits (SAT.groupClique r ψ).graph w) : ℝ) ≤
      (c_dec : ℝ) * K_encW * W ^ d_w +
      ((c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f r : ℝ) * K_gs) * X + (c_dec : ℝ) := by
    have hW' : W ^ (d_filt * d_enc) ≤ W ^ d_w := hW_pow (d_filt * d_enc) (by omega)
    have hX1' := hX_pow (D_gc * d_cg * d_filt * d_enc) (D_gc * d_cg * d_filt * d_enc)
      hrate_enc (by omega)
    have hX2' : (2 : ℝ) ^ (δ * (ψ.length : ℝ)) ≤ X :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
    have h2' : (((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length : ℝ) + 1) ^
        d_enc ≤ K_encW * W ^ d_w + K_encP * X := by
      rw [mul_assoc K_encP] at hfilt_enc_pow
      have ha := mul_le_mul_of_nonneg_left hW' hK_encW0
      have hb := mul_le_mul_of_nonneg_left hX1' hK_encP0
      dsimp only [W, L] at ha hb ⊢; linarith only [hfilt_enc_pow, ha, hb]
    have h3' : (f r : ℝ) * ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) +
        2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) ≤ (f r : ℝ) * K_gs * X := by
      have ha := mul_le_mul_of_nonneg_left (hgs_pow.trans (mul_le_mul_of_nonneg_left hX2' hK_gs0))
        (Nat.cast_nonneg (f r))
      linarith only [ha]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add h2' h3') (Nat.cast_nonneg c_dec)
    linarith only [ht_dec, hmul]
  have hW1_dw : W ≤ W ^ d_w := by simpa using hW_pow 1 (by omega)
  have hCv_W : B_W ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast
    linarith [le_trans (le_max_left B_W B_P) (Nat.le_ceil (max B_W B_P)),
      Nat.cast_nonneg (α := ℝ) c_dec]
  have hCv_P : B_P ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast
    linarith [le_trans (le_max_right B_W B_P) (Nat.le_ceil (max B_W B_P)),
      Nat.cast_nonneg (α := ℝ) c_dec]
  have hCv_c : (c_dec : ℝ) ≤ (C_v : ℝ) := by
    dsimp only [C_v]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max B_W B_P⌉₊]
  push_cast
  have hTgc_X' : (C₀ : ℝ) * (2 : ℝ) ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
      (((encPair encUnary encCNF (r, ψ)).length : ℝ) + 1) ^ D_gc ≤ K_gc * X := by
    exact_mod_cast hTgc_X
  have hsum :
      (((encPair encCNF encBits (ψ, w)).length : ℝ) + (((encCNF ψ).length + (encCNF ψ).length : ℝ) +
        (C₀ : ℝ) * (2 : ℝ) ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
          (((encPair encUnary encCNF (r, ψ)).length : ℝ) + 1) ^ D_gc +
        (((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1) ^ d_cg) +
      (encPair encCNF encBits (ψ, w)).length +
      (((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1) ^ d_filt) +
      (t_dec (filterGraphByBits (SAT.groupClique r ψ).graph w) : ℝ) ≤
      B_W * W ^ d_w + B_P * X + (c_dec : ℝ) := by
    have hdistW : B_W * W ^ d_w =
        2 * W ^ d_w + (2 : ℝ) ^ d_filt * W ^ d_w + (c_dec : ℝ) * K_encW * W ^ d_w := by
      dsimp only [B_W]; ring
    have hdistP : B_P * X =
        6 * X + K_gc * X + K_cli ^ d_cg * X + K_filt * X +
        ((c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f r : ℝ) * K_gs) * X := by
      dsimp only [B_P]; ring
    linarith only [hPW, hL_X, hW1_dw, hpair_r_X, hTgc_X', hcg_X, hfilt_X, htdec_X, hdistW, hdistP]
  have hfin : B_W * W ^ d_w + B_P * X + (c_dec : ℝ) ≤ (C_v : ℝ) * (W ^ d_w + X) + (C_v : ℝ) := by
    have ha := mul_le_mul_of_nonneg_right hCv_W (by positivity : (0 : ℝ) ≤ W ^ d_w)
    have hb := mul_le_mul_of_nonneg_right hCv_P (by positivity : (0 : ℝ) ≤ X)
    linarith only [ha, hb, hCv_c]
  exact hsum.trans hfin

/-- **Master `rETH` Lower Bound for `⊕Clique` Deciders**: assuming `rETH`, no family of deciders
for `r`-clique parity can run in time `O(|enc G|^{d_enc} + f(r) · (|G| + 2)^{ε r})` for every
`ε > 0` (with fixed `d_enc` independent of `ε` and `r`). -/
theorem rETH_not_solvableInSubPolyExpTime_parityClique_of_dec
    (f : ℕ → ℕ) (d_enc : ℕ)
    (hdec : ∀ ε : ℝ, 0 < ε →
      ∀ r : ℕ, 1 ≤ r →
        ∃ (dec : Graph → Bool) (t : Graph → ℕ) (c : ℕ),
          ComputableInO dec encGraph encBool t t ∧
          (∀ G : Graph, (⟨G, r⟩ : CliqueInstance) ∈ ParityClique ↔ dec G = true) ∧
          (∀ G : Graph, (t G : ℝ) ≤ (c : ℝ) * (((encGraph G).length + 1 : ℝ) ^ d_enc +
            (f r : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) + (c : ℝ)))
    (hrETH : rETH) : False := by
  have hfilt_graph : ComputableInPolyTime
      (fun q : Graph × List Bool => filterGraphByBits q.1 q.2)
      (encPair encGraph encBits) encGraph :=
    computableInPolyTime_filterGraphByBits
  obtain ⟨d_filt, _, hfilt_deg⟩ := hfilt_graph.exists_degree
  obtain ⟨d_cg, _, hcg_deg⟩ :=
    (encCliqueInstance_graph_polyTime (ComputableInPolyTime.id' (encIn :=
      encCliqueInstance))).exists_degree
  obtain ⟨C₀, D_gc, hred_gc⟩ := SAT.exists_computableInO_groupClique
  obtain ⟨C_ℓ0, D_ℓ0, hℓ_param⟩ := exists_computableInO_seedLen
  let d_w : ℕ := max 1 (max d_filt (d_filt * d_enc))
  apply not_rETH_of_rp_threeSAT_length d_w ?_ hrETH
  intro δ hδ
  let M_scale : ℕ :=
    6 * (D_gc + 1) * (d_cg + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1)
  let r : ℕ := max 1 ⌈(M_scale : ℝ) / δ⌉₊
  have hr : 1 ≤ r := le_max_left _ _
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hM_le : (M_scale : ℝ) ≤ δ * (r : ℝ) := by
    have hceil : (M_scale : ℝ) / δ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ hδ).mp hceil]
  have hrate : ∀ a : ℕ, 3 * a ≤ M_scale → (3 * (a : ℝ)) / (r : ℝ) ≤ δ := fun a ha => by
    rw [div_le_iff₀ hr_pos]
    have haR : 3 * (a : ℝ) ≤ (M_scale : ℝ) := by exact_mod_cast ha
    linarith
  have hpos1 : 1 ≤ D_gc + 1 := Nat.succ_pos _
  have hpos2 : 1 ≤ d_cg + 1 := Nat.succ_pos _
  have hpos3 : 1 ≤ d_filt + 1 := Nat.succ_pos _
  have hpos4 : 1 ≤ d_enc + 1 := Nat.succ_pos _
  have hpos5 : 1 ≤ D_ℓ0 + 1 := Nat.succ_pos _
  have hM_ge : ∀ a₁ a₂ a₃ a₄ a₅ : ℕ,
      a₁ ≤ D_gc + 1 → a₂ ≤ d_cg + 1 → a₃ ≤ d_filt + 1 → a₄ ≤ d_enc + 1 → a₅ ≤ D_ℓ0 + 1 →
      3 * (a₁ * a₂ * a₃ * a₄ * a₅) ≤ M_scale := fun a₁ a₂ a₃ a₄ a₅ h1 h2 h3 h4 h5 => by
    have hprod : a₁ * a₂ * a₃ * a₄ * a₅ ≤
        (D_gc + 1) * (d_cg + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    dsimp only [M_scale]
    calc 3 * (a₁ * a₂ * a₃ * a₄ * a₅)
        ≤ 6 * ((D_gc + 1) * (d_cg + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1)) :=
          Nat.mul_le_mul (by decide) hprod
      _ = 6 * (D_gc + 1) * (d_cg + 1) * (d_filt + 1) * (d_enc + 1) * (D_ℓ0 + 1) := by ring
  have hrate_Dgc : (3 * (D_gc : ℝ)) / (r : ℝ) ≤ δ := hrate D_gc (by
    simpa using hM_ge D_gc 1 1 1 1 (Nat.le_succ _) hpos2 hpos3 hpos4 hpos5)
  have hrate_Dℓ : (3 * (D_ℓ0 : ℝ)) / (r : ℝ) ≤ δ := hrate D_ℓ0 (by
    simpa using hM_ge 1 1 1 1 D_ℓ0 hpos1 hpos2 hpos3 hpos4 (Nat.le_succ _))
  have hrate_1 : (3 : ℝ) / (r : ℝ) ≤ δ := by
    have h := hrate 1 (by simpa using hM_ge 1 1 1 1 1 hpos1 hpos2 hpos3 hpos4 hpos5)
    simpa using h
  have hrate_cg : (3 * ((D_gc * d_cg : ℕ) : ℝ)) / (r : ℝ) ≤ δ := hrate (D_gc * d_cg) (by
    simpa using hM_ge D_gc d_cg 1 1 1 (Nat.le_succ _) (Nat.le_succ _) hpos3 hpos4 hpos5)
  have hrate_filt : (3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ)) / (r : ℝ) ≤ δ :=
    hrate (D_gc * d_cg * d_filt) (by
      simpa using hM_ge D_gc d_cg d_filt 1 1
        (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) hpos4 hpos5)
  have hrate_enc : (3 * ((D_gc * d_cg * d_filt * d_enc : ℕ) : ℝ)) / (r : ℝ) ≤ δ :=
    hrate (D_gc * d_cg * d_filt * d_enc) (by
      simpa using hM_ge D_gc d_cg d_filt d_enc 1
        (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _) hpos5)
  -- Obtain the `r`-clique parity decider at `ε := δ / 12`
  let ε : ℝ := δ / 12
  have hε_pos : 0 < ε := by positivity
  obtain ⟨dec, t_dec, c_dec, hdec_O, hdec_iff, ht_dec⟩ := hdec ε hε_pos r hr
  -- Seed length `ℓ m := r * 2 ^ (3 * ((m + r - 1) / r))`
  let ℓ : ℕ → ℕ := fun m => r * 2 ^ (3 * ((m + r - 1) / r))
  have hℓ_mono : Monotone ℓ := fun a b hab => by
    dsimp only [ℓ]
    exact Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 3 (Nat.div_le_div_right (by omega))))
  have hℓ_le : ∀ m : ℕ, (ℓ m : ℝ) ≤ ((r * 8 : ℕ) : ℝ) * (2 : ℝ) ^ (δ * (m : ℝ)) := fun m => by
    have h2 := two_pow_ceil_div_le (D := 1) hr m
    simp only [one_mul, mul_one, Nat.cast_one] at h2
    have h2' : ((2 ^ (3 * ((m + r - 1) / r)) : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ (δ * (m : ℝ)) :=
      h2.trans (by
        have hexp : (3 : ℝ) / (r : ℝ) * (m : ℝ) ≤ δ * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hrate_1 (Nat.cast_nonneg m)
        have h23 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
        rw [h23]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num))
    dsimp only [ℓ]
    push_cast
    calc (r : ℝ) * (2 : ℝ) ^ (3 * ((m + r - 1) / r))
        ≤ (r : ℝ) * (8 * (2 : ℝ) ^ (δ * (m : ℝ))) := by
          gcongr; exact_mod_cast h2'
      _ = (r : ℝ) * 8 * (2 : ℝ) ^ (δ * (m : ℝ)) := by ring
  have hprep_ℓ : ComputableInO (fun m : ℕ => (r, m)) encUnary (encPair encUnary encUnary)
      (fun m => (encUnary m).length + (encUnary m).length)
      (fun m => (encUnary m).length + (encUnary m).length) :=
    (ComputableInO.const r).prod ComputableInO.id'
  have hℓ_O := hℓ_param.comp hprep_ℓ
  -- Bound `T_ℓ m`
  let Lr_u : ℕ := 2 * r + 2
  have hTℓ_le : ∀ m : ℕ,
      ((((encUnary m).length + (encUnary m).length) +
        C_ℓ0 * 2 ^ (D_ℓ0 * (3 * ((m + r - 1) / r))) *
          ((encPair encUnary encUnary (r, m)).length + 1) ^ D_ℓ0 : ℕ) : ℝ) ≤
      ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * Lr_u ^ D_ℓ0 : ℕ) : ℝ) *
        (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) +
        ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * Lr_u ^ D_ℓ0 : ℕ) : ℝ) := by
    intro m
    have hpair_m : (encPair encUnary encUnary (r, m)).length + 1 ≤ Lr_u * (m + 1) := by
      have hlen : (encPair encUnary encUnary (r, m)).length = 2 * r + 1 + m := by
        simp [encPair]
      dsimp only [Lr_u]; nlinarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpow_m : (((encPair encUnary encUnary (r, m)).length + 1 : ℕ) : ℝ) ^ D_ℓ0 ≤
        (Lr_u : ℝ) ^ D_ℓ0 * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
      have h1 : (((encPair encUnary encUnary (r, m)).length + 1 : ℕ) : ℝ) ^ D_ℓ0 ≤
          ((Lr_u : ℝ) * ((m : ℝ) + 1)) ^ D_ℓ0 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair_m) D_ℓ0
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (le_max_right 1 D_ℓ0))
        (by positivity))
    have h2m : ((2 ^ (D_ℓ0 * (3 * ((m + r - 1) / r))) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (3 * D_ℓ0) * (2 : ℝ) ^ (δ * (m : ℝ)) :=
      (two_pow_ceil_div_le (D := D_ℓ0) hr m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hrate_Dℓ (Nat.cast_nonneg m))) (by positivity))
    have hm1 : ((encUnary m).length + (encUnary m).length : ℝ) ≤
        2 * ((2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0)) := by
      have hlen : (encUnary m).length = m := by simp
      rw [hlen]
      have hY : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (m : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hP : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
        simpa using pow_le_pow_right₀ (by linarith) (le_max_left 1 D_ℓ0)
      nlinarith
    have hterm2 : (C_ℓ0 : ℝ) * ((2 ^ (D_ℓ0 * (3 * ((m + r - 1) / r))) : ℕ) : ℝ) *
        (((encPair encUnary encUnary (r, m)).length + 1 : ℕ) : ℝ) ^ D_ℓ0 ≤
        ((C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (Lr_u : ℝ) ^ D_ℓ0) *
          (2 : ℝ) ^ (δ * (m : ℝ)) * ((m : ℝ) + 1) ^ (max 1 D_ℓ0) := by
      calc _ ≤ (C_ℓ0 : ℝ) * ((2 : ℝ) ^ (3 * D_ℓ0) * (2 : ℝ) ^ (δ * (m : ℝ))) *
            ((Lr_u : ℝ) ^ D_ℓ0 * ((m : ℝ) + 1) ^ (max 1 D_ℓ0)) := by gcongr
        _ = _ := by ring
    push_cast at h2m hpow_m hterm2 ⊢
    nlinarith [show (0 : ℝ) ≤ 2 + (C_ℓ0 : ℝ) * (2 : ℝ) ^ (3 * D_ℓ0) * (Lr_u : ℝ) ^ D_ℓ0 by
      positivity]
  -- Define verifier `V (ψ, w) := dec (filterGraphByBits (SAT.groupClique r ψ).graph w)`
  let encPW := encPair encCNF encBits
  let V : CNF ℕ × List Bool → Bool := fun p =>
    dec (filterGraphByBits (SAT.groupClique r p.1).graph p.2)
  have hfst : ComputableInO (fun p : CNF ℕ × List Bool => p.1) encPW encCNF
      (fun p => (encPW p).length) (fun p => (encPW p).length) :=
    ComputableInO.id'.fst'
  have hsnd : ComputableInO (fun p : CNF ℕ × List Bool => p.2) encPW encBits
      (fun p => (encPW p).length) (fun p => (encPW p).length) :=
    ComputableInO.id'.snd'
  have hpair_r : ComputableInO (fun ψ : CNF ℕ => (r, ψ)) encCNF (encPair encUnary encCNF)
      (fun ψ => (encCNF ψ).length + (encCNF ψ).length)
      (fun ψ => (encCNF ψ).length + (encCNF ψ).length) :=
    (ComputableInO.const r).prod ComputableInO.id'
  have hgc_r := hred_gc.comp hpair_r
  have hgraph_r := hcg_deg.inO.comp hgc_r
  have hfg := hfilt_deg.inO.comp ((hgraph_r.comp hfst).prod hsnd)
  have hV_O := hdec_O.comp hfg
  -- Extract space/length constants for `hred_gc`, `hcg_deg`, `hfilt_deg`
  obtain ⟨c_gc_len, -, hgc_len⟩ := hred_gc
  obtain ⟨c_cg_len, -, hcg_len⟩ := hcg_deg.inO
  obtain ⟨c_fg_len, -, hfg_len⟩ := hfilt_deg.inO
  -- Step-by-step encoding-length & runtime bounds for `V (ψ, w)`
  let Lr_c : ℕ := (frame (encUnary r)).length + 1
  have hpair_r_le : ∀ ψ : CNF ℕ,
      (((encPair encUnary encCNF (r, ψ)).length : ℝ) + 1) ≤
        (Lr_c : ℝ) * (((encCNF ψ).length : ℝ) + 1) := fun ψ => by
    have hlen : (encPair encUnary encCNF (r, ψ)).length =
        (frame (encUnary r)).length + (encCNF ψ).length := by simp [encPair]
    rw [hlen]; dsimp only [Lr_c]; push_cast; nlinarith
  let K_gc : ℝ := (C₀ : ℝ) * (2 : ℝ) ^ (3 * D_gc) * (Lr_c : ℝ) ^ D_gc
  have hTgc_le : ∀ ψ : CNF ℕ,
      ((C₀ * 2 ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
        ((encPair encUnary encCNF (r, ψ)).length + 1) ^ D_gc : ℕ) : ℝ) ≤
      K_gc * (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ D_gc := fun ψ => by
    have h2 := two_pow_ceil_div_le (D := D_gc) hr ψ.length
    have hp := pow_le_pow_left₀ (by positivity) (hpair_r_le ψ) D_gc
    rw [mul_pow] at hp
    push_cast at h2 ⊢
    change (C₀ : ℝ) * (2 : ℝ) ^ (D_gc * (3 * ((ψ.length + r - 1) / r))) *
      (((encPair encUnary encCNF (r, ψ)).length : ℝ) + 1) ^ D_gc ≤ _
    calc _ ≤ (C₀ : ℝ) * ((2 : ℝ) ^ (3 * D_gc) *
            (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ))) *
          ((Lr_c : ℝ) ^ D_gc * (((encCNF ψ).length : ℝ) + 1) ^ D_gc) := by gcongr
      _ = K_gc * (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
          (((encCNF ψ).length : ℝ) + 1) ^ D_gc := by dsimp only [K_gc]; ring
  let K_cli : ℝ := (c_gc_len : ℝ) * K_gc + (c_gc_len : ℝ) + 1
  have hcli_len : ∀ ψ : CNF ℕ,
      ((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1 ≤
      K_cli * (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ D_gc := fun ψ => by
    have h1 : ((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1 ≤
        (c_gc_len : ℝ) * ((C₀ * 2 ^ (D_gc * (3 * SAT.GroupClique.blockSize ψ r)) *
          ((encPair encUnary encCNF (r, ψ)).length + 1) ^ D_gc : ℕ) : ℝ) +
          ((c_gc_len : ℝ) + 1) := by
      have := Nat.add_le_add_right (hgc_len (r, ψ)) 1
      exact_mod_cast this.trans (by ring_nf; omega)
    have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 * (D_gc : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ D_gc :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) (by positivity))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encCNF ψ).length]))
    have h2 := hTgc_le ψ
    dsimp only [K_cli]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_gc_len)]
  let K_G : ℝ := (c_cg_len : ℝ) * K_cli ^ d_cg + (c_cg_len : ℝ) + 1
  have hG_len : ∀ ψ : CNF ℕ,
      ((encGraph (SAT.groupClique r ψ).graph).length : ℝ) + 1 ≤
      K_G * (2 : ℝ) ^ ((3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg) := fun ψ => by
    have hpow := pow_le_pow_left₀ (by positivity) (hcli_len ψ) d_cg
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← pow_mul] at hpow
    have hexp_eq : 3 * (D_gc : ℝ) / (r : ℝ) * (ψ.length : ℝ) * (d_cg : ℝ) =
        3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ) * (ψ.length : ℝ) := by push_cast; ring
    rw [hexp_eq] at hpow
    have h1 : ((encGraph (SAT.groupClique r ψ).graph).length : ℝ) + 1 ≤
        (c_cg_len : ℝ) * (((encCliqueInstance (SAT.groupClique r ψ)).length : ℝ) + 1) ^ d_cg +
          ((c_cg_len : ℝ) + 1) := by
      have hle : ((encGraph (SAT.groupClique r ψ).graph).length + 1 : ℝ) ≤
          (c_cg_len * (((encCliqueInstance (SAT.groupClique r ψ)).length + 1) ^ d_cg + 1) + 1 :
            ℕ) :=
        by exact_mod_cast Nat.add_le_add_right (hcg_len (SAT.groupClique r ψ)) 1
      push_cast at hle
      linarith
    have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ ((3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) (by positivity))
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encCNF ψ).length]))
    dsimp only [K_G]
    nlinarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg c_cg_len)]
  -- Bound `((encPair encGraph encBits (G, w)).length + 1) ^ d_filt`
  let K_filt : ℝ := (2 : ℝ) ^ d_filt * (2 * K_G) ^ d_filt
  have hfilt_pow : ∀ (ψ : CNF ℕ) (w : List Bool),
      (((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1) ^ d_filt ≤
      (2 : ℝ) ^ d_filt * ((w.length : ℝ) + 1) ^ d_filt +
      K_filt * (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt) := fun ψ w => by
    have hlen : ((encPair encGraph encBits ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1 ≤
        2 * (((encGraph (SAT.groupClique r ψ).graph).length : ℝ) + 1) + ((w.length : ℝ) + 1) := by
      have h := length_encPair ((SAT.groupClique r ψ).graph, w) (enc₁ := encGraph) (enc₂ := encBits)
      simp only [encBits, Function.Embedding.refl_apply] at h ⊢
      rw [h]; push_cast; linarith
    have h1 := (pow_le_pow_left₀ (by positivity) hlen d_filt).trans
      (add_pow_le_two_pow_mul_add_pow (by positivity) (by positivity) d_filt)
    have h2 : (2 * (((encGraph (SAT.groupClique r ψ).graph).length : ℝ) + 1)) ^ d_filt ≤
        (2 * K_G) ^ d_filt *
          (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
          (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt) := by
      have hG := mul_le_mul_of_nonneg_left (hG_len ψ) (by norm_num : (0 : ℝ) ≤ 2)
      have hp := pow_le_pow_left₀ (by positivity) hG d_filt
      have hrw : (2 * (K_G * (2 : ℝ) ^ ((3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ)) *
          (ψ.length : ℝ)) * (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg))) ^ d_filt =
          (2 * K_G) ^ d_filt *
            (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
            (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt) := by
        rw [show (2 : ℝ) * (K_G * (2 : ℝ) ^ ((3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ)) *
            (ψ.length : ℝ)) * (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg)) =
            (2 * K_G) * (2 : ℝ) ^ ((3 * ((D_gc * d_cg : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
              (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg) by ring]
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          ← pow_mul]
        congr 1; congr 1; congr 1; push_cast; ring
      exact hp.trans_eq hrw
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d_filt)
    dsimp only [K_filt]
    linarith
  -- Bound `((encGraph (filterGraphByBits G w)).length + 1) ^ d_enc`
  let K_encW : ℝ :=
    (2 : ℝ) ^ d_enc * ((c_fg_len : ℝ) * (2 : ℝ) ^ d_filt + (c_fg_len : ℝ) + 1) ^ d_enc
  let K_encP : ℝ := (2 : ℝ) ^ d_enc * ((c_fg_len : ℝ) * K_filt) ^ d_enc
  have hfilt_enc_pow : ∀ (ψ : CNF ℕ) (w : List Bool),
      (((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length : ℝ) + 1) ^ d_enc ≤
      K_encW * ((w.length : ℝ) + 1) ^ (d_filt * d_enc) +
      K_encP * (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt * d_enc : ℕ) : ℝ) / (r : ℝ)) *
        (ψ.length : ℝ)) * (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt * d_enc) := by
    intro ψ w
    have hlen1 : ((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length : ℝ) + 1 ≤
        (c_fg_len : ℝ) * (((encPair encGraph encBits
          ((SAT.groupClique r ψ).graph, w)).length : ℝ) + 1) ^ d_filt +
          ((c_fg_len : ℝ) + 1) := by
      have hle : ((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length + 1 : ℝ) ≤
          (c_fg_len * (((encPair encGraph encBits
            ((SAT.groupClique r ψ).graph, w)).length + 1) ^ d_filt + 1) + 1 : ℕ) :=
        by exact_mod_cast Nat.add_le_add_right (hfg_len ((SAT.groupClique r ψ).graph, w)) 1
      push_cast at hle
      linarith
    have hw1 : (1 : ℝ) ≤ ((w.length : ℝ) + 1) ^ d_filt :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) w.length])
    have hlin : ((encGraph (filterGraphByBits (SAT.groupClique r ψ).graph w)).length : ℝ) + 1 ≤
        ((c_fg_len : ℝ) * (2 : ℝ) ^ d_filt + (c_fg_len : ℝ) + 1) * ((w.length : ℝ) + 1) ^ d_filt +
        ((c_fg_len : ℝ) * K_filt) *
          (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
          (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt) := by
      have := mul_le_mul_of_nonneg_left (hfilt_pow ψ w) (Nat.cast_nonneg c_fg_len)
      nlinarith
    have h1 := (pow_le_pow_left₀ (by positivity) hlin d_enc).trans
      (add_pow_le_two_pow_mul_add_pow (by positivity) (by positivity) d_enc)
    have hA : (((c_fg_len : ℝ) * (2 : ℝ) ^ d_filt + (c_fg_len : ℝ) + 1) *
        ((w.length : ℝ) + 1) ^ d_filt) ^ d_enc =
        ((c_fg_len : ℝ) * (2 : ℝ) ^ d_filt + (c_fg_len : ℝ) + 1) ^ d_enc *
          ((w.length : ℝ) + 1) ^ (d_filt * d_enc) := by
      rw [mul_pow, ← pow_mul]
    have hB : (((c_fg_len : ℝ) * K_filt) *
        (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
        (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt)) ^ d_enc =
        ((c_fg_len : ℝ) * K_filt) ^ d_enc *
          (2 : ℝ) ^ ((3 * ((D_gc * d_cg * d_filt * d_enc : ℕ) : ℝ) / (r : ℝ)) * (ψ.length : ℝ)) *
          (((encCNF ψ).length : ℝ) + 1) ^ (D_gc * d_cg * d_filt * d_enc) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← pow_mul]
      congr 1; congr 1; congr 1; push_cast; ring
    rw [hA, hB] at h1
    dsimp only [K_encW, K_encP]
    linarith
  -- Bound `(graphSize (filterGraphByBits (groupClique r ψ).graph w) + 2) ^ (ε * r)`
  let K_gs : ℝ := ((4 * r ^ 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) * (2 : ℝ) ^ (6 * ε * (r : ℝ))
  have hgs_pow : ∀ (ψ : CNF ℕ) (w : List Bool),
      ((graphSize (filterGraphByBits (SAT.groupClique r ψ).graph w) + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ)) ≤
      K_gs * (2 : ℝ) ^ (δ * (ψ.length : ℝ)) := fun ψ w =>
    parityClique_gs_pow_aux hr hε_pos (by dsimp only [ε]; linarith) ψ w
  -- Assemble final constants for `not_rETH_of_rp_threeSAT_length`
  let e_ℓ : ℕ := max 1 D_ℓ0
  let C_ℓ : ℕ := max (r * 8) (2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * Lr_u ^ D_ℓ0)
  let e_v : ℕ := max 1 (max D_gc (max (D_gc * d_cg)
    (max (D_gc * d_cg * d_filt) (D_gc * d_cg * d_filt * d_enc))))
  let B_W : ℝ := 2 + (2 : ℝ) ^ d_filt + (c_dec : ℝ) * K_encW
  let B_P : ℝ := 6 + K_gc + K_cli ^ d_cg + K_filt +
    (c_dec : ℝ) * K_encP + (c_dec : ℝ) * (f r : ℝ) * K_gs
  let C_v : ℕ := ⌈max B_W B_P⌉₊ + c_dec + 1
  let ε_err : ℝ := 1 - (1 / 2 : ℝ) ^ r
  have h2pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
  have h2pow_le : (1 / 2 : ℝ) ^ r ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
      _ = 1 / 2 := pow_one _
  refine ⟨ε_err, by dsimp only [ε_err]; linarith, by dsimp only [ε_err]; linarith,
    ℓ, V, _, _, _, _, C_ℓ, C_v, e_ℓ, e_v, hℓ_mono, ?_, hℓ_O, ?_, hV_O, ?_, fun _ _ => le_rfl,
    ?_, ?_, ?_⟩
  · intro m
    exact (hℓ_le m).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_left (r * 8) _) (by positivity))
  · intro m
    have hC : ((2 + C_ℓ0 * 2 ^ (3 * D_ℓ0) * Lr_u ^ D_ℓ0 : ℕ) : ℝ) ≤ (C_ℓ : ℝ) := by
      exact_mod_cast le_max_right (r * 8) _
    have h1 := hTℓ_le m
    dsimp only [e_ℓ]
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (δ * (m : ℝ)))
      (pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (max 1 D_ℓ0))]
  · intro ψ w
    dsimp only [Function.comp_apply, encPW]
    exact parityClique_verifier_time_aux hδ.le (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) hrate_Dgc hrate_cg hrate_filt hrate_enc
      ψ w (hTgc_le ψ) (hcli_len ψ) (hfilt_pow ψ w) (hfilt_enc_pow ψ w) (hgs_pow ψ w) (ht_dec _)
  · -- Prefix independence: `V (ψ, u ++ rest) = V (ψ, u)` when `u.length = ℓ ψ.length`
    intro ψ u rest hu
    dsimp only [V]
    have hlen : (SAT.groupClique r ψ).graph.distinctVertices.length ≤ u.length := by
      rw [hu, Graph.length_distinctVertices]
      exact (List.toFinset_card_le _).trans (SAT.length_groupClique_vertices_le r ψ)
    have htake : (u.take (SAT.groupClique r ψ).graph.distinctVertices.length).length =
        (SAT.groupClique r ψ).graph.distinctVertices.length := by simp [hlen]
    conv_lhs => rw [← List.take_append_drop (SAT.groupClique r ψ).graph.distinctVertices.length u,
      List.append_assoc, filterGraphByBits_prefix _ _ _ htake]
    conv_rhs => rw [← List.take_append_drop (SAT.groupClique r ψ).graph.distinctVertices.length u,
      filterGraphByBits_prefix _ _ _ htake]
  · -- Soundness on NO-instances
    intro ψ hψ w
    dsimp only [V]
    have hnot : SAT.groupClique r ψ ∉ Clique := by
      rwa [SAT.groupClique_mem_Clique_iff hr]
    have hnot' : (⟨(SAT.groupClique r ψ).graph, r⟩ : CliqueInstance) ∉ Clique := by
      have hm : (SAT.groupClique r ψ).m = r := SAT.groupClique_snd hr ψ
      rwa [show (⟨(SAT.groupClique r ψ).graph, r⟩ : CliqueInstance) = SAT.groupClique r ψ by
        cases h : SAT.groupClique r ψ with | mk g m => rw [h] at hm; dsimp only at hm ⊢; rw [hm]]
    have hempty : cliqueIndexFamily (SAT.groupClique r ψ).graph r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      exact hnot' ((cliqueIndexFamily_nonempty_iff _ r).mp ⟨C, hC⟩)
    have hzero : subgraphCount (⊤ : SimpleGraph (Fin r))
        (filterGraphByBits (SAT.groupClique r ψ).graph w).induced = 0 := by
      rw [subgraphCount_top_filterGraphByBits, hempty]; simp
    have hnotP : (⟨filterGraphByBits (SAT.groupClique r ψ).graph w, r⟩ : CliqueInstance) ∉
        ParityClique := by
      simp [ParityClique_def, hzero]
    exact Bool.eq_false_iff.mpr fun ht => hnotP ((hdec_iff _).mpr ht)
  · -- Completeness on YES-instances (via Boolean Möbius Parity Isolation!)
    intro ψ hψ
    have hmem : SAT.groupClique r ψ ∈ Clique := (SAT.groupClique_mem_Clique_iff hr ψ).mpr hψ
    have hmem' : (⟨(SAT.groupClique r ψ).graph, r⟩ : CliqueInstance) ∈ Clique := by
      have hm : (SAT.groupClique r ψ).m = r := SAT.groupClique_snd hr ψ
      rwa [show (⟨(SAT.groupClique r ψ).graph, r⟩ : CliqueInstance) = SAT.groupClique r ψ by
        cases h : SAT.groupClique r ψ with | mk g m => rw [h] at hm; dsimp only at hm ⊢; rw [hm]]
    have hne : (cliqueIndexFamily (SAT.groupClique r ψ).graph r).Nonempty :=
      (cliqueIndexFamily_nonempty_iff _ r).mpr hmem'
    have hunif := cliqueIndexFamily_uniform (SAT.groupClique r ψ).graph r
    have hn_le : (SAT.groupClique r ψ).graph.distinctVertices.length ≤ ℓ ψ.length := by
      rw [Graph.length_distinctVertices]
      exact (List.toFinset_card_le _).trans (SAT.length_groupClique_vertices_le r ψ)
    exact acceptCount_not_le_of_parityIsolation V ψ hn_le
      (cliqueIndexFamily (SAT.groupClique r ψ).graph r) hne hunif
      (fun u hu rest => by dsimp only [V]; rw [filterGraphByBits_prefix _ u rest hu])
      (fun w => by
        dsimp only [V]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← hdec_iff]
        change Odd (subgraphCount (⊤ : SimpleGraph (Fin r))
          (filterGraphByBits (SAT.groupClique r ψ).graph (List.ofFn w)).induced) ↔ _
        rw [subgraphCount_top_filterGraphByBits]
        refine iff_of_eq (congrArg (fun S : Finset _ => Odd S.card) ?_)
        ext C
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        refine forall₂_congr fun i _ => ?_
        simp [List.getD_eq_getElem?_getD])

/-- **Tight `rETH` Lower Bound for `⊕Clique`**: assuming `rETH`, `⊕Clique` cannot be decided in
time `f(k) · |G|^{o(k)}`. -/
theorem rETH_not_solvableInSubPolyExpTime_parityClique (hrETH : rETH) :
    ¬SolvableInSubPolyExpTime encCliqueInstance ParityClique
      CliqueInstance.m CliqueInstance.m (fun x => graphSize x.graph) := by
  rintro ⟨f, hsub⟩
  have hmk : ComputableInPolyTime (fun p : Graph × ℕ => (⟨p.1, p.2⟩ : CliqueInstance))
      (encPair encGraph encNat) encCliqueInstance :=
    encCliqueInstance_mk_polyTime (ComputableInPolyTime.fst encGraph encNat)
      (ComputableInPolyTime.snd encGraph encNat)
  obtain ⟨d_mk, _, hmk_deg⟩ := hmk.exists_degree
  refine rETH_not_solvableInSubPolyExpTime_parityClique_of_dec f (max 1 d_mk) (fun ε hε r hr => ?_)
    hrETH
  obtain ⟨dec, t_dec, c_dec, hdec_O, hdec_iff, ht_dec⟩ :=
    DecidableInTimeO.exists_computableInO (hsub ε hε)
  have hprep : ComputableInO (fun G : Graph => (G, r)) encGraph (encPair encGraph encNat)
      (fun G => (encGraph G).length + (encGraph G).length)
      (fun G => (encGraph G).length + (encGraph G).length) :=
    ComputableInO.id'.prod (ComputableInO.const r)
  have hmk_r := hmk_deg.inO.comp hprep
  have hcomp := hdec_O.comp hmk_r
  let Lr : ℕ := (encNat r).length + 3
  let C : ℕ := max c_dec (2 + Lr ^ d_mk)
  refine ⟨fun G => dec ⟨G, r⟩, _, C, hcomp, fun G => hdec_iff ⟨G, r⟩, fun G => ?_⟩
  have hpair : (encPair encGraph encNat (G, r)).length + 1 ≤ Lr * ((encGraph G).length + 1) := by
    have h := length_encPair (G, r) (enc₁ := encGraph) (enc₂ := encNat)
    rw [h]; dsimp only [Lr]; nlinarith
  have hpow : (((encPair encGraph encNat (G, r)).length : ℝ) + 1) ^ d_mk ≤
      (Lr : ℝ) ^ d_mk * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
    have h1 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair :
      ((encPair encGraph encNat (G, r)).length : ℝ) + 1 ≤
        (Lr : ℝ) * (((encGraph G).length : ℝ) + 1)) d_mk
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encGraph G).length])
        (le_max_right 1 d_mk)) (by positivity))
  have hlin : (((encGraph G).length : ℝ) + 1) ≤
      (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
    simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encGraph G).length])
      (le_max_left 1 d_mk)
  have ht := ht_dec ⟨G, r⟩
  dsimp only [Function.comp_apply] at ht ⊢
  have hC1 : (2 : ℝ) + (Lr : ℝ) ^ d_mk ≤ (C : ℝ) := by
    exact_mod_cast le_max_right c_dec (2 + Lr ^ d_mk)
  have hC2 : (c_dec : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left c_dec (2 + Lr ^ d_mk)
  have hmul1 : (2 + (Lr : ℝ) ^ d_mk) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) ≤
      (C : ℝ) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) :=
    mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hmul2 : (c_dec : ℝ) * ((f r : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) ≤
      (C : ℝ) * ((f r : ℝ) * ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  push_cast at ht hmul2 ⊢
  linarith

end ParityCliqueLowerBound

/-! ### 3. Monotonicity, Sub-Logarithmic Transfer, and Clique Subgraph Classes -/

section SubgraphFineGrainedHelpers

/-- Any `f(κ a) · |host a|^{o(μ a / log μ a)}` algorithm is also an `f(κ a) · |host a|^{o(μ a)}`
algorithm (since `μ a / max 1 (log (μ a)) ≤ μ a`). -/
theorem solvableInSubPolyExpTime_of_subLogExpTime {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {κ μ hostSize : α → ℕ}
    (h : SolvableInSubLogExpTime enc A κ μ hostSize) :
    SolvableInSubPolyExpTime enc A κ μ hostSize := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun ε hε => DecidableInTimeO.mono (hf ε hε) 1 (fun a => ?_) (fun _ => by positivity)⟩
  rw [Nat.cast_one, one_mul]
  have hle : (f (κ a) : ℝ) * ((hostSize a + 2 : ℕ) : ℝ) ^
      (ε * ((μ a : ℝ) / max 1 (Real.log (μ a : ℝ)))) ≤
      (f (κ a) : ℝ) * ((hostSize a + 2 : ℕ) : ℝ) ^ (ε * (μ a : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hbase : (1 : ℝ) ≤ ((hostSize a + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ hostSize a + 2)
    refine Real.rpow_le_rpow_of_exponent_le hbase ?_
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact div_le_self (Nat.cast_nonneg _) (le_max_left 1 _)
  linarith

/-- Monotonicity of `SolvableInSubPolyExpTime` under pattern-class inclusion `ℋ₁ ⊆ ℋ₂`. -/
theorem solvableInSubPolyExpTime_of_subset {ℋ₁ ℋ₂ : Set Graph} (hsub : ℋ₁ ⊆ ℋ₂)
    (h : SolvableInSubPolyExpTime (encSubInstanceOn ℋ₂) (ParitySub ℋ₂)
      (paramSub ℋ₂) (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)) :
    SolvableInSubPolyExpTime (encSubInstanceOn ℋ₁) (ParitySub ℋ₁)
      (paramSub ℋ₁) (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)
        := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun ε hε => ?_⟩
  obtain ⟨c, t, s, ht, k, Q, hfin, tm, hcomp⟩ := hf ε hε
  let emb : SubInstanceOn ℋ₁ → SubInstanceOn ℋ₂ := fun x => ⟨x.1, hsub x.2⟩
  exact ⟨c, fun x => t (emb x), fun x => s (emb x), fun x => ht (emb x),
    k, Q, hfin, tm, fun x => hcomp (emb x)⟩

/-- Monotonicity of `SolvableInSubLogExpTime` under pattern-class inclusion `ℋ₁ ⊆ ℋ₂`. -/
theorem solvableInSubLogExpTime_of_subset {ℋ₁ ℋ₂ : Set Graph} (hsub : ℋ₁ ⊆ ℋ₂)
    (h : SolvableInSubLogExpTime (encSubInstanceOn ℋ₂) (ParitySub ℋ₂)
      (paramSub ℋ₂) (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)) :
    SolvableInSubLogExpTime (encSubInstanceOn ℋ₁) (ParitySub ℋ₁)
      (paramSub ℋ₁) (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)
        := by
  rcases h with ⟨f, hf⟩
  refine ⟨f, fun ε hε => ?_⟩
  obtain ⟨c, t, s, ht, k, Q, hfin, tm, hcomp⟩ := hf ε hε
  let emb : SubInstanceOn ℋ₁ → SubInstanceOn ℋ₂ := fun x => ⟨x.1, hsub x.2⟩
  exact ⟨c, fun x => t (emb x), fun x => s (emb x), fun x => ht (emb x),
    k, Q, hfin, tm, fun x => hcomp (emb x)⟩

/-- Canonical `k`-clique graph on vertices `0, ..., k - 1`. -/
def completeGraph (k : ℕ) : Graph where
  vertices := List.range k
  edges := (List.range k).flatMap fun i => (List.range k).filterMap fun j =>
    if i < j then some (i, j) else none

theorem completeGraph_distinctVertices_length (k : ℕ) :
    (completeGraph k).distinctVertices.length = k := by
  rw [Graph.length_distinctVertices, completeGraph, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range]

theorem completeGraph_adj_iff (k a b : ℕ) :
    (completeGraph k).toSimpleGraph.Adj a b ↔ a < k ∧ b < k ∧ a ≠ b := by
  unfold completeGraph Graph.toSimpleGraph
  simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨hne, ⟨i, hi, j, hj, hlt⟩ | ⟨i, hi, j, hj, hlt⟩⟩
    · split_ifs at hlt with h
      cases Option.some.inj hlt; exact ⟨hi, hj, hne⟩
    · split_ifs at hlt with h
      cases Option.some.inj hlt; exact ⟨hj, hi, hne⟩
  · rintro ⟨ha, hb, hne⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨a, ha, b, hb, by simp [h]⟩
    · exact Or.inr ⟨b, hb, a, ha, by simp [h]⟩

/-- `(completeGraph k).induced` is isomorphic to the complete graph `⊤` on `Fin k`. -/
def completeGraph_induced_iso (k : ℕ) :
    (completeGraph k).induced ≃g (⊤ : SimpleGraph (Fin k)) where
  toFun v := ⟨v.1, List.mem_range.mp v.2⟩
  invFun i := ⟨i.1, List.mem_range.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change (⟨a.1, List.mem_range.mp a.2⟩ : Fin k) ≠ ⟨b.1, List.mem_range.mp b.2⟩ ↔
      (completeGraph k).toSimpleGraph.Adj a.1 b.1
    rw [completeGraph_adj_iff]
    have ha := List.mem_range.mp a.2
    have hb := List.mem_range.mp b.2
    constructor
    · intro hne; exact ⟨ha, hb, fun h => hne (Fin.ext h)⟩
    · rintro ⟨_, _, hne⟩ h; exact hne (congrArg Fin.val h)

/-- If a graph class `ℋ` contains `completeGraph r` for every `r ≥ 1`, then under `rETH`,
`⊕Sub(ℋ)` cannot be decided in time `f(|H|) · |G|^{o(|V(H)|)}`. -/
theorem rETH_not_solvableInSubPolyExpTime_paritySub_of_cliques {ℋ : Set Graph}
    (hcliques : ∀ r : ℕ, 1 ≤ r → completeGraph r ∈ ℋ) (hrETH : rETH) :
    ¬SolvableInSubPolyExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
      (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length) (fun x => graphSize x.1.host)
        := by
  rintro ⟨f, hsub⟩
  have hmk : ComputableInPolyTime (fun p : Graph × Graph => (⟨p.1, p.2⟩ : SubInstance))
      (encPair encGraph encGraph) encSubInstance :=
    encSubInstance_mk_polyTime (ComputableInPolyTime.fst encGraph encGraph)
      (ComputableInPolyTime.snd encGraph encGraph)
  obtain ⟨d_mk, _, hmk_deg⟩ := hmk.exists_degree
  refine rETH_not_solvableInSubPolyExpTime_parityClique_of_dec
    (fun r => f (graphSize (completeGraph r))) (max 1 d_mk) (fun ε hε r hr => ?_) hrETH
  obtain ⟨dec, t_dec, c_dec, hdec_O, hdec_iff, ht_dec⟩ :=
    DecidableInTimeO.exists_computableInO (hsub ε hε)
  let Kr := completeGraph r
  have hKr : Kr ∈ ℋ := hcliques r hr
  have hprep : ComputableInO (fun G : Graph => (Kr, G)) encGraph (encPair encGraph encGraph)
      (fun G => (encGraph G).length + (encGraph G).length)
      (fun G => (encGraph G).length + (encGraph G).length) :=
    (ComputableInO.const Kr).prod ComputableInO.id'
  have hmk_r : ComputableInO (fun G : Graph => (⟨⟨Kr, G⟩, hKr⟩ : SubInstanceOn ℋ))
      encGraph (encSubInstanceOn ℋ)
      (fun G => ((encGraph G).length + (encGraph G).length) +
        ((encPair encGraph encGraph (Kr, G)).length + 1) ^ d_mk)
      (fun G => ((encGraph G).length + (encGraph G).length) +
        ((encPair encGraph encGraph (Kr, G)).length + 1) ^ d_mk) :=
    (hmk_deg.inO.comp hprep).of_enc_eq fun _ => rfl
  have hcomp := hdec_O.comp hmk_r
  let Lr : ℕ := 2 * (encGraph Kr).length + 3
  let C : ℕ := max c_dec (2 + Lr ^ d_mk)
  refine ⟨fun G => dec ⟨⟨Kr, G⟩, hKr⟩, _, C, hcomp, fun G => ?_, fun G => ?_⟩
  · rw [← hdec_iff ⟨⟨Kr, G⟩, hKr⟩]
    change Odd (subgraphCount (⊤ : SimpleGraph (Fin r)) G.induced) ↔
      Odd (subgraphCount Kr.induced G.induced)
    rw [subgraphCount_congr_left (completeGraph_induced_iso r).symm]
  · have hpair : (encPair encGraph encGraph (Kr, G)).length + 1 ≤
    Lr * ((encGraph G).length + 1) := by
      have h := length_encPair (Kr, G) (enc₁ := encGraph) (enc₂ := encGraph)
      rw [h]; dsimp only [Lr]; nlinarith
    have hpow : (((encPair encGraph encGraph (Kr, G)).length : ℝ) + 1) ^ d_mk ≤
        (Lr : ℝ) ^ d_mk * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
      have h1 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpair :
        ((encPair encGraph encGraph (Kr, G)).length : ℝ) + 1 ≤
          (Lr : ℝ) * (((encGraph G).length : ℝ) + 1)) d_mk
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encGraph G).length])
          (le_max_right 1 d_mk)) (by positivity))
    have hlin : (((encGraph G).length : ℝ) + 1) ≤
        (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) := by
      simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encGraph G).length])
        (le_max_left 1 d_mk)
    have ht := ht_dec ⟨⟨Kr, G⟩, hKr⟩
    simp only [paramSub_def, completeGraph_distinctVertices_length, Kr] at ht
    have hC1 : (2 : ℝ) + (Lr : ℝ) ^ d_mk ≤ (C : ℝ) := by
      exact_mod_cast le_max_right c_dec (2 + Lr ^ d_mk)
    have hC2 : (c_dec : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left c_dec (2 + Lr ^ d_mk)
    have hmul1 : (2 + (Lr : ℝ) ^ d_mk) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) ≤
        (C : ℝ) * (((encGraph G).length : ℝ) + 1) ^ (max 1 d_mk) :=
      mul_le_mul_of_nonneg_right hC1 (by positivity)
    have hmul2 : (c_dec : ℝ) * ((f (graphSize (completeGraph r)) : ℝ) *
        ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) ≤
        (C : ℝ) * ((f (graphSize (completeGraph r)) : ℝ) *
        ((graphSize G + 2 : ℕ) : ℝ) ^ (ε * (r : ℝ))) :=
      mul_le_mul_of_nonneg_right hC2 (by positivity)
    push_cast at ht hmul2 ⊢
    linarith

end SubgraphFineGrainedHelpers

end Papers.arxiv_2301_01696
