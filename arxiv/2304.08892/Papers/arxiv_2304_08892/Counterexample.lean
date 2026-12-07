module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892v4, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_08892.Defs

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_08892.HighGirthRegular

/-!
# Counterexamples for Section 4.2 Discrepancies (`arXiv:2304.08892v4`)

This module proves two counterexample theorems documenting verified discrepancies in
Section 4.2 of Haeupler, Hershkowitz, and Tan, *Parallel Greedy Spanners* (`arXiv:2304.08892v4`),
whose repaired forms are proved in `ExpanderDecomp.lean` and `RoutableSubgraph.lean`:

## Main definitions

* `Papers.arxiv_2304_08892.lineGraph`: line graph on `G.edgeSet`.
* `Papers.arxiv_2304_08892.truncExpWeight`, `Papers.arxiv_2304_08892.truncExpDemand`:
  literal truncated exponential-kernel weight and demand from `main.tex:416`.

## Main results

* `Papers.arxiv_2304_08892.not_linked_expander_decomposition_as_stated`: disproves the literal
  statement of Theorem 3 (`main.tex:404-409`) with linkedness bound
  `ℓ ≤ 1 / (100 * φ * log n)` for every real constant `C_ED`, via a layered clique-blowup cascade
  built on `exists_k_disjoint_d_regular_high_girth`.
* `Papers.arxiv_2304_08892.not_claim1_truncated`: disproves the truncated exponential-kernel
  Claim 1 (`main.tex:416, 420-422`) at `h = 1, s = 100` on an explicit `551`-vertex broom-clique.
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2304_08892

/-! ### 1. Layered Clique-Blowup Cascade Disproving Literal Theorem 3 (`main.tex:404-409`) -/

/-- The layered clique-blowup graph on `(Fin M ⊕ Fin M) × Fin B` obtained from a family of `k`
base graphs `H : Fin k → SimpleGraph (Fin M ⊕ Fin M)` by blowing up each vertex into a `B`-clique
and connecting layer-`i` adjacent blocks via `(a + b) % B < Q ^ i`. -/
private def blowupGraph {M k : ℕ} (H : Fin k → SimpleGraph (Fin M ⊕ Fin M)) (B Q : ℕ) :
    SimpleGraph ((Fin M ⊕ Fin M) × Fin B) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
    (∃ i : Fin k, (H i).Adj p.1 q.1 ∧ (p.2.1 + q.2.1) % B < Q ^ i.1)
  symm := ⟨fun _ _ hpq ↦ by
    rcases hpq with ⟨h1, h2⟩ | ⟨i, hadj, hmod⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨i, hadj.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun p hp ↦ by
    rcases hp with ⟨_, hne⟩ | ⟨i, hadj, _⟩
    · exact hne rfl
    · exact (H i).loopless.irrefl p.1 hadj⟩

/-- Cascade step for `blowupGraph`: if every vertex has linked degree at least `L` under a moving
cut `C` that is a `(φ, 1 * s)`-capacity-length expander, and `Q ^ i < φ * L`, then every layer-`i`
edge of `blowupGraph H B Q` must lie in `C.support`. -/
private lemma blowupGraph_layer_cut {M k B Q s : ℕ}
    (H : Fin k → SimpleGraph (Fin M ⊕ Fin M))
    (hs1 : 1 ≤ s) (hB_pos : 0 < B) (hQ_pos : 0 < Q)
    (hH_bip : ∀ i, IsSumBipartite (H i))
    (hH_disj : Pairwise fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet)
    (hH_girth : ∀ u v, (⨆ i, H i).Adj u v →
      ∀ p : ((⨆ i, H i).deleteEdges {s(u, v)}).Walk u v, s < p.length)
    (C : MovingCut (blowupGraph H B Q) (1 * s)) (φ ℓ L : ℝ)
    (hC_exp : IsCapLengthExpander ((blowupGraph H B Q).deleteEdges C.support) unitLen
      (linkedDegree (blowupGraph H B Q) (1 * s) C ℓ) 1 s φ)
    (i : Fin k) (hQi_le_B : Q ^ i.1 ≤ B) (hL_nn : 0 ≤ L)
    (hgap : ((Q ^ i.1 : ℕ) : ℝ) < φ * L)
    (hlink : ∀ v : (Fin M ⊕ Fin M) × Fin B, L ≤ linkedDegree (blowupGraph H B Q) (1 * s) C ℓ v) :
    ∀ (u v : Fin M ⊕ Fin M) (a b : Fin B),
      (H i).Adj u v → (a.1 + b.1) % B < Q ^ i.1 → s((u, a), (v, b)) ∈ C.support := by
  classical
  let G := blowupGraph H B Q
  let Htot : SimpleGraph (Fin M ⊕ Fin M) := ⨆ j, H j
  let V := (Fin M ⊕ Fin M) × Fin B
  have horient : ∀ (x y : Fin M), (H i).Adj (.inl x) (.inr y) →
      ∀ (a' b' : Fin B), (a'.1 + b'.1) % B < Q ^ i.1 →
        s((.inl x, a'), (.inr y, b')) ∈ C.support := by
    intro x y hxy
    let S : Finset (Sym2 V) := (G.deleteEdges C.support).edgeFinset.filter fun e ↦
      ∃ a' b' : Fin B, e = s((.inl x, a'), (.inr y, b'))
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀', b₀', hmod₀, hnot_in_C⟩ := hnot
    have hadj₀ : (G.deleteEdges C.support).Adj (.inl x, a₀') (.inr y, b₀') := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨Or.inr ⟨i, hxy, hmod₀⟩, hnot_in_C⟩
    have hS_ne : S.Nonempty := ⟨s((.inl x, a₀'), (.inr y, b₀')),
      Finset.mem_filter.mpr ⟨(G.deleteEdges C.support).mem_edgeFinset.mpr hadj₀, a₀', b₀', rfl⟩⟩
    have hS_sub : (S : Set (Sym2 V)) ⊆ (G.deleteEdges C.support).edgeSet := fun e he ↦
      (G.deleteEdges C.support).mem_edgeFinset.mp (Finset.mem_filter.mp he).1
    let C₀ : MovingCut (G.deleteEdges C.support) (1 * s) :=
      MovingCut.ofPureSet (G.deleteEdges C.support) (1 * s) (S : Set (Sym2 V)) hS_sub
    have hC₀_pure : C₀.IsPure := MovingCut.isPure_ofPureSet _ _ _ hS_sub
    have hC₀_supp : C₀.support = (S : Set (Sym2 V)) :=
      MovingCut.support_ofPureSet (by omega) _ hS_sub
    have hC₀_size : C₀.size = (S.card : ℝ) :=
      MovingCut.size_ofPureSet (by omega) S hS_sub
    have hQi_pos : (0 : ℝ) < ((Q ^ i.1 : ℕ) : ℝ) := by positivity
    let w : ℝ := L / ((Q ^ i.1 : ℕ) : ℝ)
    have hw_nn : 0 ≤ w := div_nonneg hL_nn hQi_pos.le
    let D₀ : Demand V :=
      { val := fun p q ↦
          if p.1 = .inl x ∧ q.1 = .inr y ∧ s(p, q) ∈ S then w else 0
        nonneg := fun _ _ ↦ by split_ifs <;> [exact hw_nn; exact le_rfl] }
    have hedge_unique : ∀ a' b' : Fin B,
        G.Adj (.inl x, a') (.inr y, b') → (a'.1 + b'.1) % B < Q ^ i.1 := by
      intro a' b' hadj
      rcases hadj with ⟨heq, _⟩ | ⟨j, hj, hmj⟩
      · simp at heq
      · by_cases hij : j = i
        · subst hij; exact hmj
        · exact absurd (show s(.inl x, .inr y) ∈ (H i).edgeSet from hxy)
            (Set.disjoint_left.mp (hH_disj hij)
              (show s(.inl x, .inr y) ∈ (H j).edgeSet from hj))
    have hD₀_cap : D₀.IsCapBounded (linkedDegree G (1 * s) C ℓ) := by
      rw [Demand.isCapBounded_iff]
      intro v
      have hlink_nn : 0 ≤ linkedDegree G (1 * s) C ℓ v := hL_nn.trans (hlink v)
      constructor
      · rw [Demand.inLoad_eq_sum]
        by_cases hv : v.1 = .inr y
        · have hle_sum : ∑ p : V, D₀.val p v ≤
              ∑ _a' ∈ Finset.univ.filter (fun a' : Fin B ↦ (a'.1 + v.2.1) % B < Q ^ i.1), w := by
            have h1 : ∑ p : V, D₀.val p v = ∑ a' : Fin B, D₀.val (.inl x, a') v := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (.inl x)]
              · intro u' _ hne
                exact Finset.sum_eq_zero fun a' _ ↦ by simp [D₀, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1]
            calc ∑ a' : Fin B, D₀.val (.inl x, a') v
                = ∑ a' ∈ Finset.univ.filter (fun a' : Fin B ↦ (a'.1 + v.2.1) % B < Q ^ i.1),
                    D₀.val (.inl x, a') v := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun a' _ hnot ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                  dsimp only [D₀]
                  split_ifs with hcond
                  · exfalso
                    have hGv : G.Adj (.inl x, a') v :=
                      (SimpleGraph.deleteEdges_le C.support) (hS_sub hcond.2.2)
                    have hEqv : v = (.inr y, v.2) := Prod.ext hv rfl
                    rw [hEqv] at hGv
                    exact hnot (hedge_unique a' v.2 hGv)
                  · rfl
              _ ≤ ∑ _a' ∈ Finset.univ.filter (fun a' : Fin B ↦ (a'.1 + v.2.1) % B < Q ^ i.1),
                    w := Finset.sum_le_sum fun a' _ ↦ by dsimp only [D₀]; split_ifs <;> linarith
          have hcard_f : (Finset.univ.filter fun a' : Fin B ↦
              (a'.1 + v.2.1) % B < Q ^ i.1).card = Q ^ i.1 := by
            have hcf := card_filter_mod_add_lt hB_pos hQi_le_B v.2
            convert hcf using 2
            ext a'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_comm]
          rw [Finset.sum_const, nsmul_eq_mul, hcard_f] at hle_sum
          have hmul : ((Q ^ i.1 : ℕ) : ℝ) * w = L := by
            dsimp only [w]; exact mul_div_cancel₀ L hQi_pos.ne'
          linarith [hlink v]
        · have h0 : ∑ p : V, D₀.val p v = 0 := Finset.sum_eq_zero fun p _ ↦ by simp [D₀, hv]
          linarith
      · rw [Demand.outLoad_eq_sum]
        by_cases hv : v.1 = .inl x
        · have hle_sum : ∑ q : V, D₀.val v q ≤
              ∑ _b' ∈ Finset.univ.filter (fun b' : Fin B ↦ (v.2.1 + b'.1) % B < Q ^ i.1), w := by
            have h1 : ∑ q : V, D₀.val v q = ∑ b' : Fin B, D₀.val v (.inr y, b') := by
              rw [Fintype.sum_prod_type, Finset.sum_eq_single (.inr y)]
              · intro u' _ hne
                exact Finset.sum_eq_zero fun b' _ ↦ by simp [D₀, hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1]
            calc ∑ b' : Fin B, D₀.val v (.inr y, b')
                = ∑ b' ∈ Finset.univ.filter (fun b' : Fin B ↦ (v.2.1 + b'.1) % B < Q ^ i.1),
                    D₀.val v (.inr y, b') := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun b' _ hnot ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                  dsimp only [D₀]
                  split_ifs with hcond
                  · exfalso
                    have hGv : G.Adj v (.inr y, b') :=
                      (SimpleGraph.deleteEdges_le C.support) (hS_sub hcond.2.2)
                    have hEqv : v = (.inl x, v.2) := Prod.ext hv rfl
                    rw [hEqv] at hGv
                    exact hnot (hedge_unique v.2 b' hGv)
                  · rfl
              _ ≤ ∑ _b' ∈ Finset.univ.filter (fun b' : Fin B ↦ (v.2.1 + b'.1) % B < Q ^ i.1),
                    w := Finset.sum_le_sum fun b' _ ↦ by dsimp only [D₀]; split_ifs <;> linarith
          have hcard_f := card_filter_mod_add_lt hB_pos hQi_le_B v.2
          rw [Finset.sum_const, nsmul_eq_mul, hcard_f] at hle_sum
          have hmul : ((Q ^ i.1 : ℕ) : ℝ) * w = L := by
            dsimp only [w]; exact mul_div_cancel₀ L hQi_pos.ne'
          linarith [hlink v]
        · have h0 : ∑ q : V, D₀.val v q = 0 := Finset.sum_eq_zero fun q _ ↦ by simp [D₀, hv]
          linarith
    have hD₀_len : D₀.IsHLength (G.deleteEdges C.support) unitLen ((1 : ℕ) : ℝ) := by
      rw [Demand.isHLength_iff]
      intro p q hpos
      dsimp only [D₀] at hpos
      split_ifs at hpos with hcond
      · have hadj : (G.deleteEdges C.support).Adj p q := hS_sub hcond.2.2
        simpa using wdist_le_walkLen unitLen (SimpleGraph.Walk.cons hadj .nil)
      · linarith
    have hdist_gt : ∀ a' b' : Fin B,
        ENNReal.ofReal ((1 * s : ℕ) : ℝ) <
          cutDist (G.deleteEdges C.support) unitLen (1 * s) C₀ (.inl x, a') (.inr y, b') := by
      intro a' b'
      rw [cutDist_of_isPure unitLen hC₀_pure, hC₀_supp,
        ofReal_lt_wdist_iff (fun _ _ ↦ by simp) (by positivity)]
      intro p
      have hproj : ∀ {p₁ p₂ : V}
          (r : ((G.deleteEdges C.support).deleteEdges (S : Set (Sym2 V))).Walk p₁ p₂),
          ∃ rH : (Htot.deleteEdges {s(.inl x, .inr y)}).Walk p₁.1 p₂.1,
            rH.length ≤ r.length := by
        intro p₁ p₂ r
        induction r with
        | nil => exact ⟨.nil, le_rfl⟩
        | @cons p₁ p₂ p₃ h12 r' ih =>
          obtain ⟨rH, hrH⟩ := ih
          rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at h12
          rcases h12.1.1 with ⟨heq, _⟩ | ⟨j, hj, _⟩
          · exact ⟨rH.copy heq.symm rfl, by
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]; omega⟩
          · have hne_xy : s(p₁.1, p₂.1) ≠ s(.inl x, .inr y) := fun h ↦ by
              have hmS : s(p₁, p₂) ∈ S := by
                have hadj_del : (G.deleteEdges C.support).Adj p₁ p₂ :=
                  SimpleGraph.deleteEdges_adj.mpr ⟨h12.1.1, h12.1.2⟩
                refine Finset.mem_filter.mpr
                  ⟨(G.deleteEdges C.support).mem_edgeFinset.mpr hadj_del, ?_⟩
                rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hp1 : p₁ = (.inl x, p₁.2) := Prod.ext h1 rfl
                  have hp2 : p₂ = (.inr y, p₂.2) := Prod.ext h2 rfl
                  exact ⟨p₁.2, p₂.2, by rw [hp1, hp2]⟩
                · have hp1 : p₁ = (.inr y, p₁.2) := Prod.ext h1 rfl
                  have hp2 : p₂ = (.inl x, p₂.2) := Prod.ext h2 rfl
                  exact ⟨p₂.2, p₁.2, by rw [hp1, hp2, Sym2.eq_swap]⟩
              exact h12.2 hmS
            have hadjH : (Htot.deleteEdges {s(.inl x, .inr y)}).Adj p₁.1 p₂.1 := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨SimpleGraph.iSup_adj.mpr ⟨j, hj⟩, hne_xy⟩
            exact ⟨SimpleGraph.Walk.cons hadjH rH, by simp; omega⟩
      obtain ⟨rH, hrH⟩ := hproj p.1
      have hxy_tot : Htot.Adj (.inl x) (.inr y) := SimpleGraph.iSup_adj.mpr ⟨i, hxy⟩
      have hlen_gt : s < rH.length := hH_girth (.inl x) (.inr y) hxy_tot rH
      have hwalk_len : walkLen unitLen p.1 = (p.1.length : ℝ) := walkLen_unitLen p.1
      rw [hwalk_len]
      have : 1 * s < p.1.length := by omega
      exact_mod_cast this
    have hsep_eq : sepDemand (G.deleteEdges C.support) unitLen (1 * s) C₀ D₀ =
        (S.card : ℝ) * w := by
      rw [sepDemand_eq_sum]
      have hpair : (∑ p : V, ∑ q : V,
          if ENNReal.ofReal ((1 * s : ℕ) : ℝ) <
              cutDist (G.deleteEdges C.support) unitLen (1 * s) C₀ p q then
            D₀.val p q else 0) =
          ∑ p : V, ∑ q : V, D₀.val p q := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [D₀]
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · exfalso
          have hp : p = (.inl x, p.2) := Prod.ext h3.1 rfl
          have hq : q = (.inr y, q.2) := Prod.ext h3.2.1 rfl
          rw [hp, hq] at h1
          exact h1 (hdist_gt p.2 q.2)
        · rfl
      rw [hpair]
      let P := (Finset.univ : Finset (Fin B × Fin B)).filter fun ab ↦
        s((.inl x, ab.1), (.inr y, ab.2)) ∈ S
      have hP_card : P.card = S.card := by
        refine Finset.card_bij (fun ab _ ↦ s((.inl x, ab.1), (.inr y, ab.2)))
          (fun ab hab ↦ (Finset.mem_filter.mp hab).2) ?_ ?_
        · intro ab₁ _ ab₂ _ h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
          · exact absurd (Prod.mk.inj h1).1 (by simp)
        · intro e he
          obtain ⟨a', b', rfl⟩ := (Finset.mem_filter.mp he).2
          exact ⟨(a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      have h1 : ∑ p : V, ∑ q : V, D₀.val p q = ∑ ab : Fin B × Fin B,
          if s((.inl x, ab.1), (.inr y, ab.2)) ∈ S then w else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (.inl x)]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single (.inr y)]
          · refine Finset.sum_congr rfl fun b' _ ↦ by
              dsimp only [D₀]
              by_cases hm : s((.inl x, a'), (.inr y, b')) ∈ S
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hm⟩ h,
                  ite_eq_left_iff.mpr fun h ↦ absurd hm h]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hm,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hm]
          · intro u' _ hne; exact Finset.sum_eq_zero fun b' _ ↦ by simp [D₀, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne
          exact Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [D₀, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hP_card]
    have hexp_mul := (isCapLengthExpander_iff_mul.mp hC_exp) C₀ D₀ hD₀_cap hD₀_len
    rw [hsep_eq, hC₀_size] at hexp_mul
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
    have h1 : φ * w ≤ 1 := by
      have : φ * w * (S.card : ℝ) ≤ 1 * (S.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hS_pos
    have h2 : φ * L ≤ ((Q ^ i.1 : ℕ) : ℝ) := by
      have hmul : φ * w * ((Q ^ i.1 : ℕ) : ℝ) = φ * L := by
        dsimp only [w]; field_simp [hQi_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right h1 hQi_pos.le
      linarith
    linarith
  intro u v a b huv hmod
  rcases (hH_bip i).adj huv with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · cases u with
    | inr _ => simp at hl
    | inl x =>
      cases v with
      | inl _ => simp at hr
      | inr y => exact horient x y huv a b hmod
  · cases u with
    | inl _ => simp at hr
    | inr y =>
      cases v with
      | inr _ => simp at hl
      | inl x =>
        rw [Sym2.eq_swap]
        exact horient x y huv.symm b a (by rwa [add_comm])

/-- If every edge of layer `j` lies in `C.support` for a pure moving cut `C`, then every vertex of
`blowupGraph H B Q` has `C.vertexLoad p ≥ d * Q ^ j`. -/
private lemma blowupGraph_layer_vertexLoad_ge {M k B Q d s : ℕ}
    (H : Fin k → SimpleGraph (Fin M ⊕ Fin M))
    (hs1 : 1 ≤ s) (hB_pos : 0 < B)
    (hH_deg : ∀ i u, ((H i).neighborSet u).ncard = d)
    (C : MovingCut (blowupGraph H B Q) (1 * s)) (hC_pure : C.IsPure)
    (j : Fin k) (hQj_le_B : Q ^ j.1 ≤ B)
    (hprev : ∀ (u v : Fin M ⊕ Fin M) (a b : Fin B),
      (H j).Adj u v → (a.1 + b.1) % B < Q ^ j.1 → s((u, a), (v, b)) ∈ C.support)
    (p : (Fin M ⊕ Fin M) × Fin B) :
    ((d * Q ^ j.1 : ℕ) : ℝ) ≤ C.vertexLoad p := by
  classical
  let G := blowupGraph H B Q
  let V := (Fin M ⊕ Fin M) × Fin B
  rw [MovingCut.vertexLoad_eq_sum]
  let nbrU : Finset (Fin M ⊕ Fin M) := (H j).neighborFinset p.1
  let incJ : Finset (Sym2 V) :=
    nbrU.biUnion fun w ↦
      (Finset.univ.filter fun b' : Fin B ↦ (p.2.1 + b'.1) % B < Q ^ j.1).image
        fun b' ↦ s(p, (w, b'))
  have hinc_sub : incJ ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hew
    exact G.mem_edgeFinset.mpr (Or.inr ⟨j,
      ((H j).mem_neighborFinset p.1 w).mp hw, (Finset.mem_filter.mp hb').2⟩)
  have hinc_val : ∀ e ∈ incJ, (if p ∈ e then C.val e else 0) = 1 := fun e he ↦ by
    obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hew
    have hmem_p : p ∈ s(p, (w, b')) := Sym2.mem_mk_left _ _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem_p h]
    have hmemC : s(p, (w, b')) ∈ C.support := hprev p.1 w p.2 b'
      (((H j).mem_neighborFinset p.1 w).mp hw) (Finset.mem_filter.mp hb').2
    rcases (MovingCut.isPure_iff.mp hC_pure) s(p, (w, b')) with h0 | hL
    · exact absurd h0 (MovingCut.mem_support_iff.mp hmemC)
    · rw [MovingCut.val_eq, hL]
      exact div_self (by exact_mod_cast (by omega : 1 * s ≠ 0))
  have hsum_le : (incJ.card : ℝ) ≤ ∑ e ∈ G.edgeFinset, if p ∈ e then C.val e else 0 := by
    calc (incJ.card : ℝ) = ∑ _e ∈ incJ, (1 : ℝ) := by simp
      _ = ∑ e ∈ incJ, (if p ∈ e then C.val e else 0) :=
          Finset.sum_congr rfl fun e he ↦ (hinc_val e he).symm
      _ ≤ ∑ e ∈ G.edgeFinset, (if p ∈ e then C.val e else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hinc_sub fun e _ _ ↦ by
            split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
  have hinc_card : incJ.card = d * Q ^ j.1 := by
    rw [Finset.card_biUnion]
    · calc ∑ w ∈ nbrU, ((Finset.univ.filter fun b' : Fin B ↦
              (p.2.1 + b'.1) % B < Q ^ j.1).image fun b' ↦ s(p, (w, b'))).card
          = ∑ w ∈ nbrU, (Finset.univ.filter fun b' : Fin B ↦
              (p.2.1 + b'.1) % B < Q ^ j.1).card := by
            refine Finset.sum_congr rfl fun w hw ↦ Finset.card_image_of_injective _ ?_
            intro b₁ b₂ h
            have hne : p.1 ≠ w := (H j).ne_of_adj (((H j).mem_neighborFinset p.1 w).mp hw)
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact (Prod.mk.inj h2).2
            · exact absurd (congrArg Prod.fst h1) hne
        _ = ∑ _w ∈ nbrU, Q ^ j.1 := Finset.sum_congr rfl fun _ _ ↦
            card_filter_mod_add_lt hB_pos hQj_le_B p.2
        _ = nbrU.card * Q ^ j.1 := by simp
        _ = d * Q ^ j.1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree, hH_deg]
    · intro w₁ hw₁ w₂ hw₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp he2
      have hne1 : p.1 ≠ w₁ := (H j).ne_of_adj (((H j).mem_neighborFinset p.1 w₁).mp hw₁)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne (Prod.mk.inj h2).1.symm
      · exact hne1 (congrArg Prod.fst h1)
  rw [hinc_card] at hsum_le
  exact hsum_le

/-- Lower bound on `C.size` when all edges of the top layer `iTop` (with `Q ^ iTop = B`) lie in
`C.support`. -/
private lemma blowupGraph_top_layer_cut_lb {M k B Q d s : ℕ}
    (H : Fin k → SimpleGraph (Fin M ⊕ Fin M))
    (hs1 : 1 ≤ s) (hB_pos : 0 < B)
    (hH_bip : ∀ i, IsSumBipartite (H i))
    (hH_deg : ∀ i u, ((H i).neighborSet u).ncard = d)
    (C : MovingCut (blowupGraph H B Q) (1 * s)) (hC_pure : C.IsPure)
    (iTop : Fin k) (hTop_eq : Q ^ iTop.1 = B)
    (hall : ∀ (u v : Fin M ⊕ Fin M) (a b : Fin B),
      (H iTop).Adj u v → (a.1 + b.1) % B < Q ^ iTop.1 → s((u, a), (v, b)) ∈ C.support) :
    ((M * d * B ^ 2 : ℕ) : ℝ) ≤ C.size := by
  classical
  let G := blowupGraph H B Q
  let V := (Fin M ⊕ Fin M) × Fin B
  let Etop : Finset (Sym2 V) :=
    ((Finset.univ : Finset (Fin M × Fin M)).filter fun xy ↦
      (H iTop).Adj (.inl xy.1) (.inr xy.2)).biUnion fun xy ↦
        (Finset.univ : Finset (Fin B × Fin B)).image fun ab ↦
          s((Sum.inl xy.1, ab.1), (Sum.inr xy.2, ab.2))
  have hEtop_sub : Etop ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨xy, hxy, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp he'
    have hmod : (ab.1.1 + ab.2.1) % B < Q ^ iTop.1 := by rw [hTop_eq]; exact Nat.mod_lt _ hB_pos
    exact G.mem_edgeFinset.mpr (Or.inr ⟨iTop, (Finset.mem_filter.mp hxy).2, hmod⟩)
  have hEtop_val : ∀ e ∈ Etop, C.val e = 1 := fun e he ↦ by
    obtain ⟨xy, hxy, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp he'
    have hmod : (ab.1.1 + ab.2.1) % B < Q ^ iTop.1 := by rw [hTop_eq]; exact Nat.mod_lt _ hB_pos
    have hmC := hall (.inl xy.1) (.inr xy.2) ab.1 ab.2 (Finset.mem_filter.mp hxy).2 hmod
    rcases (MovingCut.isPure_iff.mp hC_pure) _ with h0 | hL
    · exact absurd h0 (MovingCut.mem_support_iff.mp hmC)
    · rw [MovingCut.val_eq, hL]
      exact div_self (by exact_mod_cast (by omega : 1 * s ≠ 0))
  have hEtop_card : Etop.card = M * d * B ^ 2 := by
    rw [Finset.card_biUnion]
    · have hinner : ∀ xy : Fin M × Fin M,
          ((Finset.univ : Finset (Fin B × Fin B)).image fun ab ↦
            s((Sum.inl xy.1, ab.1), (Sum.inr xy.2, ab.2))).card = B ^ 2 := fun xy ↦ by
        rw [Finset.card_image_of_injective]
        · simp [sq]
        · intro ab₁ ab₂ h
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
          · exact absurd (Prod.mk.inj h1).1 (by simp)
      have houter : ((Finset.univ : Finset (Fin M × Fin M)).filter fun xy ↦
          (H iTop).Adj (.inl xy.1) (.inr xy.2)).card = M * d := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        calc ∑ x : Fin M, ∑ y : Fin M, (if (H iTop).Adj (.inl x) (.inr y) then 1 else 0)
            = ∑ x : Fin M, ((H iTop).neighborSet (.inl x)).ncard := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.card_filter, ncard_neighborSet_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun y _ ↦ Sum.inr y)
                (fun y hy ↦ ((H iTop).mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hy).2)
                (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun w hw ↦ ?_)
              have hadj : (H iTop).Adj (.inl x) w := ((H iTop).mem_neighborFinset _ _).mp hw
              cases w with
              | inl _ => rcases (hH_bip iTop).adj hadj with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
              | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          _ = ∑ _x : Fin M, d := Finset.sum_congr rfl fun x _ ↦ hH_deg iTop (.inl x)
          _ = M * d := by simp
      calc ∑ xy ∈ Finset.univ.filter (fun xy : Fin M × Fin M ↦
                (H iTop).Adj (.inl xy.1) (.inr xy.2)),
              ((Finset.univ : Finset (Fin B × Fin B)).image fun ab ↦
                s((Sum.inl xy.1, ab.1), (Sum.inr xy.2, ab.2))).card
          = ∑ _xy ∈ Finset.univ.filter (fun xy : Fin M × Fin M ↦
                (H iTop).Adj (.inl xy.1) (.inr xy.2)), B ^ 2 :=
            Finset.sum_congr rfl fun xy _ ↦ hinner xy
        _ = M * d * B ^ 2 := by rw [Finset.sum_const, smul_eq_mul, houter]
    · intro xy₁ _ xy₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨ab₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨ab₂, _, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact hne (Prod.ext (Sum.inl.inj (Prod.mk.inj ha).1).symm
          (Sum.inr.inj (Prod.mk.inj hb).1).symm)
      · exact absurd (Prod.mk.inj ha).1 (by simp)
  rw [MovingCut.size_eq_sum]
  calc ((M * d * B ^ 2 : ℕ) : ℝ) = (Etop.card : ℝ) := by rw [hEtop_card]
    _ = ∑ _e ∈ Etop, (1 : ℝ) := by simp
    _ = ∑ e ∈ Etop, C.val e := Finset.sum_congr rfl fun e he ↦ (hEtop_val e he).symm
    _ ≤ ∑ e ∈ G.edgeFinset, C.val e :=
        Finset.sum_le_sum_of_subset_of_nonneg hEtop_sub fun e _ _ ↦ C.val_nonneg e

/-- Upper bound `|E(blowupGraph H B Q)| ≤ 3 * M * d * B ^ 2` when `B = Q ^ (s + 1)` and
`k = s + 2`. -/
private lemma blowupGraph_edgeSet_ncard_le {M k B Q d s : ℕ}
    (H : Fin k → SimpleGraph (Fin M ⊕ Fin M))
    (hk_eq : k = s + 2) (hB_eq : B = Q ^ (s + 1)) (hQ_ge : 2 ≤ Q) (hd_pos : 1 ≤ d)
    (hH_deg : ∀ i u, ((H i).neighborSet u).ncard = d) :
    (blowupGraph H B Q).edgeSet.ncard ≤ 3 * (M * d * B ^ 2) := by
  classical
  let G := blowupGraph H B Q
  let V := (Fin M ⊕ Fin M) × Fin B
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hcardV : Fintype.card V = 2 * M * B := by
    simp only [V, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring
  have hdeg_ub : ∀ p : V, (G.neighborSet p).ncard ≤ B + 2 * d * B := fun p ↦ by
    let S_nbr : Finset V :=
      ((Finset.univ : Finset (Fin B)).image fun b ↦ (p.1, b)) ∪
      (Finset.univ : Finset (Fin k)).biUnion fun i ↦
        ((H i).neighborFinset p.1).biUnion fun w ↦
          (Finset.univ.filter fun b : Fin B ↦ (p.2.1 + b.1) % B < Q ^ i.1).image fun b ↦ (w, b)
    have hsub : G.neighborSet p ⊆ (S_nbr : Set V) := by
      intro q hq
      rw [Finset.mem_coe, Finset.mem_union]
      rcases hq with ⟨h1, _⟩ | ⟨i, hi, hmod⟩
      · left
        exact Finset.mem_image.mpr ⟨q.2, Finset.mem_univ _, Prod.ext h1 rfl⟩
      · right
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨q.1, ((H i).mem_neighborFinset _ _).mpr hi,
            Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩,
              Prod.ext rfl rfl⟩⟩⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hle
    have hu : S_nbr.card ≤ ((Finset.univ : Finset (Fin B)).image fun b ↦ (p.1, b)).card +
        ((Finset.univ : Finset (Fin k)).biUnion fun i ↦
          ((H i).neighborFinset p.1).biUnion fun w ↦
            (Finset.univ.filter fun b : Fin B ↦ (p.2.1 + b.1) % B < Q ^ i.1).image
              fun b ↦ (w, b)).card := Finset.card_union_le _ _
    have h1 : ((Finset.univ : Finset (Fin B)).image fun b ↦ (p.1, b)).card ≤ B :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ : Finset (Fin k)).biUnion fun i ↦
          ((H i).neighborFinset p.1).biUnion fun w ↦
            (Finset.univ.filter fun b : Fin B ↦ (p.2.1 + b.1) % B < Q ^ i.1).image
              fun b ↦ (w, b)).card ≤
        ∑ i : Fin k, d * Q ^ i.1 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ w ∈ (H i).neighborFinset p.1,
              ((Finset.univ.filter fun b : Fin B ↦ (p.2.1 + b.1) % B < Q ^ i.1).image
                fun b ↦ (w, b)).card
          ≤ ∑ _w ∈ (H i).neighborFinset p.1, Q ^ i.1 := Finset.sum_le_sum fun w _ ↦
            Finset.card_image_le.trans (le_of_eq (card_filter_mod_add_lt hB_pos
              (by rw [hB_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)) p.2))
        _ = ((H i).neighborFinset p.1).card * Q ^ i.1 := by simp
        _ = d * Q ^ i.1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree, hH_deg]
    have hgeom : ∑ i : Fin k, Q ^ i.1 ≤ 2 * B := by
      have hsum_range : ∑ i : Fin k, Q ^ i.1 = ∑ j ∈ Finset.range (s + 2), Q ^ j := by
        subst hk_eq; rw [Fin.sum_univ_eq_sum_range]
      rw [hsum_range]
      have hgeom_gen : ∀ m : ℕ, (Q - 1) * ∑ j ∈ Finset.range m, Q ^ j + 1 = Q ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, add_right_comm, ihm]
          have hQ1 : 1 ≤ Q := by omega
          have : (Q - 1) * Q ^ m + Q ^ m = Q * Q ^ m := by
            calc (Q - 1) * Q ^ m + Q ^ m = (Q - 1 + 1) * Q ^ m := by ring
              _ = Q * Q ^ m := by rw [Nat.sub_add_cancel hQ1]
          rw [pow_succ']; linarith
      have h1 := hgeom_gen (s + 2)
      have h2 : Q * B = Q ^ (s + 2) := by rw [hB_eq, ← pow_succ']
      have h3 : Q ≤ 2 * (Q - 1) := by omega
      nlinarith [h1, h2, h3]
    have h2' : ∑ i : Fin k, d * Q ^ i.1 ≤ 2 * d * B := by
      rw [← Finset.mul_sum]
      calc d * ∑ i : Fin k, Q ^ i.1 ≤ d * (2 * B) := Nat.mul_le_mul_left d hgeom
        _ = 2 * d * B := by ring
    omega
  have hhand : ∑ p : V, (G.neighborSet p).ncard = 2 * G.edgeSet.ncard := by
    have h1 : ∀ p : V, (G.neighborSet p).ncard = G.degree p := fun p ↦
      ncard_neighborSet_eq_degree G p
    simp_rw [h1]
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact G.sum_degrees_eq_twice_card_edges
  have hsum_ub : ∑ p : V, (G.neighborSet p).ncard ≤ 2 * M * B * (B + 2 * d * B) := by
    calc ∑ p : V, (G.neighborSet p).ncard
        ≤ ∑ _p : V, (B + 2 * d * B) := Finset.sum_le_sum fun p _ ↦ hdeg_ub p
      _ = Fintype.card V * (B + 2 * d * B) := by simp
      _ = 2 * M * B * (B + 2 * d * B) := by rw [hcardV]
  have hbound : 2 * M * B * (B + 2 * d * B) ≤ 2 * (3 * (M * d * B ^ 2)) := by
    have : B ≤ d * B := Nat.le_mul_of_pos_left B hd_pos
    nlinarith
  change G.edgeSet.ncard ≤ 3 * (M * d * B ^ 2)
  omega

/-- **Counterexample to Literal Theorem 3 (`main.tex:404-409`)**:
for every real constant `C_ED`, the literal theorem statement with linkedness upper bound
`ℓ ≤ 1 / (100 * φ * Real.log n)` is false, even on unit-length graphs with `h = 1`, `s ≥ 100`,
`0 < φ < 1`, and positive integer `ℓ ≥ 1` divisible by `h` (satisfying all standing assumptions of
`main.tex:392, 407`).

*Note:* The repaired version proved in `ExpanderDecomp.lean`
(`exists_linked_expander_decomposition`) and `RoutableSubgraph.lean`
(`exists_linked_expander_decomposition_unit_const`) restores the factor `h * s * n^(O(1/s))` in
the denominator of the `ℓ` bound (dropped at `main.tex:457`), which suffices unconditionally for
Lemma 1 (`main.tex:297-304`), Theorem 4 (`main.tex:621-623`), and Theorem 1
(`main.tex:228-230`). -/
theorem not_linked_expander_decomposition_as_stated :
    ¬ ∃ C_ED : ℝ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (h s ℓ : ℕ) (φ : ℝ),
      2 ≤ Fintype.card V → 1 ≤ h → 100 ≤ s → 0 < φ → φ < 1 → 1 ≤ ℓ → h ∣ ℓ →
      (ℓ : ℝ) ≤ 1 / (100 * φ * Real.log (Fintype.card V : ℝ)) →
      ∃ C : MovingCut G (h * s),
        IsPureLinkedExpanderDecomp G unitLen h s φ (ℓ : ℝ)
          ((h : ℝ) * (s : ℝ) * (Fintype.card V : ℝ) ^ (C_ED / (s : ℝ)) *
            Real.log (Fintype.card V : ℝ)) C := by
  classical
  rintro ⟨C_ED, hThm⟩
  let s : ℕ := max 100 (Nat.ceil (10 * max C_ED 1))
  have hs100 : 100 ≤ s := le_max_left _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hCED_le : C_ED / (s : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 10)]
    have h1 : 10 * max C_ED 1 ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 100 _)
    linarith [le_max_left C_ED 1]
  let k : ℕ := s + 2
  let R : ℕ := 10000 * s ^ 2
  let Q : ℕ := R ^ 2
  let d : ℕ := Q ^ 2
  let M : ℕ := 4 * (k * d + 1) ^ (s + 1)
  let B : ℕ := Q ^ (s + 1)
  have hR_ge : 100000000 ≤ R := by dsimp only [R]; nlinarith [hs100]
  have hQ_ge : 2 ≤ Q := by dsimp only [Q]; nlinarith [hR_ge]
  have hd_pos : 1 ≤ d := by dsimp only [d]; nlinarith [hQ_ge]
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_ge3 : 3 ≤ B := by
    have : 2 ^ 2 ≤ Q ^ (s + 1) := by
      calc 2 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ_ge 2
        _ ≤ Q ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [B]; omega
  obtain ⟨H, hH_bip, hH_deg, hH_disj, hH_girth⟩ :=
    exists_k_disjoint_d_regular_high_girth (k := k) (d := d) (s := s) (by omega) hd_pos (by omega)
  let V := (Fin M ⊕ Fin M) × Fin B
  let G : SimpleGraph V := blowupGraph H B Q
  have hcardV : Fintype.card V = 2 * M * B := by
    simp only [V, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hn_ge2 : 2 ≤ Fintype.card V := by
    rw [hcardV]; nlinarith [hM_pos, hB_ge3]
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hR_r : (10000 * (s : ℝ) ^ 2) = (R : ℝ) := by dsimp only [R]; push_cast; ring
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 2 ≤ R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hQ_r : (Q : ℝ) = (R : ℝ) ^ 2 := by dsimp only [Q]; push_cast; ring
  have hd_r : (d : ℝ) = (R : ℝ) ^ 4 := by dsimp only [d, Q]; push_cast; ring
  have hB_r : (B : ℝ) = (R : ℝ) ^ (2 * (s + 1)) := by
    dsimp only [B, Q]; push_cast; rw [← pow_mul]
  have hkd_le : ((k * d + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) * (R : ℝ) ^ 4 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hR4 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    push_cast [hd_r]
    nlinarith
  have hn_ub : n ≤ 8 * (2 * (k : ℝ)) ^ (s + 1) * (R : ℝ) ^ (6 * (s + 1)) := by
    have hn_eq : n = 8 * ((k * d + 1 : ℕ) : ℝ) ^ (s + 1) * (R : ℝ) ^ (2 * (s + 1)) := by
      dsimp only [n]; rw [hcardV]
      have : (2 * M * B : ℕ) = 8 * (k * d + 1) ^ (s + 1) * B := by dsimp only [M]; ring
      rw [this]; push_cast [hB_r]; ring
    rw [hn_eq]
    have hpow : ((k * d + 1 : ℕ) : ℝ) ^ (s + 1) ≤ (2 * (k : ℝ) * (R : ℝ) ^ 4) ^ (s + 1) :=
      pow_le_pow_left₀ (by positivity) hkd_le (s + 1)
    calc 8 * ((k * d + 1 : ℕ) : ℝ) ^ (s + 1) * (R : ℝ) ^ (2 * (s + 1))
        ≤ 8 * (2 * (k : ℝ) * (R : ℝ) ^ 4) ^ (s + 1) * (R : ℝ) ^ (2 * (s + 1)) := by gcongr
      _ = 8 * (2 * (k : ℝ)) ^ (s + 1) * ((R : ℝ) ^ (4 * (s + 1)) * (R : ℝ) ^ (2 * (s + 1))) := by
          rw [mul_pow, ← pow_mul]; ring
      _ = 8 * (2 * (k : ℝ)) ^ (s + 1) * (R : ℝ) ^ (6 * (s + 1)) := by
          rw [← pow_add, show 4 * (s + 1) + 2 * (s + 1) = 6 * (s + 1) by ring]
  have hlogn_pos : 0 < Real.log n :=
    Real.log_pos (by dsimp only [n]; exact_mod_cast (by omega : 1 < Fintype.card V))
  have hlogn_ub : Real.log n ≤ 10 * (s : ℝ) * (R : ℝ) := by
    have h1 := Real.log_le_log hn_pos hn_ub
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2 : Real.log (8 * (2 * (k : ℝ)) ^ (s + 1) * (R : ℝ) ^ (6 * (s + 1))) =
        Real.log 8 + (s + 1 : ℝ) * Real.log (2 * (k : ℝ)) +
          (6 * (s + 1) : ℝ) * Real.log (R : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog8 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog2k : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogR : Real.log (R : ℝ) ≤ (R : ℝ) :=
      (Real.log_le_sub_one_of_pos hR_pos).trans (by linarith)
    have h2k_le_R : 2 * (k : ℝ) ≤ (R : ℝ) := by
      have hk_eq : (k : ℝ) = (s : ℝ) + 2 := by dsimp only [k]; push_cast; ring
      have hs_r : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs100
      nlinarith only [hk_eq, hs_r, hR_r]
    have hs_r : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs100
    have hcomb : Real.log 8 + (s + 1 : ℝ) * Real.log (2 * (k : ℝ)) +
        (6 * (s + 1) : ℝ) * Real.log (R : ℝ) ≤ 10 * (s : ℝ) * (R : ℝ) := by
      have h3 : (s + 1 : ℝ) * Real.log (2 * (k : ℝ)) ≤ (s + 1 : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left (hlog2k.trans h2k_le_R) (by linarith)
      have h4 : (6 * (s + 1) : ℝ) * Real.log (R : ℝ) ≤ (6 * (s + 1) : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left hlogR (by linarith)
      nlinarith only [hlog8, h3, h4, hs_r, hR_ge2]
    linarith [h1, h2, hcomb]
  let φ : ℝ := 2 / (B : ℝ)
  have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have h400_lt_Q : 400 * Real.log n < (Q : ℝ) := by
    have hs_r : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs100
    nlinarith only [hlogn_ub, hQ_r, hR_r, hs_r, hR_pos]
  have h800_le_B : 800 * Real.log n ≤ (B : ℝ) := by
    have h2Q_le_B : 2 * (Q : ℝ) ≤ (B : ℝ) := by
      have hQ2 : Q ^ 2 ≤ Q ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2Q : 2 * Q ≤ Q ^ 2 := by nlinarith [hQ_ge]
      have : 2 * Q ≤ B := h2Q.trans hQ2
      exact_mod_cast this
    linarith [h400_lt_Q, h2Q_le_B]
  let ℓ_nat : ℕ := Nat.floor ((B : ℝ) / (400 * Real.log n))
  let ℓ : ℝ := (ℓ_nat : ℝ)
  have hfrac_ge2 : (2 : ℝ) ≤ (B : ℝ) / (400 * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]; linarith [h800_le_B]
  have hℓ_ge2 : 2 ≤ ℓ_nat := Nat.le_floor hfrac_ge2
  have hℓ_ge1_r : (1 : ℝ) ≤ ℓ := by dsimp only [ℓ]; exact_mod_cast (by omega : 1 ≤ ℓ_nat)
  have hℓ_le_ub : ℓ ≤ 1 / (100 * φ * Real.log n) := by
    have h1 : ℓ ≤ (B : ℝ) / (400 * Real.log n) := Nat.floor_le (by positivity)
    have h2 : (B : ℝ) / (400 * Real.log n) ≤ 1 / (100 * φ * Real.log n) := by
      dsimp only [φ]
      have hne1 : (B : ℝ) ≠ 0 := hB_pos_r.ne'
      have hne2 : Real.log n ≠ 0 := hlogn_pos.ne'
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      field_simp [hne1, hne2]
      linarith
    exact h1.trans h2
  have hℓ_ge_lb : (B : ℝ) / (800 * Real.log n) ≤ ℓ := by
    have h1 : (B : ℝ) / (400 * Real.log n) - 1 < ℓ := Nat.sub_one_lt_floor _
    have h2 : (B : ℝ) / (800 * Real.log n) = (B : ℝ) / (400 * Real.log n) / 2 := by ring
    linarith
  have hφ_lt1 : φ < 1 := by
    dsimp only [φ]
    rw [div_lt_one hB_pos_r]
    have : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge3
    linarith
  obtain ⟨C, hC⟩ :=
    hThm G 1 s ℓ_nat φ hn_ge2 le_rfl hs100 hφ_pos hφ_lt1 (by omega) (one_dvd _) hℓ_le_ub
  obtain ⟨hC_pure, hC_size, hC_exp⟩ := isPureLinkedExpanderDecomp_iff.mp hC
  have hlayer_cut : ∀ (i : Fin k) (L : ℝ), 0 ≤ L → ((Q ^ i.1 : ℕ) : ℝ) < φ * L →
      (∀ v : V, L ≤ linkedDegree G (1 * s) C ℓ v) →
      ∀ (u v : Fin M ⊕ Fin M) (a b : Fin B),
        (H i).Adj u v → (a.1 + b.1) % B < Q ^ i.1 → s((u, a), (v, b)) ∈ C.support :=
    fun i L hL_nn hgap hlink ↦
      blowupGraph_layer_cut H (by omega) hB_pos (by omega) hH_bip hH_disj hH_girth C φ ℓ L
        hC_exp i (by dsimp only [B]; exact Nat.pow_le_pow_right (by omega) (by omega))
        hL_nn hgap hlink
  -- Induction on j : ℕ (j < k) showing ALL edges of layer j lie in C.support.
  have hall_layers : ∀ (j : ℕ) (hj : j < k),
      ∀ (u v : Fin M ⊕ Fin M) (a b : Fin B),
        (H ⟨j, hj⟩).Adj u v → (a.1 + b.1) % B < Q ^ j → s((u, a), (v, b)) ∈ C.support := by
    intro j
    induction j with
    | zero =>
      intro hj u v a b huv hmod
      have hB3_r : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge3
      refine hlayer_cut ⟨0, hj⟩ ((B : ℝ) - 1) (by linarith) ?_ ?_ u v a b huv hmod
      · dsimp only [φ]
        rw [pow_zero, Nat.cast_one]
        have h1 : 2 / (B : ℝ) * ((B : ℝ) - 1) = (2 * (B : ℝ) - 2) / (B : ℝ) := by ring
        rw [h1, lt_div_iff₀ hB_pos_r]
        linarith
      · intro p
        have hdeg_ge : B - 1 ≤ (G.neighborSet p).ncard := by
          have hsub : ((Finset.univ.erase p.2).image fun b : Fin B ↦ (p.1, b) : Set V) ⊆
              G.neighborSet p := by
            intro q hq
            rw [Finset.coe_image, Set.mem_image] at hq
            obtain ⟨b, hb, rfl⟩ := hq
            have hne : b ≠ p.2 := (Finset.mem_erase.mp hb).1
            exact Or.inl ⟨rfl, hne.symm⟩
          have hcard : (((Finset.univ.erase p.2).image fun b : Fin B ↦ (p.1, b) : Set V)).ncard =
              B - 1 := by
            rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun _ _ h ↦
              congrArg Prod.snd h), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
          rw [← hcard]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have hsum := ncard_deleteEdges_add_vertexLoad G (by omega : 1 ≤ 1 * s) hC_pure p
        have hCv_nn : 0 ≤ C.vertexLoad p := by
          rw [MovingCut.vertexLoad_eq_sum]
          exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
        rw [linkedDegree_eq]
        have hdeg_r : (B : ℝ) - 1 ≤ ((G.neighborSet p).ncard : ℝ) := by
          have hB1 : 1 ≤ B := by omega
          have : ((B - 1 : ℕ) : ℝ) ≤ ((G.neighborSet p).ncard : ℝ) := by exact_mod_cast hdeg_ge
          rwa [Nat.cast_sub hB1, Nat.cast_one] at this
        nlinarith only [hsum, hCv_nn, hℓ_ge1_r, hdeg_r]
    | succ j ih =>
      intro hj u v a b huv hmod
      have hj_lt : j < k := by omega
      have hprev := ih hj_lt
      let L : ℝ := ℓ * (d : ℝ) * ((Q ^ j : ℕ) : ℝ)
      have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
      have hgap : ((Q ^ (j + 1) : ℕ) : ℝ) < φ * L := by
        have hφℓ : 1 / (400 * Real.log n) ≤ φ * ℓ := by
          dsimp only [φ]
          have hmul := mul_le_mul_of_nonneg_left hℓ_ge_lb (by positivity : (0 : ℝ) ≤ 2 / (B : ℝ))
          have heq : 2 / (B : ℝ) * ((B : ℝ) / (800 * Real.log n)) = 1 / (400 * Real.log n) := by
            field_simp [hB_pos_r.ne', hlogn_pos.ne']
            ring
          linarith
        have hQ_lt : (Q : ℝ) < φ * ℓ * (d : ℝ) := by
          have hd_eq : (d : ℝ) = (Q : ℝ) * (Q : ℝ) := by dsimp only [d]; push_cast; ring
          have h1 : (Q : ℝ) < (Q : ℝ) * (Q : ℝ) / (400 * Real.log n) := by
            rw [lt_div_iff₀ (by positivity)]
            have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
            nlinarith only [h400_lt_Q, hQ_pos]
          have h2 : (Q : ℝ) * (Q : ℝ) / (400 * Real.log n) =
              1 / (400 * Real.log n) * (d : ℝ) := by rw [hd_eq]; ring
          have h3 := mul_le_mul_of_nonneg_right hφℓ (by positivity : (0 : ℝ) ≤ (d : ℝ))
          linarith
        have hpow_pos : (0 : ℝ) < ((Q ^ j : ℕ) : ℝ) := by positivity
        have hLHS : ((Q ^ (j + 1) : ℕ) : ℝ) = (Q : ℝ) * ((Q ^ j : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; ring
        have hRHS : φ * L = (φ * ℓ * (d : ℝ)) * ((Q ^ j : ℕ) : ℝ) := by dsimp only [L]; ring
        rw [hLHS, hRHS]
        exact mul_lt_mul_of_pos_right hQ_lt hpow_pos
      refine hlayer_cut ⟨j + 1, hj⟩ L hL_nn hgap ?_ u v a b huv hmod
      intro p
      have hload_ge : ((d * Q ^ j : ℕ) : ℝ) ≤ C.vertexLoad p :=
        blowupGraph_layer_vertexLoad_ge H (by omega) hB_pos hH_deg C hC_pure ⟨j, hj_lt⟩
          (by dsimp only [B]; exact Nat.pow_le_pow_right (by omega) (by omega)) hprev p
      rw [linkedDegree_eq]
      have hdeg_nn : (0 : ℝ) ≤ (((G.deleteEdges C.support).neighborSet p).ncard : ℝ) :=
        Nat.cast_nonneg _
      have hmul : L ≤ ℓ * C.vertexLoad p := by
        have h1 : ((d * Q ^ j : ℕ) : ℝ) = (d : ℝ) * ((Q ^ j : ℕ) : ℝ) := by push_cast; ring
        rw [h1] at hload_ge
        dsimp only [L]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hload_ge (by linarith)
      linarith
  -- Lower-bound C.size ≥ M * d * B^2 (top layer s + 1) and upper-bound |E(G)| ≤ 3 * M * d * B^2.
  let iTop : Fin k := ⟨s + 1, by dsimp only [k]; omega⟩
  have hC_lb : ((M * d * B ^ 2 : ℕ) : ℝ) ≤ C.size :=
    blowupGraph_top_layer_cut_lb H (by omega) hB_pos hH_bip hH_deg C hC_pure iTop rfl
      (hall_layers (s + 1) iTop.2)
  have hE_ub : G.edgeSet.ncard ≤ 3 * (M * d * B ^ 2) :=
    blowupGraph_edgeSet_ncard_le H rfl rfl hQ_ge hd_pos hH_deg
  have hE_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by
    have h1 : (0 : ℝ) < ((M * d * B ^ 2 : ℕ) : ℝ) := by positivity
    have hC_pos : 0 < C.size := lt_of_lt_of_le h1 hC_lb
    by_contra hle
    push Not at hle
    have h0 : (G.edgeSet.ncard : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hC_size
    linarith
  have hratio : (1 / 3 : ℝ) ≤ (s : ℝ) * n ^ (C_ED / (s : ℝ)) * Real.log n * φ := by
    have h1 : (G.edgeSet.ncard : ℝ) ≤ 3 * C.size := by
      have hE_r : (G.edgeSet.ncard : ℝ) ≤ 3 * ((M * d * B ^ 2 : ℕ) : ℝ) := by exact_mod_cast hE_ub
      linarith [hC_lb]
    have h2 : C.size ≤ (s : ℝ) * n ^ (C_ED / (s : ℝ)) * Real.log n * φ * (G.edgeSet.ncard : ℝ) := by
      simpa [one_mul, n] using hC_size
    nlinarith only [h1, h2, hE_pos]
  have hpow_le : n ^ (C_ED / (s : ℝ)) ≤ n ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hCED_le
  have hB_le_rhs : (B : ℝ) ≤ 6 * (s : ℝ) * Real.log n * n ^ ((1 : ℝ) / 10) := by
    have h1 : (1 / 3 : ℝ) ≤ (s : ℝ) * n ^ ((1 : ℝ) / 10) * Real.log n * (2 / (B : ℝ)) := by
      have hmul : (s : ℝ) * n ^ (C_ED / (s : ℝ)) * Real.log n * φ ≤
          (s : ℝ) * n ^ ((1 : ℝ) / 10) * Real.log n * (2 / (B : ℝ)) := by
        dsimp only [φ]
        gcongr
      exact hratio.trans hmul
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 * (B : ℝ))
    field_simp [hB_pos_r.ne'] at h2
    linarith
  have h10 : (B : ℝ) ^ 10 ≤ (6 * (s : ℝ) * Real.log n) ^ 10 * n := by
    calc (B : ℝ) ^ 10
        ≤ (6 * (s : ℝ) * Real.log n * n ^ ((1 : ℝ) / 10)) ^ 10 :=
          pow_le_pow_left₀ hB_pos_r.le hB_le_rhs 10
      _ = (6 * (s : ℝ) * Real.log n) ^ 10 * (n ^ ((1 : ℝ) / 10)) ^ 10 := mul_pow _ _ 10
      _ = (6 * (s : ℝ) * Real.log n) ^ 10 * n := by
          rw [← Real.rpow_natCast (n ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hn_pos.le]
          norm_num
  have h6slog_lt : 6 * (s : ℝ) * Real.log n < (R : ℝ) ^ 2 := by
    have hs_r : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs100
    nlinarith only [hlogn_ub, hR_r, hs_r, hR_pos]
  have h6slog10 : (6 * (s : ℝ) * Real.log n) ^ 10 < (R : ℝ) ^ 20 := by
    have h1 := pow_lt_pow_left₀ h6slog_lt (by positivity) (by norm_num : 10 ≠ 0)
    rwa [← pow_mul] at h1
  have hn_lt_R : n < (R : ℝ) ^ (7 * (s + 1) + 1) := by
    have h8_lt : (8 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 8 < R)
    have h2k_lt : 2 * (k : ℝ) < (R : ℝ) := by
      have hk_eq : (k : ℝ) = (s : ℝ) + 2 := by dsimp only [k]; push_cast; ring
      have hs_r : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs100
      nlinarith only [hk_eq, hs_r, hR_r]
    have h2k_pow : (2 * (k : ℝ)) ^ (s + 1) < (R : ℝ) ^ (s + 1) :=
      pow_lt_pow_left₀ h2k_lt (by positivity) (by omega)
    calc n ≤ 8 * (2 * (k : ℝ)) ^ (s + 1) * (R : ℝ) ^ (6 * (s + 1)) := hn_ub
      _ < (R : ℝ) * (R : ℝ) ^ (s + 1) * (R : ℝ) ^ (6 * (s + 1)) := by gcongr
      _ = (R : ℝ) ^ (7 * (s + 1) + 1) := by
          rw [mul_assoc, ← pow_add, ← pow_succ']; ring_nf
  have hRHS_lt : (6 * (s : ℝ) * Real.log n) ^ 10 * n < (B : ℝ) ^ 10 := by
    have hB10 : (B : ℝ) ^ 10 = (R : ℝ) ^ (20 * (s + 1)) := by
      rw [hB_r, ← pow_mul]; ring_nf
    rw [hB10]
    calc (6 * (s : ℝ) * Real.log n) ^ 10 * n
        < (R : ℝ) ^ 20 * (R : ℝ) ^ (7 * (s + 1) + 1) :=
          mul_lt_mul'' h6slog10 hn_lt_R (by positivity) hn_pos.le
      _ = (R : ℝ) ^ (7 * s + 28) := by rw [← pow_add]; congr 1; ring
      _ < (R : ℝ) ^ (20 * (s + 1)) :=
          pow_lt_pow_right₀ (by linarith : (1 : ℝ) < (R : ℝ)) (by omega)
  linarith

/-! ### 2. Counterexample to Truncated Claim 1 (`main.tex:416, 420-422`) -/

/-- Line-graph adjacency on `G.edgeSet`: two distinct edges are adjacent iff they share a vertex. -/
@[nolint defsWithUnderscore]
def lineGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨v, h1, h2⟩ := h.2; ⟨v, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Truncated exponential edge-weight `w(e, e')` as literally defined in `main.tex:416`:
`n ^ (-dist(e, e') / (s * h / 2))` if `dist(e, e') ≤ s * h / 2`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def truncExpWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h s : ℕ) (e₁ e₂ : G.edgeSet) : ℝ :=
  if (lineGraph G).edist e₁ e₂ ≤ ((s * h / 2 : ℕ) : ℕ∞) then
    (Fintype.card V : ℝ) ^ (-((((lineGraph G).dist e₁ e₂ : ℕ) : ℝ) / (((s * h : ℕ) : ℝ) / 2)))
  else 0

/-- Truncated exponential demand `D(e, e') = w(e, e') / ∑_{e''} w(e, e'')` from `main.tex:416`. -/
@[nolint defsWithUnderscore]
noncomputable def truncExpDemand {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h s : ℕ) (e₁ e₂ : G.edgeSet) : ℝ := by
  classical
  exact truncExpWeight G h s e₁ e₂ / ∑ e' : G.edgeSet, truncExpWeight G h s e₁ e'

/-- The broom-clique graph `broomGraph p q`: a `p`-edge path `0 - 1 - ... - p` attached at
endpoint `p` to every vertex of a `q`-clique `K_q`. -/
private def broomGraph (p q : ℕ) : SimpleGraph (Fin (p + 1) ⊕ Fin q) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .inl i, .inr _ => i.1 = p
    | .inr _, .inl j => j.1 = p
    | .inr a, .inr b => a ≠ b
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [or_comm, ne_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Clique edge count in `broomGraph p q`: `q * (q - 1) / 2`. -/
private lemma broomGraph_cliqueEdges_card (p q : ℕ) [Fintype (broomGraph p q).edgeSet] :
    ((Finset.univ : Finset (broomGraph p q).edgeSet).filter fun e'' ↦
      ∃ a b : Fin q, e''.1 = s(.inr a, .inr b)).card = q * (q - 1) / 2 := by
  classical
  let pairs : Finset (Fin q × Fin q) := Finset.univ.filter fun ab ↦ ab.1.1 < ab.2.1
  have hpairs_card : pairs.card = q * (q - 1) / 2 := by
    have h1 : pairs.card = ∑ b : Fin q, b.1 := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.card_filter]
      refine (Finset.card_bij (fun a _ ↦ a.1)
        (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) b.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range b.1)
    have h2 : ∑ b : Fin q, b.1 = ∑ k ∈ Finset.range q, k :=
      Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦ k) q
    rw [h1, h2, Finset.sum_range_id]
  rw [← hpairs_card]
  symm
  refine Finset.card_bij
    (fun ab hab ↦ (⟨s(.inr ab.1, .inr ab.2), fun h ↦ lt_irrefl ab.1.1
      (by have hlt := (Finset.mem_filter.mp hab).2; rw [← h] at hlt; exact hlt)⟩ :
      (broomGraph p q).edgeSet))
    ?_ ?_ ?_
  · intro ab _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ab.1, ab.2, rfl⟩
  · intro ab₁ h1 ab₂ h2 heq
    have hlt1 : ab₁.1.1 < ab₁.2.1 := (Finset.mem_filter.mp h1).2
    have hlt2 : ab₂.1.1 < ab₂.2.1 := (Finset.mem_filter.mp h2).2
    have hv : s((Sum.inr ab₁.1 : Fin (p + 1) ⊕ Fin q), Sum.inr ab₁.2) =
        s(Sum.inr ab₂.1, Sum.inr ab₂.2) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (Sum.inr.inj ha) (Sum.inr.inj hb)
    · have h1' : ab₁.1.1 = ab₂.2.1 := congrArg Fin.val (Sum.inr.inj ha)
      have h2' : ab₁.2.1 = ab₂.1.1 := congrArg Fin.val (Sum.inr.inj hb)
      omega
  · intro e'' he''
    obtain ⟨a, b, hEq⟩ := (Finset.mem_filter.mp he'').2
    have hne : a ≠ b := by
      have hm : e''.1 ∈ (broomGraph p q).edgeSet := e''.2
      rw [hEq] at hm
      exact hm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      exact Subtype.ext hEq.symm
    · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      apply Subtype.ext
      dsimp only
      rw [hEq, Sym2.eq_swap]

/-- **Counterexample to Truncated Claim 1 (`main.tex:416, 420-422`)**:
at `h = 1, s = 100` (`s * h / 2 = 50`), on the `551`-vertex broom-clique graph consisting of a
`50`-edge path `v_0 - v_1 - ... - v_50` attached to a clique `K_500` on `500` vertices (with `v_50`
adjacent to every clique vertex), the adjacent edges `e = {v_0, v_1}` and `e' = {v_1, v_2}` satisfy
`dist(e, e') = 1 ≤ h`, yet `∑_{e''} min(D(e, e''), D(e', e'')) < n ^ (-4 / s)` because the
`124750` clique edges lie at distance `50 ≤ s * h / 2` from `e'` but distance `51 > s * h / 2`
from `e` (where the literal definition truncates `w(e, e'') = 0`). -/
theorem not_claim1_truncated :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : Fintype G.edgeSet)
      (h s : ℕ) (e e' : G.edgeSet),
      2 ≤ Fintype.card V ∧ 1 ≤ h ∧ 100 ≤ s ∧
      (lineGraph G).edist e e' ≤ (h : ℕ∞) ∧
      (∑ e'' : G.edgeSet,
        min (truncExpDemand G h s e e'') (truncExpDemand G h s e' e'')) <
          (Fintype.card V : ℝ) ^ (-(4 : ℝ) / (s : ℝ)) := by
  classical
  let V := Fin 51 ⊕ Fin 500
  let G : SimpleGraph V := broomGraph 50 500
  let vDepth : V → ℕ := fun x ↦ match x with | .inl i => i.1 | .inr _ => 51
  have hvDepth_step : ∀ {x y : V}, G.Adj x y → vDepth y ≤ vDepth x + 1 := by
    intro x y h
    cases x <;> cases y <;> simp [G, broomGraph, vDepth] at h ⊢ <;> omega
  let eDepth : G.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun x y ↦ min (vDepth x) (vDepth y), fun x y ↦ min_comm _ _⟩ e.1
  have heDepth_step : ∀ {e₁ e₂ : G.edgeSet}, (lineGraph G).Adj e₁ e₂ →
      eDepth e₂ ≤ eDepth e₁ + 1 := by
    intro e₁ e₂ ⟨_, w, hw1, hw2⟩
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : G.Adj a b := he₁
        have hcd : G.Adj c d := he₂
        have h1 := hvDepth_step hab
        have h2 := hvDepth_step hab.symm
        have h3 := hvDepth_step hcd
        have h4 := hvDepth_step hcd.symm
        simp only [eDepth, Sym2.lift_mk]
        rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hw2 with rfl | rfl <;> omega
  have heDepth_walk : ∀ {e₁ e₂ : G.edgeSet} (p : (lineGraph G).Walk e₁ e₂),
      eDepth e₂ ≤ eDepth e₁ + p.length := by
    intro e₁ e₂ p
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      have := heDepth_step hab
      simp only [SimpleGraph.Walk.length_cons]; omega
  let pEdge : Fin 50 → G.edgeSet := fun i ↦
    ⟨s(.inl ⟨i.1, by omega⟩, .inl ⟨i.1 + 1, by omega⟩), Or.inl rfl⟩
  let e : G.edgeSet := pEdge ⟨0, by omega⟩
  let e' : G.edgeSet := pEdge ⟨1, by omega⟩
  have he_depth : eDepth e = 0 := by simp [e, pEdge, eDepth, vDepth]
  have he'_depth : eDepth e' = 1 := by simp [e', pEdge, eDepth, vDepth]
  have hee'_adj : (lineGraph G).Adj e e' := by
    refine ⟨fun h ↦ ?_, .inl ⟨1, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    have h1 := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact absurd (congrArg Fin.val (Sum.inl.inj ha)) (by decide)
    · exact absurd (congrArg Fin.val (Sum.inl.inj ha)) (by decide)
  have hee'_edist : (lineGraph G).edist e e' ≤ (1 : ℕ∞) :=
    (SimpleGraph.edist_le (SimpleGraph.Walk.cons hee'_adj .nil)).trans (by simp)
  have hpath_walk : ∀ (i : ℕ) (hi : i < 50), 1 ≤ i →
      ∃ p : (lineGraph G).Walk e' (pEdge ⟨i, hi⟩), p.length = i - 1 := by
    intro i
    induction i with
    | zero => intro _ h; omega
    | succ i ih =>
      intro hi _
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨.nil, rfl⟩
      · obtain ⟨q, hq⟩ := ih (by omega) (by omega)
        have hadj : (lineGraph G).Adj (pEdge ⟨i, by omega⟩) (pEdge ⟨i + 1, hi⟩) := by
          refine ⟨fun h ↦ ?_, .inl ⟨i + 1, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          have h1 := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp h1 with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hv := congrArg Fin.val (Sum.inl.inj ha); dsimp at hv; omega
          · have hv := congrArg Fin.val (Sum.inl.inj ha); dsimp at hv; omega
        exact ⟨q.concat hadj, by rw [SimpleGraph.Walk.length_concat, hq]; omega⟩
  have hclique_dist_e : ∀ (a b : Fin 500) (hab : a ≠ b),
      (50 : ℕ∞) < (lineGraph G).edist e ⟨s(.inr a, .inr b), hab⟩ := by
    intro a b hab
    rw [lt_iff_not_ge]
    intro hle
    have hne_top : (lineGraph G).edist e ⟨s(.inr a, .inr b), hab⟩ ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, hp⟩ := (lineGraph G).exists_walk_of_edist_ne_top hne_top
    have hdp := heDepth_walk p
    have hdc : eDepth ⟨s(.inr a, .inr b), hab⟩ = 51 := by simp [eDepth, vDepth]
    rw [he_depth, hdc] at hdp
    rw [← hp] at hle
    have hlen : p.length ≤ 50 := by exact_mod_cast hle
    omega
  have hclique_dist_e' : ∀ (a b : Fin 500) (hab : a ≠ b),
      (lineGraph G).edist e' ⟨s(.inr a, .inr b), hab⟩ = 50 := by
    intro a b hab
    apply le_antisymm
    · obtain ⟨q, hq⟩ := hpath_walk 49 (by omega) (by omega)
      let sp : G.edgeSet := ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩
      have h1 : (lineGraph G).Adj (pEdge ⟨49, by omega⟩) sp := by
        refine ⟨fun h ↦ ?_, .inl ⟨50, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        have hv := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hv with ⟨_, hb⟩ | ⟨ha, _⟩
        · simp at hb
        · simp at ha
      have h2 : (lineGraph G).Adj sp ⟨s(.inr a, .inr b), hab⟩ := by
        refine ⟨fun h ↦ ?_, .inr a, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        have hv := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hv with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp at ha
      let hw := (q.concat h1).concat h2
      have hle := SimpleGraph.edist_le hw
      simpa [hw, SimpleGraph.Walk.length_concat, hq] using hle
    · by_contra hlt
      push Not at hlt
      obtain ⟨p, hp⟩ := (lineGraph G).exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
      have hdp := heDepth_walk p
      have hdc : eDepth ⟨s(.inr a, .inr b), hab⟩ = 51 := by simp [eDepth, vDepth]
      rw [he'_depth, hdc] at hdp
      rw [← hp] at hlt
      have hlen : p.length < 50 := by exact_mod_cast hlt
      omega
  have hspoke_dist_e' : ∀ a : Fin 500,
      (lineGraph G).edist e' ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ = 49 := by
    intro a
    apply le_antisymm
    · obtain ⟨q, hq⟩ := hpath_walk 49 (by omega) (by omega)
      have h1 : (lineGraph G).Adj (pEdge ⟨49, by omega⟩) ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ := by
        refine ⟨fun h ↦ ?_, .inl ⟨50, by omega⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        have hv := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hv with ⟨_, hb⟩ | ⟨ha, _⟩
        · simp at hb
        · simp at ha
      have hle := SimpleGraph.edist_le (q.concat h1)
      simpa [SimpleGraph.Walk.length_concat, hq] using hle
    · by_contra hlt
      push Not at hlt
      obtain ⟨p, hp⟩ := (lineGraph G).exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
      have hdp := heDepth_walk p
      have hds : eDepth ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ = 50 := by simp [eDepth, vDepth]
      rw [he'_depth, hds] at hdp
      rw [← hp] at hlt
      have hlen : p.length < 49 := by exact_mod_cast hlt
      omega
  have hcardV : Fintype.card V = 551 := by
    simp only [V, Fintype.card_sum, Fintype.card_fin]
  let cliqueEdges : Finset G.edgeSet := Finset.univ.filter fun e'' ↦
    ∃ a b : Fin 500, e''.1 = s(.inr a, .inr b)
  have hclique_card : cliqueEdges.card = 124750 := by
    simpa [cliqueEdges, G] using broomGraph_cliqueEdges_card 50 500
  have hw_nn : ∀ e₁ e₂ : G.edgeSet, 0 ≤ truncExpWeight G 1 100 e₁ e₂ := fun e₁ e₂ ↦ by
    dsimp only [truncExpWeight]
    split_ifs <;> positivity
  have hW'_lb : (124750 : ℝ) / 551 ≤ ∑ e'' : G.edgeSet, truncExpWeight G 1 100 e' e'' := by
    have hval : ∀ e'' ∈ cliqueEdges, truncExpWeight G 1 100 e' e'' = 1 / 551 := fun e'' he'' ↦ by
      obtain ⟨a, b, hEq⟩ := (Finset.mem_filter.mp he'').2
      have hne : a ≠ b := by have hm := e''.2; rw [hEq] at hm; exact hm
      have he''_eq : e'' = ⟨s(.inr a, .inr b), hne⟩ := Subtype.ext hEq
      rw [he''_eq]
      have hed := hclique_dist_e' a b hne
      have hd : (lineGraph G).dist e' ⟨s(.inr a, .inr b), hne⟩ = 50 := by
        unfold SimpleGraph.dist; rw [hed]; rfl
      dsimp only [truncExpWeight]
      rw [hed, hd]
      have hcond : (50 : ℕ∞) ≤ ((100 * 1 / 2 : ℕ) : ℕ∞) := by norm_num
      simp only [hcond, ↓reduceIte, hcardV]
      have hexp : -(((50 : ℕ) : ℝ) / (((100 * 1 : ℕ) : ℝ) / 2)) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      norm_num
    calc (124750 : ℝ) / 551 = ∑ _e'' ∈ cliqueEdges, ((1 : ℝ) / 551) := by
          rw [Finset.sum_const, nsmul_eq_mul, hclique_card]; ring
      _ = ∑ e'' ∈ cliqueEdges, truncExpWeight G 1 100 e' e'' :=
          Finset.sum_congr rfl fun e'' he'' ↦ (hval e'' he'').symm
      _ ≤ ∑ e'' : G.edgeSet, truncExpWeight G 1 100 e' e'' :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e'' _ _ ↦ hw_nn e' e''
  have hW'_pos : 0 < ∑ e'' : G.edgeSet, truncExpWeight G 1 100 e' e'' :=
    lt_of_lt_of_le (by norm_num) hW'_lb
  let nonClique : Finset G.edgeSet := Finset.univ \ cliqueEdges
  let spokeEdges : Finset G.edgeSet := Finset.univ.filter fun e'' ↦
    ∃ a : Fin 500, e''.1 = s(.inl ⟨50, by omega⟩, .inr a)
  let pathEdges : Finset G.edgeSet := nonClique \ spokeEdges
  have hpath_card : pathEdges.card ≤ 50 := by
    have hsub : pathEdges ⊆ Finset.univ.image pEdge := fun e'' he'' ↦ by
      have hnotC : e'' ∉ cliqueEdges := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he'').1).2
      have hnotS : e'' ∉ spokeEdges := (Finset.mem_sdiff.mp he'').2
      rcases e'' with ⟨e'', he''G⟩
      induction e'' using Sym2.ind with
      | _ x y =>
        cases x with
        | inl i =>
          cases y with
          | inl j =>
            rcases he''G with h1 | h2
            · refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
              have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1.symm
              simp [pEdge, hj]
            · refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
              have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h2.symm
              simp [pEdge, hi, Sym2.eq_swap]
          | inr a =>
            have hi50 : i = ⟨50, by omega⟩ := Fin.ext he''G
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by simp [hi50]⟩) hnotS
        | inr a =>
          cases y with
          | inl j =>
            have hj50 : j = ⟨50, by omega⟩ := Fin.ext he''G
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, by
              simp [hj50, Sym2.eq_swap]⟩) hnotS
          | inr b =>
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, rfl⟩) hnotC
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hspoke_card : spokeEdges.card ≤ 500 := by
    have hsub : spokeEdges ⊆ Finset.univ.image fun a : Fin 500 ↦
        (⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ : G.edgeSet) := fun e'' he'' ↦ by
      obtain ⟨a, hEq⟩ := (Finset.mem_filter.mp he'').2
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Subtype.ext hEq.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hw_le1 : ∀ e'' : G.edgeSet, truncExpWeight G 1 100 e' e'' ≤ 1 := fun e'' ↦ by
    dsimp only [truncExpWeight]
    split_ifs
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by rw [hcardV]; norm_num) (by
        exact neg_nonpos.mpr (by positivity))
    · norm_num
  have h551_rpow50 : (551 : ℝ) ^ ((1 : ℝ) / 50) ≤ 2 := by
    have hpow : ((551 : ℝ) ^ ((1 : ℝ) / 50)) ^ 50 ≤ (2 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : 50 ≠ 0)
    linarith
  have hspoke_val : ∀ e'' ∈ spokeEdges, truncExpWeight G 1 100 e' e'' ≤ 2 / 551 := fun e'' he'' ↦ by
    obtain ⟨a, hEq⟩ := (Finset.mem_filter.mp he'').2
    have he''_eq : e'' = ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ := Subtype.ext hEq
    rw [he''_eq]
    have hed := hspoke_dist_e' a
    have hd : (lineGraph G).dist e' ⟨s(.inl ⟨50, by omega⟩, .inr a), rfl⟩ = 49 := by
      unfold SimpleGraph.dist; rw [hed]; rfl
    dsimp only [truncExpWeight]
    rw [hed, hd]
    have hcond : (49 : ℕ∞) ≤ ((100 * 1 / 2 : ℕ) : ℕ∞) := by norm_num
    simp only [hcond, ↓reduceIte, hcardV, Nat.cast_ofNat]
    have hexp : -((49 : ℝ) / (((100 * 1 : ℕ) : ℝ) / 2)) = (1 : ℝ) / 50 - 1 := by norm_num
    rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 551), Real.rpow_one]
    exact div_le_div_of_nonneg_right h551_rpow50 (by norm_num)
  have hsum_num : ∑ e'' ∈ nonClique, truncExpWeight G 1 100 e' e'' ≤ 52 := by
    have hsub : nonClique ⊆ pathEdges ∪ spokeEdges := fun x hx ↦ by
      by_cases hs : x ∈ spokeEdges
      · exact Finset.mem_union_right _ hs
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hs⟩)
    calc ∑ e'' ∈ nonClique, truncExpWeight G 1 100 e' e''
        ≤ ∑ e'' ∈ pathEdges ∪ spokeEdges, truncExpWeight G 1 100 e' e'' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e'' _ _ ↦ hw_nn e' e''
      _ = (∑ e'' ∈ pathEdges, truncExpWeight G 1 100 e' e'') +
            ∑ e'' ∈ spokeEdges, truncExpWeight G 1 100 e' e'' :=
          Finset.sum_union Finset.sdiff_disjoint
      _ ≤ (∑ _e'' ∈ pathEdges, (1 : ℝ)) + ∑ _e'' ∈ spokeEdges, ((2 : ℝ) / 551) :=
          add_le_add (Finset.sum_le_sum fun e'' _ ↦ hw_le1 e'')
            (Finset.sum_le_sum fun e'' he'' ↦ hspoke_val e'' he'')
      _ = (pathEdges.card : ℝ) + (spokeEdges.card : ℝ) * (2 / 551) := by simp
      _ ≤ 50 + 500 * (2 / 551) := by
          have hp : (pathEdges.card : ℝ) ≤ 50 := by exact_mod_cast hpath_card
          have hs : (spokeEdges.card : ℝ) ≤ 500 := by exact_mod_cast hspoke_card
          linarith
      _ ≤ 52 := by norm_num
  have hoverlap_lt : (∑ e'' : G.edgeSet,
      min (truncExpDemand G 1 100 e e'') (truncExpDemand G 1 100 e' e'')) < 1 / 4 := by
    have hzero : ∀ e'' ∈ cliqueEdges,
        min (truncExpDemand G 1 100 e e'') (truncExpDemand G 1 100 e' e'') = 0 := fun e'' he'' ↦ by
      obtain ⟨a, b, hEq⟩ := (Finset.mem_filter.mp he'').2
      have hne : a ≠ b := by have hm := e''.2; rw [hEq] at hm; exact hm
      have he''_eq : e'' = ⟨s(.inr a, .inr b), hne⟩ := Subtype.ext hEq
      have hgt := hclique_dist_e a b hne
      have hw0 : truncExpWeight G 1 100 e e'' = 0 := by
        rw [he''_eq]
        dsimp only [truncExpWeight]
        have hnot : ¬ (lineGraph G).edist e ⟨s(.inr a, .inr b), hne⟩ ≤
            ((100 * 1 / 2 : ℕ) : ℕ∞) := by
          rw [not_le]; simpa using hgt
        simp only [hnot, ↓reduceIte]
      have hD0 : truncExpDemand G 1 100 e e'' = 0 := by
        dsimp only [truncExpDemand]; rw [hw0, zero_div]
      have hD'_nn : 0 ≤ truncExpDemand G 1 100 e' e'' :=
        div_nonneg (hw_nn e' e'') hW'_pos.le
      rw [hD0, min_eq_left hD'_nn]
    have hsplit : (∑ e'' : G.edgeSet,
          min (truncExpDemand G 1 100 e e'') (truncExpDemand G 1 100 e' e'')) =
        ∑ e'' ∈ nonClique,
          min (truncExpDemand G 1 100 e e'') (truncExpDemand G 1 100 e' e'') := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun e'' _ hnot ↦ ?_
      have hmC : e'' ∈ cliqueEdges := by
        by_contra h
        exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact hzero e'' hmC
    rw [hsplit]
    calc ∑ e'' ∈ nonClique,
            min (truncExpDemand G 1 100 e e'') (truncExpDemand G 1 100 e' e'')
        ≤ ∑ e'' ∈ nonClique, truncExpDemand G 1 100 e' e'' :=
          Finset.sum_le_sum fun e'' _ ↦ min_le_right _ _
      _ = (∑ e'' ∈ nonClique, truncExpWeight G 1 100 e' e'') /
            (∑ e'' : G.edgeSet, truncExpWeight G 1 100 e' e'') := by
          simp only [truncExpDemand, div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ 52 / (124750 / 551) :=
          div_le_div₀ (by norm_num) hsum_num (by norm_num) hW'_lb
      _ < 1 / 4 := by norm_num
  have hrpow_gt_half : (1 / 4 : ℝ) < (Fintype.card V : ℝ) ^ (-(4 : ℝ) / (100 : ℕ)) := by
    rw [hcardV, Nat.cast_ofNat]
    have h25 : (551 : ℝ) ^ ((1 : ℝ) / 25) < 2 := by
      have hpow : ((551 : ℝ) ^ ((1 : ℝ) / 25)) ^ 25 < (2 : ℝ) ^ 25 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 25
      linarith
    have hneg : (551 : ℝ) ^ (-(4 : ℝ) / (100 : ℕ)) = ((551 : ℝ) ^ ((1 : ℝ) / 25))⁻¹ := by
      rw [show -(4 : ℝ) / (100 : ℕ) = -((1 : ℝ) / 25) by norm_num, Real.rpow_neg (by norm_num)]
    rw [hneg]
    have hpos : 0 < (551 : ℝ) ^ ((1 : ℝ) / 25) := by positivity
    have hhalf : (1 / 2 : ℝ) < ((551 : ℝ) ^ ((1 : ℝ) / 25))⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
      exact h25
    linarith
  exact ⟨V, inferInstance, G, inferInstance, 1, 100, e, e', by omega, le_rfl, le_rfl, hee'_edist,
    lt_trans hoverlap_lt hrpow_gt_half⟩

end Papers.arxiv_2304_08892
