module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12028.AppendixRegularityInheritance
public import Papers.arxiv_2307_12028.SmallBlowupSizeRamsey
public import Papers.arxiv_2307_12028.TreeProductEmbedding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Generalized KRSS Blow-Up Embedding Lemma

Formalizes Lemma 3.7 (`\label{lem:KRSS_generalization}`, `main.tex:604–608, 746–858`):
`krssTildeDelta`, `ncard_neighborSet_graphPower_three_le`, deterministic regular-blow-up embedding
`isContained_of_krss_regular_blowup`, and random-host theorem `exists_krss_generalization_prob_ge`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Third-Power Degree Bound and Left-Degree Refined Partition -/

/-- The refined blow-up multiplicity `Δ₃ := Δ ^ 4 + 2 * Δ + 1` in Lemma 3.7
(`main.tex:606, 768`). -/
def krssTildeDelta (Δ : ℕ) : ℕ := Δ ^ 4 + 2 * Δ + 1

/-- Definitional unfolding of `krssTildeDelta`. -/
theorem krssTildeDelta_def (Δ : ℕ) : krssTildeDelta Δ = Δ ^ 4 + 2 * Δ + 1 := by rfl

/-- Positivity `1 ≤ krssTildeDelta Δ`. -/
theorem one_le_krssTildeDelta (Δ : ℕ) : 1 ≤ krssTildeDelta Δ := by rw [krssTildeDelta_def]; omega

/-- Exact factorization `(Δ ^ 3 - Δ ^ 2 + Δ + 1) * (Δ + 1) = krssTildeDelta Δ` for `1 ≤ Δ`
(`main.tex:768`). -/
theorem krssTildeDelta_eq_mul {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (Δ ^ 3 - Δ ^ 2 + Δ + 1) * (Δ + 1) = krssTildeDelta Δ := by
  obtain ⟨d₀, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
  have hge : (d₀ + 1) ^ 2 ≤ (d₀ + 1) ^ 3 := by nlinarith
  have hsub : (d₀ + 1) ^ 3 - (d₀ + 1) ^ 2 + (d₀ + 1) + 1 = d₀ ^ 3 + 2 * d₀ ^ 2 + 2 * d₀ + 2 := by
    zify [hge]; ring
  rw [hsub, krssTildeDelta_def]; ring

/-- Every finite graph `H` of maximum degree at most `Δ` (`1 ≤ Δ`) has third-power `graphPower H 3`
maximum degree at most `Δ ^ 3 - Δ ^ 2 + Δ` (`main.tex:765`). -/
theorem ncard_neighborSet_graphPower_three_le {V_H : Type*} [Finite V_H]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (H : SimpleGraph V_H)
    (hdeg : ∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) (u : V_H) :
    ((graphPower H 3).neighborSet u).ncard ≤ Δ ^ 3 - Δ ^ 2 + Δ := by
  classical
  cases nonempty_fintype V_H
  obtain ⟨d₀, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
  have hdeg_fin : ∀ v : V_H, #(H.neighborFinset v) ≤ d₀ + 1 := fun v ↦ by
    simpa [SimpleGraph.ncard_neighborSet] using hdeg v
  have herase_le : ∀ {x y : V_H}, H.Adj x y → #((H.neighborFinset y).erase x) ≤ d₀ :=
    fun {x y} hxy ↦ by
      have hx : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hxy.symm
      have := hdeg_fin y; rw [card_erase_of_mem hx]; omega
  let S₁ : Finset V_H := H.neighborFinset u
  let S₂ : Finset V_H := S₁.biUnion fun v ↦ (H.neighborFinset v).erase u
  let S₃ : Finset V_H := S₁.biUnion fun v₁ ↦
    ((H.neighborFinset v₁).erase u).biUnion fun v₂ ↦ (H.neighborFinset v₂).erase v₁
  have hsub : (graphPower H 3).neighborSet u ⊆ ((S₁ ∪ S₂ ∪ S₃ : Finset V_H) : Set V_H) := by
    intro w hw
    rcases graphPower_adj.mp ((SimpleGraph.mem_neighborSet (graphPower H 3) u w).mp hw) with
      ⟨hne, p, hp⟩
    match p with
    | .nil => exact False.elim (hne rfl)
    | .cons h₁ .nil =>
      exact Finset.mem_coe.mpr (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl ((H.mem_neighborFinset _ _).mpr h₁)))))
    | .cons h₁ (.cons h₂ .nil) =>
      exact Finset.mem_coe.mpr (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_biUnion.mpr ⟨_, (H.mem_neighborFinset _ _).mpr h₁,
          mem_erase.mpr ⟨hne.symm, (H.mem_neighborFinset _ _).mpr h₂⟩⟩)))))
    | .cons (v := v₁) h₁ (.cons (v := v₂) h₂ (.cons h₃ .nil)) =>
      by_cases hv₂u : v₂ = u
      · subst hv₂u
        exact Finset.mem_coe.mpr (mem_union.mpr (Or.inl (mem_union.mpr
          (Or.inl ((H.mem_neighborFinset _ _).mpr h₃)))))
      · by_cases hwv₁ : w = v₁
        · subst hwv₁
          exact Finset.mem_coe.mpr (mem_union.mpr (Or.inl (mem_union.mpr
            (Or.inl ((H.mem_neighborFinset _ _).mpr h₁)))))
        · exact Finset.mem_coe.mpr (mem_union.mpr (Or.inr (mem_biUnion.mpr
            ⟨v₁, (H.mem_neighborFinset _ _).mpr h₁, mem_biUnion.mpr
              ⟨v₂, mem_erase.mpr ⟨hv₂u, (H.mem_neighborFinset _ _).mpr h₂⟩,
                mem_erase.mpr ⟨hwv₁, (H.mem_neighborFinset _ _).mpr h₃⟩⟩⟩)))
    | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
      simp only [SimpleGraph.Walk.length_cons] at hp; omega
  have hc₁ : #S₁ ≤ d₀ + 1 := hdeg_fin u
  have hc₂ : #S₂ ≤ (d₀ + 1) * d₀ := card_biUnion_le.trans
    ((sum_le_sum fun v hv ↦ herase_le ((H.mem_neighborFinset _ _).mp hv)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right d₀ hc₁))
  have hc₃ : #S₃ ≤ (d₀ + 1) * (d₀ * d₀) := by
    refine card_biUnion_le.trans ((sum_le_sum fun v₁ hv₁ ↦ ?_).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc₁))
    have hv₁_er := herase_le ((H.mem_neighborFinset _ _).mp hv₁)
    exact card_biUnion_le.trans ((sum_le_sum fun v₂ hv₂ ↦
      herase_le ((H.mem_neighborFinset _ _).mp (mem_erase.mp hv₂).2)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right d₀ hv₁_er))
  have htot : #(S₁ ∪ S₂ ∪ S₃) ≤ (d₀ + 1) ^ 3 - (d₀ + 1) ^ 2 + (d₀ + 1) := by
    have hu12 := (card_union_le (S₁ ∪ S₂) S₃).trans (Nat.add_le_add_right (card_union_le S₁ S₂) _)
    have hpoly : (d₀ + 1) + (d₀ + 1) * d₀ + (d₀ + 1) * (d₀ * d₀) =
        (d₀ + 1) ^ 3 - (d₀ + 1) ^ 2 + (d₀ + 1) := by
      have hge : (d₀ + 1) ^ 2 ≤ (d₀ + 1) ^ 3 := by nlinarith
      zify [hge]; ring
    linarith [hu12]
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)).trans htot

private structure KrssPartition {V_H : Type*} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) [DecidableRel H.Adj] {τ s Δ : ℕ}
    (R₀ : SimpleGraph (Fin τ)) where
  π₁ : V_H → Fin τ
  c_loc : V_H → Fin (krssTildeDelta Δ)
  g : V_H → Fin (τ * krssTildeDelta Δ)
  hg_eq : ∀ u, g u = finProdFinEquiv (π₁ u, c_loc u)
  hfiber_le : ∀ q : Fin (τ * krssTildeDelta Δ), #{u : V_H | g u = q} ≤ s
  hpower_indep : ∀ {u v : V_H}, g u = g v → u ≠ v → ¬ (graphPower H 3).Adj u v
  hadj_prod : ∀ {u v : V_H}, H.Adj u v →
    (R₀ ⊠ SimpleGraph.completeGraph (Fin (krssTildeDelta Δ))).Adj (π₁ u, c_loc u) (π₁ v, c_loc v)
  hldeg_eq : ∀ {u v : V_H}, g u = g v →
    #{w ∈ H.neighborFinset u | (g w).1 < (g u).1} =
      #{w ∈ H.neighborFinset v | (g w).1 < (g v).1}

private lemma finProdFinEquiv_val {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).1 = a.1 * n + b.1 := by
  change b.1 + n * a.1 = a.1 * n + b.1; ring

private lemma exists_krss_partition {V_H : Type*} [Fintype V_H] [DecidableEq V_H]
    {Δ τ s : ℕ} (hΔ : 1 ≤ Δ) (R₀ : SimpleGraph (Fin τ))
    (H : SimpleGraph V_H) [DecidableRel H.Adj]
    (hdeg : ∀ v : V_H, (H.neighborSet v).ncard ≤ Δ)
    (hHS : H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s)) :
    Nonempty (KrssPartition H R₀ (s := s) (Δ := Δ)) := by
  classical
  obtain ⟨f_HS⟩ := hHS
  let π₁ : V_H → Fin τ := fun u ↦ (f_HS u).1
  let C₃ : ℕ := Δ ^ 3 - Δ ^ 2 + Δ + 1
  obtain ⟨col₃⟩ := exists_coloring_of_ncard_neighborSet_le (Δ ^ 3 - Δ ^ 2 + Δ) (graphPower H 3)
    (ncard_neighborSet_graphPower_three_le hΔ H hdeg)
  let stageIdx : V_H → Fin (τ * C₃) := fun u ↦ finProdFinEquiv (π₁ u, col₃ u)
  have hdeg_fin : ∀ u : V_H, #(H.neighborFinset u) ≤ Δ := fun u ↦ by
    simpa [SimpleGraph.ncard_neighborSet] using hdeg u
  let preDeg (u : V_H) : Fin (Δ + 1) :=
    ⟨#{w ∈ H.neighborFinset u | (stageIdx w).1 < (stageIdx u).1},
      Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans (hdeg_fin u))⟩
  let eqvLoc : Fin C₃ × Fin (Δ + 1) ≃ Fin (krssTildeDelta Δ) :=
    finProdFinEquiv.trans (finCongr (krssTildeDelta_eq_mul hΔ))
  let c_loc : V_H → Fin (krssTildeDelta Δ) := fun u ↦ eqvLoc (col₃ u, preDeg u)
  let g : V_H → Fin (τ * krssTildeDelta Δ) := fun u ↦ finProdFinEquiv (π₁ u, c_loc u)
  have hcol_ne_of_adj : ∀ {u v : V_H}, H.Adj u v → col₃ u ≠ col₃ v := fun {u v} huv ↦
    col₃.valid (graphPower_adj.mpr ⟨H.ne_of_adj huv, .cons huv .nil, by simp⟩)
  have hg_lt_iff_stage : ∀ {u w : V_H}, H.Adj u w →
      ((g w).1 < (g u).1 ↔ (stageIdx w).1 < (stageIdx u).1) := fun {u w} huw ↦ by
    have hgw : (g w).1 = ((π₁ w).1 * C₃ + (col₃ w).1) * (Δ + 1) + (preDeg w).1 := by
      dsimp only [g, c_loc, eqvLoc]
      rw [finProdFinEquiv_val, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_val, ← krssTildeDelta_eq_mul hΔ]
      ring
    have hgu : (g u).1 = ((π₁ u).1 * C₃ + (col₃ u).1) * (Δ + 1) + (preDeg u).1 := by
      dsimp only [g, c_loc, eqvLoc]
      rw [finProdFinEquiv_val, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finProdFinEquiv_val, ← krssTildeDelta_eq_mul hΔ]
      ring
    have hsw : (stageIdx w).1 = (π₁ w).1 * C₃ + (col₃ w).1 := finProdFinEquiv_val _ _
    have hsu : (stageIdx u).1 = (π₁ u).1 * C₃ + (col₃ u).1 := finProdFinEquiv_val _ _
    have hne_st : (stageIdx w).1 ≠ (stageIdx u).1 := fun hEq ↦
      hcol_ne_of_adj huw.symm (Prod.ext_iff.mp (finProdFinEquiv.injective (Fin.ext hEq))).2
    have hpw := (preDeg w).2; have hpu := (preDeg u).2
    rw [hgw, hgu, ← hsw, ← hsu]
    refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · have hm := Nat.mul_le_mul_right (Δ + 1) (by omega : (stageIdx u).1 + 1 ≤ (stageIdx w).1)
      nlinarith
    · have hm := Nat.mul_le_mul_right (Δ + 1) (hlt : (stageIdx w).1 + 1 ≤ (stageIdx u).1)
      nlinarith
  refine ⟨⟨π₁, c_loc, g, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro q
    let embS : {u : V_H // g u = q} → Fin s := fun u ↦ (f_HS u.1).2
    have hinj : Function.Injective embS := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq ↦ Subtype.ext <| by
      have hπ : π₁ u₁ = π₁ u₂ :=
        (Prod.ext_iff.mp (finProdFinEquiv.injective (hu₁.trans hu₂.symm))).1
      exact f_HS.injective (Prod.ext hπ hEq)
    simpa [Fintype.card_subtype] using
      (Fintype.card_le_of_injective embS hinj).trans_eq (Fintype.card_fin s)
  · intro u v hguv hne hadj3
    have hc_eq : c_loc u = c_loc v := (Prod.ext_iff.mp (finProdFinEquiv.injective hguv)).2
    have hcol_eq : col₃ u = col₃ v := (Prod.ext_iff.mp (eqvLoc.injective hc_eq)).1
    exact col₃.valid hadj3 hcol_eq
  · intro u v huv
    have hprod := (SimpleGraph.strongProd_adj.mp (f_HS.toHom.map_adj huv)).2.1
    have hloc_ne : c_loc u ≠ c_loc v := fun hEq ↦
      hcol_ne_of_adj huv (Prod.ext_iff.mp (eqvLoc.injective hEq)).1
    rw [SimpleGraph.strongProd_adj]
    exact ⟨fun h ↦ hloc_ne (Prod.ext_iff.mp h).2, hprod, Or.inr (by simpa using hloc_ne)⟩
  · intro u v hguv
    have hc_eq : c_loc u = c_loc v := (Prod.ext_iff.mp (finProdFinEquiv.injective hguv)).2
    have hpre_eq : (preDeg u).1 = (preDeg v).1 :=
      congrArg Fin.val (Prod.ext_iff.mp (eqvLoc.injective hc_eq)).2
    have hfilt_eq : ∀ x : V_H,
        #{w ∈ H.neighborFinset x | (g w).1 < (g x).1} = (preDeg x).1 := fun x ↦
      congrArg card (filter_congr fun w hw ↦
        hg_lt_iff_stage ((H.mem_neighborFinset _ _).mp hw))
    rw [hfilt_eq u, hfilt_eq v, hpre_eq]

/-! ### 2. Deterministic Inductive KRSS Blow-Up Embedding -/

private lemma card_neighborFinset_inter_class_le_one {V_H : Type*} [Fintype V_H] [DecidableEq V_H]
    {H : SimpleGraph V_H} [DecidableRel H.Adj] {τ s Δ : ℕ} {R₀ : SimpleGraph (Fin τ)}
    (P : KrssPartition H R₀ (s := s) (Δ := Δ)) (z : V_H) (q : Fin (τ * krssTildeDelta Δ)) :
    #(H.neighborFinset z ∩ Finset.univ.filter (fun y ↦ P.g y = q)) ≤ 1 :=
  card_le_one.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
    by_contra hne
    have hadj1 := (H.mem_neighborFinset _ _).mp (mem_inter.mp hy₁).1
    have hadj2 := (H.mem_neighborFinset _ _).mp (mem_inter.mp hy₂).1
    have hq1 := (mem_filter.mp (mem_inter.mp hy₁).2).2
    have hq2 := (mem_filter.mp (mem_inter.mp hy₂).2).2
    exact P.hpower_indep (hq1.trans hq2.symm) hne
      (graphPower_adj.mpr ⟨hne, .cons hadj1.symm (.cons hadj2 .nil), by simp⟩)

/-- Deterministic inductive KRSS blow-up embedding (`main.tex:775–879`): embeds any graph `H` of
maximum degree at most `Δ` contained in `R₀ ⊠ K_s` into any spanning subgraph `F ≤ G` whose vertex
parts `F_part (u, c)` of size `C' * s` form `(ε 0, ρ, p)`-lower-dense pairs along edges of
`R₀ ⊠ K_{Δ₃}` and whose local closed-neighborhood covers `Cover u` satisfy `HasCongestionProperty`
(and `HasDensenessProperty` when `2 ≤ Δ`). -/
theorem isContained_of_krss_regular_blowup
    {V_H V : Type*} [Finite V_H] [Finite V] [DecidableEq V]
    {Δ τ s C' L_cov : ℕ} (hΔ : 1 ≤ Δ) (hs : 1 ≤ s) (hC' : 1 ≤ C') (hL : 1 ≤ L_cov)
    {ρ p η : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (ε : Fin (2 * Δ + 1) → ℝ) (hε₀ : 0 < ε 0) (hmono : Monotone ε)
    (hε_top : ε (Fin.last (2 * Δ)) ≤ min (ρ / 2) (1 / (4 * (Δ : ℝ) + 1)))
    (hη_cond : 2 ≤ Δ → 0 < η ∧ ε (Fin.last (2 * Δ)) ≤ η)
    (hC'_large : (6 * (L_cov : ℝ) + 2) * (2 ^ (Δ + 1) / ρ ^ Δ) ≤ (C' : ℝ))
    (R₀ : SimpleGraph (Fin τ)) (H : SimpleGraph V_H)
    (hdeg : ∀ v : V_H, (H.neighborSet v).ncard ≤ Δ)
    (hHS : H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s))
    (G F : SimpleGraph V) [DecidableRel F.Adj] (hFG : F ≤ G)
    (F_part : Fin τ × Fin (krssTildeDelta Δ) → Finset V)
    (hdisj_part : Pairwise fun a b ↦ Disjoint (F_part a) (F_part b))
    (hcard_part : ∀ a, #(F_part a) = C' * s)
    (hF_ld : ∀ ⦃a b : Fin τ × Fin (krssTildeDelta Δ)⦄,
      (R₀ ⊠ SimpleGraph.completeGraph (Fin (krssTildeDelta Δ))).Adj a b →
        F.IsLowerDensePair (ε 0) ρ p (F_part a) (F_part b))
    (Cover : Fin τ → Finset V)
    (hCover_sub : ∀ (u u' : Fin τ), (u' = u ∨ R₀.Adj u u') →
      ∀ c : Fin (krssTildeDelta Δ), F_part (u', c) ⊆ Cover u)
    (hCover_card : ∀ u : Fin τ, (#(Cover u) : ℝ) ≤ (L_cov : ℝ) * (C' : ℝ) * (s : ℝ))
    (hCong : ∀ (u : Fin τ), ∀ k ∈ Finset.Icc 1 Δ,
      HasCongestionProperty (G.induce (Cover u : Set V)) k p (1 / (C' : ℝ)))
    (hDense : 2 ≤ Δ → ∀ (u : Fin τ) (j : Fin (2 * Δ)),
      HasDensenessProperty (G.induce (Cover u : Set V)) Δ
        (1 / ((2 / ρ) ^ (Δ - 1) * (L_cov : ℝ))) ρ
        (ε j.succ) (ε j.castSucc) (1 / (4 * ((Δ : ℝ) ^ 2) + 1)) η p) :
    H ⊑ F := by
  classical
  cases nonempty_fintype V_H
  cases nonempty_fintype V
  obtain ⟨P⟩ := exists_krss_partition hΔ R₀ H hdeg hHS
  let Δ₃ : ℕ := krssTildeDelta Δ
  let Q : ℕ := τ * Δ₃
  let m : ℕ := C' * s
  have hm_pos : 1 ≤ m := Nat.mul_pos hC' hs
  have hm_cast : (m : ℝ) = (C' : ℝ) * (s : ℝ) := by push_cast [m]; ring
  let F_flat : Fin Q → Finset V := fun q ↦ F_part (finProdFinEquiv.symm q)
  have hdisj_flat : Pairwise fun q₁ q₂ ↦ Disjoint (F_flat q₁) (F_flat q₂) :=
    fun q₁ q₂ hne ↦ hdisj_part (finProdFinEquiv.symm.injective.ne hne)
  have hcard_flat : ∀ q : Fin Q, #(F_flat q) = m := fun q ↦ hcard_part _
  have hF_flat_eq : ∀ u : V_H, F_flat (P.g u) = F_part (P.π₁ u, P.c_loc u) := fun u ↦ by
    dsimp [F_flat]; rw [P.hg_eq u, Equiv.symm_apply_apply]
  have hH_adj_ne_g : ∀ {u v : V_H}, H.Adj u v → P.g u ≠ P.g v := fun {u v} huv hEq ↦
    P.hpower_indep hEq (H.ne_of_adj huv)
      (graphPower_adj.mpr ⟨H.ne_of_adj huv, .cons huv .nil, by simp⟩)
  have hF_ld_g : ∀ {u v : V_H}, H.Adj u v →
      F.IsLowerDensePair (ε 0) ρ p (F_flat (P.g u)) (F_flat (P.g v)) := fun {u v} huv ↦ by
    rw [hF_flat_eq u, hF_flat_eq v]; exact hF_ld (P.hadj_prod huv)
  have hdeg_fin : ∀ u : V_H, #(H.neighborFinset u) ≤ Δ := fun u ↦ by
    simpa [SimpleGraph.ncard_neighborSet] using hdeg u
  let W_cls (q : Fin Q) : Finset V_H := Finset.univ.filter (fun u ↦ P.g u = q)
  let pastNbrs (ℓ : ℕ) (u : V_H) : Finset V_H := {w ∈ H.neighborFinset u | (P.g w).1 < ℓ}
  let ldeg (ℓ : ℕ) (u : V_H) : ℕ := #(pastNbrs ℓ u)
  have hldeg_le : ∀ (ℓ : ℕ) (u : V_H), ldeg ℓ u ≤ Δ := fun ℓ u ↦
    (card_le_card (filter_subset _ _)).trans (hdeg_fin u)
  have hldeg_add_fut : ∀ (ℓ : ℕ) (u : V_H),
      ldeg ℓ u + #{w ∈ H.neighborFinset u | ℓ ≤ (P.g w).1} = #(H.neighborFinset u) := fun ℓ u ↦ by
    have hd : Disjoint (pastNbrs ℓ u) {w ∈ H.neighborFinset u | ℓ ≤ (P.g w).1} :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hu : pastNbrs ℓ u ∪ {w ∈ H.neighborFinset u | ℓ ≤ (P.g w).1} = H.neighborFinset u := by
      ext w; simp only [pastNbrs, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hw ↦ if hlt : (P.g w).1 < ℓ then Or.inl ⟨hw, hlt⟩ else Or.inr ⟨hw, by omega⟩⟩
    rw [← card_union_of_disjoint hd, hu]
  let Cand (ℓ : ℕ) (φ : V_H → V) (z : V_H) : Finset V :=
    {v ∈ F_flat (P.g z) | ∀ x ∈ pastNbrs ℓ z, F.Adj (φ x) v}
  have hρp_pos : 0 < ρ * p / 2 := by positivity
  have hρp_le1 : ρ * p / 2 ≤ 1 := by nlinarith
  have hstep : ∀ (ℓ : ℕ) (hℓ : ℓ < Q) (φ : V_H → V),
      (∀ u : V_H, (P.g u).1 < ℓ → φ u ∈ F_flat (P.g u)) →
      (∀ u v : V_H, (P.g u).1 < ℓ → (P.g v).1 < ℓ → u ≠ v → φ u ≠ φ v) →
      (∀ u v : V_H, (P.g u).1 < ℓ → (P.g v).1 < ℓ → H.Adj u v → F.Adj (φ u) (φ v)) →
      (∀ z : V_H, ℓ ≤ (P.g z).1 → (ρ * p / 2) ^ (ldeg ℓ z) * (m : ℝ) ≤ (#(Cand ℓ φ z) : ℝ)) →
      (∀ z z' : V_H, ℓ ≤ (P.g z).1 → ℓ ≤ (P.g z').1 → H.Adj z z' →
        F.IsLowerDensePair (ε ⟨ldeg ℓ z + ldeg ℓ z', by
          have := hldeg_le ℓ z; have := hldeg_le ℓ z'; omega⟩) ρ p (Cand ℓ φ z) (Cand ℓ φ z')) →
      ∃ φ' : V_H → V,
        (∀ u : V_H, (P.g u).1 < ℓ + 1 → φ' u ∈ F_flat (P.g u)) ∧
        (∀ u v : V_H, (P.g u).1 < ℓ + 1 → (P.g v).1 < ℓ + 1 → u ≠ v → φ' u ≠ φ' v) ∧
        (∀ u v : V_H, (P.g u).1 < ℓ + 1 → (P.g v).1 < ℓ + 1 → H.Adj u v → F.Adj (φ' u) (φ' v)) ∧
        (∀ z : V_H, ℓ + 1 ≤ (P.g z).1 →
          (ρ * p / 2) ^ (ldeg (ℓ + 1) z) * (m : ℝ) ≤ (#(Cand (ℓ + 1) φ' z) : ℝ)) ∧
        (∀ z z' : V_H, ℓ + 1 ≤ (P.g z).1 → ℓ + 1 ≤ (P.g z').1 → H.Adj z z' →
          F.IsLowerDensePair (ε ⟨ldeg (ℓ + 1) z + ldeg (ℓ + 1) z', by
            have := hldeg_le (ℓ + 1) z; have := hldeg_le (ℓ + 1) z'; omega⟩) ρ p
            (Cand (ℓ + 1) φ' z) (Cand (ℓ + 1) φ' z')) := by
    intro ℓ hℓ φ hφ_mem hφ_inj hφ_adj hCand_sz hCand_ld
    let q_cur : Fin Q := ⟨ℓ, hℓ⟩
    have hq_cur_val : q_cur.1 = ℓ := rfl
    let futY (y : V_H) : Finset V_H := {z ∈ H.neighborFinset y | ℓ + 1 ≤ (P.g z).1}
    let futEdges (y : V_H) : Finset (V_H × V_H) :=
      (futY y).biUnion fun z ↦ ({z} : Finset V_H) ×ˢ {z' ∈ H.neighborFinset z | ℓ + 1 ≤ (P.g z').1}
    let hatCand (y : V_H) (v : V) (w : V_H) : Finset V :=
      if H.Adj y w then F.neighborFinset v ∩ Cand ℓ φ w else Cand ℓ φ w
    let badB (y z : V_H) : Finset V :=
      {v ∈ Cand ℓ φ y | (#(F.neighborFinset v ∩ Cand ℓ φ z) : ℝ) <
        (ρ - ε (Fin.last (2 * Δ))) * p * (#(Cand ℓ φ z) : ℝ)}
    let badC (y : V_H) (e : V_H × V_H) : Finset V :=
      let j := ldeg ℓ e.1 + ldeg ℓ e.2
      if hj : j < 2 * Δ then
        {v ∈ Cand ℓ φ y | ¬ F.IsLowerDensePair (ε ⟨j + 1, by omega⟩) ρ p
          (hatCand y v e.1) (hatCand y v e.2)}
      else ∅
    obtain ⟨goodC, hgoodC_def⟩ : ∃ g : V_H → Finset V, ∀ y,
        g y = Cand ℓ φ y \ (((futY y).biUnion (badB y)) ∪ ((futEdges y).biUnion (badC y))) :=
      ⟨_, fun _ ↦ rfl⟩
    have hε_pos_all : ∀ idx : Fin (2 * Δ + 1), 0 < ε idx :=
      fun idx ↦ hε₀.trans_le (hmono (Fin.zero_le idx))
    have hgoodC_card : ∀ y ∈ W_cls q_cur,
        (ρ ^ (ldeg ℓ y) / 2 ^ (ldeg ℓ y + 1)) * p ^ (ldeg ℓ y) * (C' : ℝ) * (s : ℝ) ≤
          (#(goodC y) : ℝ) := by
      intro y hyW
      have hy_g : P.g y = q_cur := (mem_filter.mp hyW).2
      have hy_val : (P.g y).1 = ℓ := congrArg Fin.val hy_g
      have hCy_lb : (ρ * p / 2) ^ (ldeg ℓ y) * (m : ℝ) ≤ (#(Cand ℓ φ y) : ℝ) :=
        hCand_sz y hy_val.symm.le
      have hCy_pos : (0 : ℝ) < (#(Cand ℓ φ y) : ℝ) :=
        (mul_pos (pow_pos hρp_pos _) (Nat.cast_pos.mpr hm_pos)).trans_le hCy_lb
      have hCy_ne : (Cand ℓ φ y).Nonempty := card_pos.mp (Nat.cast_pos.mp hCy_pos)
      have hfutY_card : #(futY y) ≤ Δ := (card_le_card (filter_subset _ _)).trans (hdeg_fin y)
      have hbadB_each : ∀ z ∈ futY y, (#(badB y z) : ℝ) ≤
          ε (Fin.last (2 * Δ)) * (#(Cand ℓ φ y) : ℝ) := fun z hz ↦ by
        rcases mem_filter.mp hz with ⟨hyz_mem, hgz⟩
        have hyz : H.Adj y z := (H.mem_neighborFinset _ _).mp hyz_mem
        let idx : Fin (2 * Δ + 1) := ⟨ldeg ℓ y + ldeg ℓ z, by
          have := hldeg_le ℓ y; have := hldeg_le ℓ z; omega⟩
        have hld_yz : F.IsLowerDensePair (ε (Fin.last (2 * Δ))) ρ p (Cand ℓ φ y) (Cand ℓ φ z) :=
          (hCand_ld y z hy_val.symm.le (by omega) hyz).mono_eps
            (hmono (Fin.le_last idx)) hp₀.le
        exact (hld_yz.card_filter_degree_lt (hε_pos_all _) hCy_ne).le
      have hbadB_tot : (#((futY y).biUnion (badB y)) : ℝ) ≤ (1 / 4) * (#(Cand ℓ φ y) : ℝ) := by
        have h1 : (#((futY y).biUnion (badB y)) : ℝ) ≤
            (Δ : ℝ) * (ε (Fin.last (2 * Δ)) * (#(Cand ℓ φ y) : ℝ)) := by
          have hnat : #((futY y).biUnion (badB y)) ≤ ∑ z ∈ futY y, #(badB y z) := card_biUnion_le
          calc (#((futY y).biUnion (badB y)) : ℝ) ≤ ∑ z ∈ futY y, (#(badB y z) : ℝ) := by
                exact_mod_cast hnat
            _ ≤ ∑ _z ∈ futY y, ε (Fin.last (2 * Δ)) * (#(Cand ℓ φ y) : ℝ) :=
                sum_le_sum hbadB_each
            _ = (#(futY y) : ℝ) * (ε (Fin.last (2 * Δ)) * (#(Cand ℓ φ y) : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ (Δ : ℝ) * (ε (Fin.last (2 * Δ)) * (#(Cand ℓ φ y) : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfutY_card)
                  (mul_nonneg (hε_pos_all _).le hCy_pos.le)
        have hε_bound : (Δ : ℝ) * ε (Fin.last (2 * Δ)) ≤ 1 / 4 := by
          have hle := hε_top.trans (min_le_right _ _)
          have hm1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) Δ)
          have hdiv : (Δ : ℝ) / (4 * (Δ : ℝ) + 1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact (hm1.trans_eq (mul_one_div _ _)).trans hdiv
        nlinarith [hCy_pos]
      have hfutEdges_card : #(futEdges y) ≤ Δ ^ 2 := by
        have heach : ∀ z ∈ futY y, #{z' ∈ H.neighborFinset z | ℓ + 1 ≤ (P.g z').1} ≤ Δ :=
          fun z _ ↦ (card_le_card (filter_subset _ _)).trans (hdeg_fin z)
        calc #(futEdges y)
            ≤ ∑ z ∈ futY y, #(({z} : Finset V_H) ×ˢ
                {z' ∈ H.neighborFinset z | ℓ + 1 ≤ (P.g z').1}) := card_biUnion_le
          _ ≤ ∑ _z ∈ futY y, Δ := sum_le_sum fun z hz ↦ by
                rw [card_product, card_singleton, one_mul]; exact heach z hz
          _ = #(futY y) * Δ := by rw [sum_const, smul_eq_mul]
          _ ≤ Δ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right Δ hfutY_card
      have hbadC_each : ∀ e ∈ futEdges y,
          (#(badC y e) : ℝ) ≤ (1 / (4 * ((Δ : ℝ) ^ 2) + 1)) * (#(Cand ℓ φ y) : ℝ) := by
        rintro ⟨z, z'⟩ he
        rcases mem_biUnion.mp he with ⟨z₀, hz₀, hprod⟩
        rcases mem_product.mp hprod with ⟨hz_eq, hz'_mem⟩
        have hzz₀ : z = z₀ := mem_singleton.mp hz_eq
        subst z₀
        dsimp only at hz'_mem
        rcases mem_filter.mp hz₀ with ⟨hyz_mem, hgz⟩
        rcases mem_filter.mp hz'_mem with ⟨hzz'_mem, hgz'⟩
        have hyz : H.Adj y z := (H.mem_neighborFinset _ _).mp hyz_mem
        have hzz' : H.Adj z z' := (H.mem_neighborFinset _ _).mp hzz'_mem
        have hy_ne_z' : y ≠ z' := fun hEq ↦ by subst hEq; omega
        have h2_fut_z : 2 ≤ #{w ∈ H.neighborFinset z | ℓ ≤ (P.g w).1} := by
          have hsub2 : ({y, z'} : Finset V_H) ⊆ {w ∈ H.neighborFinset z | ℓ ≤ (P.g w).1} := by
            intro w hw; rcases mem_insert.mp hw with rfl | hw'
            · exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, hy_val.symm.le⟩
            · rw [mem_singleton.mp hw']
              exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hzz', by omega⟩
          simpa [card_pair hy_ne_z'] using card_le_card hsub2
        have hΔ2 : 2 ≤ Δ := by have := hldeg_add_fut ℓ z; have := hdeg_fin z; omega
        have hldeg_z : ldeg ℓ z ≤ Δ - 2 := by
          have := hldeg_add_fut ℓ z; have := hdeg_fin z; omega
        have h1_fut_y : 1 ≤ #{w ∈ H.neighborFinset y | ℓ ≤ (P.g w).1} :=
          card_pos.mpr ⟨z, mem_filter.mpr ⟨hyz_mem, by omega⟩⟩
        have h1_fut_z' : 1 ≤ #{w ∈ H.neighborFinset z' | ℓ ≤ (P.g w).1} :=
          card_pos.mpr ⟨z, mem_filter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hzz'.symm, by omega⟩⟩
        have hldeg_y1 : ldeg ℓ y ≤ Δ - 1 := by
          have := hldeg_add_fut ℓ y; have := hdeg_fin y; omega
        have hldeg_z'1 : ldeg ℓ z' ≤ Δ - 1 := by
          have := hldeg_add_fut ℓ z'; have := hdeg_fin z'; omega
        have hj_lt : ldeg ℓ z + ldeg ℓ z' < 2 * Δ := by omega
        dsimp only [badC]; simp only [hj_lt, ↓reduceDIte]
        obtain ⟨hη₀, hε_le_η⟩ := hη_cond hΔ2
        let u_mid : Fin τ := P.π₁ z
        let γ : ℝ := 1 / ((2 / ρ) ^ (Δ - 1) * (L_cov : ℝ))
        let μ : ℝ := 1 / (4 * ((Δ : ℝ) ^ 2) + 1)
        let j_fin : Fin (2 * Δ) := ⟨ldeg ℓ z + ldeg ℓ z', hj_lt⟩
        have hS_dense := hDense hΔ2 u_mid j_fin
        have hy_cov : Cand ℓ φ y ⊆ Cover u_mid := (filter_subset _ _).trans <| by
          rw [hF_flat_eq y]
          have hp1 := (SimpleGraph.strongProd_adj.mp (P.hadj_prod hyz.symm)).2.1
          dsimp only at hp1
          exact hCover_sub u_mid (P.π₁ y) (hp1.imp Eq.symm id) (P.c_loc y)
        have hz_cov : Cand ℓ φ z ⊆ Cover u_mid := (filter_subset _ _).trans <| by
          rw [hF_flat_eq z]; exact hCover_sub u_mid u_mid (Or.inl rfl) (P.c_loc z)
        have hz'_cov : Cand ℓ φ z' ⊆ Cover u_mid := (filter_subset _ _).trans <| by
          rw [hF_flat_eq z']
          have hp2 := (SimpleGraph.strongProd_adj.mp (P.hadj_prod hzz')).2.1
          dsimp only at hp2
          exact hCover_sub u_mid (P.π₁ z') (hp2.imp Eq.symm id) (P.c_loc z')
        have hd_yz : Disjoint (Cand ℓ φ y) (Cand ℓ φ z) :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _)
            (hdisj_flat (fun h ↦ by have := congrArg Fin.val h; omega))
        have hd_yz' : Disjoint (Cand ℓ φ y) (Cand ℓ φ z') :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _)
            (hdisj_flat (fun h ↦ by have := congrArg Fin.val h; omega))
        have hd_zz' : Disjoint (Cand ℓ φ z) (Cand ℓ φ z') :=
          Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj_flat (hH_adj_ne_g hzz'))
        have hld_yz_η : F.IsLowerDensePair η ρ p (Cand ℓ φ y) (Cand ℓ φ z) :=
          (hCand_ld y z hy_val.symm.le (by omega) hyz).mono_eps
            ((hmono (Fin.le_last _)).trans hε_le_η) hp₀.le
        have hld_zz' : F.IsLowerDensePair (ε j_fin.castSucc) ρ p (Cand ℓ φ z) (Cand ℓ φ z') :=
          hCand_ld z z' (by omega) (by omega) hzz'
        have hsz_bound : ∀ (w : V_H) (e_pow : ℕ), ℓ ≤ (P.g w).1 →
            ldeg ℓ w ≤ e_pow → e_pow ≤ Δ - 1 →
            γ * p ^ e_pow * (#(Cover u_mid) : ℝ) ≤ (#(Cand ℓ φ w) : ℝ) :=
          fun w e_pow hgw hlw he_le ↦ by
            have h1 : γ * p ^ e_pow * (#(Cover u_mid) : ℝ) ≤
                (ρ / 2) ^ (Δ - 1) * p ^ e_pow * (m : ℝ) := by
              have hcov := hCover_card u_mid
              have hγ_eq : γ = (ρ / 2) ^ (Δ - 1) / (L_cov : ℝ) := by
                dsimp [γ]; rw [one_div, mul_inv, ← inv_pow, inv_div, ← div_eq_mul_inv]
              have hL_ne : (L_cov : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              calc γ * p ^ e_pow * (#(Cover u_mid) : ℝ)
                  ≤ γ * p ^ e_pow * ((L_cov : ℝ) * (C' : ℝ) * (s : ℝ)) :=
                    mul_le_mul_of_nonneg_left hcov (by dsimp [γ]; positivity)
                _ = (ρ / 2) ^ (Δ - 1) * p ^ e_pow * (m : ℝ) := by
                    rw [hm_cast, hγ_eq]; field_simp
            have h2 : (ρ / 2) ^ (Δ - 1) * p ^ e_pow ≤ (ρ * p / 2) ^ e_pow := by
              calc (ρ / 2) ^ (Δ - 1) * p ^ e_pow
                  ≤ (ρ / 2) ^ e_pow * p ^ e_pow :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_of_le_one (by positivity) (by linarith) he_le)
                      (pow_nonneg hp₀.le _)
                _ = (ρ * p / 2) ^ e_pow := by rw [← mul_pow]; congr 1; ring
            have h3 : (ρ * p / 2) ^ e_pow ≤ (ρ * p / 2) ^ (ldeg ℓ w) :=
              pow_le_pow_of_le_one hρp_pos.le hρp_le1 hlw
            exact h1.trans ((mul_le_mul_of_nonneg_right (h2.trans h3) (Nat.cast_nonneg m)).trans
              (hCand_sz w hgw))
        by_cases hyz' : H.Adj y z'
        · have h2_fut_y : 2 ≤ #{w ∈ H.neighborFinset y | ℓ ≤ (P.g w).1} := by
            have hsub2 : ({z, z'} : Finset V_H) ⊆ {w ∈ H.neighborFinset y | ℓ ≤ (P.g w).1} := by
              intro w hw; rcases mem_insert.mp hw with rfl | hw'
              · exact mem_filter.mpr ⟨hyz_mem, by omega⟩
              · rw [mem_singleton.mp hw']
                exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz', by omega⟩
            simpa [card_pair (H.ne_of_adj hzz')] using card_le_card hsub2
          have h2_fut_z' : 2 ≤ #{w ∈ H.neighborFinset z' | ℓ ≤ (P.g w).1} := by
            have hsub2 : ({y, z} : Finset V_H) ⊆ {w ∈ H.neighborFinset z' | ℓ ≤ (P.g w).1} := by
              intro w hw; rcases mem_insert.mp hw with rfl | hw'
              · exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz'.symm, hy_val.symm.le⟩
              · rw [mem_singleton.mp hw']
                exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hzz'.symm, by omega⟩
            simpa [card_pair (H.ne_of_adj hyz)] using card_le_card hsub2
          have hldeg_y2 : ldeg ℓ y ≤ Δ - 2 := by
            have := hldeg_add_fut ℓ y; have := hdeg_fin y; omega
          have hldeg_z'2 : ldeg ℓ z' ≤ Δ - 2 := by
            have := hldeg_add_fut ℓ z'; have := hdeg_fin z'; omega
          have hld_yz'_η : F.IsLowerDensePair η ρ p (Cand ℓ φ y) (Cand ℓ φ z') :=
            (hCand_ld y z' hy_val.symm.le (by omega) hyz').mono_eps
              ((hmono (Fin.le_last _)).trans hε_le_η) hp₀.le
          have hlt := hS_dense.card_not_isLowerDensePair_twoSided_lt_of_induce hFG
            hy_cov hz_cov hz'_cov hd_yz hd_yz' hd_zz'
            (hsz_bound y (Δ - 2) hy_val.symm.le hldeg_y2 (by omega))
            (hsz_bound z (Δ - 2) (by omega) hldeg_z (by omega))
            (hsz_bound z' (Δ - 2) (by omega) hldeg_z'2 (by omega))
            hld_yz_η hld_yz'_η hld_zz'
          have heq_set : {v ∈ Cand ℓ φ y | ¬ F.IsLowerDensePair (ε j_fin.succ) ρ p
              (hatCand y v z) (hatCand y v z')} =
              badTwoSidedVertices F (ε j_fin.succ) ρ p (Cand ℓ φ y) (Cand ℓ φ z) (Cand ℓ φ z') := by
            ext v; simp [hatCand, hyz, hyz']
          exact (heq_set ▸ hlt).le
        · have hlt := hS_dense.card_not_isLowerDensePair_oneSided_lt_of_induce hFG
            hy_cov hz_cov hz'_cov hd_yz hd_yz' hd_zz'
            (hsz_bound y (Δ - 1) hy_val.symm.le hldeg_y1 le_rfl)
            (hsz_bound z (Δ - 2) (by omega) hldeg_z (by omega))
            (hsz_bound z' (Δ - 1) (by omega) hldeg_z'1 le_rfl)
            hld_yz_η hld_zz'
          have heq_set : {v ∈ Cand ℓ φ y | ¬ F.IsLowerDensePair (ε j_fin.succ) ρ p
              (hatCand y v z) (hatCand y v z')} =
              badOneSidedVertices F (ε j_fin.succ) ρ p (Cand ℓ φ y) (Cand ℓ φ z) (Cand ℓ φ z') := by
            ext v; simp [hatCand, hyz, hyz']
          exact (heq_set ▸ hlt).le
      have hbadC_tot : (#((futEdges y).biUnion (badC y)) : ℝ) ≤ (1 / 4) * (#(Cand ℓ φ y) : ℝ) := by
        have h1 : (#((futEdges y).biUnion (badC y)) : ℝ) ≤
            ((Δ : ℝ) ^ 2) * ((1 / (4 * ((Δ : ℝ) ^ 2) + 1)) * (#(Cand ℓ φ y) : ℝ)) := by
          have hnat : #((futEdges y).biUnion (badC y)) ≤ ∑ e ∈ futEdges y, #(badC y e) :=
            card_biUnion_le
          calc (#((futEdges y).biUnion (badC y)) : ℝ) ≤ ∑ e ∈ futEdges y, (#(badC y e) : ℝ) := by
                exact_mod_cast hnat
            _ ≤ ∑ _e ∈ futEdges y, (1 / (4 * ((Δ : ℝ) ^ 2) + 1)) * (#(Cand ℓ φ y) : ℝ) :=
                sum_le_sum hbadC_each
            _ = (#(futEdges y) : ℝ) *
                  ((1 / (4 * ((Δ : ℝ) ^ 2) + 1)) * (#(Cand ℓ φ y) : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Δ : ℝ) ^ 2) * ((1 / (4 * ((Δ : ℝ) ^ 2) + 1)) * (#(Cand ℓ φ y) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hfutEdges_card)
                  (mul_nonneg (by positivity) hCy_pos.le)
        have hμ_bound : ((Δ : ℝ) ^ 2) * (1 / (4 * ((Δ : ℝ) ^ 2) + 1)) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
        nlinarith [hCy_pos]
      have hsdiff_ge : (1 / 2) * (#(Cand ℓ φ y) : ℝ) ≤ (#(goodC y) : ℝ) := by
        let Bad := ((futY y).biUnion (badB y)) ∪ ((futEdges y).biUnion (badC y))
        have hBad_le : (#Bad : ℝ) ≤ (1 / 2) * (#(Cand ℓ φ y) : ℝ) := by
          have hu : (#Bad : ℝ) ≤
              (#((futY y).biUnion (badB y)) : ℝ) + (#((futEdges y).biUnion (badC y)) : ℝ) := by
            exact_mod_cast card_union_le _ _
          linarith
        have hadd : #(goodC y) + #(Cand ℓ φ y ∩ Bad) = #(Cand ℓ φ y) := by
          have hs : goodC y = Cand ℓ φ y \ (Cand ℓ φ y ∩ Bad) := by
            rw [hgoodC_def y]; ext v; simp [Bad]
          rw [hs]; exact card_sdiff_add_card_eq_card inter_subset_left
        have hint : (#(Cand ℓ φ y ∩ Bad) : ℝ) ≤ (#Bad : ℝ) :=
          Nat.cast_le.mpr (card_le_card inter_subset_right)
        have hadd_R : (#(goodC y) : ℝ) + (#(Cand ℓ φ y ∩ Bad) : ℝ) = (#(Cand ℓ φ y) : ℝ) := by
          exact_mod_cast hadd
        linarith
      calc (ρ ^ (ldeg ℓ y) / 2 ^ (ldeg ℓ y + 1)) * p ^ (ldeg ℓ y) * (C' : ℝ) * (s : ℝ)
          = (1 / 2) * ((ρ * p / 2) ^ (ldeg ℓ y) * (m : ℝ)) := by
              rw [hm_cast, pow_succ, div_pow, mul_pow]; field_simp
        _ ≤ (1 / 2) * (#(Cand ℓ φ y) : ℝ) := mul_le_mul_of_nonneg_left hCy_lb (by positivity)
        _ ≤ (#(goodC y) : ℝ) := hsdiff_ge
    have hhall : ∀ Y : Finset {y : V_H // y ∈ W_cls q_cur},
        #Y ≤ #(Y.biUnion fun y ↦ goodC y.1) := by
      intro Y
      rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
      · simp
      · let k := ldeg ℓ y₀.1
        have hk_Δ : k ≤ Δ := hldeg_le ℓ y₀.1
        have hldeg_const : ∀ y ∈ Y, ldeg ℓ y.1 = k := fun y _ ↦ by
          have hg1 : P.g y.1 = q_cur := (mem_filter.mp y.2).2
          have hg0 : P.g y₀.1 = q_cur := (mem_filter.mp y₀.2).2
          have hEq := P.hldeg_eq (hg1.trans hg0.symm)
          have h1 : (P.g y.1).1 = ℓ := congrArg Fin.val hg1
          have h0 : (P.g y₀.1).1 = ℓ := congrArg Fin.val hg0
          dsimp only [k, ldeg, pastNbrs]; rwa [h1, h0] at hEq
        have hY_le_s : #Y ≤ s := by
          have hc : #Y ≤ Fintype.card {y : V_H // y ∈ W_cls q_cur} := card_le_univ Y
          rw [Fintype.card_coe] at hc
          exact hc.trans (P.hfiber_le q_cur)
        by_cases hsmall : (#Y : ℝ) ≤
            (ρ ^ k / 2 ^ (k + 1)) * p ^ k * (C' : ℝ) * (s : ℝ)
        · refine Nat.cast_le (α := ℝ).mp (hsmall.trans ?_)
          have hsub_y₀ : goodC y₀.1 ⊆ Y.biUnion (fun y ↦ goodC y.1) :=
            subset_biUnion_of_mem (fun y : {y : V_H // y ∈ W_cls q_cur} ↦ goodC y.1) hy₀
          exact (hgoodC_card y₀.1 y₀.2).trans (Nat.cast_le.mpr (card_le_card hsub_y₀))
        · push Not at hsmall
          have hC'_ge3 : (3 : ℝ) ≤ (C' : ℝ) := by
            have h1 : (1 : ℝ) ≤ 2 ^ (Δ + 1) / ρ ^ Δ := by
              rw [one_le_div (pow_pos hρ₀ Δ)]
              exact (pow_le_one₀ hρ₀.le hρ₁).trans (one_le_pow₀ (by norm_num))
            have h2 : (8 : ℝ) ≤ 6 * (L_cov : ℝ) + 2 := by
              have : (1 : ℝ) ≤ (L_cov : ℝ) := by exact_mod_cast hL
              linarith
            nlinarith
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with hk0 | hpos
            · exfalso
              rw [hk0] at hsmall
              simp only [pow_zero, zero_add, pow_one, one_div, mul_one] at hsmall
              have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
              have hY_s : (#Y : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hY_le_s
              nlinarith
            · exact hpos
          let U : Finset V := Y.biUnion fun y ↦ goodC y.1
          by_contra hlt_U; push Not at hlt_U
          let u_cur : Fin τ := (finProdFinEquiv.symm q_cur).1
          have hFq_cov : F_flat q_cur ⊆ Cover u_cur :=
            hCover_sub u_cur u_cur (Or.inl rfl) (finProdFinEquiv.symm q_cur).2
          have hU_Fq : U ⊆ F_flat q_cur := biUnion_subset.mpr fun y _ ↦ by
            have hsub : Cand ℓ φ y.1 ⊆ F_flat (P.g y.1) := filter_subset _ _
            rw [(mem_filter.mp y.2).2] at hsub
            exact (hgoodC_def y.1).trans_subset (sdiff_subset.trans hsub)
          have hU_cov : U ⊆ Cover u_cur := hU_Fq.trans hFq_cov
          let K_V (y : {y : V_H // y ∈ W_cls q_cur}) : Finset V := (pastNbrs ℓ y.1).image φ
          have hKV_card : ∀ y ∈ Y, #(K_V y) = k := fun y hy ↦ by
            rw [card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hEq ↦
              by_contra fun hne ↦ hφ_inj w₁ w₂ (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2 hne hEq]
            exact hldeg_const y hy
          have hKV_cov_disj : ∀ y ∈ Y, K_V y ⊆ Cover u_cur ∧ Disjoint (K_V y) U := fun y _ ↦ by
            have hy_g : P.g y.1 = q_cur := (mem_filter.mp y.2).2
            have hπy : P.π₁ y.1 = u_cur := by
              have h1 : (finProdFinEquiv.symm (P.g y.1)).1 = P.π₁ y.1 := by
                rw [P.hg_eq y.1, Equiv.symm_apply_apply]
              rw [hy_g] at h1; exact h1.symm
            refine ⟨fun v hv ↦ ?_, Finset.disjoint_left.mpr fun v hv hU ↦ ?_⟩
            · rcases mem_image.mp hv with ⟨w, hw, rfl⟩
              rcases mem_filter.mp hw with ⟨hyw, hgw_lt⟩
              have hadj := (H.mem_neighborFinset _ _).mp hyw
              have hp_adj := (SimpleGraph.strongProd_adj.mp (P.hadj_prod hadj.symm)).2.1
              dsimp only at hp_adj; rw [hπy] at hp_adj
              have hmemF := hφ_mem w hgw_lt
              rw [hF_flat_eq w] at hmemF
              exact hCover_sub u_cur (P.π₁ w) (hp_adj.imp id SimpleGraph.Adj.symm)
                (P.c_loc w) hmemF
            · rcases mem_image.mp hv with ⟨w, hw, rfl⟩
              have hgw_lt : (P.g w).1 < ℓ := (mem_filter.mp hw).2
              have hne_q : P.g w ≠ q_cur := fun h ↦ by
                have h1 := (congrArg Fin.val h).trans hq_cur_val; omega
              exact Finset.disjoint_left.mp (hdisj_flat hne_q) (hφ_mem w hgw_lt) (hU_Fq hU)
          have hKV_pd : (Y : Set {y : V_H // y ∈ W_cls q_cur}).PairwiseDisjoint K_V := by
            intro y₁ hy₁ y₂ hy₂ hne
            rw [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
            rcases mem_image.mp hv₁ with ⟨w₁, hw₁, rfl⟩
            rcases mem_image.mp hv₂ with ⟨w₂, hw₂, hEq⟩
            have hw₁₂ : w₁ = w₂ := by_contra fun hne_w ↦
              hφ_inj w₁ w₂ (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2 hne_w hEq.symm
            subst hw₁₂
            have ha₁ := (H.mem_neighborFinset _ _).mp (mem_filter.mp hw₁).1
            have ha₂ := (H.mem_neighborFinset _ _).mp (mem_filter.mp hw₂).1
            have hg₁ := (mem_filter.mp y₁.2).2; have hg₂ := (mem_filter.mp y₂.2).2
            exact P.hpower_indep (hg₁.trans hg₂.symm) (Subtype.coe_ne_coe.mpr hne)
              (graphPower_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne,
                .cons ha₁ (.cons ha₂.symm .nil), by simp⟩)
          have hKV_inj : Set.InjOn K_V (Y : Set {y : V_H // y ∈ W_cls q_cur}) := by
            intro y₁ hy₁ y₂ hy₂ hEq
            by_contra hne
            have hd := hKV_pd hy₁ hy₂ hne
            rw [Function.onFun, hEq, disjoint_self] at hd
            have hc0 := hKV_card y₂ hy₂; rw [hd, Finset.bot_eq_empty, card_empty] at hc0; omega
          let emb : (Cover u_cur : Set V) ↪ V := Function.Embedding.subtype _
          let U' : Finset (Cover u_cur : Set V) := U.subtype (· ∈ (Cover u_cur : Set V))
          let K_V' (y : {y : V_H // y ∈ W_cls q_cur}) : Finset (Cover u_cur : Set V) :=
            (K_V y).subtype (· ∈ (Cover u_cur : Set V))
          let F_k' : Finset (Finset (Cover u_cur : Set V)) := Y.image K_V'
          have hmap_sub : ∀ {A : Finset V}, A ⊆ Cover u_cur →
              (A.subtype (· ∈ (Cover u_cur : Set V))).map emb = A := fun {A} hA ↦ by
            ext x; simp only [emb, mem_map, mem_subtype, Finset.mem_coe,
              Function.Embedding.coe_subtype, Subtype.exists, exists_and_left, exists_prop,
              exists_eq_right_right, and_iff_left_iff_imp]; exact fun hx ↦ hA hx
          have hU'_map : U'.map emb = U := hmap_sub hU_cov
          have hKV'_map : ∀ y ∈ Y, (K_V' y).map emb = K_V y :=
            fun y hy ↦ hmap_sub (hKV_cov_disj y hy).1
          have hFk'_map : F_k'.map ⟨Finset.map emb, Finset.map_injective emb⟩ = Y.image K_V := by
            ext K; simp only [F_k', mem_map, mem_image, Function.Embedding.coeFn_mk]
            refine ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (hKV'_map y hy).symm⟩,
              by rintro ⟨y, hy, rfl⟩; exact ⟨K_V' y, ⟨y, hy, rfl⟩, hKV'_map y hy⟩⟩
          have hKV'_inj : Set.InjOn K_V' (Y : Set _) := fun y₁ hy₁ y₂ hy₂ hEq ↦
            hKV_inj hy₁ hy₂ (by rw [← hKV'_map y₁ hy₁, ← hKV'_map y₂ hy₂, hEq])
          have hFk'_card : #F_k' = #Y := card_image_of_injOn hKV'_inj
          have hU'_card : #U' = #U := by rw [← hU'_map, card_map]
          have hFk'_props : ∀ K' ∈ F_k', #K' = k ∧ Disjoint K' U' := by
            intro K' hK'; rcases mem_image.mp hK' with ⟨y, hy, rfl⟩
            refine ⟨by rw [← card_map emb, hKV'_map y hy, hKV_card y hy],
              Finset.disjoint_left.mpr fun x hxK hxU ↦ Finset.disjoint_left.mp
                (hKV_cov_disj y hy).2 (hKV'_map y hy ▸ mem_map_of_mem emb hxK)
                (hU'_map ▸ mem_map_of_mem emb hxU)⟩
          have hFk'_pd : (F_k' : Set (Finset (Cover u_cur : Set V))).PairwiseDisjoint id := by
            intro K₁ hK₁ K₂ hK₂ hne
            rcases mem_image.mp hK₁ with ⟨y₁, hy₁, rfl⟩
            rcases mem_image.mp hK₂ with ⟨y₂, hy₂, rfl⟩
            have hd := hKV_pd hy₁ hy₂ (fun h ↦ hne (congrArg K_V' h))
            rw [Function.onFun, id_eq, Finset.disjoint_left]
            intro x hx₁ hx₂
            exact Finset.disjoint_left.mp hd (hKV'_map y₁ hy₁ ▸ mem_map_of_mem emb hx₁)
              (hKV'_map y₂ hy₂ ▸ mem_map_of_mem emb hx₂)
          have hCov_lb : (C' : ℝ) * (s : ℝ) ≤ (#(Cover u_cur) : ℝ) := by
            have := Nat.cast_le (α := ℝ).mpr (card_le_card hFq_cov)
            rwa [hcard_flat q_cur, hm_cast] at this
          have hFk'_ub : (#F_k' : ℝ) ≤ (1 / (C' : ℝ)) * (#(Cover u_cur) : ℝ) := by
            rw [hFk'_card, one_div_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hC'), mul_comm]
            exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hY_le_s) (Nat.cast_nonneg C')).trans
              hCov_lb
          have hfc : Fintype.card (Cover u_cur : Set V) = #(Cover u_cur) := by simp
          have hcong_ineq := hasCongestionProperty_iff.mp (hCong u_cur k (mem_Icc.mpr ⟨hk1, hk_Δ⟩))
            U' F_k' hFk'_props hFk'_pd (by rwa [hfc]) (by rw [hU'_card, hFk'_card]; exact hlt_U.le)
          rw [auxCommonEdgeCount_induce, hFk'_map, hU'_map, hFk'_card, hU'_card, hfc] at hcong_ineq
          have haux_lb : (#Y : ℝ) * ((ρ ^ k / 2 ^ (k + 1)) * p ^ k * (C' : ℝ) * (s : ℝ)) ≤
              (auxCommonEdgeCount G (Y.image K_V) U : ℝ) := by
            let edgeSetY := Y.biUnion fun y ↦ ({K_V y} : Finset (Finset V)) ×ˢ goodC y.1
            have hsub_aux : edgeSetY ⊆ auxCommonEdges G (Y.image K_V) U := by
              intro ⟨K, v⟩ hP; rcases mem_biUnion.mp hP with ⟨y, hy, hprod⟩
              rcases mem_product.mp hprod with ⟨hK_eq, hv_good⟩
              dsimp only at hK_eq hv_good; rw [mem_singleton.mp hK_eq]
              refine mem_auxCommonEdges.mpr ⟨mem_image_of_mem K_V hy,
                mem_biUnion.mpr ⟨y, hy, hv_good⟩, fun x hx ↦ ?_⟩
              rcases mem_image.mp hx with ⟨w, hw, rfl⟩
              have hvC : v ∈ Cand ℓ φ y.1 := sdiff_subset (by rwa [← hgoodC_def y.1])
              exact hFG ((mem_filter.mp hvC).2 w hw)
            have hpd_edge : (Y : Set _).PairwiseDisjoint
                (fun y ↦ ({K_V y} : Finset (Finset V)) ×ˢ goodC y.1) := by
              intro y₁ hy₁ y₂ hy₂ hne
              rw [Function.onFun, Finset.disjoint_left]; rintro ⟨K, v⟩ h₁ h₂
              have hK1 := mem_singleton.mp (mem_product.mp h₁).1
              have hK2 := mem_singleton.mp (mem_product.mp h₂).1
              exact hne (hKV_inj hy₁ hy₂ (hK1.symm.trans hK2))
            have hcard_edge : (#edgeSetY : ℝ) = ∑ y ∈ Y, (#(goodC y.1) : ℝ) := by
              have hnat := card_biUnion hpd_edge
              simp only [card_product, card_singleton, one_mul] at hnat
              exact_mod_cast hnat
            calc (#Y : ℝ) * ((ρ ^ k / 2 ^ (k + 1)) * p ^ k * (C' : ℝ) * (s : ℝ))
                = ∑ _y ∈ Y, (ρ ^ k / 2 ^ (k + 1)) * p ^ k * (C' : ℝ) * (s : ℝ) := by
                    rw [sum_const, nsmul_eq_mul]
              _ ≤ ∑ y ∈ Y, (#(goodC y.1) : ℝ) := sum_le_sum fun y hy ↦ by
                    simpa only [hldeg_const y hy] using hgoodC_card y.1 y.2
              _ = (#edgeSetY : ℝ) := hcard_edge.symm
              _ ≤ (auxCommonEdgeCount G (Y.image K_V) U : ℝ) :=
                    Nat.cast_le.mpr ((card_le_card hsub_aux).trans_eq
                      (auxCommonEdgeCount_def G _ U).symm)
          have h6_cov : 6 * (1 / (C' : ℝ)) * (#(Cover u_cur) : ℝ) ≤ 6 * (L_cov : ℝ) * (s : ℝ) := by
            have hcov := hCover_card u_cur
            have hC'_ne : (C' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            calc 6 * (1 / (C' : ℝ)) * (#(Cover u_cur) : ℝ)
                ≤ 6 * (1 / (C' : ℝ)) * ((L_cov : ℝ) * (C' : ℝ) * (s : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcov (by positivity)
              _ = 6 * (L_cov : ℝ) * (s : ℝ) := by field_simp
          have hpkY_pos : 0 < p ^ k * (#Y : ℝ) :=
            mul_pos (pow_pos hp₀ k) (Nat.cast_pos.mpr (card_pos.mpr ⟨y₀, hy₀⟩))
          have hcomb : ((ρ ^ k / 2 ^ (k + 1)) * (C' : ℝ) - 6 * (L_cov : ℝ)) * (s : ℝ) ≤
              (#U : ℝ) := by
            have h1 := haux_lb.trans hcong_ineq
            have h2 : 6 * (1 / (C' : ℝ)) * (#(Cover u_cur) : ℝ) * p ^ k * (#Y : ℝ) ≤
                (6 * (L_cov : ℝ) * (s : ℝ)) * (p ^ k * (#Y : ℝ)) := by
              have := mul_le_mul_of_nonneg_right h6_cov hpkY_pos.le
              linarith
            have h3 : (((ρ ^ k / 2 ^ (k + 1)) * (C' : ℝ) - 6 * (L_cov : ℝ)) * (s : ℝ)) *
                (p ^ k * (#Y : ℝ)) ≤ (#U : ℝ) * (p ^ k * (#Y : ℝ)) := by linarith
            exact le_of_mul_le_mul_right h3 hpkY_pos
          have hC'_k : (6 * (L_cov : ℝ) + 2) * (2 ^ (k + 1) / ρ ^ k) ≤ (C' : ℝ) := by
            refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hC'_large
            rw [div_le_div_iff₀ (pow_pos hρ₀ k) (pow_pos hρ₀ Δ)]
            exact mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hk_Δ 1))
              (pow_le_pow_of_le_one hρ₀.le hρ₁ hk_Δ) (by positivity) (by positivity)
          have hcoef_ge2 : 2 ≤ (ρ ^ k / 2 ^ (k + 1)) * (C' : ℝ) - 6 * (L_cov : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hC'_k (by positivity : 0 ≤ ρ ^ k / 2 ^ (k + 1))
            have hρ_ne : ρ ^ k ≠ 0 := (pow_pos hρ₀ k).ne'
            have heq : (ρ ^ k / 2 ^ (k + 1)) * ((6 * (L_cov : ℝ) + 2) * (2 ^ (k + 1) / ρ ^ k)) =
                6 * (L_cov : ℝ) + 2 := by field_simp
            linarith
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
          have hU_ge_2s : 2 * (s : ℝ) ≤ (#U : ℝ) :=
            (mul_le_mul_of_nonneg_right hcoef_ge2 hs_pos.le).trans hcomb
          have hY_le_sR : (#Y : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hY_le_s
          have hU_lt_Y : (#U : ℝ) < (#Y : ℝ) := Nat.cast_lt.mpr hlt_U
          linarith
    obtain ⟨ψ, hψ_inj, hψ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective'
        (fun y : {y : V_H // y ∈ W_cls q_cur} ↦ goodC y.1)).mp hhall
    let φ' : V_H → V := fun u ↦ if hu : u ∈ W_cls q_cur then ψ ⟨u, hu⟩ else φ u
    have hφ'_old : ∀ {u : V_H}, (P.g u).1 < ℓ → φ' u = φ u := fun {u} hu ↦ by
      have hnot : u ∉ W_cls q_cur := fun hW ↦ by
        have h1 : (P.g u).1 = ℓ := (congrArg Fin.val (mem_filter.mp hW).2).trans hq_cur_val
        omega
      simp only [φ', hnot, ↓reduceDIte]
    have hφ'_cur : ∀ (u : V_H) (hu : u ∈ W_cls q_cur), φ' u = ψ ⟨u, hu⟩ := fun u hu ↦ by
      simp only [φ', hu, ↓reduceDIte]
    have hψ_in_Cand : ∀ (y : V_H) (hy : y ∈ W_cls q_cur), ψ ⟨y, hy⟩ ∈ Cand ℓ φ y :=
      fun y hy ↦ sdiff_subset (hgoodC_def y ▸ hψ_mem ⟨y, hy⟩)
    have hCand_next : ∀ {z : V_H}, ℓ + 1 ≤ (P.g z).1 →
        Cand (ℓ + 1) φ' z =
          {v ∈ Cand ℓ φ z | ∀ y : {y // y ∈ W_cls q_cur}, H.Adj y.1 z → F.Adj (ψ y) v} := by
      intro z _; ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · rcases mem_filter.mp hv with ⟨hvF, hall⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hvF, fun x hx ↦ ?_⟩, fun y hyz ↦ ?_⟩
        · rcases mem_filter.mp hx with ⟨hxz, hx_lt⟩
          rw [← hφ'_old hx_lt]; exact hall x (mem_filter.mpr ⟨hxz, by omega⟩)
        · have hy_val : (P.g y.1).1 = ℓ := (congrArg Fin.val (mem_filter.mp y.2).2).trans hq_cur_val
          rw [← hφ'_cur y.1 y.2]
          exact hall y.1 (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, by omega⟩)
      · rcases mem_filter.mp hv with ⟨hvC, hall_cur⟩
        rcases mem_filter.mp hvC with ⟨hvF, hall_old⟩
        refine mem_filter.mpr ⟨hvF, fun x hx ↦ ?_⟩
        rcases mem_filter.mp hx with ⟨hxz, hx_lt1⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx_lt1 with hlt | heq
        · rw [hφ'_old hlt]; exact hall_old x (mem_filter.mpr ⟨hxz, hlt⟩)
        · have hxW : x ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ x, Fin.ext heq⟩
          rw [hφ'_cur x hxW]; exact hall_cur ⟨x, hxW⟩ ((H.mem_neighborFinset _ _).mp hxz).symm
    have hCand_eq_hat : ∀ {y z : V_H} (hy : y ∈ W_cls q_cur), ℓ + 1 ≤ (P.g z).1 →
        (H.Adj y z ∨ H.neighborFinset z ∩ W_cls q_cur = ∅) →
        Cand (ℓ + 1) φ' z = hatCand y (ψ ⟨y, hy⟩) z := by
      intro y z hy hgz hcase
      rw [hCand_next hgz]
      by_cases hyz : H.Adj y z
      · simp only [hatCand, hyz, ↓reduceIte]
        ext v; simp only [mem_filter, mem_inter, SimpleGraph.mem_neighborFinset]
        refine ⟨fun ⟨hvC, hall⟩ ↦ ⟨hall ⟨y, hy⟩ hyz, hvC⟩,
          fun ⟨hadj, hvC⟩ ↦ ⟨hvC, fun y' hy'z ↦ ?_⟩⟩
        have hy_mem : y ∈ H.neighborFinset z ∩ W_cls q_cur :=
          mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, hy⟩
        have hy'_mem : y'.1 ∈ H.neighborFinset z ∩ W_cls q_cur :=
          mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hy'z.symm, y'.2⟩
        have hEq : y'.1 = y :=
          card_le_one.mp (card_neighborFinset_inter_class_le_one P z q_cur) y'.1 hy'_mem y hy_mem
        have hsub_eq : y' = ⟨y, hy⟩ := Subtype.ext hEq
        rwa [hsub_eq]
      · have hemp := hcase.resolve_left hyz
        simp only [hatCand, hyz, ↓reduceIte]
        ext v; simp only [mem_filter, and_iff_left_iff_imp]
        intro _ y' hy'z
        exact False.elim (notMem_empty y'.1 (hemp ▸ mem_inter.mpr
          ⟨(H.mem_neighborFinset _ _).mpr hy'z.symm, y'.2⟩))
    have hldeg_next : ∀ {z : V_H}, ℓ + 1 ≤ (P.g z).1 →
        ldeg (ℓ + 1) z = ldeg ℓ z + #(H.neighborFinset z ∩ W_cls q_cur) := fun {z} _ ↦ by
      have hd : Disjoint (pastNbrs ℓ z) (H.neighborFinset z ∩ W_cls q_cur) :=
        disjoint_left.mpr fun w hw₁ hw₂ ↦ by
          have h1 := (mem_filter.mp hw₁).2
          have h2 : (P.g w).1 = ℓ :=
            (congrArg Fin.val (mem_filter.mp (mem_inter.mp hw₂).2).2).trans hq_cur_val
          omega
      have hu : pastNbrs (ℓ + 1) z = pastNbrs ℓ z ∪ (H.neighborFinset z ∩ W_cls q_cur) := by
        ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
        · rcases mem_filter.mp hw with ⟨hv, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
          · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hv, h1⟩))
          · exact mem_union.mpr (Or.inr
              (mem_inter.mpr ⟨hv, mem_filter.mpr ⟨mem_univ w, Fin.ext h2⟩⟩))
        · rcases mem_union.mp hw with hw₁ | hw₂
          · exact mem_filter.mpr ⟨(mem_filter.mp hw₁).1, by have := (mem_filter.mp hw₁).2; omega⟩
          · have hEq := (congrArg Fin.val (mem_filter.mp (mem_inter.mp hw₂).2).2).trans hq_cur_val
            exact mem_filter.mpr ⟨(mem_inter.mp hw₂).1, by omega⟩
      change #(pastNbrs (ℓ + 1) z) = #(pastNbrs ℓ z) + #(H.neighborFinset z ∩ W_cls q_cur)
      rw [hu, card_union_of_disjoint hd]
    refine ⟨φ', ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · rw [hφ'_old hlt]; exact hφ_mem u hlt
      · have huW : u ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ u, Fin.ext heq⟩
        rw [hφ'_cur u huW]; exact (mem_filter.mp (hψ_in_Cand u huW)).1
    · intro u v hu hv hne
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu_lt | hu_eq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv_lt | hv_eq
      · rw [hφ'_old hu_lt, hφ'_old hv_lt]; exact hφ_inj u v hu_lt hv_lt hne
      · have hvW : v ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ v, Fin.ext hv_eq⟩
        rw [hφ'_old hu_lt, hφ'_cur v hvW]
        have hm1 := hφ_mem u hu_lt
        have hm2 : ψ ⟨v, hvW⟩ ∈ F_flat (P.g v) := (mem_filter.mp (hψ_in_Cand v hvW)).1
        rw [show P.g v = q_cur from Fin.ext hv_eq] at hm2
        exact fun hEq ↦ Finset.disjoint_left.mp
          (hdisj_flat (fun h ↦ by have h1 := (congrArg Fin.val h).trans hq_cur_val; omega))
          hm1 (hEq ▸ hm2)
      · have huW : u ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ u, Fin.ext hu_eq⟩
        rw [hφ'_cur u huW, hφ'_old hv_lt]
        have hm1 : ψ ⟨u, huW⟩ ∈ F_flat (P.g u) := (mem_filter.mp (hψ_in_Cand u huW)).1
        rw [show P.g u = q_cur from Fin.ext hu_eq] at hm1
        have hm2 := hφ_mem v hv_lt
        exact fun hEq ↦ Finset.disjoint_left.mp
          (hdisj_flat (fun h ↦ by have h1 := (congrArg Fin.val h.symm).trans hq_cur_val; omega))
          hm1 (hEq ▸ hm2)
      · have huW : u ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ u, Fin.ext hu_eq⟩
        have hvW : v ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ v, Fin.ext hv_eq⟩
        rw [hφ'_cur u huW, hφ'_cur v hvW]
        exact fun hEq ↦ hne (congrArg Subtype.val (hψ_inj hEq))
    · intro u v hu hv huv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu_lt | hu_eq <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv_lt | hv_eq
      · rw [hφ'_old hu_lt, hφ'_old hv_lt]; exact hφ_adj u v hu_lt hv_lt huv
      · have hvW : v ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ v, Fin.ext hv_eq⟩
        rw [hφ'_old hu_lt, hφ'_cur v hvW]
        exact (mem_filter.mp (hψ_in_Cand v hvW)).2 u
          (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr huv.symm, hu_lt⟩)
      · have huW : u ∈ W_cls q_cur := mem_filter.mpr ⟨mem_univ u, Fin.ext hu_eq⟩
        rw [hφ'_cur u huW, hφ'_old hv_lt]
        exact ((mem_filter.mp (hψ_in_Cand u huW)).2 v
          (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr huv, hv_lt⟩)).symm
      · exact False.elim (hH_adj_ne_g huv (Fin.ext (hu_eq.trans hv_eq.symm)))
    · intro z hgz
      rcases (H.neighborFinset z ∩ W_cls q_cur).eq_empty_or_nonempty with hemp | ⟨y, hy_int⟩
      · have hcand_eq : Cand (ℓ + 1) φ' z = Cand ℓ φ z := by
          rw [hCand_next hgz]; ext v; simp only [mem_filter, and_iff_left_iff_imp]
          intro _ y hyz
          exact False.elim (notMem_empty y.1 (hemp ▸ mem_inter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, y.2⟩))
        have hld_eq : ldeg (ℓ + 1) z = ldeg ℓ z := by
          rw [hldeg_next hgz, hemp, card_empty, add_zero]
        rw [hcand_eq, hld_eq]; exact hCand_sz z (by omega)
      · rcases mem_inter.mp hy_int with ⟨hzy_mem, hyW⟩
        have hyz : H.Adj y z := ((H.mem_neighborFinset _ _).mp hzy_mem).symm
        have hc1 : #(H.neighborFinset z ∩ W_cls q_cur) = 1 :=
          le_antisymm (card_neighborFinset_inter_class_le_one P z q_cur)
            (card_pos.mpr ⟨y, hy_int⟩)
        have hld_eq : ldeg (ℓ + 1) z = ldeg ℓ z + 1 := by rw [hldeg_next hgz, hc1]
        have hcand_eq : Cand (ℓ + 1) φ' z = F.neighborFinset (ψ ⟨y, hyW⟩) ∩ Cand ℓ φ z := by
          rw [hCand_eq_hat hyW hgz (Or.inl hyz)]; simp [hatCand, hyz]
        have hnot_badB : ψ ⟨y, hyW⟩ ∉ badB y z := fun hb ↦
          (mem_sdiff.mp (hgoodC_def y ▸ hψ_mem ⟨y, hyW⟩)).2 (mem_union.mpr (Or.inl (mem_biUnion.mpr
            ⟨z, mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz, hgz⟩, hb⟩)))
        have hdeg_ge : (ρ - ε (Fin.last (2 * Δ))) * p * (#(Cand ℓ φ z) : ℝ) ≤
            (#(F.neighborFinset (ψ ⟨y, hyW⟩) ∩ Cand ℓ φ z) : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hnot_badB (mem_filter.mpr ⟨hψ_in_Cand y hyW, hlt⟩)
        have hρ_half : ρ / 2 ≤ ρ - ε (Fin.last (2 * Δ)) := by
          linarith [hε_top.trans (min_le_left _ _)]
        rw [hcand_eq, hld_eq, pow_succ]
        calc (ρ * p / 2) ^ ldeg ℓ z * (ρ * p / 2) * (m : ℝ)
            = (ρ / 2) * p * ((ρ * p / 2) ^ ldeg ℓ z * (m : ℝ)) := by ring
          _ ≤ (ρ - ε (Fin.last (2 * Δ))) * p * (#(Cand ℓ φ z) : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hρ_half hp₀.le) (hCand_sz z (by omega))
                (by positivity) (mul_nonneg (by linarith) hp₀.le)
          _ ≤ (#(F.neighborFinset (ψ ⟨y, hyW⟩) ∩ Cand ℓ φ z) : ℝ) := hdeg_ge
    · intro z z' hgz hgz' hzz'
      by_cases hboth_emp :
          H.neighborFinset z ∩ W_cls q_cur = ∅ ∧ H.neighborFinset z' ∩ W_cls q_cur = ∅
      · rcases hboth_emp with ⟨he₁, he₂⟩
        have hc₁ : Cand (ℓ + 1) φ' z = Cand ℓ φ z := by
          rw [hCand_next hgz]; ext v; simp only [mem_filter, and_iff_left_iff_imp]
          intro _ y hyz
          exact False.elim (notMem_empty y.1 (he₁ ▸ mem_inter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, y.2⟩))
        have hc₂ : Cand (ℓ + 1) φ' z' = Cand ℓ φ z' := by
          rw [hCand_next hgz']; ext v; simp only [mem_filter, and_iff_left_iff_imp]
          intro _ y hyz'
          exact False.elim (notMem_empty y.1 (he₂ ▸ mem_inter.mpr
            ⟨(H.mem_neighborFinset _ _).mpr hyz'.symm, y.2⟩))
        have hl₁ : ldeg (ℓ + 1) z = ldeg ℓ z := by rw [hldeg_next hgz, he₁, card_empty, add_zero]
        have hl₂ : ldeg (ℓ + 1) z' = ldeg ℓ z' := by rw [hldeg_next hgz', he₂, card_empty, add_zero]
        rw [hc₁, hc₂]
        have hld0 := hCand_ld z z' (by omega) (by omega) hzz'
        convert hld0 using 2; ext; simp [hl₁, hl₂]
      · have hex_y : ∃ y ∈ W_cls q_cur, H.Adj y z ∨ H.Adj y z' := by
          by_cases he₁ : (H.neighborFinset z ∩ W_cls q_cur).Nonempty
          · rcases he₁ with ⟨y, hy⟩
            exact ⟨y, (mem_inter.mp hy).2,
              Or.inl ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm⟩
          · rw [not_nonempty_iff_eq_empty] at he₁
            have he₂ : (H.neighborFinset z' ∩ W_cls q_cur).Nonempty :=
              nonempty_iff_ne_empty.mpr fun h ↦ hboth_emp ⟨he₁, h⟩
            rcases he₂ with ⟨y, hy⟩
            exact ⟨y, (mem_inter.mp hy).2,
              Or.inr ((H.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm⟩
        rcases hex_y with ⟨y, hyW, hy_or⟩
        have hno_other : ∀ {w₁ w₂ : V_H}, H.Adj w₁ w₂ → H.Adj y w₁ →
            (H.Adj y w₂ ∨ H.neighborFinset w₂ ∩ W_cls q_cur = ∅) := fun {w₁ w₂} hw₁₂ hyw₁ ↦ by
          by_cases hyw₂ : H.Adj y w₂
          · exact Or.inl hyw₂
          · right; refine eq_empty_iff_forall_notMem.mpr fun y' hy' ↦ ?_
            rcases mem_inter.mp hy' with ⟨hw₂y', hy'W⟩
            have hy_ne : y ≠ y' := fun hEq ↦
              hyw₂ (hEq ▸ ((H.mem_neighborFinset _ _).mp hw₂y').symm)
            have hg_eq : P.g y = P.g y' :=
              (mem_filter.mp hyW).2.trans (mem_filter.mp hy'W).2.symm
            exact P.hpower_indep hg_eq hy_ne (graphPower_adj.mpr ⟨hy_ne, .cons hyw₁ (.cons hw₁₂
              (.cons ((H.mem_neighborFinset _ _).mp hw₂y') .nil)), by simp⟩)
        have hcand_z_eq : Cand (ℓ + 1) φ' z = hatCand y (ψ ⟨y, hyW⟩) z :=
          hCand_eq_hat hyW hgz (hy_or.elim Or.inl (hno_other hzz'.symm))
        have hcand_z'_eq : Cand (ℓ + 1) φ' z' = hatCand y (ψ ⟨y, hyW⟩) z' :=
          hCand_eq_hat hyW hgz' (hy_or.elim (hno_other hzz') Or.inl)
        have hsum_ge : ldeg ℓ z + ldeg ℓ z' + 1 ≤ ldeg (ℓ + 1) z + ldeg (ℓ + 1) z' := by
          rw [hldeg_next hgz, hldeg_next hgz']
          rcases hy_or with hyz | hyz'
          · have : 1 ≤ #(H.neighborFinset z ∩ W_cls q_cur) :=
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz.symm, hyW⟩⟩
            omega
          · have : 1 ≤ #(H.neighborFinset z' ∩ W_cls q_cur) :=
              card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz'.symm, hyW⟩⟩
            omega
        have hj_lt : ldeg ℓ z + ldeg ℓ z' < 2 * Δ := by
          have := hldeg_le (ℓ + 1) z; have := hldeg_le (ℓ + 1) z'; omega
        rw [hcand_z_eq, hcand_z'_eq]
        have hld_j1 : F.IsLowerDensePair (ε ⟨ldeg ℓ z + ldeg ℓ z' + 1, by omega⟩) ρ p
            (hatCand y (ψ ⟨y, hyW⟩) z) (hatCand y (ψ ⟨y, hyW⟩) z') := by
          rcases hy_or with hyz | hyz'
          · have he_mem : (z, z') ∈ futEdges y := mem_biUnion.mpr
              ⟨z, mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz, hgz⟩,
                mem_product.mpr ⟨mem_singleton_self z,
                  mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hzz', hgz'⟩⟩⟩
            have hnot : ψ ⟨y, hyW⟩ ∉ badC y (z, z') := fun hb ↦
              (mem_sdiff.mp (hgoodC_def y ▸ hψ_mem ⟨y, hyW⟩)).2 (mem_union.mpr (Or.inr
                (mem_biUnion.mpr ⟨(z, z'), he_mem, hb⟩)))
            dsimp only [badC] at hnot; simp only [hj_lt, ↓reduceDIte, mem_filter] at hnot
            push Not at hnot; exact hnot (hψ_in_Cand y hyW)
          · have hj_lt_sym : ldeg ℓ z' + ldeg ℓ z < 2 * Δ := by omega
            have he_mem : (z', z) ∈ futEdges y := mem_biUnion.mpr
              ⟨z', mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hyz', hgz'⟩,
                mem_product.mpr ⟨mem_singleton_self z',
                  mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr hzz'.symm, hgz⟩⟩⟩
            have hnot : ψ ⟨y, hyW⟩ ∉ badC y (z', z) := fun hb ↦
              (mem_sdiff.mp (hgoodC_def y ▸ hψ_mem ⟨y, hyW⟩)).2 (mem_union.mpr (Or.inr
                (mem_biUnion.mpr ⟨(z', z), he_mem, hb⟩)))
            dsimp only [badC] at hnot; simp only [hj_lt_sym, ↓reduceDIte, mem_filter] at hnot
            push Not at hnot
            have hsym := (hnot (hψ_in_Cand y hyW)).symm
            convert hsym using 2; ext; simp [add_comm]
        exact hld_j1.mono_eps (hmono (Fin.mk_le_mk.mpr hsum_ge)) hp₀.le
  have hind : ∀ ℓ ≤ Q, ∃ φ : V_H → V,
      (∀ u : V_H, (P.g u).1 < ℓ → φ u ∈ F_flat (P.g u)) ∧
      (∀ u v : V_H, (P.g u).1 < ℓ → (P.g v).1 < ℓ → u ≠ v → φ u ≠ φ v) ∧
      (∀ u v : V_H, (P.g u).1 < ℓ → (P.g v).1 < ℓ → H.Adj u v → F.Adj (φ u) (φ v)) ∧
      (∀ z : V_H, ℓ ≤ (P.g z).1 → (ρ * p / 2) ^ (ldeg ℓ z) * (m : ℝ) ≤ (#(Cand ℓ φ z) : ℝ)) ∧
      (∀ z z' : V_H, ℓ ≤ (P.g z).1 → ℓ ≤ (P.g z').1 → H.Adj z z' →
        F.IsLowerDensePair (ε ⟨ldeg ℓ z + ldeg ℓ z', by
          have := hldeg_le ℓ z; have := hldeg_le ℓ z'; omega⟩) ρ p (Cand ℓ φ z) (Cand ℓ φ z')) := by
    intro ℓ hℓQ
    induction ℓ with
    | zero =>
      by_cases hVH : Nonempty V_H
      · obtain ⟨u₀⟩ := hVH
        obtain ⟨v₀, _⟩ := card_pos.mp (hcard_flat (P.g u₀) ▸ hm_pos)
        have hCand0 : ∀ z : V_H, Cand 0 (fun _ ↦ v₀) z = F_flat (P.g z) := fun z ↦ by
          ext v; simp [Cand, pastNbrs]
        have hld0 : ∀ z : V_H, ldeg 0 z = 0 := fun z ↦ by simp [ldeg, pastNbrs]
        refine ⟨fun _ ↦ v₀, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
          fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
          fun z _ ↦ by rw [hCand0, hld0, pow_zero, one_mul, hcard_flat],
          fun z z' _ _ hzz' ↦ ?_⟩
        rw [hCand0 z, hCand0 z']
        convert hF_ld_g hzz' using 2; ext; simp [hld0]
      · rw [not_nonempty_iff] at hVH
        exact ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
          fun u ↦ isEmptyElim u, fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z⟩
    | succ ℓ ih =>
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ih (Nat.le_of_succ_le hℓQ)
      exact hstep ℓ (Nat.lt_of_succ_le hℓQ) φ h1 h2 h3 h4 h5
  by_cases hVH : Nonempty V_H
  · obtain ⟨φ, _, hφ_inj, hφ_adj, _, _⟩ := hind Q le_rfl
    exact ⟨⟨⟨φ, fun {u v} huv ↦ hφ_adj u v (P.g u).2 (P.g v).2 huv⟩,
      fun u v hEq ↦ by_contra fun hne ↦ hφ_inj u v (P.g u).2 (P.g v).2 hne hEq⟩⟩
  · rw [not_nonempty_iff] at hVH
    exact ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩⟩

/-! ### 3. Probabilistic Generalized KRSS Lemma -/

theorem log_div_self_lt_inv_sqrt {x : ℝ} (hx : 16 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hx_pos.le] at h1; linarith
  rw [div_le_div_iff₀ hx_pos hsqrt_pos]
  calc Real.log x * Real.sqrt x ≤ (2 * Real.sqrt x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hlog_le hsqrt_pos.le
    _ = 2 * x := by rw [mul_assoc, Real.mul_self_sqrt hx_pos.le]

theorem rpow_log_div_lt_one {Δ : ℕ} (hΔ : 1 ≤ Δ) {C s : ℝ}
    (hC : 1 ≤ C) (hs : max 16 ((2 * C ^ Δ + 2) ^ 2) ≤ s) :
    0 < C * (Real.log s / s) ^ (1 / (Δ : ℝ)) ∧ C * (Real.log s / s) ^ (1 / (Δ : ℝ)) < 1 := by
  have hs16 : 16 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := by linarith
  have hlog_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hdiv_pos : 0 < Real.log s / s := div_pos hlog_pos hs_pos
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  refine ⟨mul_pos (by linarith) (Real.rpow_pos_of_pos hdiv_pos _), ?_⟩
  have hsqrt_ge : 2 * C ^ Δ + 2 ≤ Real.sqrt s := by
    have hsq := Real.sqrt_le_sqrt ((le_max_right 16 _).trans hs)
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hprod_lt1 : C ^ Δ * (Real.log s / s) < 1 := by
    have h1 :=
      mul_le_mul_of_nonneg_left (log_div_self_lt_inv_sqrt hs16) (pow_nonneg (by linarith : 0 ≤ C) Δ)
    have h2 : C ^ Δ * (2 / Real.sqrt s) < 1 := by
      rw [← mul_div_assoc, div_lt_one (Real.sqrt_pos.mpr hs_pos)]; linarith
    exact h1.trans_lt h2
  have heq : C * (Real.log s / s) ^ (1 / (Δ : ℝ)) =
      (C ^ Δ * (Real.log s / s)) ^ (1 / (Δ : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg (by linarith) Δ) hdiv_pos.le, ← Real.rpow_natCast C Δ,
      ← Real.rpow_mul (by linarith), mul_one_div_cancel hΔ_pos.ne', Real.rpow_one]
  rw [heq]
  exact (Real.rpow_lt_rpow (by positivity) hprod_lt1 (div_pos zero_lt_one hΔ_pos)).trans_eq
    (Real.one_rpow _)

theorem log_div_anti_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hx)
  rw [div_le_div_iff₀ hy_pos hx_pos]
  have hlog_yx : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  have hlog_y : Real.log y = Real.log x + Real.log (y / x) := by
    rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
  have hmul := mul_le_mul_of_nonneg_right hlog_yx hx_pos.le
  have hdiv_eq : (y / x - 1) * x = y - x := by field_simp
  have hdiff_nn : 0 ≤ (y - x) * (Real.log x - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Canonical `u`-th vertex cluster of size `krssTildeDelta Δ * m_blk` inside
`Fin (τ * krssTildeDelta Δ * m_blk)` for Lemma 3.7. -/
def krssHostBlock (Δ τ m_blk : ℕ) (u : Fin τ) : Finset (Fin (τ * krssTildeDelta Δ * m_blk)) :=
  (Finset.univ : Finset (Fin (krssTildeDelta Δ) × Fin m_blk)).map
    ⟨fun p_idx ↦ finProdFinEquiv (finProdFinEquiv (u, p_idx.1), p_idx.2), fun _ _ h ↦ by
      rcases Prod.ext_iff.mp (finProdFinEquiv.injective h) with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext_iff.mp (finProdFinEquiv.injective h1)).2 h2⟩

private lemma card_krssHostBlock (Δ τ m_blk : ℕ) (u : Fin τ) :
    #(krssHostBlock Δ τ m_blk u) = krssTildeDelta Δ * m_blk := by simp [krssHostBlock]

private lemma pairwise_disjoint_krssHostBlock (Δ τ m_blk : ℕ) :
    Pairwise fun u₁ u₂ : Fin τ ↦
      Disjoint (krssHostBlock Δ τ m_blk u₁) (krssHostBlock Δ τ m_blk u₂) := by
  intro u₁ u₂ hne; rw [krssHostBlock, krssHostBlock, Finset.disjoint_left]; intro v hv₁ hv₂
  rcases mem_map.mp hv₁ with ⟨p₁, _, hp₁⟩; rcases mem_map.mp hv₂ with ⟨p₂, _, hp₂⟩
  have hEq := finProdFinEquiv.injective
    ((Prod.ext_iff.mp (finProdFinEquiv.injective (hp₁.trans hp₂.symm))).1)
  exact hne (Prod.ext_iff.mp hEq).1

/-- **Lemma 3.7 (`\label{lem:KRSS_generalization}`, `main.tex:604–608`)**: for all `Δ ≥ 1`, `d : ℕ`,
`0 < ρ ≤ 1`, and `c_s > 0`, there exist `ε > 0`, `C' ≥ 1`, `C > 1`, and `n₀ ≥ 1` such that for all
`n ≥ n₀`, `s : ℕ` with `s ≥ c_s * exp(√(log n))`, `τ : ℕ` with `n ≤ τ * s` and `τ ≤ n`, and every
`τ`-vertex graph `R₀ : SimpleGraph (Fin τ)` of maximum degree at most `d`, with
`Δ₃ := krssTildeDelta Δ` and `p := C * (log s / s) ^ (1 / Δ) ∈ (0, 1)`, the binomial random graph
`G ~ G(Fin (τ * Δ₃ * (C' * s)), p)` satisfies with probability at least `1 - (n : ℝ) ^ (-1 : ℝ)`
(tending to `1` as `n → ∞`) that every `n`-vertex graph `H` of maximum degree at most `Δ` contained
in `R₀ ⊠ K_s` embeds into every spanning subgraph `F ≤ G` whose canonical `(u, c)`-blocks
`F_part (u, c) ⊆ krssHostBlock Δ τ (C' * s) u` of size `C' * s` form `(ε, ρ, p)`-lower-dense pairs
along edges of `R₀ ⊠ K_{Δ₃}`. -/
theorem exists_krss_generalization_prob_ge.{u}
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (d : ℕ) {ρ c_s : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hcs : 0 < c_s) :
    ∃ (ε : ℝ) (C' : ℕ) (C : ℝ) (n₀ : ℕ),
      0 < ε ∧ 1 ≤ C' ∧ 1 < C ∧ 2 ≤ n₀ ∧
      ∀ {n s τ : ℕ}, n₀ ≤ n →
        c_s * Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) →
        n ≤ τ * s → τ ≤ n →
        ∀ (R₀ : SimpleGraph (Fin τ)), (∀ u : Fin τ, (R₀.neighborSet u).ncard ≤ d) →
        ∃ (p : unitInterval),
          (p : ℝ) = C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) ∧
          1 - ((n : ℝ))⁻¹ ≤
            (SimpleGraph.binomialRandom (Fin (τ * krssTildeDelta Δ * (C' * s))) p).real
              {G | ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
                Nat.card V_H = n → (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
                H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s) →
                ∀ (F : SimpleGraph (Fin (τ * krssTildeDelta Δ * (C' * s))))
                  [DecidableRel F.Adj], F ≤ G →
                ∀ (F_part : Fin τ × Fin (krssTildeDelta Δ) →
                    Finset (Fin (τ * krssTildeDelta Δ * (C' * s)))),
                  Pairwise (fun a b ↦ Disjoint (F_part a) (F_part b)) →
                  (∀ a, F_part a ⊆ krssHostBlock Δ τ (C' * s) a.1) →
                  (∀ a, #(F_part a) = C' * s) →
                  (∀ ⦃a b : Fin τ × Fin (krssTildeDelta Δ)⦄,
                    (R₀ ⊠ SimpleGraph.completeGraph (Fin (krssTildeDelta Δ))).Adj a b →
                      F.IsLowerDensePair ε ρ (p : ℝ) (F_part a) (F_part b)) →
                  H ⊑ F} := by
  let Δ₃ : ℕ := krssTildeDelta Δ
  have hΔ₃1 : 1 ≤ Δ₃ := one_le_krssTildeDelta Δ
  let L_cov : ℕ := (d + 1) * Δ₃
  have hL1 : 1 ≤ L_cov := Nat.mul_pos (Nat.succ_pos d) hΔ₃1
  let μ : ℝ := 1 / (4 * ((Δ : ℝ) ^ 2) + 1)
  have hμ₀ : 0 < μ := by positivity
  let γ : ℝ := 1 / ((2 / ρ) ^ (Δ - 1) * (L_cov : ℝ))
  have hγ₀ : 0 < γ := by positivity
  let ε_cap : ℝ := min (ρ / 2) (1 / (4 * (Δ : ℝ) + 1))
  have hε_cap₀ : 0 < ε_cap := lt_min (by positivity) (by positivity)
  have hreg_params : ∃ (η C_inh c_exp : ℝ) (ε_seq : Fin (2 * Δ + 1) → ℝ),
      1 < C_inh ∧ 0 < c_exp ∧ 0 < ε_seq 0 ∧ Monotone ε_seq ∧
      ε_seq (Fin.last (2 * Δ)) ≤ ε_cap ∧
      (2 ≤ Δ → 0 < η ∧ ε_seq (Fin.last (2 * Δ)) ≤ η ∧
        ∀ {V : Type} [Finite V] [DecidableEq V] (S : Finset V), 1 ≤ #S →
          ∀ (p : unitInterval),
            C_inh * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
            (SimpleGraph.binomialRandom V p).real
              {G | ¬ ∀ j : Fin (2 * Δ),
                HasDensenessProperty (G.induce (S : Set V)) Δ γ ρ
                  (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)} ≤
              (#S : ℝ) ^ (-(c_exp * (#S : ℝ) * (p : ℝ) ^ (Δ - 2)))) := by
    by_cases hΔ2 : 2 ≤ Δ
    · obtain ⟨η, hη₀, hinh⟩ :=
        exists_eta_regularity_inheritance_induce.{0} hΔ2 hρ₀ hμ₀
      obtain ⟨C_inh, c_exp, ε_seq, hC_inh, hc_exp, hε0, hmono, htop, hprob⟩ :=
        hinh (Δ' := 2 * Δ) (by omega) hγ₀ (lt_min hε_cap₀ hη₀)
      exact ⟨η, C_inh, c_exp, ε_seq, hC_inh, hc_exp, hε0, hmono,
        htop.trans (min_le_left _ _),
        fun _ ↦ ⟨hη₀, htop.trans (min_le_right _ _), hprob⟩⟩
    · exact ⟨1, 2, 1, fun _ ↦ ε_cap, one_lt_two, one_pos, hε_cap₀, monotone_const, le_rfl,
        fun h ↦ False.elim (hΔ2 h)⟩
  obtain ⟨η, C_inh, c_exp, ε_seq, hC_inh, hc_exp, hε0, hmono, hε_top, hΔ2_inh⟩ := hreg_params
  let C' : ℕ := ⌈(6 * (L_cov : ℝ) + 2) * (2 ^ (Δ + 1) / ρ ^ Δ)⌉₊ + 1
  have hC'1 : 1 ≤ C' := by omega
  have hC'_large : (6 * (L_cov : ℝ) + 2) * (2 ^ (Δ + 1) / ρ ^ Δ) ≤ (C' : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  obtain ⟨C_cong, hC_cong, hcong_fail⟩ :=
    exists_congestion_fail_prob_le_induce.{0} hΔ (ξ := 1 / (C' : ℝ)) (by positivity)
  let C : ℝ := max (max C_inh C_cong + 1) (16 / c_exp + 2)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by linarith [le_max_left C_inh C_cong]) (le_max_left _ _)
  let S_min : ℝ := max 16 (max ((2 * C ^ Δ + 2) ^ 2) (Real.exp 2))
  have hSmin_pos : 0 < S_min := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left 16 _)
  have hSmin_lg_pos : 0 < Real.log (S_min / c_s + 1) :=
    Real.log_pos (by linarith [div_pos hSmin_pos hcs])
  let L_req : ℝ := max (2 * Real.log (S_min / c_s + 1) + 2) 10
  let n₀ : ℕ := max 3 (⌈Real.exp (L_req ^ 2)⌉₊ + 1)
  refine ⟨ε_seq 0, C', C, n₀, hε0, hC'1, hC_gt1, by omega,
    fun {n s τ} hn hs_lb hnts hτn R₀ hR₀_deg ↦ ?_⟩
  classical
  have hn3 : 3 ≤ n := (le_max_left 3 _).trans hn
  have hlog_n_ge : L_req ^ 2 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (L_req ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right 3 _).trans hn)))
    simpa using Real.log_le_log (Real.exp_pos _) h1
  have hsqrt_log_ge : L_req ≤ Real.sqrt (Real.log (n : ℝ)) := by
    have hsq := Real.sqrt_le_sqrt hlog_n_ge
    rwa [Real.sqrt_sq (by positivity : 0 ≤ L_req)] at hsq
  have hs_ge_Smin : S_min ≤ (s : ℝ) := by
    have hL1 : Real.log (S_min / c_s + 1) ≤ Real.sqrt (Real.log (n : ℝ)) :=
      ((by linarith : Real.log (S_min / c_s + 1) ≤ 2 * Real.log (S_min / c_s + 1) + 2).trans
        (le_max_left _ 10)).trans hsqrt_log_ge
    have hexp := Real.exp_le_exp.mpr hL1
    rw [Real.exp_log (by positivity)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hcs.le
    have heq : c_s * (S_min / c_s + 1) = S_min + c_s := by field_simp
    linarith [hs_lb]
  have hs16 : 16 ≤ (s : ℝ) := (le_max_left 16 _).trans hs_ge_Smin
  have hs1 : 1 ≤ s := Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  have hτ1 : 1 ≤ τ := by
    rcases Nat.eq_zero_or_pos τ with rfl | hpos
    · simp at hnts; omega
    · exact hpos
  obtain ⟨hp_pos, hp_lt1⟩ := rpow_log_div_lt_one hΔ hC_gt1.le
    ((le_max_left _ _).trans ((le_max_right 16 _).trans hs_ge_Smin) |>.trans_eq' rfl |> fun h ↦
      max_le hs16 h)
  let p : unitInterval := ⟨C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)),
    ⟨hp_pos.le, hp_lt1.le⟩⟩
  refine ⟨p, rfl, ?_⟩
  let V_host := Fin (τ * Δ₃ * (C' * s))
  let block : Fin τ → Finset V_host := krssHostBlock Δ τ (C' * s)
  obtain ⟨Cover, hCover_def⟩ : ∃ cov : Fin τ → Finset V_host,
      ∀ u, cov u = (insert u (R₀.neighborFinset u)).biUnion block := ⟨_, fun _ ↦ rfl⟩
  have hblock_disj : Pairwise fun u₁ u₂ : Fin τ ↦ Disjoint (block u₁) (block u₂) :=
    pairwise_disjoint_krssHostBlock Δ τ (C' * s)
  have hblock_card : ∀ u : Fin τ, #(block u) = Δ₃ * (C' * s) :=
    card_krssHostBlock Δ τ (C' * s)
  have hCover_bounds : ∀ u : Fin τ,
      (s : ℝ) ≤ (#(Cover u) : ℝ) ∧ (#(Cover u) : ℝ) ≤ (L_cov : ℝ) * (C' : ℝ) * (s : ℝ) := by
    intro u
    let Nbrs : Finset (Fin τ) := insert u (R₀.neighborFinset u)
    have hpd : (Nbrs : Set (Fin τ)).PairwiseDisjoint block := fun x _ y _ hne ↦ hblock_disj hne
    have hcard_eq : #(Cover u) = #Nbrs * (Δ₃ * (C' * s)) := by
      rw [hCover_def u, card_biUnion hpd, sum_congr rfl fun x _ ↦ hblock_card x,
        sum_const, smul_eq_mul]
    have hdeg_u : #(R₀.neighborFinset u) ≤ d := by
      simpa [SimpleGraph.ncard_neighborSet] using hR₀_deg u
    have hins_ub : #Nbrs ≤ d + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right hdeg_u 1)
    have hins_lb : 1 ≤ #Nbrs := card_pos.mpr ⟨u, mem_insert_self u _⟩
    have hlb_nat : s ≤ #(Cover u) := by
      rw [hcard_eq]
      calc s = 1 * (1 * (1 * s)) := by ring
        _ ≤ #Nbrs * (Δ₃ * (C' * s)) :=
            Nat.mul_le_mul hins_lb (Nat.mul_le_mul hΔ₃1 (Nat.mul_le_mul_right s hC'1))
    have hub_nat : #(Cover u) ≤ L_cov * (C' * s) := by
      rw [hcard_eq]; dsimp [L_cov]; rw [mul_assoc]
      exact Nat.mul_le_mul_right _ hins_ub
    exact ⟨Nat.cast_le.mpr hlb_nat,
      (Nat.cast_le.mpr hub_nat).trans_eq (by push_cast; ring)⟩
  have hp_gt_cov : ∀ (C₀ : ℝ) (u : Fin τ), 0 < C₀ → C₀ < C →
      C₀ * (Real.log (#(Cover u) : ℝ) / (#(Cover u) : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) := by
    intro C₀ u hC₀ hC₀_lt
    have hs3 : (3 : ℝ) ≤ (s : ℝ) := by linarith
    have hanti := log_div_anti_of_three_le hs3 (hCover_bounds u).1
    have hdiv_pos : 0 < Real.log (s : ℝ) / (s : ℝ) :=
      div_pos (Real.log_pos (by linarith)) (by linarith)
    have hcov_nn : 0 ≤ Real.log (#(Cover u) : ℝ) / (#(Cover u) : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith [(hCover_bounds u).1]))
        (by linarith [(hCover_bounds u).1])
    calc C₀ * (Real.log (#(Cover u) : ℝ) / (#(Cover u) : ℝ)) ^ (1 / (Δ : ℝ))
        ≤ C₀ * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hcov_nn hanti (by positivity)) hC₀.le
      _ < C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
          mul_lt_mul_of_pos_right hC₀_lt (Real.rpow_pos_of_pos hdiv_pos _)
  let badCong (u : Fin τ) : Set (SimpleGraph V_host) :=
    {G | ¬ ∀ k ∈ Finset.Icc 1 Δ,
      HasCongestionProperty (G.induce (Cover u : Set V_host)) k (p : ℝ) (1 / (C' : ℝ))}
  let badDense (u : Fin τ) : Set (SimpleGraph V_host) :=
    {G | 2 ≤ Δ ∧ ¬ ∀ j : Fin (2 * Δ),
      HasDensenessProperty (G.induce (Cover u : Set V_host)) Δ γ ρ
        (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)}
  let goodEv : Set (SimpleGraph V_host) :=
    {G | ∀ (u : Fin τ), G ∉ badCong u ∧ G ∉ badDense u}
  have hgood_imp : goodEv ⊆
      {G | ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
        Nat.card V_H = n → (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
        H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s) →
        ∀ (F : SimpleGraph V_host) [DecidableRel F.Adj], F ≤ G →
        ∀ (F_part : Fin τ × Fin Δ₃ → Finset V_host),
          Pairwise (fun a b ↦ Disjoint (F_part a) (F_part b)) →
          (∀ a, F_part a ⊆ block a.1) →
          (∀ a, #(F_part a) = C' * s) →
          (∀ ⦃a b : Fin τ × Fin Δ₃⦄,
            (R₀ ⊠ SimpleGraph.completeGraph (Fin Δ₃)).Adj a b →
              F.IsLowerDensePair (ε_seq 0) ρ (p : ℝ) (F_part a) (F_part b)) →
          H ⊑ F} := by
    intro G hG V_H _ H _ hHdeg hHS F _ hFG F_part hdisj hsub_blk hcard hFld
    refine isContained_of_krss_regular_blowup hΔ hs1 hC'1 hL1 hρ₀ hρ₁ hp_pos hp_lt1.le
      ε_seq hε0 hmono hε_top (fun h2 ↦ ⟨(hΔ2_inh h2).1, (hΔ2_inh h2).2.1⟩) hC'_large
      R₀ H hHdeg hHS G F hFG F_part hdisj hcard hFld Cover
      (fun u u' hu' c ↦ (hsub_blk (u', c)).trans ((subset_biUnion_of_mem block (by
        rcases hu' with rfl | hadj
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((R₀.mem_neighborFinset _ _).mpr hadj))).trans_eq
          (hCover_def u).symm))
      (fun u ↦ (hCover_bounds u).2)
      (fun u ↦ not_not.mp (hG u).1)
      (fun h2 u ↦ by
        have hnD := (hG u).2
        simp only [badDense, Set.mem_ofPred, h2, true_and, not_not] at hnD
        exact hnD)
  have hcompl_sub : goodEvᶜ ⊆
      ⋃ u ∈ (Finset.univ : Finset (Fin τ)), (badCong u ∪ badDense u) := by
    intro G hG; simp only [goodEv, Set.mem_compl_iff, Set.mem_ofPred, not_forall, not_and_or,
      not_not] at hG
    rcases hG with ⟨u, hu⟩; exact Set.mem_iUnion₂.mpr ⟨u, mem_univ u, hu⟩
  have hlog_s_ge : 2 ≤ Real.log (s : ℝ) := by
    have he2 : Real.exp 2 ≤ (s : ℝ) :=
      ((le_max_right _ _).trans (le_max_right 16 _)).trans hs_ge_Smin
    simpa using Real.log_le_log (Real.exp_pos 2) he2
  have hlog_s_half : Real.sqrt (Real.log (n : ℝ)) / 2 ≤ Real.log (s : ℝ) := by
    have h1 : (s : ℝ) * (1 / c_s + 1) ≥ (s : ℝ) / c_s := by
      have hs_nn : 0 ≤ (s : ℝ) := by positivity
      calc (s : ℝ) * (1 / c_s + 1) = (s : ℝ) / c_s + (s : ℝ) := by ring
        _ ≥ (s : ℝ) / c_s := le_add_of_nonneg_right hs_nn
    have h2 : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) * (1 / c_s + 1) := by
      have hdiv : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) / c_s :=
        (le_div_iff₀ hcs).mpr (by linarith [hs_lb])
      exact hdiv.trans h1
    have hlg := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by linarith) (by positivity)] at hlg
    have hcs_bd : Real.log (1 / c_s + 1) ≤ Real.sqrt (Real.log (n : ℝ)) / 2 := by
      have hS1 : 1 / c_s + 1 ≤ S_min / c_s + 1 := add_le_add_left (div_le_div_of_nonneg_right
        ((by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left 16 _)) hcs.le) 1
      have hlgS := Real.log_le_log (by positivity) hS1
      have hlm : 2 * Real.log (S_min / c_s + 1) + 2 ≤ Real.sqrt (Real.log (n : ℝ)) :=
        (le_max_left _ 10).trans hsqrt_log_ge
      linarith
    linarith
  have hlogs_sq : 25 * Real.log (n : ℝ) ≤ 100 * (Real.log (s : ℝ)) ^ 2 := by
    have hsq : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 ≤ (Real.log (s : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_s_half 2
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := (by positivity : 0 ≤ L_req ^ 2).trans hlog_n_ge
    have heq : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 = Real.log (n : ℝ) / 4 := by
      rw [div_pow, Real.sq_sqrt hlogn_nn]; norm_num
    linarith
  have hterm_u : ∀ u : Fin τ,
      (SimpleGraph.binomialRandom V_host p).real (badCong u ∪ badDense u) ≤
        2 * Real.exp (-4 * Real.log (n : ℝ)) := by
    intro u
    have hCu_ge_s : (s : ℝ) ≤ (#(Cover u) : ℝ) := (hCover_bounds u).1
    have hCu1 : 1 ≤ #(Cover u) := hs1.trans (Nat.cast_le.mp hCu_ge_s)
    have hC_cong_lt : C_cong < C :=
      lt_of_le_of_lt (le_max_right C_inh C_cong)
        (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hc_prob : (SimpleGraph.binomialRandom V_host p).real (badCong u) ≤
        Real.exp (-4 * Real.log (n : ℝ)) := by
      refine (hcong_fail (Cover u) p
        (hp_gt_cov C_cong u (zero_lt_one.trans hC_cong) hC_cong_lt)).trans (Real.exp_le_exp.mpr ?_)
      have hlg_mono : Real.log (s : ℝ) ≤ Real.log (#(Cover u) : ℝ) :=
        Real.log_le_log (by linarith) hCu_ge_s
      have hsq_mono : (Real.log (s : ℝ)) ^ 2 ≤ (Real.log (#(Cover u) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlg_mono 2
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        (by positivity : 0 < L_req ^ 2).trans_le hlog_n_ge
      linarith
    have hd_prob : (SimpleGraph.binomialRandom V_host p).real (badDense u) ≤
        Real.exp (-4 * Real.log (n : ℝ)) := by
      by_cases hΔ2 : 2 ≤ Δ
      · have hC_inh_lt : C_inh < C :=
          lt_of_le_of_lt (le_max_left C_inh C_cong)
            (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have heq_set : badDense u = {G | ¬ ∀ j : Fin (2 * Δ),
            HasDensenessProperty (G.induce (Cover u : Set V_host)) Δ γ ρ
              (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)} := by
          ext G; simp only [badDense, Set.mem_ofPred, hΔ2, true_and]
        rw [heq_set]
        refine ((hΔ2_inh hΔ2).2.2 (Cover u) hCu1 p
          (hp_gt_cov C_inh u (zero_lt_one.trans hC_inh) hC_inh_lt)).trans ?_
        rw [← exp_neg_mul_log_eq_rpow hCu1]
        refine Real.exp_le_exp.mpr ?_
        have hsp_ge : (16 / c_exp) * Real.log (s : ℝ) ≤ (s : ℝ) * (p : ℝ) ^ (Δ - 2) := by
          have hC_cexp : 16 / c_exp ≤ C ^ Δ :=
            ((by linarith : 16 / c_exp ≤ 16 / c_exp + 2).trans (le_max_right _ _)).trans
              (le_self_pow₀ hC_gt1.le (by omega))
          have hp_Δ : (p : ℝ) ^ Δ = C ^ Δ * (Real.log (s : ℝ) / (s : ℝ)) := by
            dsimp [p]
            have hdiv_nn : 0 ≤ Real.log (s : ℝ) / (s : ℝ) := by positivity
            have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_pow, ← Real.rpow_natCast ((Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ))) Δ,
              ← Real.rpow_mul hdiv_nn, one_div_mul_cancel hΔ_ne, Real.rpow_one]
          have hp_mono : (p : ℝ) ^ Δ ≤ (p : ℝ) ^ (Δ - 2) :=
            pow_le_pow_of_le_one hp_pos.le hp_lt1.le (by omega)
          have hsp_Δ : (s : ℝ) * (p : ℝ) ^ Δ = C ^ Δ * Real.log (s : ℝ) := by
            rw [hp_Δ]; have hs_ne : (s : ℝ) ≠ 0 := by linarith
            field_simp
          calc (16 / c_exp) * Real.log (s : ℝ) ≤ C ^ Δ * Real.log (s : ℝ) :=
                mul_le_mul_of_nonneg_right hC_cexp (by linarith)
            _ = (s : ℝ) * (p : ℝ) ^ Δ := hsp_Δ.symm
            _ ≤ (s : ℝ) * (p : ℝ) ^ (Δ - 2) :=
                mul_le_mul_of_nonneg_left hp_mono (by linarith)
        have hcexp_sp : 16 * Real.log (s : ℝ) ≤ c_exp * (#(Cover u) : ℝ) * (p : ℝ) ^ (Δ - 2) := by
          have hm1 := mul_le_mul_of_nonneg_left hsp_ge hc_exp.le
          have heq1 : c_exp * ((16 / c_exp) * Real.log (s : ℝ)) = 16 * Real.log (s : ℝ) := by
            field_simp
          have hm2 : c_exp * ((s : ℝ) * (p : ℝ) ^ (Δ - 2)) ≤
              c_exp * (#(Cover u) : ℝ) * (p : ℝ) ^ (Δ - 2) := by
            calc c_exp * ((s : ℝ) * (p : ℝ) ^ (Δ - 2))
                = (c_exp * (p : ℝ) ^ (Δ - 2)) * (s : ℝ) := by ring
              _ ≤ (c_exp * (p : ℝ) ^ (Δ - 2)) * (#(Cover u) : ℝ) :=
                  mul_le_mul_of_nonneg_left hCu_ge_s (by positivity)
              _ = c_exp * (#(Cover u) : ℝ) * (p : ℝ) ^ (Δ - 2) := by ring
          linarith
        have hlg_Cu : Real.log (s : ℝ) ≤ Real.log (#(Cover u) : ℝ) :=
          Real.log_le_log (by linarith) hCu_ge_s
        have hprod_ge : 16 * (Real.log (s : ℝ)) ^ 2 ≤
            c_exp * (#(Cover u) : ℝ) * (p : ℝ) ^ (Δ - 2) * Real.log (#(Cover u) : ℝ) := by
          calc 16 * (Real.log (s : ℝ)) ^ 2 = (16 * Real.log (s : ℝ)) * Real.log (s : ℝ) := by ring
            _ ≤ (c_exp * (#(Cover u) : ℝ) * (p : ℝ) ^ (Δ - 2)) * Real.log (#(Cover u) : ℝ) :=
                mul_le_mul hcexp_sp hlg_Cu (by linarith) (by positivity)
        linarith [hlogs_sq]
      · have hemp : badDense u = ∅ := by
          ext G; simp only [badDense, Set.mem_ofPred, Set.mem_empty_iff_false, hΔ2, false_and]
        rw [hemp, MeasureTheory.measureReal_empty]; exact (Real.exp_pos _).le
    exact (measureReal_union_le _ _).trans (by linarith)
  have hcompl_prob : (SimpleGraph.binomialRandom V_host p).real goodEvᶜ ≤ ((n : ℝ))⁻¹ := by
    have hsum_le : (SimpleGraph.binomialRandom V_host p).real goodEvᶜ ≤
        (τ : ℝ) * (2 * Real.exp (-4 * Real.log (n : ℝ))) := by
      calc (SimpleGraph.binomialRandom V_host p).real goodEvᶜ
          ≤ ∑ u ∈ (Finset.univ : Finset (Fin τ)),
              (SimpleGraph.binomialRandom V_host p).real (badCong u ∪ badDense u) :=
            (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
              (MeasureTheory.measureReal_biUnion_finset_le _ _)
        _ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin τ)), 2 * Real.exp (-4 * Real.log (n : ℝ)) :=
            sum_le_sum fun u _ ↦ hterm_u u
        _ = (τ : ℝ) * (2 * Real.exp (-4 * Real.log (n : ℝ))) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine hsum_le.trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hτ_le_n : (τ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hτn
    have hexp_eq : Real.exp (-4 * Real.log (n : ℝ)) = 1 / ((n : ℝ) ^ 4) := by
      rw [show -4 * Real.log (n : ℝ) = -((4 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    rw [hexp_eq]
    have hn3_R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have h2n : 2 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hc : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 7) :=
        mul_nonneg (sub_nonneg.mpr hn3_R) (by positivity)
      ring_nf at hc; linarith
    calc (τ : ℝ) * (2 * (1 / (n : ℝ) ^ 4)) ≤ (n : ℝ) * (2 * (1 / (n : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hτ_le_n (by positivity)
      _ = (2 * (n : ℝ)) / (n : ℝ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right h2n (by positivity)
      _ = ((n : ℝ))⁻¹ := by field_simp
  have hsum : (SimpleGraph.binomialRandom V_host p).real goodEv +
      (SimpleGraph.binomialRandom V_host p).real goodEvᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl goodEv.toFinite.measurableSet,
      probReal_univ]
  have hgood_ge : 1 - ((n : ℝ))⁻¹ ≤ (SimpleGraph.binomialRandom V_host p).real goodEv := by linarith
  exact hgood_ge.trans (measureReal_mono hgood_imp (measure_ne_top _ _))

end Papers.arxiv_2307_12028
