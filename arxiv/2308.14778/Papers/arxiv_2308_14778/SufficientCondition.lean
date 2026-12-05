module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Penny Haxell, Ross J. Kang,
   Ronen Wdowinski, "A Precise Condition for Independent Transversals in Bipartite Covers",
   arXiv:2308.14778, https://arxiv.org/abs/2308.14778, DOI: https://doi.org/10.1137/23m1600384.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph

import PaperLib.Combinatorics.SimpleGraph.IndependentTransversal
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sufficient Condition for Independent Transversals in Bipartite Covers

Formalization of the sufficient condition in Cambie, Haxell, Kang, and Wdowinski, *A Precise
Condition for Independent Transversals in Bipartite Covers* (`arXiv:2308.14778`), including:

- `Papers.arxiv_2308_14778.minimal_it_lemma` (`Minimal-IT-lemma`): Haxell's minimal-obstruction
  total-domination lemma for finite cover graphs without an independent transversal.
- `Papers.arxiv_2308_14778.hasIndepTransversal_of_ratio_le_one` (`thm:main`) and
  `Papers.arxiv_2308_14778.thm_main_exact_maxDegree`: any finite bipartite-cover graph
  `H = H(A, B, G, L)` with maximum degrees at most (or equal to) `D_A` in `A_H` and `D_B` in
  `B_H`, part sizes at least `k_A` on `A_G` and `k_B` on `B_G`, and `D_B / k_A + D_A / k_B ≤ 1`
  admits an independent transversal.
- `Papers.arxiv_2308_14778.hasIndepTransversal_of_ge_two_mul_degree`,
  `Papers.arxiv_2308_14778.hasIndepTransversal_two_mul_degree`,
  `Papers.arxiv_2308_14778.hasIndepTransversal_two_mul_maxDegree`, and
  `Papers.arxiv_2308_14778.hasIndepTransversal_two_mul_exact_maxDegree` (positive half of
  `cor:symmetric`): any `(2 * D)`-fold bipartite-cover graph of maximum degree at most (or equal
  to) `D ≥ 1` admits an independent transversal.
- `Papers.arxiv_2308_14778.exists_asymmetric_bipartiteCover_hasIndepTransversal`: concrete
  asymmetric witness attaining equality `D_B / k_A + D_A / k_B = 1` for
  `thm_main_exact_maxDegree`.
- `Papers.arxiv_2308_14778.exists_minimal_it_witness`: concrete `K_2` cover witness
  instantiating `minimal_it_lemma` with no independent transversal.
- `Papers.arxiv_2308_14778.exists_symmetric_bipartiteCover_hasIndepTransversal`: concrete
  `1`-regular bipartite-cover witness over `K_2` instantiating
  `hasIndepTransversal_two_mul_exact_maxDegree` at `D = 1`.

## Source correspondence

Corresponds to `bihaxell.tex`:
- `Minimal-IT-lemma`: `minimal_it_lemma`.
- `thm:main`: `hasIndepTransversal_of_ratio_le_one`, `thm_main_exact_maxDegree`.
- `cor:symmetric` (positive half): `hasIndepTransversal_of_ge_two_mul_degree`,
  `hasIndepTransversal_two_mul_degree`, `hasIndepTransversal_two_mul_maxDegree`,
  `hasIndepTransversal_two_mul_exact_maxDegree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_14778

open SimpleGraph

section MinimalITLemma

/-- **Minimal IT Lemma**: if a finite cover graph `H` of `G` with respect to `L` admits no
independent transversal, then there exist a nonempty subset `S` of parts and a set `Z` of edges
of `H` inside `⋃ v ∈ S, L v` such that `Z.card ≤ S.card - 1` and the endpoints of `Z` totally
dominate `⋃ v ∈ S, L v`. -/
theorem minimal_it_lemma {V W : Type*} [Finite V] [Finite W]
    {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (hcov : H.IsCoverGraph G L) (hno : ¬ H.HasIndepTransversal L) :
    ∃ (S : Finset V) (Z : Finset (Sym2 W)),
      S.Nonempty ∧ Z.card ≤ S.card - 1 ∧
      (∀ e ∈ Z, e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ ⋃ v ∈ S, L v) ∧
      H.IsTotalDominating {x : W | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v) := by
  obtain ⟨S, Z, hSne, hcard, hZ, hdom⟩ :=
    SimpleGraph.exists_induce_totalDominating_of_not_hasIndepTransversal hcov hno
  exact ⟨S, Z, hSne, by omega, hZ, hdom⟩

end MinimalITLemma

section SufficientCondition

private lemma card_filter_left_add_right
    {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    [DecidablePred (· ∈ A_G)] [DecidablePred (· ∈ B_G)]
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) (S : Finset V) :
    (S.filter (· ∈ A_G)).card + (S.filter (· ∈ B_G)).card = S.card := by
  classical
  have hcov' := isBipartiteCoverGraph_iff.mp hcov
  have hbipG := hcov'.2.1
  have hunivG := hcov'.2.2.1
  have hdisj : Disjoint (S.filter (· ∈ A_G)) (S.filter (· ∈ B_G)) := by
    rw [Finset.disjoint_filter]
    intro v _ hvA hvB
    exact Set.disjoint_left.mp hbipG.disjoint hvA hvB
  have hunion : S.filter (· ∈ A_G) ∪ S.filter (· ∈ B_G) = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hv_ab : v ∈ A_G ∪ B_G := by rw [hunivG]; trivial
      rcases hv_ab with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma edgeFinset_nonempty_of_totalDominating
    {V W : Type*} {H : SimpleGraph W} {L : V → Set W}
    (hL : IsPartitionMap L) {S : Finset V} (hSne : S.Nonempty)
    {Z : Finset (Sym2 W)}
    (hdom : H.IsTotalDominating {x : W | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v)) :
    Z.Nonempty := by
  obtain ⟨v₀, hv₀⟩ := hSne
  obtain ⟨x₀, hx₀⟩ := hL.nonempty v₀
  have hx₀_mem : x₀ ∈ ⋃ v ∈ S, L v := Set.mem_iUnion₂.mpr ⟨v₀, hv₀, hx₀⟩
  obtain ⟨u₀, ⟨e, heZ, _⟩, _⟩ := (isTotalDominating_iff.mp hdom) x₀ hx₀_mem
  exact ⟨e, heZ⟩

private lemma card_filter_mul_le_edgeCard_mul
    {V W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    [DecidablePred (· ∈ A_G)]
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    (S : Finset V) (Z : Finset (Sym2 W))
    (hZ : ∀ e ∈ Z, e ∈ H.edgeSet)
    (hdom : H.IsTotalDominating {x : W | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v))
    {k_A D_B : ℕ}
    (hdegB : ∀ y ∈ B_H, H.degree y ≤ D_B)
    (hsizeA : ∀ v ∈ A_G, k_A ≤ (L v).ncard) :
    (S.filter (· ∈ A_G)).card * k_A ≤ Z.card * D_B := by
  let S_A := S.filter (· ∈ A_G)
  let T_A : Set W := ⋃ v ∈ S_A, L v
  let U : Set W := {x : W | ∃ e ∈ Z, x ∈ e}
  have hcov' := isBipartiteCoverGraph_iff.mp hcov
  have hpart := hcov.isCoverGraph.isPartitionMap
  have hbipH := hcov'.2.2.2.1
  have hLA := hcov'.2.2.2.2.2.1
  have hT_sub_S : T_A ⊆ ⋃ v ∈ S, L v := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨v, (Finset.mem_filter.mp hv).1, hxv⟩
  have hT_sub_A : T_A ⊆ A_H := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
    exact hLA v (Finset.mem_filter.mp hv).2 hxv
  have hdomA : H.IsTotalDominating (U ∩ B_H) T_A :=
    (hdom.anti_right hT_sub_S).inter_right_of_isBipartiteWith hbipH hT_sub_A
  have hT_lower : S_A.card * k_A ≤ T_A.ncard := by
    calc
      S_A.card * k_A = ∑ _v ∈ S_A, k_A := by simp
      _ ≤ ∑ v ∈ S_A, (L v).ncard :=
        Finset.sum_le_sum fun v hv ↦ hsizeA v (Finset.mem_filter.mp hv).2
      _ = T_A.ncard := (hpart.ncard_biUnion S_A).symm
  have hU_upper : (U ∩ B_H).ncard ≤ Z.card :=
    ncard_inter_edgeEndpoints_le_of_isBipartiteWith hbipH.symm Z hZ
  calc
    S_A.card * k_A ≤ T_A.ncard := hT_lower
    _ ≤ (U ∩ B_H).ncard * D_B :=
      hdomA.ncard_le_ncard_mul fun y hy ↦ hdegB y hy.2
    _ ≤ Z.card * D_B := Nat.mul_le_mul_right D_B hU_upper

private lemma ratio_contradiction
    {a b m k_A k_B D_A D_B : ℕ}
    (hm_pos : 1 ≤ m) (hab : a + b = m + 1)
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B)
    (ha_le : a * k_A ≤ m * D_B) (hb_le : b * k_B ≤ m * D_A)
    (hratio : (D_B : ℝ) / k_A + (D_A : ℝ) / k_B ≤ 1) : False := by
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hkA_real : (0 : ℝ) < (k_A : ℝ) := by exact_mod_cast hkA
  have hkB_real : (0 : ℝ) < (k_B : ℝ) := by exact_mod_cast hkB
  have ha_real : (a : ℝ) * (k_A : ℝ) ≤ (D_B : ℝ) * (m : ℝ) := by
    have h : (a : ℝ) * (k_A : ℝ) ≤ (m : ℝ) * (D_B : ℝ) := by exact_mod_cast ha_le
    linarith
  have hb_real : (b : ℝ) * (k_B : ℝ) ≤ (D_A : ℝ) * (m : ℝ) := by
    have h : (b : ℝ) * (k_B : ℝ) ≤ (m : ℝ) * (D_A : ℝ) := by exact_mod_cast hb_le
    linarith
  have ha_div : (a : ℝ) / (m : ℝ) ≤ (D_B : ℝ) / (k_A : ℝ) :=
    (div_le_div_iff₀ hm_real hkA_real).mpr ha_real
  have hb_div : (b : ℝ) / (m : ℝ) ≤ (D_A : ℝ) / (k_B : ℝ) :=
    (div_le_div_iff₀ hm_real hkB_real).mpr hb_real
  have hsum : ((a : ℝ) + (b : ℝ)) / (m : ℝ) ≤ 1 := by
    calc
      ((a : ℝ) + (b : ℝ)) / (m : ℝ) = (a : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) := add_div _ _ _
      _ ≤ (D_B : ℝ) / (k_A : ℝ) + (D_A : ℝ) / (k_B : ℝ) := add_le_add ha_div hb_div
      _ ≤ 1 := hratio
  have hab_real : (a : ℝ) + (b : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hab
  have hgt : 1 < ((a : ℝ) + (b : ℝ)) / (m : ℝ) := by
    rw [hab_real, add_div, div_self hm_real.ne']
    have hinv : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr hm_real
    linarith
  linarith

/-- **Bipartite-cover sufficient condition**: let `H = H(A, B, G, L)` be a finite bipartite-cover
graph with degrees at most `D_A` in `A_H` and `D_B` in `B_H`, and part sizes at least `k_A` on
`A_G` and `k_B` on `B_G`, where `k_A, k_B ≥ 1`. If `D_B / k_A + D_A / k_B ≤ 1`, then `H` admits an
independent transversal with respect to `L`. -/
theorem hasIndepTransversal_of_ratio_le_one
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B)
    (hratio : (D_B : ℝ) / k_A + (D_A : ℝ) / k_B ≤ 1)
    (hdegA : ∀ x ∈ A_H, H.degree x ≤ D_A)
    (hdegB : ∀ y ∈ B_H, H.degree y ≤ D_B)
    (hsizeA : ∀ v ∈ A_G, k_A ≤ (L v).ncard)
    (hsizeB : ∀ w ∈ B_G, k_B ≤ (L w).ncard) :
    H.HasIndepTransversal L := by
  classical
  by_contra hno
  obtain ⟨S, Z, hSne, hZcard, hZedges, hdom⟩ :=
    minimal_it_lemma hcov.isCoverGraph hno
  have hZpos : 1 ≤ Z.card :=
    Finset.Nonempty.card_pos
      (edgeFinset_nonempty_of_totalDominating hcov.isCoverGraph.isPartitionMap hSne hdom)
  let a : ℕ := (S.filter (· ∈ A_G)).card
  let b : ℕ := (S.filter (· ∈ B_G)).card
  have hab_card : a + b = S.card := card_filter_left_add_right hcov S
  have hm_pos : 1 ≤ a + b - 1 := by omega
  have hab_eq : a + b = (a + b - 1) + 1 := by omega
  have hZ_le_m : Z.card ≤ a + b - 1 := by omega
  have hZ_edge : ∀ e ∈ Z, e ∈ H.edgeSet := fun e he ↦ (hZedges e he).1
  have ha_bound : a * k_A ≤ (a + b - 1) * D_B := by
    calc
      a * k_A ≤ Z.card * D_B :=
        card_filter_mul_le_edgeCard_mul hcov S Z hZ_edge hdom hdegB hsizeA
      _ ≤ (a + b - 1) * D_B := Nat.mul_le_mul_right D_B hZ_le_m
  have hb_bound : b * k_B ≤ (a + b - 1) * D_A := by
    calc
      b * k_B ≤ Z.card * D_A :=
        card_filter_mul_le_edgeCard_mul hcov.symm S Z hZ_edge hdom hdegA hsizeB
      _ ≤ (a + b - 1) * D_A := Nat.mul_le_mul_right D_A hZ_le_m
  exact ratio_contradiction hm_pos hab_eq hkA hkB ha_bound hb_bound hratio

/-- Exact max-degree formulation of the bipartite-cover sufficient condition: if the maximum
degrees in `A_H` and `B_H` are `D_A` and `D_B`, the parts on `A_G` and `B_G` have sizes at least
`k_A ≥ 1` and `k_B ≥ 1`, and `D_B / k_A + D_A / k_B ≤ 1`, then `H` admits an independent
transversal with respect to `L`. -/
theorem thm_main_exact_maxDegree
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B)
    (hratio : (D_B : ℝ) / k_A + (D_A : ℝ) / k_B ≤ 1)
    (hmaxA : (∀ x ∈ A_H, H.degree x ≤ D_A) ∧ ∃ x ∈ A_H, H.degree x = D_A)
    (hmaxB : (∀ y ∈ B_H, H.degree y ≤ D_B) ∧ ∃ y ∈ B_H, H.degree y = D_B)
    (hsizeA : ∀ v ∈ A_G, k_A ≤ (L v).ncard)
    (hsizeB : ∀ w ∈ B_G, k_B ≤ (L w).ncard) :
    H.HasIndepTransversal L :=
  hasIndepTransversal_of_ratio_le_one hcov hkA hkB hratio hmaxA.1 hmaxB.1 hsizeA hsizeB

/-- Symmetric specialization of the bipartite-cover sufficient condition: when every vertex of `H`
has degree at most `D ≥ 1` and every part has size at least `k ≥ 2 * D`, `H` admits an
independent transversal. -/
theorem hasIndepTransversal_of_ge_two_mul_degree
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {k D : ℕ} (hD : 1 ≤ D) (hk : 2 * D ≤ k)
    (hdeg : ∀ x : W, H.degree x ≤ D)
    (hsize : ∀ v : V, k ≤ (L v).ncard) :
    H.HasIndepTransversal L := by
  have hk_pos : 1 ≤ k := by omega
  have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hD2_le : (D : ℝ) + (D : ℝ) ≤ (k : ℝ) := by
    have h : (2 : ℝ) * (D : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hratio : (D : ℝ) / k + (D : ℝ) / k ≤ 1 := by
    rw [← add_div]
    exact (div_le_one hk_real).mpr hD2_le
  exact hasIndepTransversal_of_ratio_le_one hcov hk_pos hk_pos hratio
    (fun x _ ↦ hdeg x) (fun y _ ↦ hdeg y) (fun v _ ↦ hsize v) (fun w _ ↦ hsize w)

/-- **Symmetric bipartite-cover condition** (positive half): any `(2 * D)`-fold bipartite-cover
graph `H = H(A, B, G, L)` of maximum degree at most `D ≥ 1` admits an independent transversal. -/
theorem hasIndepTransversal_two_mul_degree
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ x : W, H.degree x ≤ D)
    (hsize : ∀ v : V, (L v).ncard = 2 * D) :
    H.HasIndepTransversal L :=
  hasIndepTransversal_of_ge_two_mul_degree hcov hD le_rfl hdeg (fun v ↦ (hsize v).ge)

/-- Maximum-degree formulation (`H.maxDegree ≤ D`) of the positive half of the symmetric
bipartite-cover condition. -/
theorem hasIndepTransversal_two_mul_maxDegree
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {D : ℕ} (hD : 1 ≤ D)
    (hmax : H.maxDegree ≤ D)
    (hsize : ∀ v : V, (L v).ncard = 2 * D) :
    H.HasIndepTransversal L :=
  hasIndepTransversal_two_mul_degree hcov hD (fun x ↦ (H.degree_le_maxDegree x).trans hmax) hsize

/-- Exact maximum-degree formulation (`H.maxDegree = D`) of the positive half of the symmetric
bipartite-cover condition. -/
theorem hasIndepTransversal_two_mul_exact_maxDegree
    {V W : Type*} [Finite V] [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L)
    {D : ℕ} (hD : 1 ≤ D)
    (hmax : H.maxDegree = D)
    (hsize : ∀ v : V, (L v).ncard = 2 * D) :
    H.HasIndepTransversal L :=
  hasIndepTransversal_two_mul_maxDegree hcov hD hmax.le hsize

end SufficientCondition

section NonVacuity

/-- Concrete asymmetric witness satisfying all hypotheses of `thm_main_exact_maxDegree` at the
sharp boundary `D_B / k_A + D_A / k_B = 1` (`k_A = 2`, `k_B = 4`, `D_A = 2`, `D_B = 1`), yielding
an independent transversal directly from `thm_main_exact_maxDegree`. -/
theorem exists_asymmetric_bipartiteCover_hasIndepTransversal :
    ∃ (G : SimpleGraph Bool) (H : SimpleGraph (Fin 2 ⊕ Fin 4))
      (A_G B_G : Set Bool) (A_H B_H : Set (Fin 2 ⊕ Fin 4))
      (L : Bool → Set (Fin 2 ⊕ Fin 4)),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        ((∀ x ∈ A_H, (H.neighborSet x).ncard ≤ 2) ∧
          ∃ x ∈ A_H, (H.neighborSet x).ncard = 2) ∧
        ((∀ y ∈ B_H, (H.neighborSet y).ncard ≤ 1) ∧
          ∃ y ∈ B_H, (H.neighborSet y).ncard = 1) ∧
        (∀ v ∈ A_G, 2 ≤ (L v).ncard) ∧
        (∀ w ∈ B_G, 4 ≤ (L w).ncard) ∧
        H.HasIndepTransversal L := by
  classical
  let G : SimpleGraph Bool :=
    SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩
  let adjH : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4 → Prop
    | Sum.inl i, Sum.inr j => j.1 / 2 = i.1
    | Sum.inr j, Sum.inl i => j.1 / 2 = i.1
    | _, _ => False
  have symmH : Std.Symm adjH := ⟨by
    rintro (i | j) (i' | j') h <;> exact h⟩
  have looplessH : Std.Irrefl adjH := ⟨by rintro (i | j) h <;> simp [adjH] at h⟩
  let H : SimpleGraph (Fin 2 ⊕ Fin 4) := SimpleGraph.mk adjH symmH looplessH
  let A_G : Set Bool := {false}
  let B_G : Set Bool := {true}
  let A_H : Set (Fin 2 ⊕ Fin 4) := Set.range Sum.inl
  let B_H : Set (Fin 2 ⊕ Fin 4) := Set.range Sum.inr
  let L : Bool → Set (Fin 2 ⊕ Fin 4)
    | false => A_H
    | true => B_H
  have hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L := by
    rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm)
      · exact (hab rfl).elim
    · rintro (false | true)
      · exact ⟨Sum.inl 0, 0, rfl⟩
      · exact ⟨Sum.inr 0, 0, rfl⟩
    · ext (i | j) <;> simp [L, A_H, B_H]
    · intro u v huv x hx y hy hadj
      apply huv
      cases u <;> cases v
      · rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; simp [H, adjH] at hadj
      · decide
      · decide
      · rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; simp [H, adjH] at hadj
    · refine ⟨by simp [A_G, B_G], ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G, A_G, B_G]
    · ext b; cases b <;> simp [A_G, B_G]
    · refine ⟨Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm), ?_⟩
      rintro (i | j) (i' | j') hadj
      · simp [H, adjH] at hadj
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
      · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
      · simp [H, adjH] at hadj
    · ext (i | j) <;> simp [A_H, B_H]
    · intro v hv; simp [Set.mem_singleton_iff.mp hv, L]
    · intro w hw; simp [Set.mem_singleton_iff.mp hw, L]
  have hdegA_eq : ∀ x ∈ A_H, (H.neighborSet x).ncard = 2 := by
    rintro _ ⟨i, rfl⟩
    have hns : H.neighborSet (Sum.inl i) =
        Sum.inr '' {j : Fin 4 | j.1 / 2 = i.1} := by
      ext (i' | j')
      · simp [H, adjH]
      · simp [H, adjH]
    rw [hns, Set.ncard_image_of_injective _ Sum.inr_injective]
    have hfin : {j : Fin 4 | j.1 / 2 = i.1} =
        if i = 0 then ({0, 1} : Set (Fin 4)) else ({2, 3} : Set (Fin 4)) := by
      ext j
      fin_cases i <;> fin_cases j <;> simp
    rw [hfin]
    split_ifs <;> simp
  have hdegB_eq : ∀ y ∈ B_H, (H.neighborSet y).ncard = 1 := by
    rintro _ ⟨j, rfl⟩
    have hns : H.neighborSet (Sum.inr j) = {Sum.inl ⟨j.1 / 2, by omega⟩} := by
      ext (i' | j')
      · simp [H, adjH, Fin.ext_iff, eq_comm]
      · simp [H, adjH]
    rw [hns, Set.ncard_singleton]
  have hmaxA : (∀ x ∈ A_H, H.degree x ≤ 2) ∧ ∃ x ∈ A_H, H.degree x = 2 := by
    refine ⟨fun x hx ↦ ?_, Sum.inl 0, ⟨0, rfl⟩, ?_⟩
    · rw [← H.ncard_neighborSet, hdegA_eq x hx]
    · rw [← H.ncard_neighborSet, hdegA_eq _ ⟨0, rfl⟩]
  have hmaxB : (∀ y ∈ B_H, H.degree y ≤ 1) ∧ ∃ y ∈ B_H, H.degree y = 1 := by
    refine ⟨fun y hy ↦ ?_, Sum.inr 0, ⟨0, rfl⟩, ?_⟩
    · rw [← H.ncard_neighborSet, hdegB_eq y hy]
    · rw [← H.ncard_neighborSet, hdegB_eq _ ⟨0, rfl⟩]
  have hsizeA : ∀ v ∈ A_G, 2 ≤ (L v).ncard := by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    simp [L, A_H, Set.ncard_range_of_injective Sum.inl_injective]
  have hsizeB : ∀ w ∈ B_G, 4 ≤ (L w).ncard := by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    simp [L, B_H, Set.ncard_range_of_injective Sum.inr_injective]
  have hit : H.HasIndepTransversal L :=
    thm_main_exact_maxDegree hcov (by decide) (by decide)
      (by push_cast; linarith) hmaxA hmaxB hsizeA hsizeB
  refine ⟨G, H, A_G, B_G, A_H, B_H, L, hcov,
    ⟨fun x hx ↦ (hdegA_eq x hx).le, Sum.inl 0, ⟨0, rfl⟩, hdegA_eq _ ⟨0, rfl⟩⟩,
    ⟨fun y hy ↦ (hdegB_eq y hy).le, Sum.inr 0, ⟨0, rfl⟩, hdegB_eq _ ⟨0, rfl⟩⟩,
    hsizeA, hsizeB, hit⟩

/-- Non-vacuity witness instantiating `minimal_it_lemma` on `K_2` covering `K_2` with two
singleton parts, admitting no independent transversal. -/
theorem exists_minimal_it_witness :
    ∃ (G H : SimpleGraph Bool) (L : Bool → Set Bool),
      H.IsCoverGraph G L ∧ ¬ H.HasIndepTransversal L ∧
        ∃ (S : Finset Bool) (Z : Finset (Sym2 Bool)),
          S.Nonempty ∧ Z.card ≤ S.card - 1 ∧
          (∀ e ∈ Z, e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ ⋃ v ∈ S, L v) ∧
          H.IsTotalDominating {x : Bool | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v) := by
  let G : SimpleGraph Bool :=
    SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩
  let L : Bool → Set Bool := fun b ↦ {b}
  have hcov : G.IsCoverGraph G L := by
    rw [isCoverGraph_iff, isPartitionMap_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      simp [L, hab]
    · intro b
      exact ⟨b, rfl⟩
    · ext b
      cases b <;> simp [L]
    · intro u v huv x hx y hy hadj
      exact huv (hx ▸ hy ▸ hadj)
  have hno : ¬ G.HasIndepTransversal L := by
    rw [hasIndepTransversal_iff]
    rintro ⟨I, hI⟩
    rw [isIndepTransversal_iff] at hI
    rcases hI with ⟨hIndep, _, huniq⟩
    obtain ⟨x₀, ⟨hx₀I, hx₀L⟩, _⟩ := huniq false
    obtain ⟨x₁, ⟨hx₁I, hx₁L⟩, _⟩ := huniq true
    have h0 : x₀ = false := Set.mem_singleton_iff.mp hx₀L
    have h1 : x₁ = true := Set.mem_singleton_iff.mp hx₁L
    subst h0; subst h1
    exact hIndep hx₀I hx₁I (by decide) (by simp [G])
  exact ⟨G, G, L, hcov, hno, minimal_it_lemma hcov hno⟩

/-- Non-vacuity witness instantiating `hasIndepTransversal_two_mul_exact_maxDegree` at `D = 1`
(`2 * D = 2`) on a `1`-regular bipartite-cover graph over `K_2`. -/
theorem exists_symmetric_bipartiteCover_hasIndepTransversal :
    ∃ (G : SimpleGraph Bool) (H : SimpleGraph (Bool × Fin 2)) (_ : DecidableRel H.Adj)
      (A_G B_G : Set Bool) (A_H B_H : Set (Bool × Fin 2))
      (L : Bool → Set (Bool × Fin 2)),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.maxDegree = 1 ∧
        (∀ v : Bool, (L v).ncard = 2 * 1) ∧
        H.HasIndepTransversal L := by
  classical
  let G : SimpleGraph Bool :=
    SimpleGraph.mk (fun a b ↦ a ≠ b) ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h rfl⟩
  let H : SimpleGraph (Bool × Fin 2) :=
    SimpleGraph.mk (fun p q ↦ p.1 ≠ q.1 ∧ p.2 = q.2) ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      ⟨fun _ h ↦ h.1 rfl⟩
  let A_G : Set Bool := {false}
  let B_G : Set Bool := {true}
  let A_H : Set (Bool × Fin 2) := {p | p.1 = false}
  let B_H : Set (Bool × Fin 2) := {p | p.1 = true}
  let L : Bool → Set (Bool × Fin 2) := fun b ↦ {p | p.1 = b}
  have hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L := by
    rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro p ha hb
      exact hab (ha.symm.trans hb)
    · intro b
      exact ⟨(b, 0), rfl⟩
    · ext p
      simp [L]
    · intro u v huv x hx y hy hadj
      exact huv (hx ▸ hy ▸ hadj.1)
    · refine ⟨by simp [A_G, B_G], ?_⟩
      intro u v huv
      cases u <;> cases v <;> simp_all [G, A_G, B_G]
    · ext b
      cases b <;> simp [A_G, B_G]
    · refine ⟨Set.disjoint_left.mpr fun p h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2), ?_⟩
      intro p q hadj
      rcases p with ⟨⟨_ | _⟩, _⟩ <;> rcases q with ⟨⟨_ | _⟩, _⟩ <;> simp_all [H, A_H, B_H]
    · ext p
      cases p.1 <;> simp [A_H, B_H]
    · intro v hv p hp
      rw [Set.mem_singleton_iff.mp hv] at hp
      exact hp
    · intro w hw p hp
      rw [Set.mem_singleton_iff.mp hw] at hp
      exact hp
  have hns : ∀ x : Bool × Fin 2, H.neighborSet x = {(!x.1, x.2)} := by
    rintro ⟨b, i⟩
    ext ⟨b', i'⟩
    cases b <;> cases b' <;> simp [H, eq_comm]
  have hdeg : ∀ x : Bool × Fin 2, H.degree x = 1 := by
    intro x
    rw [← H.ncard_neighborSet, hns x, Set.ncard_singleton]
  have hmax : H.maxDegree = 1 := by
    apply le_antisymm
    · exact H.maxDegree_le_of_forall_degree_le 1 fun x ↦ (hdeg x).le
    · exact (hdeg (false, 0)) ▸ H.degree_le_maxDegree (false, 0)
  have hsize : ∀ v : Bool, (L v).ncard = 2 * 1 := by
    intro b
    have hrange : L b = Set.range (fun i : Fin 2 ↦ (b, i)) := by
      ext ⟨b', i⟩
      simp [L, eq_comm]
    rw [hrange, Set.ncard_range_of_injective (fun i j hij ↦ by simpa using hij),
      Nat.card_fin]
  have hit : H.HasIndepTransversal L :=
    hasIndepTransversal_two_mul_exact_maxDegree hcov le_rfl hmax hsize
  exact ⟨G, H, inferInstance, A_G, B_G, A_H, B_H, L, hcov, hmax, hsize, hit⟩

end NonVacuity

end Papers.arxiv_2308_14778
