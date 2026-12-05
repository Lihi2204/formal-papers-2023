module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v-I$ into $5$-stars", arXiv:2312.09371,
   https://arxiv.org/abs/2312.09371v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2312_09371.AlmostFactorBase
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Section 4: Part I $5$-Star Factors on $6v$ Vertices

Formalizes Section 4 (Lemma 4.1) of Jehyun Lee and Melissa Keranen, *Uniformly resolvable
decompositions of $K_v - I$ into $5$-stars* (`arXiv:2312.09371v1`), under standard Lean axioms.

## Main declarations
- `PartIBaseFactor.shiftedFactor`, `PartIBaseFactor.isUniformFactor_shift`,
  `PartIBaseFactor.iUnion_edgeSet_shiftedFactor`, `AlmostFactorBlueprint.toPartIBaseFactor`.
- `AlmostFactorBlueprint.partI_t1Rows`, `AlmostFactorBlueprint.exists_t1Subarray`,
  `partI_factors_of_blueprint`, `partI_exists_fiveStarFactors`.

## Source correspondence
- `arXiv:2312.09371v1`, Section 4, Lemma 4.1 (`\label{Part I}`, lines 725–858); errata in
  `README.md#formalization-notes` (`6c' + i` prime centers; `6x_2` leaf in `s*_2`, `t = 2`).
-/

public section
namespace Papers.arxiv_2312_09371
open SimpleGraph

section ShiftedBaseFactor
private theorem add_mod_of_lt_two_mul {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h; · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
private theorem exists_cycDiff_of_lt {g : ℕ} (hg : 0 < g) {x y : Fin (6 * g)} (hxy : x.val < y.val)
    (hne3 : y.val - x.val ≠ 3 * g) : ∃ (u : Fin (6 * g)) (d : ℕ), 1 ≤ d ∧ d < 3 * g ∧
      s(x, y) = s(u, ⟨(u.val + d) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) hg)⟩) := by
  have hx := x.isLt; have hy := y.isLt; by_cases hd : y.val - x.val < 3 * g
  · refine ⟨x, y.val - x.val, by omega, hd, Sym2.eq_iff.mpr (Or.inl ⟨rfl, Fin.ext ?_⟩)⟩
    dsimp only; rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt hy]
  · refine ⟨y, 6 * g - (y.val - x.val), by omega, by omega,
      Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext ?_, rfl⟩)⟩
    dsimp only; rw [show y.val + (6 * g - (y.val - x.val)) = x.val + 6 * g by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hx]
/-- Forward cyclic-difference parameterization `s(u, (u + d) mod 6g)` (`1 ≤ d < 3g`) of `K_{6g}`. -/
theorem mem_kvMinusAntipodal_edgeSet_iff {g : ℕ} (hg : 0 < g) (e : Sym2 (Fin (6 * g))) :
    e ∈ (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).edgeSet ↔
      ∃ (u : Fin (6 * g)) (d : ℕ), 1 ≤ d ∧ d < 3 * g ∧
        e = s(u, ⟨(u.val + d) % (6 * g), Nat.mod_lt _ (Nat.mul_pos (by decide) hg)⟩) := by
  have heven : Even (6 * g) := ⟨3 * g, by omega⟩; have hhalf : (6 * g) / 2 = 3 * g := by omega
  constructor
  · induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, sdiff_adj, completeGraph_eq_top, top_adj, Subgraph.spanningCoe_adj,
      adj_antipodalSubgraph]; rintro ⟨hne, hnot⟩; have hy := y.isLt
    have hantip : (x.val + 3 * g) % (6 * g) ≠ y.val := fun heq ↦
      hnot ⟨heven, hne, by rw [hhalf]; exact heq⟩
    rcases lt_trichotomy x.val y.val with hxy | hxy | hyx
    · exact exists_cycDiff_of_lt hg hxy fun h3 ↦
        hantip (by rw [show x.val + 3 * g = y.val by omega, Nat.mod_eq_of_lt hy])
    · exact absurd (Fin.ext hxy) hne
    · obtain ⟨u, d, hd1, hd2, heq⟩ := exists_cycDiff_of_lt hg hyx fun h3 ↦ hantip (by
        rw [show x.val + 3 * g = y.val + 6 * g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy])
      exact ⟨u, d, hd1, hd2, Sym2.eq_swap.trans heq⟩
  · rintro ⟨u, d, hd1, hd2, rfl⟩
    simp only [mem_edgeSet, sdiff_adj, completeGraph_eq_top, top_adj, Subgraph.spanningCoe_adj,
      adj_antipodalSubgraph]; have hu := u.isLt; refine ⟨fun h ↦ ?_, fun ⟨_, _, hm⟩ ↦ ?_⟩
    · have hv : u.val = (u.val + d) % (6 * g) := congrArg Fin.val h
      rw [add_mod_of_lt_two_mul hu (by omega)] at hv; split_ifs at hv <;> omega
    · rw [hhalf, add_mod_of_lt_two_mul hu (by omega), add_mod_of_lt_two_mul hu (by omega)] at hm
      split_ifs at hm <;> omega
/-- Cyclic shift of `Fin (6 * g)` by `+ 6 * s (mod 6 * g)`, preserving each residue class `V_i`. -/
def PartIBaseFactor.shiftVert {g : ℕ} (s : Fin g) (u : Fin (6 * g)) : Fin (6 * g) :=
  ⟨(u.val + 6 * s.val) % (6 * g), Nat.mod_lt _ (by have := s.isLt; omega)⟩
theorem PartIBaseFactor.shiftVert_def {g : ℕ} (s : Fin g) (u : Fin (6 * g)) :
    PartIBaseFactor.shiftVert s u =
      ⟨(u.val + 6 * s.val) % (6 * g), Nat.mod_lt _ (by have := s.isLt; omega)⟩ := by rfl
@[simp] theorem PartIBaseFactor.val_shiftVert {g : ℕ} (s : Fin g) (u : Fin (6 * g)) :
    (PartIBaseFactor.shiftVert s u).val = (u.val + 6 * s.val) % (6 * g) := by rfl
private theorem shiftVert_mod_six {g : ℕ} (s : Fin g) (u : Fin (6 * g)) :
    (PartIBaseFactor.shiftVert s u).val % 6 = u.val % 6 := by
  rw [PartIBaseFactor.val_shiftVert, Nat.mod_mod_of_dvd _ ⟨g, rfl⟩]; omega
private theorem shiftVert_bijective {g : ℕ} (s : Fin g) :
    Function.Bijective (PartIBaseFactor.shiftVert s) := by
  refine Finite.injective_iff_bijective.mp (fun u₁ u₂ h ↦ Fin.ext ?_); have hv := congrArg Fin.val h
  rw [PartIBaseFactor.val_shiftVert, PartIBaseFactor.val_shiftVert,
    add_mod_of_lt_two_mul u₁.isLt (by have := s.isLt; omega),
    add_mod_of_lt_two_mul u₂.isLt (by have := s.isLt; omega)] at hv
  split_ifs at hv <;> omega
/-- The `a`-th base `5`-star of `B` shifted by `+ 6 * s (mod 6 * g)`. -/
def PartIBaseFactor.shiftedStar {g : ℕ} (B : PartIBaseFactor g) (s a : Fin g) :
    RawStar (Fin (6 * g)) 5 :=
  { center := PartIBaseFactor.shiftVert s (B.baseStars a).center
    leaves k := PartIBaseFactor.shiftVert s ((B.baseStars a).leaves k) }
private theorem shiftedStar_edge_eq {g : ℕ} (B : PartIBaseFactor g) (s a : Fin g) (k : Fin 5) :
    s((B.shiftedStar s a).center, (B.shiftedStar s a).leaves k) =
      s(PartIBaseFactor.shiftVert s (B.edgeStart a k),
        ⟨((PartIBaseFactor.shiftVert s (B.edgeStart a k)).val + B.cycDiff a k) % (6 * g),
          Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩) := by
  have hmap : s((B.shiftedStar s a).center, (B.shiftedStar s a).leaves k) =
      Sym2.map (PartIBaseFactor.shiftVert s)
        s(B.edgeStart a k, ⟨((B.edgeStart a k).val + B.cycDiff a k) % (6 * g),
          Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩) := by rw [← B.edge_eq a k]; rfl
  refine hmap.trans ?_; change s(PartIBaseFactor.shiftVert s (B.edgeStart a k), _) = _
  congr 2; ext; simp only [PartIBaseFactor.val_shiftVert, Nat.mod_add_mod]; congr 1; omega
private theorem shiftedStar_bijective_vertex {g : ℕ} (B : PartIBaseFactor g) (s : Fin g) :
    Function.Bijective (fun p : Fin g × (Unit ⊕ Fin 5) ↦ (B.shiftedStar s p.1).vertex p.2) := by
  have hcomp : (fun p : Fin g × (Unit ⊕ Fin 5) ↦ (B.shiftedStar s p.1).vertex p.2) =
      PartIBaseFactor.shiftVert s ∘ fun p ↦ (B.baseStars p.1).vertex p.2 := by
    funext ⟨a, x⟩; cases x <;> simp [PartIBaseFactor.shiftedStar]
  rw [hcomp]; exact (shiftVert_bijective s).comp B.bijective_vertex
/-- Every shifted star of `B` embeds into `K_{6g} - I`. -/
theorem PartIBaseFactor.shiftedStar_isEmbedded {g : ℕ} (B : PartIBaseFactor g) (s a : Fin g) :
    (B.shiftedStar s a).IsEmbeddedIn
      (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe) := by
  rw [RawStar.isEmbeddedIn_iff]; refine ⟨fun x y hxy ↦ congrArg Prod.snd
    ((shiftedStar_bijective_vertex B s).1 (a₁ := (a, x)) (a₂ := (a, y)) hxy), fun k ↦ ?_⟩
  rw [← mem_edgeSet, shiftedStar_edge_eq, mem_kvMinusAntipodal_edgeSet_iff B.g_pos]
  exact ⟨_, B.cycDiff a k, B.one_le_cycDiff a k, B.cycDiff_lt a k, rfl⟩
/-- The `s`-th Part I `5`-star factor (`s : Fin g`) generated by cyclically shifting `B`. -/
def PartIBaseFactor.shiftedFactor {g : ℕ} (B : PartIBaseFactor g) (s : Fin g) :
    Fin g → (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).Subgraph :=
  fun a ↦ (B.shiftedStar s a).toSubgraph _ (B.shiftedStar_isEmbedded s a)
theorem PartIBaseFactor.shiftedFactor_def {g : ℕ} (B : PartIBaseFactor g) (s a : Fin g) :
    B.shiftedFactor s a =
      (B.shiftedStar s a).toSubgraph _ (B.shiftedStar_isEmbedded s a) := by rfl
/-- Each cyclic shift `B.shiftedFactor s` (`s : Fin g`) is a uniform `5`-star factor. -/
theorem PartIBaseFactor.isUniformFactor_shift {g : ℕ} (B : PartIBaseFactor g) (s : Fin g) :
    IsUniformFactor (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe)
      (starModel 5) (B.shiftedFactor s) :=
  (isUniformFactor_of_bijective_stars _ (B.shiftedStar s) (shiftedStar_bijective_vertex B s)
    (fun a k ↦ (RawStar.isEmbeddedIn_iff.mp (B.shiftedStar_isEmbedded s a)).2 k)).2
private theorem shiftedEdge_injective {g : ℕ} (B : PartIBaseFactor g) :
    Function.Injective (fun q : (Fin g × Fin g) × Fin 5 ↦
      s((B.shiftedStar q.1.1 q.1.2).center, (B.shiftedStar q.1.1 q.1.2).leaves q.2)) := by
  rintro ⟨⟨s₁, a₁⟩, k₁⟩ ⟨⟨s₂, a₂⟩, k₂⟩ heq
  dsimp only at heq; rw [shiftedStar_edge_eq, shiftedStar_edge_eq, Sym2.eq_iff] at heq
  let u₁ := PartIBaseFactor.shiftVert s₁ (B.edgeStart a₁ k₁)
  let u₂ := PartIBaseFactor.shiftVert s₂ (B.edgeStart a₂ k₂)
  have hd₁_lo := B.one_le_cycDiff a₁ k₁; have hd₁_hi := B.cycDiff_lt a₁ k₁
  have hd₂_lo := B.one_le_cycDiff a₂ k₂; have hd₂_hi := B.cycDiff_lt a₂ k₂
  have hu₁ := u₁.isLt; have hu₂ := u₂.isLt
  have hu_eq : u₁ = u₂ ∧
      (u₁.val + B.cycDiff a₁ k₁) % (6 * g) = (u₂.val + B.cycDiff a₂ k₂) % (6 * g) := by
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩; · exact ⟨h1, congrArg Fin.val h2⟩
    · exfalso; have hv1 : u₁.val = (u₂.val + B.cycDiff a₂ k₂) % (6 * g) := congrArg Fin.val h1
      have hv2 : (u₁.val + B.cycDiff a₁ k₁) % (6 * g) = u₂.val := congrArg Fin.val h2
      rw [add_mod_of_lt_two_mul hu₂ (by omega)] at hv1
      rw [add_mod_of_lt_two_mul hu₁ (by omega)] at hv2; split_ifs at hv1 hv2 <;> omega
  have hd_eq : B.cycDiff a₁ k₁ = B.cycDiff a₂ k₂ := by
    have hv := hu_eq.2; rw [hu_eq.1, add_mod_of_lt_two_mul hu₂ (by omega),
      add_mod_of_lt_two_mul hu₂ (by omega)] at hv; split_ifs at hv <;> omega
  have hmod_u := congrArg (fun v : Fin (6 * g) ↦ v.val % 6) hu_eq.1
  rw [shiftVert_mod_six, shiftVert_mod_six] at hmod_u
  rcases Prod.mk.inj (B.injective_res_diff (Prod.ext (Fin.ext hmod_u) hd_eq)) with ⟨rfl, rfl⟩
  have hs_eq : s₁ = s₂ := by
    have hv := congrArg Fin.val hu_eq.1; dsimp only [u₁, u₂] at hv
    rw [PartIBaseFactor.val_shiftVert, PartIBaseFactor.val_shiftVert,
      add_mod_of_lt_two_mul (B.edgeStart a₁ k₁).isLt (by have := s₁.isLt; omega),
      add_mod_of_lt_two_mul (B.edgeStart a₁ k₁).isLt (by have := s₂.isLt; omega)] at hv
    have := s₁.isLt; have := s₂.isLt; split_ifs at hv <;> exact Fin.ext (by omega)
  subst hs_eq; rfl
/-- All `g * g` shifted `5`-star blocks `B.shiftedFactor s a` are pairwise edge-disjoint. -/
theorem PartIBaseFactor.pairwise_disjoint_shiftedFactor {g : ℕ} (B : PartIBaseFactor g) :
    Pairwise (fun p q : Fin g × Fin g ↦
      Disjoint (B.shiftedFactor p.1 p.2).edgeSet (B.shiftedFactor q.1 q.2).edgeSet) := by
  intro p q hpq; rw [Set.disjoint_left]; intro e hep heq
  rw [PartIBaseFactor.shiftedFactor_def, RawStar.edgeSet_toSubgraph] at hep heq
  obtain ⟨k₁, rfl⟩ := hep; obtain ⟨k₂, hk₂⟩ := heq
  exact hpq (congrArg Prod.fst (shiftedEdge_injective B (a₁ := (p, k₁)) (a₂ := (q, k₂)) hk₂.symm))
/-- Distinct cyclic shifts `s₁ ≠ s₂ : Fin g` of `B` have disjoint factor edge sets. -/
theorem PartIBaseFactor.disjoint_edges_shift {g : ℕ} (B : PartIBaseFactor g) :
    Pairwise (fun s₁ s₂ : Fin g ↦
      Disjoint (⋃ a, (B.shiftedFactor s₁ a).edgeSet) (⋃ a, (B.shiftedFactor s₂ a).edgeSet)) := by
  intro s₁ s₂ hs; rw [Set.disjoint_iUnion_left]; intro a₁; rw [Set.disjoint_iUnion_right]; intro a₂
  exact @PartIBaseFactor.pairwise_disjoint_shiftedFactor g B (s₁, a₁) (s₂, a₂)
    (fun h ↦ hs (congrArg Prod.fst h))
/-- Exact union of all edges covered by the `g` cyclic shifts of `B : PartIBaseFactor g`. -/
theorem PartIBaseFactor.iUnion_edgeSet_shiftedFactor {g : ℕ} (B : PartIBaseFactor g) :
    (⋃ (s : Fin g) (a : Fin g), (B.shiftedFactor s a).edgeSet) =
      {e ∈ (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).edgeSet |
        ∃ (u : Fin (6 * g)) (p : Fin g × Fin 5), u.val % 6 = (B.resClass p.1 p.2).val ∧
          e = s(u, ⟨(u.val + B.cycDiff p.1 p.2) % (6 * g),
            Nat.mod_lt _ (Nat.mul_pos (by decide) B.g_pos)⟩)} := by
  ext e; simp only [Set.mem_iUnion, PartIBaseFactor.shiftedFactor_def, RawStar.edgeSet_toSubgraph,
    Set.mem_range, Set.mem_sep_iff]; constructor
  · rintro ⟨s, a, k, rfl⟩; rw [shiftedStar_edge_eq]
    refine ⟨(mem_kvMinusAntipodal_edgeSet_iff B.g_pos _).mpr ⟨_, B.cycDiff a k,
      B.one_le_cycDiff a k, B.cycDiff_lt a k, rfl⟩,
      PartIBaseFactor.shiftVert s (B.edgeStart a k), (a, k), ?_, rfl⟩
    rw [shiftVert_mod_six, PartIBaseFactor.val_resClass]
  · rintro ⟨-, u, ⟨a, k⟩, hmod, rfl⟩; dsimp only at hmod; rw [PartIBaseFactor.val_resClass] at hmod
    have hu := u.isLt; have hu₀ := (B.edgeStart a k).isLt
    let s : Fin g := ⟨if (B.edgeStart a k).val / 6 ≤ u.val / 6 then
        u.val / 6 - (B.edgeStart a k).val / 6
      else u.val / 6 + g - (B.edgeStart a k).val / 6, by split_ifs <;> omega⟩
    have hshift : PartIBaseFactor.shiftVert s (B.edgeStart a k) = u := by
      ext; rw [PartIBaseFactor.val_shiftVert]; dsimp only [s]; split_ifs with hle
      · rw [show (B.edgeStart a k).val + 6 * (u.val / 6 - (B.edgeStart a k).val / 6) =
            u.val by omega, Nat.mod_eq_of_lt hu]
      · rw [show (B.edgeStart a k).val + 6 * (u.val / 6 + g - (B.edgeStart a k).val / 6) =
            u.val + 6 * g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    exact ⟨s, a, k, by rw [shiftedStar_edge_eq, hshift]⟩
end ShiftedBaseFactor
section BlueprintLifting
private abbrev LiftedIdx {g t : ℕ} (bp : AlmostFactorBlueprint g t) : Type :=
  (Fin bp.nPure × Fin 6) ⊕ ((Fin (t % 2) × Fin 6) ⊕ ((Fin bp.nPrime × Fin 6) ⊕ Fin t))
private abbrev PureEdge {g t : ℕ} (bp : AlmostFactorBlueprint g t) : Type :=
  (Fin bp.nPure × Fin 5) ⊕ (Fin (t % 2) × Fin 3)
private abbrev PrimeEdge {g t : ℕ} (bp : AlmostFactorBlueprint g t) : Type :=
  (Fin (t % 2) × Fin 2) ⊕ ((Fin bp.nPrime × Fin 5) ⊕ Fin (t - 1))
private def liftedIdxEquiv {g t : ℕ} (bp : AlmostFactorBlueprint g t) : Fin g ≃ LiftedIdx bp :=
  have h : bp.nPure * 6 + ((t % 2) * 6 + (bp.nPrime * 6 + t)) = g := by have := bp.card_eq; omega
  (finCongr h.symm).trans (finSumFinEquiv.symm.trans
    (Equiv.sumCongr finProdFinEquiv.symm (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finProdFinEquiv.symm (finSumFinEquiv.symm.trans
        (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl (Fin t))))))))
private def isoBaseIdx {t : ℕ} (p : Fin t × (Unit ⊕ Fin 5)) : Fin t :=
  match p.2 with
  | .inl () => ⟨0, by have := p.1.isLt; omega⟩
  | .inr k => if hr : p.1.val + 1 < t then ⟨p.1.val + 1, hr⟩
    else if t + k.val < 6 then ⟨0, by have := p.1.isLt; omega⟩
    else ⟨t + k.val - 5, by have := p.1.isLt; have := k.isLt; omega⟩
private def isoRemVal (t : ℕ) (p : Fin t × (Unit ⊕ Fin 5)) : ℕ :=
  match p.2 with
  | .inl () => p.1.val
  | .inr k => if p.1.val + 1 < t then (p.1.val + k.val + 1) % 6
    else if t + k.val < 6 then t + k.val else t + k.val - 6
private theorem isoRemVal_lt_six {t : ℕ} (ht : t < 6) (p : Fin t × (Unit ⊕ Fin 5)) :
    isoRemVal t p < 6 := by
  rcases p with ⟨r, ⟨⟩ | k⟩ <;> dsimp [isoRemVal]; · exact r.isLt.trans ht
  · have := r.isLt; have := k.isLt; split_ifs <;> omega
private theorem isoCoord_bijective {t : ℕ} (ht : t < 6) :
    Function.Bijective (fun p : Fin t × (Unit ⊕ Fin 5) ↦
      (isoBaseIdx p, (⟨isoRemVal t p, isoRemVal_lt_six ht p⟩ : Fin 6))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p₁ p₂ h ↦ ?_, by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]⟩
  dsimp only at h; rcases Prod.mk.inj h with ⟨h1, h2⟩
  have hp : (isoBaseIdx p₁, isoRemVal t p₁) = (isoBaseIdx p₂, isoRemVal t p₂) :=
    Prod.ext h1 (congrArg Fin.val h2)
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  clear h h1 h2 ht; revert p₁ p₂ hp
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private def liftedBaseVert {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    LiftedIdx bp × (Unit ⊕ Fin 5) → Fin g
  | (.inl (a, _), w) => (bp.pureStars a).vertex w
  | (.inr (.inl (m, _)), w) => (bp.mixedStars m).vertex w
  | (.inr (.inr (.inl (b, _))), w) => (bp.primeStars b).vertex w
  | (.inr (.inr (.inr r)), w) => bp.isoVerts (isoBaseIdx (r, w))
private def liftedRemVal {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    LiftedIdx bp × (Unit ⊕ Fin 5) → ℕ
  | (.inl (_, i), _) | (.inr (.inl (_, i)), .inl ()) | (.inr (.inr (.inl (_, i))), .inl ()) => i.val
  | (.inr (.inl (_, i)), .inr k) => if k.val < 3 then i.val else (i.val + (k.val - 2)) % 6
  | (.inr (.inr (.inl (_, i))), .inr k) => (i.val + k.val + 1) % 6
  | (.inr (.inr (.inr r)), w) => isoRemVal t (r, w)
private theorem liftedRemVal_lt_six {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (p : LiftedIdx bp × (Unit ⊕ Fin 5)) : liftedRemVal bp p < 6 := by
  rcases p with ⟨⟨_, i⟩ | ⟨_, i⟩ | ⟨_, i⟩ | r, ⟨⟩ | k⟩ <;> dsimp [liftedRemVal]
  all_goals try exact i.isLt
  · have := i.isLt; split_ifs <;> omega
  · exact Nat.mod_lt _ (by decide)
  all_goals exact isoRemVal_lt_six bp.t_lt_six _
private def liftedVertVal {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (p : LiftedIdx bp × (Unit ⊕ Fin 5)) : ℕ := 6 * (liftedBaseVert bp p).val + liftedRemVal bp p
private theorem liftedVertVal_lt {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (p : LiftedIdx bp × (Unit ⊕ Fin 5)) : liftedVertVal bp p < 6 * g := by
  have := (liftedBaseVert bp p).isLt; have := liftedRemVal_lt_six bp p; dsimp [liftedVertVal]; omega
private def liftedRawStar {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (idx : LiftedIdx bp) : RawStar (Fin (6 * g)) 5 where
  center := ⟨liftedVertVal bp (idx, .inl ()), liftedVertVal_lt bp (idx, .inl ())⟩
  leaves k := ⟨liftedVertVal bp (idx, .inr k), liftedVertVal_lt bp (idx, .inr k)⟩
private theorem fin6_add_mod_inj {i₁ i₂ : Fin 6} {s : ℕ} (hs : s < 6)
    (h : (i₁.val + s) % 6 = (i₂.val + s) % 6) : i₁ = i₂ := by
  rw [add_mod_of_lt_two_mul i₁.isLt hs, add_mod_of_lt_two_mul i₂.isLt hs] at h
  have := i₁.isLt; have := i₂.isLt; split_ifs at h <;> exact Fin.ext (by omega)
private theorem liftedRawStar_bijective {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    Function.Bijective (fun p : LiftedIdx bp × _ ↦ (liftedRawStar bp p.1).vertex p.2) := by
  have hcard : Fintype.card (LiftedIdx bp × (Unit ⊕ Fin 5)) = Fintype.card (Fin (6 * g)) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := bp.card_eq; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p₁ p₂ hp ↦ ?_, hcard⟩
  have hv : liftedVertVal bp p₁ = liftedVertVal bp p₂ := by
    have h := congrArg Fin.val hp
    rcases p₁ with ⟨_, ⟨⟩ | _⟩ <;> rcases p₂ with ⟨_, ⟨⟩ | _⟩ <;> simpa [liftedRawStar] using h
  have hr₁ := liftedRemVal_lt_six bp p₁; have hr₂ := liftedRemVal_lt_six bp p₂
  dsimp [liftedVertVal] at hv; have hrem : liftedRemVal bp p₁ = liftedRemVal bp p₂ := by omega
  have hbase : liftedBaseVert bp p₁ = liftedBaseVert bp p₂ := Fin.ext (by omega)
  let tag : LiftedIdx bp × (Unit ⊕ Fin 5) → (Fin bp.nPure × (Unit ⊕ Fin 5)) ⊕
      ((Fin (t % 2) × (Unit ⊕ Fin 5)) ⊕ ((Fin bp.nPrime × (Unit ⊕ Fin 5)) ⊕ Fin t))
    | (.inl (a, _), w) => .inl (a, w)
    | (.inr (.inl (m, _)), w) => .inr (.inl (m, w))
    | (.inr (.inr (.inl (b, _))), w) => .inr (.inr (.inl (b, w)))
    | (.inr (.inr (.inr r)), w) => .inr (.inr (.inr (isoBaseIdx (r, w))))
  have htag_eval : ∀ p, Sum.elim (fun q : Fin bp.nPure × _ ↦ (bp.pureStars q.1).vertex q.2)
      (Sum.elim (fun q : Fin (t % 2) × _ ↦ (bp.mixedStars q.1).vertex q.2)
        (Sum.elim (fun q : Fin bp.nPrime × _ ↦ (bp.primeStars q.1).vertex q.2) bp.isoVerts))
      (tag p) = liftedBaseVert bp p := by rintro ⟨⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _, _⟩ <;> rfl
  have htag := bp.vertex_injective ((htag_eval p₁).trans (hbase.trans (htag_eval p₂).symm))
  rcases p₁ with ⟨⟨a₁, i₁⟩ | ⟨m₁, i₁⟩ | ⟨b₁, i₁⟩ | r₁, w₁⟩ <;>
    rcases p₂ with ⟨⟨a₂, i₂⟩ | ⟨m₂, i₂⟩ | ⟨b₂, i₂⟩ | r₂, w₂⟩ <;>
    dsimp only [tag] at htag <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at htag
  · rcases htag with ⟨rfl, rfl⟩; exact Prod.ext (congrArg Sum.inl (Prod.ext rfl (Fin.ext hrem))) rfl
  · rcases htag with ⟨rfl, rfl⟩
    have hi : i₁ = i₂ := by
      rcases w₁ with ⟨⟩ | k; · exact Fin.ext hrem
      dsimp only [liftedRemVal] at hrem; split_ifs at hrem; · exact Fin.ext hrem
      exact fin6_add_mod_inj (by have := k.isLt; omega) hrem
    exact Prod.ext (congrArg (Sum.inr ∘ Sum.inl) (Prod.ext rfl hi)) rfl
  · rcases htag with ⟨rfl, rfl⟩
    have hi : i₁ = i₂ := by
      rcases w₁ with ⟨⟩ | k; · exact Fin.ext hrem
      dsimp only [liftedRemVal] at hrem; rw [Nat.add_assoc, Nat.add_assoc] at hrem
      exact fin6_add_mod_inj (by have := k.isLt; omega) hrem
    exact Prod.ext (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext rfl hi)) rfl
  · rcases Prod.mk.inj ((isoCoord_bijective bp.t_lt_six).1
      (a₁ := (r₁, w₁)) (a₂ := (r₂, w₂)) (Prod.ext htag (Fin.ext hrem))) with ⟨rfl, rfl⟩; rfl
private theorem liftedCenter_lt_leaf {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (idx : LiftedIdx bp) (k : Fin 5) :
    liftedVertVal bp (idx, .inl ()) < liftedVertVal bp (idx, .inr k) := by
  rcases idx with ⟨a, i⟩ | ⟨m, i⟩ | ⟨b, i⟩ | r
  · have : ((bp.pureStars a).center).val < _ := bp.pure_center_lt a k
    simp only [liftedVertVal, liftedBaseVert, liftedRemVal, RawStar.vertex_inl,
      RawStar.vertex_inr]; omega
  · have : ((bp.mixedStars m).center).val < _ := bp.mixed_center_lt m k; have := i.isLt
    simp only [liftedVertVal, liftedBaseVert, liftedRemVal, RawStar.vertex_inl,
      RawStar.vertex_inr]; split_ifs <;> omega
  · have : ((bp.primeStars b).center).val < _ := bp.prime_center_lt b k; have := i.isLt
    simp only [liftedVertVal, liftedBaseVert, liftedRemVal, RawStar.vertex_inl,
      RawStar.vertex_inr]; omega
  · have := r.isLt; have := k.isLt; have := bp.t_lt_six
    simp only [liftedVertVal, liftedBaseVert, liftedRemVal, isoBaseIdx, isoRemVal]
    split_ifs with hr hk
    · have : (bp.isoVerts ⟨0, by omega⟩).val < (bp.isoVerts ⟨r.val + 1, hr⟩).val :=
        bp.iso_strictMono (by change (0 : ℕ) < r.val + 1; omega)
      omega
    · omega
    · have : (bp.isoVerts ⟨0, by omega⟩).val < (bp.isoVerts ⟨t + k.val - 5, by omega⟩).val :=
        bp.iso_strictMono (by change (0 : ℕ) < t + k.val - 5; omega)
      omega
private def liftedCycDiff {g t : ℕ} (bp : AlmostFactorBlueprint g t) (idx : LiftedIdx bp)
    (k : Fin 5) : ℕ := liftedVertVal bp (idx, .inr k) - liftedVertVal bp (idx, .inl ())
private theorem liftedCenter_mod_six {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (idx : LiftedIdx bp) : liftedVertVal bp (idx, .inl ()) % 6 = match idx with
      | .inl (_, i) | .inr (.inl (_, i)) | .inr (.inr (.inl (_, i))) => i.val
      | .inr (.inr (.inr r)) => r.val := by
  have := liftedRemVal_lt_six bp (idx, .inl ())
  rcases idx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;>
    (dsimp [liftedVertVal, liftedRemVal, isoRemVal] at this ⊢; omega)
private def shiftSixDiff (c d j : ℕ) : ℕ := 6 * (if c + j + 1 < 6 then d else d - 1) + (j + 1)
private theorem lift_prime_diff {c₀ l c j : ℕ} (hlt : c₀ < l) (hc : c < 6) (hj : j < 5) :
    6 * l + (c + (j + 1)) % 6 - (6 * c₀ + c) = shiftSixDiff c (l - c₀) j := by
  rw [add_mod_of_lt_two_mul hc (by omega), show c + (j + 1) = c + j + 1 by omega]
  dsimp [shiftSixDiff]; split_ifs <;> omega
private def blueprintPrimeDiff {g t : ℕ} (bp : AlmostFactorBlueprint g t) : PrimeEdge bp → ℕ :=
  Sum.elim (fun p : Fin (t % 2) × Fin 2 ↦
    ((bp.mixedStars p.1).leaves ⟨p.2.val + 3, by have := p.2.isLt; omega⟩).val -
      ((bp.mixedStars p.1).center).val)
    (Sum.elim (fun p : Fin bp.nPrime × Fin 5 ↦
      ((bp.primeStars p.1).leaves p.2).val - ((bp.primeStars p.1).center).val)
      (fun r : Fin (t - 1) ↦ (bp.isoVerts ⟨r.val + 1, by have := r.isLt; omega⟩).val -
        (bp.isoVerts ⟨0, by have := r.isLt; omega⟩).val))
/-- Number of rows in the Part I subarray `T¹` for residue class `V_i` (`i : Fin 6`). -/
def AlmostFactorBlueprint.t1RowCount {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6) : ℕ :=
  bp.nPrime + (if i.val < t then 1 else 0) + t % 2
theorem AlmostFactorBlueprint.t1RowCount_def {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) : bp.t1RowCount i = bp.nPrime + (if i.val < t then 1 else 0) + t % 2 := by rfl
private def t1Source {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (row : Fin (bp.t1RowCount i)) (j : Fin 5) : Option (LiftedIdx bp × Fin 5) :=
  if hb : row.val < bp.nPrime then some (.inr (.inr (.inl (⟨row.val, hb⟩, i))), j)
  else if hfull : row.val < bp.nPrime + (if i.val < t then 1 else 0) then
    some (.inr (.inr (.inr ⟨i.val, by
      by_contra hni; simp only [hni, ↓reduceIte, Nat.add_zero] at hfull; exact hb hfull⟩)), j)
  else if hj : j.val < 2 then
    have hm : 0 < t % 2 := by
      have hlt : row.val < bp.nPrime + (if i.val < t then 1 else 0) + t % 2 := row.isLt; omega
    some (.inr (.inl (⟨0, hm⟩, i)), ⟨j.val + 3, by omega⟩)
  else none
/-- Explicit `T¹` subarray recording non-`0 (mod 6)` differences covered on `V_i`. -/
def AlmostFactorBlueprint.partI_t1Rows {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (row : Fin (bp.t1RowCount i)) (j : Fin 5) : Option ℕ :=
  (t1Source bp i row j).map (fun p ↦ liftedCycDiff bp p.1 p.2)
private def rowOfCode {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6) :
    PrimeEdge bp ⊕ Unit → ℕ
  | .inl (.inr (.inl (b, _))) => b.val
  | .inl (.inr (.inr _)) | .inr () => bp.nPrime
  | .inl (.inl _) => bp.nPrime + (if i.val < t then 1 else 0)
private def evalT1Code {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6) (j : Fin 5) :
    PrimeEdge bp ⊕ Unit → ℕ
  | .inr () => j.val + 1
  | .inl x => shiftSixDiff i.val (blueprintPrimeDiff bp x) j.val
private theorem evalT1Code_mod_six {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (j : Fin 5) (c : PrimeEdge bp ⊕ Unit) : evalT1Code bp i j c % 6 = j.val + 1 := by
  have := j.isLt; cases c <;> dsimp [evalT1Code, shiftSixDiff] <;> omega
private theorem t1Source_spec {g t : ℕ} (bp : AlmostFactorBlueprint g t) {i : Fin 6}
    {a : Fin (bp.t1RowCount i)} {j : Fin 5} {p : LiftedIdx bp × Fin 5}
    (hs : t1Source bp i a j = some p) : liftedVertVal bp (p.1, .inl ()) % 6 = i.val ∧
      ∃ c : PrimeEdge bp ⊕ Unit, rowOfCode bp i c = a.val ∧
        liftedCycDiff bp p.1 p.2 = evalT1Code bp i j c ∧
        evalT1Code bp i j c < 3 * g ∧ (c = .inr () → i.val + j.val + 1 < 6) := by
  have ha_lt : a.val < bp.nPrime + (if i.val < t then 1 else 0) + t % 2 := a.isLt
  have hi := i.isLt; have hj := j.isLt; have hg12 := bp.twelve_le_g; have ht6 := bp.t_lt_six
  dsimp [t1Source] at hs; by_cases hb : a.val < bp.nPrime
  · simp only [hb, ↓reduceDIte, Option.some.injEq] at hs; subst hs
    refine ⟨liftedCenter_mod_six bp _, .inl (.inr (.inl (⟨a.val, hb⟩, j))), rfl, ?_, ?_,
      fun h ↦ nomatch h⟩
    · simp only [liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal, RawStar.vertex_inl,
        RawStar.vertex_inr, evalT1Code, blueprintPrimeDiff, Sum.elim_inr, Sum.elim_inl]
      rw [Nat.add_assoc i.val]; exact lift_prime_diff (bp.prime_center_lt _ j) hi hj
    · have := bp.prime_lift_lt ⟨a.val, hb⟩ j
      dsimp [evalT1Code, shiftSixDiff, blueprintPrimeDiff]; split_ifs <;> omega
  · by_cases hf : a.val < bp.nPrime + (if i.val < t then 1 else 0)
    · have hit : i.val < t := by
        by_contra hni; simp only [hni, ↓reduceIte, Nat.add_zero] at hf; exact hb hf
      have ha_eq : bp.nPrime = a.val := by simp only [hit, ↓reduceIte] at hf; omega
      simp only [hb, hf, ↓reduceDIte, Option.some.injEq] at hs; subst hs
      refine ⟨liftedCenter_mod_six bp _, ?_⟩; by_cases hi1 : i.val + 1 < t
      · refine ⟨.inl (.inr (.inr ⟨i.val, by omega⟩)), ha_eq, ?_, ?_, fun h ↦ nomatch h⟩
        · simp only [liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal, isoBaseIdx,
            isoRemVal, hi1, ↓reduceDIte, ↓reduceIte, evalT1Code, blueprintPrimeDiff, Sum.elim_inr]
          rw [Nat.add_assoc i.val]
          exact lift_prime_diff (bp.iso_strictMono (by change (0 : ℕ) < i.val + 1; omega)) hi hj
        · have hll := bp.little_lift_lt ⟨i.val, by omega⟩
          dsimp [evalT1Code, shiftSixDiff, blueprintPrimeDiff] at hll ⊢; split_ifs <;> omega
      · by_cases hk : t + j.val < 6
        · refine ⟨.inr (), ha_eq, ?_, by dsimp [evalT1Code]; omega, fun _ ↦ by omega⟩
          simp only [liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal, isoBaseIdx,
            isoRemVal, hi1, hk, ↓reduceDIte, ↓reduceIte, evalT1Code]; omega
        · refine ⟨.inl (.inr (.inr ⟨t + j.val - 6, by omega⟩)), ha_eq, ?_, ?_, fun h ↦ nomatch h⟩
          · have hd := (bp.prime_diff_range (.inr (.inr ⟨t + j.val - 6, by omega⟩))).1
            have hnot6 : ¬ (i.val + j.val + 1 < 6) := by omega
            have heq : (⟨t + j.val - 5, by omega⟩ : Fin t) = ⟨t + j.val - 6 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal, isoBaseIdx,
              isoRemVal, hi1, hk, hnot6, ↓reduceDIte, ↓reduceIte, evalT1Code, shiftSixDiff,
              blueprintPrimeDiff, Sum.elim_inr] at hd ⊢; rw [heq]; omega
          · have hll := bp.little_lift_lt ⟨t + j.val - 6, by omega⟩
            dsimp [evalT1Code, shiftSixDiff, blueprintPrimeDiff] at hll ⊢; split_ifs <;> omega
    · by_cases hj2 : j.val < 2
      · simp only [hb, hf, hj2, ↓reduceDIte, Option.some.injEq] at hs; subst hs
        have hm : 0 < t % 2 := by omega
        refine ⟨liftedCenter_mod_six bp _, .inl (.inl (⟨0, hm⟩, ⟨j.val, hj2⟩)),
          by dsimp [rowOfCode]; omega, ?_, ?_, fun h ↦ nomatch h⟩
        · have h3 : ¬ (j.val + 3 < 3) := by omega
          simp only [liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal, RawStar.vertex_inl,
            RawStar.vertex_inr, h3, ↓reduceIte, evalT1Code, blueprintPrimeDiff, Sum.elim_inl]
          rw [show j.val + 3 - 2 = j.val + 1 by omega]
          exact lift_prime_diff (bp.mixed_center_lt _ _) hi hj
        · have hrng := bp.prime_diff_range (.inl (⟨0, hm⟩, ⟨j.val, hj2⟩))
          dsimp [Sum.elim_inl, evalT1Code, shiftSixDiff, blueprintPrimeDiff] at hrng ⊢
          split_ifs <;> omega
      · simp only [hb, hf, hj2, ↓reduceDIte, reduceCtorEq] at hs
/-- Every filled cell in column `j` of `bp.partI_t1Rows i` has residue `j.val + 1 (mod 6)`. -/
theorem AlmostFactorBlueprint.partI_t1Rows_mod_six {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (row : Fin (bp.t1RowCount i)) (j : Fin 5) (d : ℕ)
    (hd : bp.partI_t1Rows i row j = some d) : d % 6 = j.val + 1 := by
  obtain ⟨p, hs, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨-, c, -, heq, -, -⟩ := t1Source_spec bp hs; rw [heq, evalT1Code_mod_six]
/-- Filled cells of `bp.partI_t1Rows i` are pairwise distinct (`BalancedStarArray.t1_injective`). -/
theorem AlmostFactorBlueprint.partI_t1Rows_injective {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (a₁ : Fin (bp.t1RowCount i)) (j₁ : Fin 5) (a₂ : Fin (bp.t1RowCount i))
    (j₂ : Fin 5) (d : ℕ) (h₁ : bp.partI_t1Rows i a₁ j₁ = some d)
    (h₂ : bp.partI_t1Rows i a₂ j₂ = some d) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hj_eq : j₁ = j₂ := Fin.ext (by
    have := bp.partI_t1Rows_mod_six i a₁ j₁ d h₁
    have := bp.partI_t1Rows_mod_six i a₂ j₂ d h₂; omega)
  subst hj_eq; refine ⟨?_, rfl⟩
  obtain ⟨p₁, hs₁, hp₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨p₂, hs₂, hp₂⟩ := Option.map_eq_some_iff.mp h₂
  obtain ⟨-, c₁, hr₁, hd₁, -, hlt₁⟩ := t1Source_spec bp hs₁
  obtain ⟨-, c₂, hr₂, hd₂, -, hlt₂⟩ := t1Source_spec bp hs₂
  have heval : evalT1Code bp i j₁ c₁ = evalT1Code bp i j₁ c₂ :=
    hd₁.symm.trans (hp₁.trans (hp₂.symm.trans hd₂))
  have hc_eq : c₁ = c₂ := by
    rcases c₁ with x₁ | ⟨⟩ <;> rcases c₂ with x₂ | ⟨⟩
    · dsimp only [evalT1Code, shiftSixDiff] at heval
      have hx₁ : 1 ≤ blueprintPrimeDiff bp x₁ := (bp.prime_diff_range x₁).1
      have hx₂ : 1 ≤ blueprintPrimeDiff bp x₂ := (bp.prime_diff_range x₂).1
      have hbp : blueprintPrimeDiff bp x₁ = blueprintPrimeDiff bp x₂ := by
        split_ifs at heval <;> omega
      exact congrArg Sum.inl (bp.prime_diff_injective hbp)
    · exfalso; dsimp only [evalT1Code, shiftSixDiff] at heval
      simp only [hlt₂ rfl, ↓reduceIte] at heval
      have : 1 ≤ blueprintPrimeDiff bp x₁ := (bp.prime_diff_range x₁).1; omega
    · exfalso; dsimp only [evalT1Code, shiftSixDiff] at heval
      simp only [hlt₁ rfl, ↓reduceIte] at heval
      have : 1 ≤ blueprintPrimeDiff bp x₂ := (bp.prime_diff_range x₂).1; omega
    · rfl
  exact Fin.ext (hr₁.symm.trans ((congrArg (rowOfCode bp i) hc_eq).trans hr₂))
private def fromPureEdge {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    Fin 6 × PureEdge bp → LiftedIdx bp × Fin 5
  | (i, .inl (a, k)) => (.inl (a, i), k)
  | (i, .inr (m, k)) => (.inr (.inl (m, i)), ⟨k.val, by have := k.isLt; omega⟩)
private def blueprintPureDiff {g t : ℕ} (bp : AlmostFactorBlueprint g t) : PureEdge bp → ℕ :=
  Sum.elim (fun r : Fin bp.nPure × Fin 5 ↦
    ((bp.pureStars r.1).leaves r.2).val - ((bp.pureStars r.1).center).val)
    (fun r : Fin (t % 2) × Fin 3 ↦
      ((bp.mixedStars r.1).leaves ⟨r.2.val, by have := r.2.isLt; omega⟩).val -
        ((bp.mixedStars r.1).center).val)
private theorem fromPureEdge_spec {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (q : Fin 6 × PureEdge bp) :
    liftedVertVal bp ((fromPureEdge bp q).1, .inl ()) % 6 = q.1.val ∧
    liftedCycDiff bp (fromPureEdge bp q).1 (fromPureEdge bp q).2 =
      6 * blueprintPureDiff bp q.2 := by
  rcases q with ⟨i, ⟨a, k⟩ | ⟨m, k⟩⟩
  · have : ((bp.pureStars a).center).val < _ := bp.pure_center_lt a k
    refine ⟨liftedCenter_mod_six bp _, ?_⟩; simp only [fromPureEdge, blueprintPureDiff,
      Sum.elim_inl, liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal,
      RawStar.vertex_inl, RawStar.vertex_inr]; omega
  · have : ((bp.mixedStars m).center).val < _ :=
      bp.mixed_center_lt m ⟨k.val, by have := k.isLt; omega⟩
    refine ⟨liftedCenter_mod_six bp _, ?_⟩; simp only [fromPureEdge, blueprintPureDiff,
      Sum.elim_inr, liftedCycDiff, liftedVertVal, liftedBaseVert, liftedRemVal,
      RawStar.vertex_inl, RawStar.vertex_inr, k.isLt, ↓reduceIte]; omega
private theorem classify_liftedEdge {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (p : LiftedIdx bp × Fin 5) : (∃ q : Fin 6 × PureEdge bp, fromPureEdge bp q = p) ∨
      ∃ (i : Fin 6) (a : Fin (bp.t1RowCount i)) (j : Fin 5), t1Source bp i a j = some p := by
  rcases p with ⟨⟨a, i⟩ | ⟨m, i⟩ | ⟨b, i⟩ | r, k⟩
  · exact Or.inl ⟨(i, .inl (a, k)), rfl⟩
  · by_cases hk : k.val < 3
    · exact Or.inl ⟨(i, .inr (m, ⟨k.val, hk⟩)), Prod.ext rfl (Fin.ext rfl)⟩
    · have hk5 := k.isLt; have hj2 : k.val - 3 < 2 := by omega
      have hb : ¬ bp.nPrime + (if i.val < t then 1 else 0) < bp.nPrime := by omega
      have hf : ¬ bp.nPrime + (if i.val < t then 1 else 0) <
          bp.nPrime + (if i.val < t then 1 else 0) := by omega
      have hm0 : (⟨0, by have := m.isLt; omega⟩ : Fin (t % 2)) = m :=
        Fin.ext (by have := m.isLt; omega)
      have hk_eq : (⟨k.val - 3 + 3, by omega⟩ : Fin 5) = k := Fin.ext (by dsimp; omega)
      refine Or.inr ⟨i, ⟨bp.nPrime + (if i.val < t then 1 else 0), by
        rw [AlmostFactorBlueprint.t1RowCount_def]; have := m.isLt; omega⟩, ⟨k.val - 3, by omega⟩,
        by unfold t1Source; simp only [hb, hf, hj2, ↓reduceDIte, hm0, hk_eq]⟩
  · refine Or.inr ⟨i, ⟨b.val, by rw [AlmostFactorBlueprint.t1RowCount_def]; have := b.isLt; omega⟩,
      k, by unfold t1Source; simp only [b.isLt, ↓reduceDIte]⟩
  · let i : Fin 6 := ⟨r.val, by have := r.isLt; have := bp.t_lt_six; omega⟩
    have hb : ¬ bp.nPrime < bp.nPrime := Nat.lt_irrefl _
    have hf : bp.nPrime < bp.nPrime + (if i.val < t then 1 else 0) := by
      simp only [i, r.isLt, ↓reduceIte]; omega
    refine Or.inr ⟨i, ⟨bp.nPrime, by rw [AlmostFactorBlueprint.t1RowCount_def]; omega⟩, k,
      by unfold t1Source; simp only [hb, hf, ↓reduceDIte]; rfl⟩
private theorem liftedCycDiff_bounds {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (idx : LiftedIdx bp) (k : Fin 5) :
    1 ≤ liftedCycDiff bp idx k ∧ liftedCycDiff bp idx k < 3 * g := by
  have hlt := liftedCenter_lt_leaf bp idx k; refine ⟨by dsimp [liftedCycDiff]; omega, ?_⟩
  rcases classify_liftedEdge bp (idx, k) with ⟨q, hq⟩ | ⟨i, a, j, hs⟩
  · have hd := (fromPureEdge_spec bp q).2; rw [hq] at hd; dsimp only at hd; rw [hd]
    have hrng : 1 ≤ blueprintPureDiff bp q.2 ∧ blueprintPureDiff bp q.2 ≤ (g - 1) / 2 :=
      bp.pure_diff_range q.2
    have := bp.twelve_le_g; omega
  · obtain ⟨-, c, -, heq, hlt3, -⟩ := t1Source_spec bp hs; rw [heq]; exact hlt3
private theorem lifted_injective_res_diff {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    Function.Injective (fun p : LiftedIdx bp × Fin 5 ↦
      (liftedVertVal bp (p.1, .inl ()) % 6, liftedCycDiff bp p.1 p.2)) := by
  intro p₁ p₂ heq; rcases Prod.mk.inj heq with ⟨hres, hdiff⟩
  rcases classify_liftedEdge bp p₁ with ⟨q₁, rfl⟩ | ⟨i₁, a₁, j₁, hs₁⟩ <;>
    rcases classify_liftedEdge bp p₂ with ⟨q₂, rfl⟩ | ⟨i₂, a₂, j₂, hs₂⟩
  · obtain ⟨hr₁, hd₁⟩ := fromPureEdge_spec bp q₁; obtain ⟨hr₂, hd₂⟩ := fromPureEdge_spec bp q₂
    have hq₁ : q₁.1 = q₂.1 := Fin.ext (hr₁.symm.trans (hres.trans hr₂))
    have hbp : blueprintPureDiff bp q₁.2 = blueprintPureDiff bp q₂.2 := by
      rw [hd₁, hd₂] at hdiff; omega
    exact congrArg (fromPureEdge bp) (Prod.ext hq₁ (bp.pure_diff_injective hbp))
  · exfalso; obtain ⟨-, hd₁⟩ := fromPureEdge_spec bp q₁
    obtain ⟨-, c₂, -, hd₂, -, -⟩ := t1Source_spec bp hs₂
    have := evalT1Code_mod_six bp i₂ j₂ c₂; have := j₂.isLt; rw [hd₁, hd₂] at hdiff; omega
  · exfalso; obtain ⟨-, hd₂⟩ := fromPureEdge_spec bp q₂
    obtain ⟨-, c₁, -, hd₁, -, -⟩ := t1Source_spec bp hs₁
    have := evalT1Code_mod_six bp i₁ j₁ c₁; have := j₁.isLt; rw [hd₁, hd₂] at hdiff; omega
  · obtain rfl : i₁ = i₂ :=
      Fin.ext ((t1Source_spec bp hs₁).1.symm.trans (hres.trans (t1Source_spec bp hs₂).1))
    have ht₁ : bp.partI_t1Rows i₁ a₁ j₁ = some (liftedCycDiff bp p₂.1 p₂.2) := by
      rw [← hdiff]; exact Option.map_eq_some_iff.mpr ⟨p₁, hs₁, rfl⟩
    have ht₂ : bp.partI_t1Rows i₁ a₂ j₂ = some (liftedCycDiff bp p₂.1 p₂.2) :=
      Option.map_eq_some_iff.mpr ⟨p₂, hs₂, rfl⟩
    obtain ⟨rfl, rfl⟩ := bp.partI_t1Rows_injective i₁ a₁ j₁ a₂ j₂ _ ht₁ ht₂
    exact Option.some.inj (hs₁.symm.trans hs₂)
/-- Parametric Section 4 lifting of `bp : AlmostFactorBlueprint g t` to `PartIBaseFactor g`. -/
def AlmostFactorBlueprint.toPartIBaseFactor {g t : ℕ}
    (bp : AlmostFactorBlueprint g t) : PartIBaseFactor g where
  g_pos := by have := bp.twelve_le_g; omega
  baseStars a := liftedRawStar bp (liftedIdxEquiv bp a)
  bijective_vertex :=
    (liftedRawStar_bijective bp).comp (Equiv.prodCongr (liftedIdxEquiv bp) (Equiv.refl _)).bijective
  edgeStart a _ := (liftedRawStar bp (liftedIdxEquiv bp a)).center
  cycDiff a k := liftedCycDiff bp (liftedIdxEquiv bp a) k
  one_le_cycDiff a k := (liftedCycDiff_bounds bp (liftedIdxEquiv bp a) k).1
  cycDiff_lt a k := (liftedCycDiff_bounds bp (liftedIdxEquiv bp a) k).2
  edge_eq a k := by
    let idx := liftedIdxEquiv bp a
    have hlt := liftedCenter_lt_leaf bp idx k; have hl := liftedVertVal_lt bp (idx, .inr k)
    congr 2; ext; change _ = (liftedVertVal bp (idx, .inl ()) +
      (liftedVertVal bp (idx, .inr k) - liftedVertVal bp (idx, .inl ()))) % (6 * g)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), Nat.mod_eq_of_lt hl]; rfl
  injective_res_diff := by
    intro p₁ p₂ h; rcases Prod.mk.inj h with ⟨hres, hdiff⟩
    rcases Prod.mk.inj (lifted_injective_res_diff bp
      (a₁ := (liftedIdxEquiv bp p₁.1, p₁.2)) (a₂ := (liftedIdxEquiv bp p₂.1, p₂.2))
      (Prod.ext (congrArg Fin.val hres) hdiff)) with ⟨hidx, hk⟩
    exact Prod.ext ((liftedIdxEquiv bp).injective hidx) hk
  covers_mul_six := by
    intro i d hd1 hd2 hd6; obtain ⟨e, hq_diff⟩ :=
      bp.exists_pure_diff (d := d / 6) (by omega) (by have := bp.twelve_le_g; omega)
    let p := fromPureEdge bp (i, e); obtain ⟨hres, hdiff⟩ := fromPureEdge_spec bp (i, e)
    refine ⟨((liftedIdxEquiv bp).symm p.1, p.2), ?_, ?_⟩
    · change liftedVertVal bp (liftedIdxEquiv bp _, .inl ()) % 6 = i.val
      rwa [Equiv.apply_symm_apply]
    · change liftedCycDiff bp (liftedIdxEquiv bp _) p.2 = d
      rw [Equiv.apply_symm_apply, hdiff]; change 6 * Sum.elim _ _ e = d; rw [hq_diff]; omega
/-- Every filled entry `d` of `bp.partI_t1Rows i` satisfies `1 ≤ d ≤ (6 * g - 2) / 2`. -/
theorem AlmostFactorBlueprint.partI_t1Rows_bounds {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (row : Fin (bp.t1RowCount i)) (j : Fin 5) (d : ℕ)
    (hd : bp.partI_t1Rows i row j = some d) : 1 ≤ d ∧ d ≤ (6 * g - 2) / 2 := by
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp hd
  have := liftedCycDiff_bounds bp p.1 p.2; have := bp.twelve_le_g; omega
private theorem partI_t1Rows_isSome_iff {g t : ℕ} (bp : AlmostFactorBlueprint g t) (i : Fin 6)
    (a : Fin (bp.t1RowCount i)) (j : Fin 5) : (bp.partI_t1Rows i a j).isSome = true ↔
      a.val < bp.nPrime + (if i.val < t then 1 else 0) ∨ j.val < 2 := by
  rw [AlmostFactorBlueprint.partI_t1Rows, Option.isSome_map]; dsimp [t1Source]
  by_cases hb : a.val < bp.nPrime
  · simp only [hb, ↓reduceDIte]; exact ⟨fun _ ↦ Or.inl (by omega), fun _ ↦ rfl⟩
  · by_cases hf : a.val < bp.nPrime + (if i.val < t then 1 else 0)
    · simp [hb, hf]
    · by_cases hj2 : j.val < 2 <;> simp [hb, hf, hj2]
/-- Empty-cell shape of `bp.partI_t1Rows i`, matching `BalancedStarArray.t1_shape`. -/
theorem AlmostFactorBlueprint.partI_t1Rows_shape {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) : (((6 * g - 2) / 2) % 6 = 5 ∧ ∀ a j, (bp.partI_t1Rows i a j).isSome = true) ∨
      (((6 * g - 2) / 2) % 6 < 5 ∧ ∃ a₀ : Fin (bp.t1RowCount i),
        (∀ j : Fin 5, ((bp.partI_t1Rows i a₀ j).isSome = true ↔ j.val < ((6 * g - 2) / 2) % 6)) ∧
        ∀ a : Fin (bp.t1RowCount i), a ≠ a₀ → ∀ j : Fin 5,
          (bp.partI_t1Rows i a j).isSome = true) := by
  have := bp.twelve_le_g; have := bp.g_mod_six; by_cases hpar : t % 2 = 0
  · left; refine ⟨by omega, fun a j ↦ (partI_t1Rows_isSome_iff bp i a j).mpr (Or.inl ?_)⟩
    have ha : a.val < bp.nPrime + (if i.val < t then 1 else 0) + t % 2 := a.isLt; omega
  · right; have hrem_val : ((6 * g - 2) / 2) % 6 = 2 := by omega
    rw [hrem_val]; refine ⟨by decide, ⟨bp.nPrime + (if i.val < t then 1 else 0), by
      rw [AlmostFactorBlueprint.t1RowCount_def]; omega⟩, fun j ↦ ?_, fun a hne j ↦ ?_⟩
    · rw [partI_t1Rows_isSome_iff]; dsimp only; omega
    · rw [partI_t1Rows_isSome_iff]; left
      have ha : a.val < bp.nPrime + (if i.val < t then 1 else 0) + t % 2 := a.isLt
      have : a.val ≠ bp.nPrime + (if i.val < t then 1 else 0) := fun h ↦ hne (Fin.ext h); omega
/-- Column-by-column characterization of non-`0 (mod 6)` cyclic differences covered on `V_i`. -/
theorem AlmostFactorBlueprint.partI_nonMulSix_iff {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (j : Fin 5) (d : ℕ) :
    (∃ a : Fin (bp.t1RowCount i), bp.partI_t1Rows i a j = some d) ↔ (d % 6 = j.val + 1 ∧
      ∃ p : Fin g × Fin 5,
        bp.toPartIBaseFactor.resClass p.1 p.2 = i ∧ bp.toPartIBaseFactor.cycDiff p.1 p.2 = d) := by
  constructor
  · rintro ⟨a, ha⟩; obtain ⟨q, hs, hd_eq⟩ := Option.map_eq_some_iff.mp ha
    refine ⟨bp.partI_t1Rows_mod_six i a j d ha, ((liftedIdxEquiv bp).symm q.1, q.2), ?_, ?_⟩
    · ext; rw [PartIBaseFactor.val_resClass]
      change liftedVertVal bp (liftedIdxEquiv bp _, .inl ()) % 6 = i.val
      rw [Equiv.apply_symm_apply]; exact (t1Source_spec bp hs).1
    · change liftedCycDiff bp (liftedIdxEquiv bp _) q.2 = d
      rw [Equiv.apply_symm_apply]; exact hd_eq
  · rintro ⟨hd_mod, ⟨a₀, k⟩, hres, rfl⟩
    change liftedCycDiff bp (liftedIdxEquiv bp a₀) k % 6 = j.val + 1 at hd_mod
    rcases classify_liftedEdge bp (liftedIdxEquiv bp a₀, k) with ⟨q, hq⟩ | ⟨i', a, j', hs⟩
    · exfalso; have hd := (fromPureEdge_spec bp q).2
      rw [hq] at hd; dsimp only at hd; have := j.isLt; omega
    · obtain rfl : i' = i := by
        have hv := congrArg Fin.val hres; rw [PartIBaseFactor.val_resClass] at hv
        exact Fin.ext ((t1Source_spec bp hs).1.symm.trans hv)
      have ht : bp.partI_t1Rows i' a j' = some (liftedCycDiff bp (liftedIdxEquiv bp a₀) k) :=
        Option.map_eq_some_iff.mpr ⟨_, hs, rfl⟩
      obtain rfl : j' = j := Fin.ext (by have := bp.partI_t1Rows_mod_six i' a j' _ ht; omega)
      exact ⟨a, ht⟩
/-- Characterization of all non-`0 (mod 6)` differences in `bp.partI_t1Rows i`. -/
theorem AlmostFactorBlueprint.partI_t1Rows_iff {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (d : ℕ) : (∃ a j, bp.partI_t1Rows i a j = some d) ↔ (d % 6 ≠ 0 ∧
      ∃ p : Fin g × Fin 5,
        bp.toPartIBaseFactor.resClass p.1 p.2 = i ∧ bp.toPartIBaseFactor.cycDiff p.1 p.2 = d) := by
  constructor
  · rintro ⟨a, j, ha⟩; obtain ⟨hmod, hp⟩ := (bp.partI_nonMulSix_iff i j d).mp ⟨a, ha⟩
    exact ⟨by have := j.isLt; omega, hp⟩
  · rintro ⟨hnz, hp⟩; let j : Fin 5 := ⟨d % 6 - 1, by omega⟩
    obtain ⟨a, ha⟩ := (bp.partI_nonMulSix_iff i j d).mpr ⟨by dsimp [j]; omega, hp⟩; exact ⟨a, j, ha⟩
/-- Exact count of filled entries in column `j : Fin 5` of `bp.partI_t1Rows i`. -/
theorem AlmostFactorBlueprint.card_partI_t1Rows_col {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) (j : Fin 5) : (Finset.univ.filter (fun a : Fin (bp.t1RowCount i) ↦
        (bp.partI_t1Rows i a j).isSome = true)).card =
      bp.nPrime + (if i.val < t then 1 else 0) + (if t % 2 = 1 ∧ j.val < 2 then 1 else 0) := by
  let full := bp.nPrime + (if i.val < t then 1 else 0); by_cases hj2 : j.val < 2
  · have hfilter : Finset.univ.filter (fun a : Fin (bp.t1RowCount i) ↦
        (bp.partI_t1Rows i a j).isSome = true) = Finset.univ := by
      ext a; simp [partI_t1Rows_isSome_iff, hj2]
    rw [hfilter, Finset.card_univ, Fintype.card_fin, AlmostFactorBlueprint.t1RowCount_def]
    simp only [hj2, and_true]; split_ifs <;> omega
  · refine (Finset.card_bij (fun (a : Fin (bp.t1RowCount i)) ha ↦
        (⟨a.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          partI_t1Rows_isSome_iff, hj2, or_false] at ha; exact ha⟩ : Fin full))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := full)) h))
      (fun b _ ↦ ⟨⟨b.val, by rw [AlmostFactorBlueprint.t1RowCount_def]; have := b.isLt; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, partI_t1Rows_isSome_iff, hj2,
          or_false]; exact b.isLt, rfl⟩)).trans ?_
    simp [full, hj2]
/-- Combined `T¹` subarray interface for Section 5 (`BalancedStarArrays`). -/
theorem AlmostFactorBlueprint.exists_t1Subarray {g t : ℕ} (bp : AlmostFactorBlueprint g t)
    (i : Fin 6) : ∃ (r1 : ℕ) (T1 : Fin r1 → Fin 5 → Option ℕ),
      r1 = bp.nPrime + (if i.val < t then 1 else 0) + t % 2 ∧
      (∀ a j d, T1 a j = some d → d % 6 = j.val + 1 ∧ 1 ≤ d ∧ d ≤ (6 * g - 2) / 2) ∧
      ((((6 * g - 2) / 2) % 6 = 5 ∧ ∀ a j, (T1 a j).isSome = true) ∨
        (((6 * g - 2) / 2) % 6 < 5 ∧ ∃ a₀ : Fin r1,
          (∀ j : Fin 5, ((T1 a₀ j).isSome = true ↔ j.val < ((6 * g - 2) / 2) % 6)) ∧
          ∀ a : Fin r1, a ≠ a₀ → ∀ j : Fin 5, (T1 a j).isSome = true)) ∧
      (∀ a₁ j₁ a₂ j₂ d, T1 a₁ j₁ = some d → T1 a₂ j₂ = some d → a₁ = a₂ ∧ j₁ = j₂) ∧
      (∀ d : ℕ, (∃ a j, T1 a j = some d) ↔ (d % 6 ≠ 0 ∧ ∃ p : Fin g × Fin 5,
        bp.toPartIBaseFactor.resClass p.1 p.2 = i ∧ bp.toPartIBaseFactor.cycDiff p.1 p.2 = d)) ∧
      (∀ j : Fin 5, (Finset.univ.filter (fun a : Fin r1 ↦ (T1 a j).isSome = true)).card =
        bp.nPrime + (if i.val < t then 1 else 0) + (if t % 2 = 1 ∧ j.val < 2 then 1 else 0)) :=
  ⟨bp.t1RowCount i, bp.partI_t1Rows i, bp.t1RowCount_def i,
    fun a j d hd ↦ ⟨bp.partI_t1Rows_mod_six i a j d hd, bp.partI_t1Rows_bounds i a j d hd⟩,
    bp.partI_t1Rows_shape i, bp.partI_t1Rows_injective i, bp.partI_t1Rows_iff i,
    bp.card_partI_t1Rows_col i⟩
end BlueprintLifting
section Lemma41
/-- Section 4 Part I `5`-star factors of `K_{6g} - I` from `bp : AlmostFactorBlueprint g t`. -/
theorem partI_factors_of_blueprint {g t : ℕ} (bp : AlmostFactorBlueprint g t) :
    ∃ factors : Fin g → Fin g →
        (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe).Subgraph,
      Pairwise (fun p q : Fin g × Fin g ↦
        Disjoint (factors p.1 p.2).edgeSet (factors q.1 q.2).edgeSet) ∧
      Pairwise (fun s₁ s₂ : Fin g ↦
        Disjoint (⋃ a, (factors s₁ a).edgeSet) (⋃ a, (factors s₂ a).edgeSet)) ∧
      ∀ s : Fin g, IsUniformFactor
        (completeGraph (Fin (6 * g)) \ (antipodalSubgraph (6 * g)).spanningCoe)
        (starModel 5) (factors s) :=
  ⟨bp.toPartIBaseFactor.shiftedFactor, bp.toPartIBaseFactor.pairwise_disjoint_shiftedFactor,
    bp.toPartIBaseFactor.disjoint_edges_shift, bp.toPartIBaseFactor.isUniformFactor_shift⟩
private def directFiveStar {v : ℕ} (s a : Fin v) : RawStar (Fin (6 * v)) 5 where
  center := ⟨6 * a.val, by have := a.isLt; omega⟩
  leaves k := ⟨6 * ((a.val + s.val) % v) + (k.val + 1), by
    have hv : 0 < v := by have := a.isLt; omega
    have := Nat.mod_lt (a.val + s.val) hv; have := k.isLt; omega⟩
private theorem fin_add_mod_inj {v : ℕ} (x₁ x₂ y : Fin v)
    (h : (x₁.val + y.val) % v = (x₂.val + y.val) % v) : x₁ = x₂ := by
  rw [add_mod_of_lt_two_mul x₁.isLt y.isLt, add_mod_of_lt_two_mul x₂.isLt y.isLt] at h
  have := x₁.isLt; have := x₂.isLt; split_ifs at h <;> exact Fin.ext (by omega)
private theorem directFiveStar_bijective {v : ℕ} (s : Fin v) :
    Function.Bijective (fun p : Fin v × (Unit ⊕ Fin 5) ↦ (directFiveStar s p.1).vertex p.2) := by
  have hcard : Fintype.card (Fin v × (Unit ⊕ Fin 5)) = Fintype.card (Fin (6 * v)) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ heq ↦ ?_, hcard⟩
  dsimp only at heq; have hv := congrArg Fin.val heq
  rcases w₁ with ⟨⟩ | k₁ <;> rcases w₂ with ⟨⟩ | k₂ <;>
    simp only [RawStar.vertex_inl, RawStar.vertex_inr, directFiveStar] at hv
  · exact Prod.ext (show a₁ = a₂ from Fin.ext (by omega)) rfl
  · have := k₂.isLt; omega
  · have := k₁.isLt; omega
  · have := k₁.isLt; have := k₂.isLt
    exact Prod.ext (fin_add_mod_inj a₁ a₂ s (by omega)) (congrArg Sum.inr (Fin.ext (by omega)))
/-- Unconditional existence of `v` pairwise edge-disjoint uniform `5`-star factors of `K_{6v}`. -/
theorem partI_exists_fiveStarFactors (v : ℕ) :
    ∃ factors : Fin v → Fin v → (completeGraph (Fin (6 * v))).Subgraph,
      Pairwise (fun p q : Fin v × Fin v ↦
        Disjoint (factors p.1 p.2).edgeSet (factors q.1 q.2).edgeSet) ∧
      Pairwise (fun i j : Fin v ↦
        Disjoint (⋃ a, (factors i a).edgeSet) (⋃ a, (factors j a).edgeSet)) ∧
      ∀ i : Fin v, IsUniformFactor (completeGraph (Fin (6 * v))) (starModel 5) (factors i) := by
  have hadj : ∀ (s a : Fin v) (k : Fin 5), (completeGraph (Fin (6 * v))).Adj
      (directFiveStar s a).center ((directFiveStar s a).leaves k) := fun s a k h ↦ by
    have hv := congrArg Fin.val h; dsimp [directFiveStar] at hv; have := k.isLt; omega
  have hembed : ∀ s a : Fin v, (directFiveStar s a).IsEmbeddedIn (completeGraph (Fin (6 * v))) :=
    fun s a ↦ RawStar.isEmbeddedIn_iff.mpr ⟨fun x y hxy ↦ congrArg Prod.snd
      ((directFiveStar_bijective s).1 (a₁ := (a, x)) (a₂ := (a, y)) hxy), hadj s a⟩
  let factors (s a : Fin v) := (directFiveStar s a).toSubgraph _ (hembed s a)
  have hpdisj : Pairwise (fun p q : Fin v × Fin v ↦
      Disjoint (factors p.1 p.2).edgeSet (factors q.1 q.2).edgeSet) := by
    intro ⟨s₁, a₁⟩ ⟨s₂, a₂⟩ hne; rw [Set.disjoint_left]; intro e he₁ he₂
    dsimp [factors] at he₁ he₂; rw [RawStar.edgeSet_toSubgraph] at he₁ he₂
    obtain ⟨k₁, rfl⟩ := he₁; obtain ⟨k₂, hk₂⟩ := he₂
    obtain ⟨hc, hl⟩ : (directFiveStar s₁ a₁).center = (directFiveStar s₂ a₂).center ∧
        (directFiveStar s₁ a₁).leaves k₁ = (directFiveStar s₂ a₂).leaves k₂ := by
      rcases Sym2.eq_iff.mp hk₂ with ⟨hc, hl⟩ | ⟨hcl, -⟩; · exact ⟨hc.symm, hl.symm⟩
      · exfalso; have hv := congrArg Fin.val hcl; dsimp [directFiveStar] at hv
        have := k₁.isLt; omega
    obtain rfl : a₁ = a₂ := by
      have hv := congrArg Fin.val hc; dsimp [directFiveStar] at hv; exact Fin.ext (by omega)
    have hl_val := congrArg Fin.val hl; dsimp [directFiveStar] at hl_val
    have := k₁.isLt; have := k₂.isLt
    have hmod : (a₁.val + s₁.val) % v = (a₁.val + s₂.val) % v := by omega
    rw [Nat.add_comm a₁.val s₁.val, Nat.add_comm a₁.val s₂.val] at hmod
    exact hne (Prod.ext (fin_add_mod_inj s₁ s₂ a₁ hmod) rfl)
  refine ⟨factors, hpdisj, fun s₁ s₂ hs ↦ ?_, fun s ↦ (isUniformFactor_of_bijective_stars _
    (directFiveStar s) (directFiveStar_bijective s) (hadj s)).2⟩
  dsimp only; rw [Set.disjoint_iUnion_left]; intro a₁; rw [Set.disjoint_iUnion_right]; intro a₂
  exact @hpdisj (s₁, a₁) (s₂, a₂) (fun h ↦ hs (congrArg Prod.fst h))
end Lemma41
end Papers.arxiv_2312_09371
